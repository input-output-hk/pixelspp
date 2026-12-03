// Canonical wire codecs for hoskinson/pixelspp_custody (design.md lines 195-210):
// - Slot sealing nonce (12B) and AAD (124B)
// - Immutable sealed snapshot ("PXPS" v3)
// - WAL intent record ("PXPW" v3, 120B — metadata & digest only, zero secrets/signatures)
// - Monotonic authenticated .anchor ("PXPA" v3, 120B fixed prefix + bounded attestation <= 4096B)

///|
pub let pxp_wal_record_len : Int = 120

///|
pub let pxp_anchor_prefix_len : Int = 120

///|
pub let pxp_max_attestation_len : Int = 4096

///|
pub let pxp_slot_plaintext_len : Int = 192

///|
pub let pxp_slot_tag_len : Int = 16

///|
pub let pxp_slot_record_len : Int = 212

///|
pub let pxp_share_wire_len : Int = 183

///|
/// Builds the 12-byte AES-256-GCM-SIV slot nonce: `u32(0) || u64(index)` (design.md line 195).
pub fn build_slot_seal_nonce(index : UInt32) -> Bytes {
  let out : Array[Byte] = Array(capacity=12)
  push_u32_be(out, 0U)
  push_u64_be(out, index.to_uint64())
  Bytes::from_array(out)
}

///|
/// Builds the 124-byte AES-256-GCM-SIV slot AAD (design.md line 195):
/// `"PXP-SLOT-SEAL-v1" || identity[32] || ppid[32] || u64(generation) || u32(index) || previous_anchor_digest[32]`
pub fn build_slot_seal_aad(
  identity : Bytes32,
  ppid : Bytes32,
  generation : UInt64,
  index : UInt32,
  previous_anchor_digest : Bytes32,
) -> Bytes {
  let out : Array[Byte] = Array(capacity=124)
  push_bytes(out, ascii_bytes("PXP-SLOT-SEAL-v1"))
  push_bytes(out, identity.to_bytes())
  push_bytes(out, ppid.to_bytes())
  push_u64_be(out, generation)
  push_u32_be(out, index)
  push_bytes(out, previous_anchor_digest.to_bytes())
  Bytes::from_array(out)
}

///|
/// One sealed live slot entry inside an immutable PXPS v3 snapshot.
#derive(Debug, Eq)
pub(all) struct SealedSlotRecord {
  index : UInt32
  ciphertext : Bytes
  tag : Bytes
}

///|
pub fn SealedSlotRecord::new(
  index : UInt32,
  ciphertext : Bytes,
  tag : Bytes,
) -> Result[SealedSlotRecord, CustodyStatus] {
  if ciphertext.length() != pxp_slot_plaintext_len ||
    tag.length() != pxp_slot_tag_len {
    return Err(Invalid)
  }
  Ok({ index, ciphertext, tag })
}

///|
/// Decoded immutable sealed snapshot ("PXPS" v3, design.md lines 199-207).
#derive(Debug, Eq)
pub(all) struct SealedSnapshot {
  identity : Bytes32
  ppid : Bytes32
  generation : UInt64
  previous_anchor_digest : Bytes32
  state : SnapshotState
  closed_slots : UInt32
  finalized_history_head : Bytes32
  local_burn : Bool
  burn_count : UInt32
  ell : UInt32
  bitmap : Bytes
  live_records : Array[SealedSlotRecord]
}

///|
fn check_bitmap_reserved_bits(bitmap : Bytes, ell : UInt32) -> Bool {
  let expected_len = ((ell + 7U) / 8U).reinterpret_as_int()
  if bitmap.length() != expected_len {
    return false
  }
  let rem = (ell & 7U).reinterpret_as_int()
  if rem != 0 {
    let last = bitmap[expected_len - 1].to_int()
    let valid_mask = (1 << rem) - 1
    if (last & valid_mask.lnot()) != 0 {
      return false
    }
  }
  true
}

///|
/// Validates all structural invariants of a SealedSnapshot before encoding or after decoding.
pub fn SealedSnapshot::validate(self : SealedSnapshot) -> Result[Unit, CustodyStatus] {
  if !is_valid_ell(self.ell) {
    return Err(Invalid)
  }
  if !check_bitmap_reserved_bits(self.bitmap, self.ell) {
    return Err(Invalid)
  }
  match self.state {
    Active => ()
    Inactive | Retired => if self.local_burn { return Err(Invalid) }
  }
  let bm = bytes_to_fixed(self.bitmap)
  let occupied = bitmap_occupied_count(bm, self.ell)
  let expected_live = self.ell - occupied
  if self.live_records.length().reinterpret_as_uint() != expected_live {
    return Err(Invalid)
  }
  match self.state {
    Retired =>
      if occupied != self.ell || self.live_records.length() != 0 {
        return Err(Invalid)
      }
    _ => ()
  }
  let mut has_prev = false
  let mut prev_idx = 0U
  for i = 0; i < self.live_records.length(); i = i + 1 {
    let rec = self.live_records[i]
    if rec.index >= self.ell {
      return Err(Invalid)
    }
    if has_prev && rec.index <= prev_idx {
      return Err(Invalid)
    }
    if bitmap_get(bm, rec.index) {
      // Burned bit MUST NOT have a live sealed record.
      return Err(Invalid)
    }
    if rec.ciphertext.length() != pxp_slot_plaintext_len ||
      rec.tag.length() != pxp_slot_tag_len {
      return Err(Invalid)
    }
    has_prev = true
    prev_idx = rec.index
  }
  Ok(())
}

///|
/// Encodes a validated SealedSnapshot into exact canonical "PXPS" v3 bytes.
pub fn SealedSnapshot::encode(
  self : SealedSnapshot,
) -> Result[Bytes, CustodyStatus] {
  match self.validate() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let total_cap = 162 +
    self.bitmap.length() +
    self.live_records.length() * pxp_slot_record_len
  let out : Array[Byte] = Array(capacity=total_cap)
  push_bytes(out, ascii_bytes("PXPS"))
  push_u32_be(out, 3U)
  push_bytes(out, self.identity.to_bytes())
  push_bytes(out, self.ppid.to_bytes())
  push_u64_be(out, self.generation)
  push_bytes(out, self.previous_anchor_digest.to_bytes())
  out.push(self.state.to_byte())
  push_u32_be(out, self.closed_slots)
  push_bytes(out, self.finalized_history_head.to_bytes())
  out.push(if self.local_burn { b'\x01' } else { b'\x00' })
  push_u32_be(out, self.burn_count)
  push_u32_be(out, self.ell)
  push_bytes(out, self.bitmap)
  push_u32_be(out, self.live_records.length().reinterpret_as_uint())
  for i = 0; i < self.live_records.length(); i = i + 1 {
    let rec = self.live_records[i]
    push_u32_be(out, rec.index)
    push_bytes(out, rec.ciphertext)
    push_bytes(out, rec.tag)
  }
  Ok(Bytes::from_array(out))
}

///|
/// Strictly decodes canonical "PXPS" v3 bytes, rejecting bad magic/version,
/// non-zero reserved bits, unsorted/duplicate indices, live records on burned
/// bits, retired snapshots with live records, truncation, or trailing bytes.
pub fn SealedSnapshot::decode(
  raw : Bytes,
) -> Result[SealedSnapshot, CustodyStatus] {
  if raw.length() < 162 {
    return Err(Invalid)
  }
  if raw[0] != b'P' || raw[1] != b'X' || raw[2] != b'P' || raw[3] != b'S' {
    return Err(Invalid)
  }
  if read_u32_be(raw, 4) != 3U {
    return Err(Invalid)
  }
  let identity = match Bytes32::from_bytes(slice_bytes(raw, 8, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let ppid = match Bytes32::from_bytes(slice_bytes(raw, 40, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let generation = read_u64_be(raw, 72)
  let previous_anchor_digest = match
    Bytes32::from_bytes(slice_bytes(raw, 80, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let state = match SnapshotState::from_byte(raw[112]) {
    Some(s) => s
    None => return Err(Invalid)
  }
  let closed_slots = read_u32_be(raw, 113)
  let finalized_history_head = match
    Bytes32::from_bytes(slice_bytes(raw, 117, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let local_burn = if raw[149] == b'\x00' {
    false
  } else if raw[149] == b'\x01' {
    true
  } else {
    return Err(Invalid)
  }
  let burn_count = read_u32_be(raw, 150)
  let ell = read_u32_be(raw, 154)
  if !is_valid_ell(ell) {
    return Err(Invalid)
  }
  let bmlen = ((ell + 7U) / 8U).reinterpret_as_int()
  if raw.length() < 162 + bmlen {
    return Err(Invalid)
  }
  let bitmap = slice_bytes(raw, 158, bmlen)
  let live_count = read_u32_be(raw, 158 + bmlen)
  if live_count > ell {
    return Err(Invalid)
  }
  let live_int = live_count.reinterpret_as_int()
  let expected_total = 162 + bmlen + live_int * pxp_slot_record_len
  if raw.length() != expected_total {
    return Err(Invalid)
  }
  let live_records : Array[SealedSlotRecord] = Array(capacity=live_int)
  let mut off = 162 + bmlen
  for i = 0; i < live_int; i = i + 1 {
    let idx = read_u32_be(raw, off)
    let ct = slice_bytes(raw, off + 4, pxp_slot_plaintext_len)
    let tag = slice_bytes(raw, off + 4 + pxp_slot_plaintext_len, pxp_slot_tag_len)
    live_records.push({ index: idx, ciphertext: ct, tag })
    off = off + pxp_slot_record_len
  }
  let snap : SealedSnapshot = {
    identity,
    ppid,
    generation,
    previous_anchor_digest,
    state,
    closed_slots,
    finalized_history_head,
    local_burn,
    burn_count,
    ell,
    bitmap,
    live_records,
  }
  match snap.validate() {
    Err(e) => Err(e)
    Ok(_) => Ok(snap)
  }
}

///|
/// Intent-only wal.v3 record ("PXPW" v3, 120 bytes, design.md line 209).
/// Contains ONLY metadata and snapshot_digest; grants no recovery authority
/// and carries zero secret components or unpublished signatures.
#derive(Debug, Eq)
pub(all) struct WalIntentRecord {
  identity : Bytes32
  epoch : UInt64
  generation : UInt64
  previous_anchor_digest : Bytes32
  snapshot_digest : Bytes32
}

///|
pub fn WalIntentRecord::encode(self : WalIntentRecord) -> Bytes {
  let out : Array[Byte] = Array(capacity=pxp_wal_record_len)
  push_bytes(out, ascii_bytes("PXPW"))
  push_u32_be(out, 3U)
  push_bytes(out, self.identity.to_bytes())
  push_u64_be(out, self.epoch)
  push_u64_be(out, self.generation)
  push_bytes(out, self.previous_anchor_digest.to_bytes())
  push_bytes(out, self.snapshot_digest.to_bytes())
  Bytes::from_array(out)
}

///|
pub fn WalIntentRecord::decode_at(
  raw : Bytes,
  off : Int,
) -> Result[WalIntentRecord, CustodyStatus] {
  if off < 0 || off + pxp_wal_record_len > raw.length() {
    return Err(Invalid)
  }
  if raw[off] != b'P' ||
    raw[off + 1] != b'X' ||
    raw[off + 2] != b'P' ||
    raw[off + 3] != b'W' {
    return Err(Invalid)
  }
  if read_u32_be(raw, off + 4) != 3U {
    return Err(Invalid)
  }
  let identity = match Bytes32::from_bytes(slice_bytes(raw, off + 8, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let epoch = read_u64_be(raw, off + 40)
  let generation = read_u64_be(raw, off + 48)
  let previous_anchor_digest = match
    Bytes32::from_bytes(slice_bytes(raw, off + 56, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let snapshot_digest = match
    Bytes32::from_bytes(slice_bytes(raw, off + 88, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  Ok({ identity, epoch, generation, previous_anchor_digest, snapshot_digest })
}

///|
/// Parses all complete 120-byte intent records from wal.v3 (tolerant of a
/// torn tail during crash recovery because WAL grants zero recovery authority;
/// returns `(complete_records, had_torn_tail)`).
pub fn parse_wal_intents(raw : Bytes) -> (Array[WalIntentRecord], Bool) {
  let out : Array[WalIntentRecord] = []
  let mut off = 0
  let mut torn = false
  while off + pxp_wal_record_len <= raw.length() {
    match WalIntentRecord::decode_at(raw, off) {
      Ok(rec) => {
        out.push(rec)
        off = off + pxp_wal_record_len
      }
      Err(_) => {
        torn = true
        break
      }
    }
  }
  if off != raw.length() {
    torn = true
  }
  (out, torn)
}

///|
/// Monotonic authenticated anchor ("PXPA" v3, design.md line 209).
/// Fixed 120-byte prefix hashed with SHA-256 for chaining; attestation bounded
/// to 1..4096 bytes and verified under the pinned provider verification key.
#derive(Debug, Eq)
pub(all) struct AnchorRecord {
  identity : Bytes32
  epoch : UInt64
  generation : UInt64
  previous_anchor_digest : Bytes32
  snapshot_digest : Bytes32
  attestation : Bytes
}

///|
/// Builds the exact 120-byte signed/chained prefix for "PXPA" v3.
pub fn build_anchor_prefix(
  identity : Bytes32,
  epoch : UInt64,
  generation : UInt64,
  previous_anchor_digest : Bytes32,
  snapshot_digest : Bytes32,
) -> Bytes {
  let out : Array[Byte] = Array(capacity=pxp_anchor_prefix_len)
  push_bytes(out, ascii_bytes("PXPA"))
  push_u32_be(out, 3U)
  push_bytes(out, identity.to_bytes())
  push_u64_be(out, epoch)
  push_u64_be(out, generation)
  push_bytes(out, previous_anchor_digest.to_bytes())
  push_bytes(out, snapshot_digest.to_bytes())
  Bytes::from_array(out)
}

///|
pub fn AnchorRecord::prefix_bytes(self : AnchorRecord) -> Bytes {
  build_anchor_prefix(
    self.identity,
    self.epoch,
    self.generation,
    self.previous_anchor_digest,
    self.snapshot_digest,
  )
}

///|
/// Anchor chaining digest = SHA-256 of the fixed 120-byte prefix through
/// `snapshot_digest` (design.md line 209).
pub fn AnchorRecord::digest(self : AnchorRecord) -> Bytes32 {
  sha256_bytes(self.prefix_bytes())
}

///|
pub fn AnchorRecord::encode(self : AnchorRecord) -> Result[Bytes, CustodyStatus] {
  let alen = self.attestation.length()
  if alen < 1 || alen > pxp_max_attestation_len {
    return Err(Invalid)
  }
  let out : Array[Byte] = Array(capacity=pxp_anchor_prefix_len + 4 + alen)
  push_bytes(out, self.prefix_bytes())
  push_u32_be(out, alen.reinterpret_as_uint())
  push_bytes(out, self.attestation)
  Ok(Bytes::from_array(out))
}

///|
pub fn AnchorRecord::decode(raw : Bytes) -> Result[AnchorRecord, CustodyStatus] {
  if raw.length() < pxp_anchor_prefix_len + 4 {
    return Err(Invalid)
  }
  if raw[0] != b'P' || raw[1] != b'X' || raw[2] != b'P' || raw[3] != b'A' {
    return Err(Invalid)
  }
  if read_u32_be(raw, 4) != 3U {
    return Err(Invalid)
  }
  let identity = match Bytes32::from_bytes(slice_bytes(raw, 8, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let epoch = read_u64_be(raw, 40)
  let generation = read_u64_be(raw, 48)
  let previous_anchor_digest = match
    Bytes32::from_bytes(slice_bytes(raw, 56, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let snapshot_digest = match
    Bytes32::from_bytes(slice_bytes(raw, 88, 32)) {
    Some(v) => v
    None => return Err(Invalid)
  }
  let alen_u32 = read_u32_be(raw, 120)
  if alen_u32 < 1U || alen_u32 > pxp_max_attestation_len.reinterpret_as_uint() {
    return Err(Invalid)
  }
  let alen = alen_u32.reinterpret_as_int()
  if raw.length() != pxp_anchor_prefix_len + 4 + alen {
    return Err(Invalid)
  }
  let attestation = slice_bytes(raw, 124, alen)
  Ok({
    identity,
    epoch,
    generation,
    previous_anchor_digest,
    snapshot_digest,
    attestation,
  })
}
