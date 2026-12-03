// Protocol types, domain derivations, parameter validation, Bloom rejection
// sampling, lowest-(position, selector) selection, and finalized-history rules
// for hoskinson/pixelspp_custody (design.md, PXP-006, PXP-007, PXP-012..014,
// PXP-030..033).

///|
/// Exact Pixels++ v0.1 C11 ABI / custody status codes (design.md lines 129-133).
#derive(Debug, Eq)
pub(all) enum CustodyStatus {
  Ok
  Invalid
  Punctured
  Limit
  NotReady
  Policy
  Resource
  Entropy
  Storage
  Fenced
  CryptoFault
  HashFailure
}

///|
pub fn CustodyStatus::to_code(self : CustodyStatus) -> Int32 {
  match self {
    Ok => 0
    Invalid => 1
    Punctured => 2
    Limit => 3
    NotReady => 4
    Policy => 5
    Resource => 6
    Entropy => 7
    Storage => 8
    Fenced => 9
    CryptoFault => 10
    HashFailure => 11
  }
}

///|
/// Puncturing mode: 0 = MessageMode, 1 = SlotTagMode (PoS).
#derive(Debug, Eq)
pub(all) enum EpochMode {
  MessageMode
  SlotTagMode
}

///|
pub fn EpochMode::to_byte(self : EpochMode) -> Byte {
  match self {
    MessageMode => b'\x00'
    SlotTagMode => b'\x01'
  }
}

///|
pub fn EpochMode::from_byte(b : Byte) -> EpochMode? {
  if b == b'\x00' {
    Some(MessageMode)
  } else if b == b'\x01' {
    Some(SlotTagMode)
  } else {
    None
  }
}

///|
/// Snapshot lifecycle state stored in PXPS v3 (design.md line 207).
#derive(Debug, Eq)
pub(all) enum SnapshotState {
  Inactive
  Active
  Retired
}

///|
pub fn SnapshotState::to_byte(self : SnapshotState) -> Byte {
  match self {
    Inactive => b'\x00'
    Active => b'\x01'
    Retired => b'\x02'
  }
}

///|
pub fn SnapshotState::from_byte(b : Byte) -> SnapshotState? {
  if b == b'\x00' {
    Some(Inactive)
  } else if b == b'\x01' {
    Some(Active)
  } else if b == b'\x02' {
    Some(Retired)
  } else {
    None
  }
}

///|
/// Live controller phase (includes protective Fenced terminal state).
#derive(Debug, Eq)
pub(all) enum CustodyPhase {
  Inactive
  Ready
  Retired
  Fenced
}

///|
/// Validated Pixels++ v0.1 epoch parameters (design.md lines 20-30).
/// All fields are private so external callers must construct via `EpochParams::new` (`L-07`).
#derive(Debug, Eq)
pub struct EpochParams {
  priv mode : EpochMode
  priv network_id : Bytes32
  priv epoch : UInt64
  priv ell : UInt32
  priv k : Byte
  priv capacity : UInt32
  priv first_slot : UInt64
  priv membership_digest : Bytes32
  priv beacon : Bytes32
}

///|
pub fn EpochParams::mode(self : EpochParams) -> EpochMode {
  self.mode
}

///|
pub fn EpochParams::network_id(self : EpochParams) -> Bytes32 {
  self.network_id
}

///|
pub fn EpochParams::epoch(self : EpochParams) -> UInt64 {
  self.epoch
}

///|
pub fn EpochParams::ell(self : EpochParams) -> UInt32 {
  self.ell
}

///|
pub fn EpochParams::k(self : EpochParams) -> Byte {
  self.k
}

///|
pub fn EpochParams::capacity(self : EpochParams) -> UInt32 {
  self.capacity
}

///|
pub fn EpochParams::first_slot(self : EpochParams) -> UInt64 {
  self.first_slot
}

///|
pub fn EpochParams::membership_digest(self : EpochParams) -> Bytes32 {
  self.membership_digest
}

///|
pub fn EpochParams::beacon(self : EpochParams) -> Bytes32 {
  self.beacon
}

///|
pub fn is_valid_ell(ell : UInt32) -> Bool {
  ell == 480U || ell == 14380U || ell == 76704U
}

///|
pub fn EpochParams::new(
  mode~ : EpochMode,
  network_id~ : Bytes32,
  epoch~ : UInt64,
  ell~ : UInt32,
  k~ : Byte,
  capacity~ : UInt32,
  first_slot~ : UInt64,
  membership_digest~ : Bytes32,
  beacon~ : Bytes32,
) -> Result[EpochParams, CustodyStatus] {
  if !is_valid_ell(ell) {
    return Err(Invalid)
  }
  let k_u32 = k.to_uint()
  if k_u32 < 1U || k_u32 > 16U {
    return Err(Invalid)
  }
  let max_cap = ell / (2U * k_u32)
  if capacity < 1U || capacity > max_cap {
    return Err(Invalid)
  }
  match mode {
    MessageMode => if first_slot != 0UL { return Err(Invalid) }
    SlotTagMode => {
      // Check first_slot + capacity - 1 does not overflow u64.
      let span : UInt64 = (capacity - 1U).to_uint64()
      if first_slot > 0xffff_ffff_ffff_ffffUL - span {
        return Err(Invalid)
      }
    }
  }
  Ok({
    mode,
    network_id,
    epoch,
    ell,
    k,
    capacity,
    first_slot,
    membership_digest,
    beacon,
  })
}

///|
/// Canonical 126-byte parameter block (design.md lines 23-25):
/// "PXP1" || u8(mode) || network_id[32] || u64(epoch) || u32(ell) ||
/// u8(k) || u32(capacity) || u64(first_slot) || membership_digest[32] || beacon[32]
pub fn EpochParams::encode(self : EpochParams) -> Bytes {
  let out : Array[Byte] = Array(capacity=126)
  push_bytes(out, ascii_bytes("PXP1"))
  out.push(self.mode.to_byte())
  push_bytes(out, self.network_id.to_bytes())
  push_u64_be(out, self.epoch)
  push_u32_be(out, self.ell)
  out.push(self.k)
  push_u32_be(out, self.capacity)
  push_u64_be(out, self.first_slot)
  push_bytes(out, self.membership_digest.to_bytes())
  push_bytes(out, self.beacon.to_bytes())
  Bytes::from_array(out)
}

///|
/// `ppid = SHA256("PXP-PP-v1" || params)` (design.md line 26).
pub fn EpochParams::ppid(self : EpochParams) -> Bytes32 {
  let out : Array[Byte] = Array(capacity=135)
  push_bytes(out, ascii_bytes("PXP-PP-v1"))
  push_bytes(out, self.encode())
  sha256_bytes(Bytes::from_array(out))
}

///|
/// `salt = SHA256("PXP-BLOOM-SALT-v1" || ppid)` (design.md line 27).
pub fn EpochParams::salt(self : EpochParams) -> Bytes32 {
  let out : Array[Byte] = Array(capacity=49)
  push_bytes(out, ascii_bytes("PXP-BLOOM-SALT-v1"))
  push_bytes(out, self.ppid().to_bytes())
  sha256_bytes(Bytes::from_array(out))
}

///|
pub fn EpochParams::max_occupied(self : EpochParams) -> UInt32 {
  self.k.to_uint() * self.capacity
}

///|
pub fn EpochParams::bitmap_len(self : EpochParams) -> Int {
  ((self.ell + 7U) / 8U).reinterpret_as_int()
}

///|
/// External signer custody identity (design.md line 185):
/// `identity = SHA256("PXP-CUSTODY-ID-v1" || network_id[32] || member_id[32])`
pub fn derive_custody_identity(
  network_id : Bytes32,
  member_id : Bytes32,
) -> Bytes32 {
  let out : Array[Byte] = Array(capacity=81)
  push_bytes(out, ascii_bytes("PXP-CUSTODY-ID-v1"))
  push_bytes(out, network_id.to_bytes())
  push_bytes(out, member_id.to_bytes())
  sha256_bytes(Bytes::from_array(out))
}

///|
/// Initial finalized history head (design.md line 207):
/// `SHA256("PXP-HISTORY-v1" || ppid)`
pub fn derive_history_init(ppid : Bytes32) -> Bytes32 {
  let out : Array[Byte] = Array(capacity=46)
  push_bytes(out, ascii_bytes("PXP-HISTORY-v1"))
  push_bytes(out, ppid.to_bytes())
  sha256_bytes(Bytes::from_array(out))
}

///|
/// SHA-256 history chain step over authenticated canonical event digest.
pub fn derive_history_step(
  prev_head : Bytes32,
  event_digest : Bytes32,
) -> Bytes32 {
  let out : Array[Byte] = Array(capacity=64)
  push_bytes(out, prev_head.to_bytes())
  push_bytes(out, event_digest.to_bytes())
  sha256_bytes(Bytes::from_array(out))
}

///|
/// Framed canonical message (design.md line 35):
/// `m = ppid[32] || roster_digest[32] || u64(slot) || u32(payload_length) || payload`
/// Requires payload length in 1..1_048_576 and slot == 0 for MessageMode.
pub fn frame_message(
  params : EpochParams,
  roster_digest : Bytes32,
  slot : UInt64,
  payload : Bytes,
) -> Result[Bytes, CustodyStatus] {
  let plen = payload.length()
  if plen < 1 || plen > 1048576 {
    return Err(Invalid)
  }
  match params.mode {
    MessageMode => if slot != 0UL { return Err(Invalid) }
    SlotTagMode => {
      let last_slot = params.first_slot + (params.capacity - 1U).to_uint64()
      if slot < params.first_slot || slot > last_slot {
        return Err(Invalid)
      }
    }
  }
  let out : Array[Byte] = Array(capacity=76 + plen)
  push_bytes(out, params.ppid().to_bytes())
  push_bytes(out, roster_digest.to_bytes())
  push_u64_be(out, slot)
  push_u32_be(out, plen.reinterpret_as_uint())
  push_bytes(out, payload)
  Ok(Bytes::from_array(out))
}

///|
/// Puncturing tag for slot-tag mode (design.md line 37): `u64(epoch) || u64(slot)`.
pub fn slot_tag_bytes(epoch : UInt64, slot : UInt64) -> Bytes {
  let out : Array[Byte] = Array(capacity=16)
  push_u64_be(out, epoch)
  push_u64_be(out, slot)
  Bytes::from_array(out)
}

///|
/// Computes `2^256 mod ell` and `(v_256 < ceiling, v_256 mod ell)` in exact
/// unsigned 256-bit arithmetic without overflow (design.md line 61).
fn u256_mod_and_check_ceiling(hash_32 : Bytes, ell : UInt32) -> (Bool, UInt32) {
  let ell64 = ell.to_uint64()
  // Compute rem256 = 2^256 mod ell: start with 1, multiply by 256 thirty-two times mod ell.
  let mut rem256 = 1UL
  for i = 0; i < 32; i = i + 1 {
    rem256 = (rem256 * 256UL) % ell64
  }
  // ceiling = 2^256 - rem256.
  // If rem256 == 0, every 256-bit value is < 2^256 (always accepted).
  // Otherwise, ceiling has bytes:
  //   0xff, ..., 0xff (bytes 0..23), then u64_be(0 - rem256) (bytes 24..31),
  //   since rem256 < ell <= 76704 < 2^64.
  let mut lt_ceiling = true
  if rem256 != 0UL {
    let mut all_ff = true
    for i = 0; i < 24; i = i + 1 {
      if hash_32[i] != b'\xff' {
        all_ff = false
        break
      }
    }
    if all_ff {
      let low64 = read_u64_be(hash_32, 24)
      let ceil_low64 = 0UL - rem256
      if low64 >= ceil_low64 {
        lt_ceiling = false
      }
    }
  }
  let mut acc = 0UL
  for i = 0; i < 32; i = i + 1 {
    acc = (acc * 256UL + hash_32[i].to_uint64()) % ell64
  }
  (lt_ceiling, acc.to_uint())
}

///|
/// Evaluates independent Bloom hash `H_BF_j(tag)` with exact rejection sampling
/// up to 128 draws (design.md line 61).
pub fn eval_h_bf(
  salt : Bytes32,
  ell : UInt32,
  selector : Byte,
  tag : Bytes,
) -> Result[UInt32, CustodyStatus] {
  if !is_valid_ell(ell) {
    return Err(Invalid)
  }
  let pfx = ascii_bytes("PXP-V1-H_BF")
  let tlen = tag.length().reinterpret_as_uint()
  let salt_bytes = salt.to_bytes()
  for a = 0U; a < 128U; a = a + 1U {
    let buf : Array[Byte] = Array(capacity=11 + 32 + 1 + 4 + 4 + tag.length())
    push_bytes(buf, pfx)
    push_bytes(buf, salt_bytes)
    buf.push(selector)
    push_u32_be(buf, a)
    push_u32_be(buf, tlen)
    push_bytes(buf, tag)
    let digest = sha256_bytes(Bytes::from_array(buf)).to_bytes()
    let (ok, pos) = u256_mod_and_check_ceiling(digest, ell)
    if ok {
      return Ok(pos)
    }
  }
  Err(HashFailure)
}

///|
/// Computes all `k` Bloom positions for `tag`.
pub fn eval_all_positions(
  params : EpochParams,
  tag : Bytes,
) -> Result[Array[UInt32], CustodyStatus] {
  let salt = params.salt()
  let k_int = params.k.to_int()
  let out : Array[UInt32] = Array(capacity=k_int)
  for j = 0; j < k_int; j = j + 1 {
    match eval_h_bf(salt, params.ell, j.to_byte(), tag) {
      Ok(pos) => out.push(pos)
      Err(e) => return Err(e)
    }
  }
  Ok(out)
}

///|
/// LSB-first bitmap bit test (design.md line 207).
fn bitmap_get(bitmap : FixedArray[Byte], idx : UInt32) -> Bool {
  let byte_idx = (idx >> 3).reinterpret_as_int()
  let bit_idx = (idx & 7U).reinterpret_as_int()
  ((bitmap[byte_idx].to_int() >> bit_idx) & 1) != 0
}

///|
/// LSB-first bitmap bit set (design.md line 207).
fn bitmap_set(bitmap : FixedArray[Byte], idx : UInt32) -> Unit {
  let byte_idx = (idx >> 3).reinterpret_as_int()
  let bit_idx = (idx & 7U).reinterpret_as_int()
  bitmap[byte_idx] = bitmap[byte_idx] | (1 << bit_idx).to_byte()
}

///|
/// Counts occupied (burned = 1) bits in bitmap over `0..ell-1`.
fn bitmap_occupied_count(bitmap : FixedArray[Byte], ell : UInt32) -> UInt32 {
  let mut count = 0U
  for i = 0U; i < ell; i = i + 1U {
    if bitmap_get(bitmap, i) {
      count = count + 1U
    }
  }
  count
}

///|
/// Selects lexicographically least live `(position, selector)` among `positions`
/// (design.md line 63, PXP-002). Returns `None` iff all `k` positions are already burned.
fn select_min_live_position(
  bitmap : FixedArray[Byte],
  positions : Array[UInt32],
) -> (UInt32, Byte)? {
  let mut best : (UInt32, Byte)? = None
  for j = 0; j < positions.length(); j = j + 1 {
    let pos = positions[j]
    if !bitmap_get(bitmap, pos) {
      let sel = j.to_byte()
      match best {
        None => best = Some((pos, sel))
        Some((bpos, bsel)) =>
          if pos < bpos || (pos == bpos && sel < bsel) {
            best = Some((pos, sel))
          }
      }
    }
  }
  best
}

///|
/// Exact PoS epoch schedule preflight (design.md line 107, PXP-006).
/// Simulates burns for every slot `first_slot..first_slot+capacity-1` from an
/// empty bitmap and rejects if any slot is already fully marked, any hash fails,
/// or the occupancy ceiling `k * capacity` would be exceeded.
pub fn preflight_pos_schedule(
  params : EpochParams,
) -> Result[UInt32, CustodyStatus] {
  match params.mode {
    MessageMode => Ok(0U)
    SlotTagMode => {
      let bm = FixedArray::make(params.bitmap_len(), b'\x00')
      let max_occ = params.max_occupied()
      for offset = 0U; offset < params.capacity; offset = offset + 1U {
        let slot = params.first_slot + offset.to_uint64()
        let tag = slot_tag_bytes(params.epoch, slot)
        let positions = match eval_all_positions(params, tag) {
          Ok(p) => p
          Err(e) => return Err(e)
        }
        match select_min_live_position(bm, positions) {
          None => return Err(Punctured)
          Some(_) => ()
        }
        for i = 0; i < positions.length(); i = i + 1 {
          bitmap_set(bm, positions[i])
        }
        if bitmap_occupied_count(bm, params.ell) > max_occ {
          return Err(Limit)
        }
      }
      Ok(bitmap_occupied_count(bm, params.ell))
    }
  }
}

///|
/// 144-byte public key registration (`pk[96] || pop[48]`, design.md line 95).
#derive(Debug, Eq)
pub struct RegistrationRecord {
  priv raw : Bytes
}

///|
pub fn RegistrationRecord::from_bytes(b : Bytes) -> RegistrationRecord? {
  if b.length() != 144 {
    None
  } else {
    Some({ raw: b })
  }
}

///|
pub fn RegistrationRecord::to_bytes(self : RegistrationRecord) -> Bytes {
  self.raw
}

///|
pub fn RegistrationRecord::pk_bytes(self : RegistrationRecord) -> Bytes {
  slice_bytes(self.raw, 0, 96)
}

///|
pub fn RegistrationRecord::pop_bytes(self : RegistrationRecord) -> Bytes {
  slice_bytes(self.raw, 96, 48)
}

///|
/// Authenticated finalized closure or message-puncture stream event (`PXP-007`).
#derive(Debug, Eq)
pub(all) struct FinalizedEvent {
  /// Sequence index: for SlotTagMode, `slot - first_slot`; for MessageMode, 0-based stream index.
  seq_index : UInt32
  /// Slot number (for SlotTagMode) or 0 (for MessageMode).
  slot : UInt64
  /// Tag bytes to puncture (`u64(epoch) || u64(slot)` for SlotTagMode, framed `m` for MessageMode).
  tag : Bytes
  /// Canonical authenticated digest of this finalized consensus event.
  event_digest : Bytes32
}

///|
/// Authenticated epoch activation / open manifest supplied by the consensus adapter.
#derive(Debug, Eq)
pub(all) struct EpochActivation {
  params : EpochParams
  member_id : Bytes32
  member_index : UInt16
  roster_digest : Bytes32
  registration : RegistrationRecord
  /// Ordered authenticated finalized events from index 0 up to the current consensus finality head.
  finalized_history : Array[FinalizedEvent]
}

///|
/// Public summary of current custody state (NEVER contains secret slot bytes or keys).
#derive(Debug, Eq)
pub(all) struct CustodySnapshotSummary {
  phase : CustodyPhase
  identity : Bytes32
  ppid : Bytes32
  epoch : UInt64
  generation : UInt64
  anchor_digest : Bytes32
  snapshot_digest : Bytes32
  closed_slots : UInt32
  finalized_history_head : Bytes32
  local_burn : Bool
  burn_count : UInt32
  occupied_bits : UInt32
  live_count : UInt32
}
