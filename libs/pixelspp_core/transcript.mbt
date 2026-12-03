///|
/// Canonical domain separation constants, message and PoS slot-tag framing,
/// RFC 9380 scalar/curve hash inputs, and batch verdict digests
/// (`PXP-001`, `PXP-004`, `PXP-021`, `PXP-028`).

///|
pub const MIN_PAYLOAD_LEN : Int = 1

///|
pub const MAX_PAYLOAD_LEN : Int = 1048576

///|
pub const FRAMED_MESSAGE_HEADER_LEN : Int = 76

///|
pub const POS_SLOT_TAG_LEN : Int = 16

///|
pub const DST_H1 : String = "PXP-V1-H1-BLS12381FR-XMD:SHA-256"

///|
pub const DST_H2 : String = "PXP-V1-H2-BLS12381G1_XMD:SHA-256_SSWU_RO_"

///|
pub const DST_H3 : String = "PXP-V1-H3-BLS12381FR-XMD:SHA-256"

///|
pub const DST_BASE_0 : String = "PXP-V1-BASE-0-BLS12381G1_XMD:SHA-256_SSWU_RO_"

///|
pub const DST_BASE_1 : String = "PXP-V1-BASE-1-BLS12381G1_XMD:SHA-256_SSWU_RO_"

///|
pub const DST_BASE_2 : String = "PXP-V1-BASE-2-BLS12381G1_XMD:SHA-256_SSWU_RO_"

///|
pub const DST_BASE_3 : String = "PXP-V1-BASE-3-BLS12381G1_XMD:SHA-256_SSWU_RO_"

///|
pub const DOMAIN_PP : String = "PXP-PP-v1"

///|
pub const DOMAIN_BLOOM_SALT : String = "PXP-BLOOM-SALT-v1"

///|
pub const DOMAIN_MEMBERS : String = "PXP-MEMBERS-v1"

///|
pub const DOMAIN_ROSTER : String = "PXP-ROSTER-v1"

///|
pub const DOMAIN_H_BF : String = "PXP-V1-H_BF"

///|
pub const DOMAIN_CUSTODY_ID : String = "PXP-CUSTODY-ID-v1"

///|
pub const DOMAIN_SLOT_SEAL : String = "PXP-SLOT-SEAL-v1"

///|
pub const DOMAIN_HISTORY : String = "PXP-HISTORY-v1"

///|
pub const DOMAIN_BATCH : String = "PXP-BATCH-v1"

///|
/// Return the exact RFC 9380 ASCII DST for transparent base `i in 0..3` (`h, h0, h1, h2`).
pub fn base_dst(index : Int) -> Result[String, CoreError] {
  match index {
    0 => Ok(DST_BASE_0)
    1 => Ok(DST_BASE_1)
    2 => Ok(DST_BASE_2)
    3 => Ok(DST_BASE_3)
    _ => Err(InvalidBaseIndex)
  }
}

///|
/// Construct the canonical `H_1` input: `ppid[32] || u32(position)`.
pub fn h1_input(ppid : Bytes32, position : BloomPosition) -> Bytes {
  let w = ByteWriter::new(36)
  w.write_bytes(ppid.as_bytes())
  w.write_u32_be(position.value())
  w.to_bytes()
}

///|
/// Construct the canonical `H_2` input: `ppid[32] || compressed_pk[96]`.
pub fn h2_input(ppid : Bytes32, pk : PubKey) -> Bytes {
  let w = ByteWriter::new(128)
  w.write_bytes(ppid.as_bytes())
  w.write_bytes(pk.as_bytes())
  w.to_bytes()
}

///|
/// Compute RFC 9380 count-1 degree-1 scalar hash `H_1(ppid || u32(position))` in `Fr`.
pub fn hash_h1_scalar(
  ppid : Bytes32,
  position : BloomPosition,
) -> Result[Scalar32, CoreError] {
  let input = h1_input(ppid, position)
  match expand_message_xmd_sha256(input, ascii_to_bytes(DST_H1), 48) {
    Err(e) => Err(e)
    Ok(uniform) => Ok(reduce_be_bytes_mod_r(uniform))
  }
}

///|
/// Opaque validated canonical framed message:
/// `m = ppid[32] || roster_digest[32] || u64(slot) || u32(payload_length) || payload`.
#derive(Debug, Eq)
pub struct FramedMessage {
  priv ppid : Bytes32
  priv roster_digest : Bytes32
  priv slot : UInt64
  priv payload : Bytes
  priv encoded : Bytes
  priv statement_digest : Bytes32
}

///|
/// Build and validate a canonical `FramedMessage` bound to `params` and `roster_digest`.
pub fn FramedMessage::new(
  params : Params,
  roster_digest : Bytes32,
  slot : UInt64,
  payload : Bytes,
) -> Result[FramedMessage, CoreError] {
  let plen = payload.length()
  if plen < MIN_PAYLOAD_LEN {
    return Err(EmptyPayload)
  }
  if plen > MAX_PAYLOAD_LEN {
    return Err(PayloadTooLarge)
  }
  if !params.is_valid_slot(slot) {
    return Err(InvalidSlotForMode)
  }
  let w = ByteWriter::new(FRAMED_MESSAGE_HEADER_LEN + plen)
  w.write_bytes(params.ppid().as_bytes())
  w.write_bytes(roster_digest.as_bytes())
  w.write_u64_be(slot)
  w.write_u32_be(plen.reinterpret_as_uint())
  w.write_bytes(payload)
  let encoded = w.to_bytes()
  let statement_digest = sha256_domain("PXP-STATEMENT-v1", encoded)
  Ok({
    ppid: params.ppid(),
    roster_digest,
    slot,
    payload,
    encoded,
    statement_digest,
  })
}

///|
/// Decode and validate canonical `FramedMessage` bytes against `params` and `roster_digest`.
pub fn FramedMessage::decode(
  params : Params,
  roster_digest : Bytes32,
  raw : Bytes,
) -> Result[FramedMessage, CoreError] {
  if raw.length() < FRAMED_MESSAGE_HEADER_LEN {
    return Err(InvalidLength)
  }
  let r = ByteReader::new(raw)
  let ppid_raw = match r.read_exact(BYTES32_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let ppid = match Bytes32::from_bytes(ppid_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if ppid != params.ppid() {
    return Err(ContextMismatch)
  }
  let rd_raw = match r.read_exact(BYTES32_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let rd = match Bytes32::from_bytes(rd_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if rd != roster_digest {
    return Err(RosterDigestMismatch)
  }
  let slot = match r.read_u64_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if !params.is_valid_slot(slot) {
    return Err(InvalidSlotForMode)
  }
  let plen_u32 = match r.read_u32_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if plen_u32 == 0U {
    return Err(EmptyPayload)
  }
  if plen_u32 > MAX_PAYLOAD_LEN.reinterpret_as_uint() {
    return Err(PayloadTooLarge)
  }
  let plen = plen_u32.reinterpret_as_int()
  let payload = match r.read_exact(plen) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let statement_digest = sha256_domain("PXP-STATEMENT-v1", raw)
  Ok({ ppid, roster_digest: rd, slot, payload, encoded: raw, statement_digest })
}

///|
pub fn FramedMessage::ppid(self : FramedMessage) -> Bytes32 {
  self.ppid
}

///|
pub fn FramedMessage::roster_digest(self : FramedMessage) -> Bytes32 {
  self.roster_digest
}

///|
pub fn FramedMessage::slot(self : FramedMessage) -> UInt64 {
  self.slot
}

///|
pub fn FramedMessage::payload(self : FramedMessage) -> Bytes {
  self.payload
}

///|
pub fn FramedMessage::encode(self : FramedMessage) -> Bytes {
  self.encoded
}

///|
pub fn FramedMessage::statement_digest(self : FramedMessage) -> Bytes32 {
  self.statement_digest
}

///|
/// Compute RFC 9380 count-1 degree-1 scalar hash `H_3(m)` in `Fr`.
pub fn hash_h3_scalar(msg : FramedMessage) -> Result[Scalar32, CoreError] {
  match expand_message_xmd_sha256(msg.encode(), ascii_to_bytes(DST_H3), 48) {
    Err(e) => Err(e)
    Ok(uniform) => Ok(reduce_be_bytes_mod_r(uniform))
  }
}

///|
/// Opaque validated Bloom puncture tag:
/// - `Mode::Message`: full framed message `m`
/// - `Mode::SlotTag`: canonical `u64(epoch) || u64(slot)` (16 bytes)
#derive(Debug, Eq)
pub struct PunctureTag {
  priv mode : Mode
  priv data : Bytes
}

///|
/// Derive the canonical `PunctureTag` for a validated `FramedMessage` under `params`.
pub fn PunctureTag::from_message(
  params : Params,
  msg : FramedMessage,
) -> Result[PunctureTag, CoreError] {
  if msg.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  match params.mode() {
    Message => Ok({ mode: Message, data: msg.encode() })
    SlotTag => PunctureTag::for_pos_slot(params, msg.slot())
  }
}

///|
/// Derive the canonical 16-byte PoS slot tag `u64(epoch) || u64(slot)` for `Mode::SlotTag`.
/// Used for signing, verification, empty slot closures, and schedule preflight.
pub fn PunctureTag::for_pos_slot(
  params : Params,
  slot : UInt64,
) -> Result[PunctureTag, CoreError] {
  match params.mode() {
    Message => Err(UnsupportedMode)
    SlotTag => {
      if !params.is_valid_slot(slot) {
        return Err(InvalidSlotForMode)
      }
      let w = ByteWriter::new(POS_SLOT_TAG_LEN)
      w.write_u64_be(params.epoch())
      w.write_u64_be(slot)
      Ok({ mode: SlotTag, data: w.to_bytes() })
    }
  }
}

///|
pub fn PunctureTag::mode(self : PunctureTag) -> Mode {
  self.mode
}

///|
pub fn PunctureTag::as_bytes(self : PunctureTag) -> Bytes {
  self.data
}

///|
/// Canonical AES-256-GCM-SIV AAD for sealing slot `index`:
/// `"PXP-SLOT-SEAL-v1" || identity[32] || ppid[32] || u64(generation) || u32(index) || previous_anchor_digest[32]`.
pub fn slot_seal_aad(
  identity : Bytes32,
  ppid : Bytes32,
  generation : UInt64,
  index : BloomPosition,
  previous_anchor_digest : Bytes32,
) -> Bytes {
  let w = ByteWriter::new(16 + 32 + 32 + 8 + 4 + 32)
  w.write_ascii(DOMAIN_SLOT_SEAL)
  w.write_bytes(identity.as_bytes())
  w.write_bytes(ppid.as_bytes())
  w.write_u64_be(generation)
  w.write_u32_be(index.value())
  w.write_bytes(previous_anchor_digest.as_bytes())
  w.to_bytes()
}

///|
/// Canonical batch adjudication digest (`design.md` verify-only workers):
/// `SHA256("PXP-BATCH-v1" || u32(n) || verdict_bytes || u32(first_invalid))`.
pub fn batch_verdict_digest(
  verdict_bytes : Bytes,
  first_invalid : UInt,
) -> Bytes32 {
  let n = verdict_bytes.length()
  let w = ByteWriter::new(12 + 4 + n + 4)
  w.write_ascii(DOMAIN_BATCH)
  w.write_u32_be(n.reinterpret_as_uint())
  w.write_bytes(verdict_bytes)
  w.write_u32_be(first_invalid)
  sha256(w.to_bytes())
}
