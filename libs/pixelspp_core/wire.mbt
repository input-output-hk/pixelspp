///|
/// Canonical wire codecs for Pixels++ v0.1 shares (`"PXS1"`), share batches,
/// aggregate certificates (`"PXC1"`), share compatibility checks, and certificate
/// envelope verification (`PXP-003`, `PXP-005`, `PXP-027`).

///|
pub const SHARE_WIRE_LEN : Int = 183

///|
pub const CERT_FIXED_OVERHEAD : Int = 183

///|
/// Opaque validated Pixels++ v0.1 individual signature share (`"PXS1"`, exact 183 bytes):
/// `"PXS1" || ppid[32] || u16(member_index) || S1[48] || S2[96] || u8(omega)`.
#derive(Debug, Eq)
pub struct Signature {
  priv ppid : Bytes32
  priv member_index : Int
  priv s1 : G1Point
  priv s2 : G2Point
  priv selector : Selector
  priv encoded : Bytes
}

///|
pub fn Signature::new(
  params : Params,
  roster : Roster,
  member_index : Int,
  s1 : G1Point,
  s2 : G2Point,
  selector : Selector,
) -> Result[Signature, CoreError] {
  if roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if member_index < 0 || member_index >= roster.len() {
    return Err(InvalidMemberIndex)
  }
  if selector.value() < 0 || selector.value() >= params.k() {
    return Err(SelectorOutOfRange)
  }
  let w = ByteWriter::new(SHARE_WIRE_LEN)
  w.write_ascii("PXS1")
  w.write_bytes(params.ppid().as_bytes())
  w.write_u16_be(member_index)
  w.write_bytes(s1.as_bytes())
  w.write_bytes(s2.as_bytes())
  w.write_u8(selector.value())
  Ok({
    ppid: params.ppid(),
    member_index,
    s1,
    s2,
    selector,
    encoded: w.to_bytes(),
  })
}

///|
/// Decode and validate a canonical `"PXS1"` signature share (exact 183 bytes)
/// against `params` and `roster`.
pub fn Signature::decode(
  params : Params,
  roster : Roster,
  raw : Bytes,
) -> Result[Signature, CoreError] {
  if roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if raw.length() < SHARE_WIRE_LEN {
    return Err(InvalidLength)
  }
  if raw.length() > SHARE_WIRE_LEN {
    return Err(TrailingBytes)
  }
  let r = ByteReader::new(raw)
  match r.expect_magic("PXS1") {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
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
  let member_index = match r.read_u16_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if member_index >= roster.len() {
    return Err(InvalidMemberIndex)
  }
  let s1_raw = match r.read_exact(G1_COMPRESSED_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let s1 = match G1Point::from_bytes(s1_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let s2_raw = match r.read_exact(G2_COMPRESSED_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let s2 = match G2Point::from_bytes(s2_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let omega_raw = match r.read_u8() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let selector = match Selector::new(params, omega_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  Ok({ ppid, member_index, s1, s2, selector, encoded: raw })
}

///|
pub fn Signature::ppid(self : Signature) -> Bytes32 {
  self.ppid
}

///|
pub fn Signature::member_index(self : Signature) -> Int {
  self.member_index
}

///|
pub fn Signature::s1(self : Signature) -> G1Point {
  self.s1
}

///|
pub fn Signature::s2(self : Signature) -> G2Point {
  self.s2
}

///|
pub fn Signature::selector(self : Signature) -> Selector {
  self.selector
}

///|
pub fn Signature::encode(self : Signature) -> Bytes {
  self.encoded
}

///|
/// Validated compatible share set ready for native `SigAgg` (`PXP-003`, `PXP-005`):
/// non-empty, same `ppid`, common selector `omega`, pairwise-distinct registered members,
/// ordered canonically by ascending `member_index`.
#derive(Debug, Eq)
pub struct ShareBatch {
  priv ppid : Bytes32
  priv selector : Selector
  priv selection : RosterSelection
  priv shares : Array[Signature]
  priv encoded : Bytes
}

///|
/// Validate and canonically order a set of shares for `SigAgg`.
/// Rejects empty sets, context mismatches, selector mismatches, invalid member indices,
/// and duplicate signers.
pub fn ShareBatch::new(
  params : Params,
  roster : Roster,
  shares : Array[Signature],
) -> Result[ShareBatch, CoreError] {
  if roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  let n = shares.length()
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > roster.len() {
    return Err(InvalidMemberIndex)
  }
  let first_sel = shares[0].selector()
  if first_sel.value() < 0 || first_sel.value() >= params.k() {
    return Err(SelectorOutOfRange)
  }
  // Validate ppid, common selector, and valid member index for every share.
  let ordered : Array[Signature] = Array(capacity=n)
  for i = 0; i < n; i = i + 1 {
    let sh = shares[i]
    if sh.ppid() != params.ppid() {
      return Err(ContextMismatch)
    }
    if sh.selector() != first_sel {
      return Err(SelectorMismatch)
    }
    if sh.member_index() < 0 || sh.member_index() >= roster.len() {
      return Err(InvalidMemberIndex)
    }
    ordered.push(sh)
  }
  // Insertion sort by ascending member_index (n <= 1024), rejecting duplicates.
  for i = 1; i < n; i = i + 1 {
    let cur = ordered[i]
    let mut j = i
    while j > 0 && ordered[j - 1].member_index() > cur.member_index() {
      ordered[j] = ordered[j - 1]
      j = j - 1
    }
    if j > 0 && ordered[j - 1].member_index() == cur.member_index() {
      return Err(DuplicateMemberIndex)
    }
    ordered[j] = cur
  }
  let indices : Array[Int] = Array(capacity=n)
  let w = ByteWriter::new(2 + n * SHARE_WIRE_LEN)
  w.write_u16_be(n)
  for i = 0; i < n; i = i + 1 {
    indices.push(ordered[i].member_index())
    w.write_bytes(ordered[i].encode())
  }
  let selection = match RosterSelection::new(roster, indices) {
    Err(e) => return Err(e)
    Ok(sel) => sel
  }
  Ok({
    ppid: params.ppid(),
    selector: first_sel,
    selection,
    shares: ordered,
    encoded: w.to_bytes(),
  })
}

///|
/// Decode `u16(n) || share[n]` (`design.md` `pxp_sig_agg` wire input) and validate share compatibility.
pub fn ShareBatch::decode(
  params : Params,
  roster : Roster,
  raw : Bytes,
) -> Result[ShareBatch, CoreError] {
  if roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if raw.length() < 2 {
    return Err(InvalidLength)
  }
  let r = ByteReader::new(raw)
  let n = match r.read_u16_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > roster.len() {
    return Err(InvalidMemberIndex)
  }
  let expected = 2 + n * SHARE_WIRE_LEN
  if raw.length() < expected {
    return Err(InvalidLength)
  }
  if raw.length() > expected {
    return Err(TrailingBytes)
  }
  let shares : Array[Signature] = Array(capacity=n)
  for i = 0; i < n; i = i + 1 {
    let sh_raw = match r.read_exact(SHARE_WIRE_LEN) {
      Err(e) => return Err(e)
      Ok(b) => b
    }
    let sh = match Signature::decode(params, roster, sh_raw) {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    shares.push(sh)
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  ShareBatch::new(params, roster, shares)
}

///|
pub fn ShareBatch::ppid(self : ShareBatch) -> Bytes32 {
  self.ppid
}

///|
pub fn ShareBatch::selector(self : ShareBatch) -> Selector {
  self.selector
}

///|
pub fn ShareBatch::selection(self : ShareBatch) -> RosterSelection {
  self.selection
}

///|
pub fn ShareBatch::len(self : ShareBatch) -> Int {
  self.shares.length()
}

///|
pub fn ShareBatch::share_at(self : ShareBatch, pos : Int) -> Signature? {
  if pos < 0 || pos >= self.shares.length() {
    None
  } else {
    Some(self.shares[pos])
  }
}

///|
pub fn ShareBatch::encode(self : ShareBatch) -> Bytes {
  self.encoded
}

///|
/// Opaque validated Pixels++ v0.1 aggregate signature / certificate (`"PXC1"`, `183 + 2*n` bytes):
/// `"PXC1" || ppid[32] || u16(n) || u16(member_index)[n] || S1[48] || S2[96] || u8(omega)`.
#derive(Debug, Eq)
pub struct AggregateSignature {
  priv ppid : Bytes32
  priv selection : RosterSelection
  priv s1 : G1Point
  priv s2 : G2Point
  priv selector : Selector
  priv encoded : Bytes
}

///|
pub fn AggregateSignature::new(
  params : Params,
  roster : Roster,
  selection : RosterSelection,
  s1 : G1Point,
  s2 : G2Point,
  selector : Selector,
) -> Result[AggregateSignature, CoreError] {
  if roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if selector.value() < 0 || selector.value() >= params.k() {
    return Err(SelectorOutOfRange)
  }
  // Re-verify selection indices against this roster.
  let n = selection.len()
  for i = 0; i < n; i = i + 1 {
    match selection.index_at(i) {
      None => return Err(InvalidMemberIndex)
      Some(idx) =>
        if idx < 0 || idx >= roster.len() {
          return Err(InvalidMemberIndex)
        }
    }
  }
  let sel_bytes = selection.encode()
  let w = ByteWriter::new(CERT_FIXED_OVERHEAD + 2 * n)
  w.write_ascii("PXC1")
  w.write_bytes(params.ppid().as_bytes())
  // selection.encode() is already `u16(n) || u16(member_index)[n]`.
  w.write_bytes(sel_bytes)
  w.write_bytes(s1.as_bytes())
  w.write_bytes(s2.as_bytes())
  w.write_u8(selector.value())
  Ok({
    ppid: params.ppid(),
    selection,
    s1,
    s2,
    selector,
    encoded: w.to_bytes(),
  })
}

///|
/// Decode and validate a canonical `"PXC1"` aggregate certificate against `params` and `roster`.
pub fn AggregateSignature::decode(
  params : Params,
  roster : Roster,
  raw : Bytes,
) -> Result[AggregateSignature, CoreError] {
  if roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  // Minimum valid certificate has n = 1 => 185 bytes.
  if raw.length() < CERT_FIXED_OVERHEAD + 2 {
    return Err(InvalidLength)
  }
  let r = ByteReader::new(raw)
  match r.expect_magic("PXC1") {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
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
  let n = match r.read_u16_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > roster.len() {
    return Err(InvalidMemberIndex)
  }
  let expected_len = CERT_FIXED_OVERHEAD + 2 * n
  if raw.length() < expected_len {
    return Err(InvalidLength)
  }
  if raw.length() > expected_len {
    return Err(TrailingBytes)
  }
  let indices : Array[Int] = Array(capacity=n)
  for i = 0; i < n; i = i + 1 {
    let idx = match r.read_u16_be() {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    indices.push(idx)
  }
  let selection = match RosterSelection::new(roster, indices) {
    Err(e) => return Err(e)
    Ok(sel) => sel
  }
  let s1_raw = match r.read_exact(G1_COMPRESSED_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let s1 = match G1Point::from_bytes(s1_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let s2_raw = match r.read_exact(G2_COMPRESSED_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let s2 = match G2Point::from_bytes(s2_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let omega_raw = match r.read_u8() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let selector = match Selector::new(params, omega_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  Ok({ ppid, selection, s1, s2, selector, encoded: raw })
}

///|
pub fn AggregateSignature::ppid(self : AggregateSignature) -> Bytes32 {
  self.ppid
}

///|
pub fn AggregateSignature::selection(
  self : AggregateSignature,
) -> RosterSelection {
  self.selection
}

///|
pub fn AggregateSignature::s1(self : AggregateSignature) -> G1Point {
  self.s1
}

///|
pub fn AggregateSignature::s2(self : AggregateSignature) -> G2Point {
  self.s2
}

///|
pub fn AggregateSignature::selector(self : AggregateSignature) -> Selector {
  self.selector
}

///|
pub fn AggregateSignature::encode(self : AggregateSignature) -> Bytes {
  self.encoded
}

///|
/// Structurally validated public certificate envelope prepared for native pairing
/// evaluation (`PXP-002`..`PXP-005`, `PXP-027`).
/// Note: pure-MoonBit envelope validation checks canonical framing, context digests,
/// Bloom selector derivation, and RFC 9380 scalar hashing only; cryptographic
/// BLS12-381 subgroup checks (`blst_p1_in_g1`/`blst_p2_in_g2`) and pairing
/// verification occur at the native `blst` boundary (`pixelspp_ffi` / `pixelspp_mt`).
#derive(Debug, Eq)
pub struct VerifiedEnvelope {
  priv position : BloomPosition
  priv h1_scalar : Scalar32
  priv h3_scalar : Scalar32
  priv total_weight : UInt64
  priv certificate_id : CertificateId
}

///|
pub fn VerifiedEnvelope::position(self : VerifiedEnvelope) -> BloomPosition {
  self.position
}

///|
pub fn VerifiedEnvelope::h1_scalar(self : VerifiedEnvelope) -> Scalar32 {
  self.h1_scalar
}

///|
pub fn VerifiedEnvelope::h3_scalar(self : VerifiedEnvelope) -> Scalar32 {
  self.h3_scalar
}

///|
pub fn VerifiedEnvelope::total_weight(self : VerifiedEnvelope) -> UInt64 {
  self.total_weight
}

///|
pub fn VerifiedEnvelope::certificate_id(
  self : VerifiedEnvelope,
) -> CertificateId {
  self.certificate_id
}

///|
/// Validate public certificate binding before native pairing verification:
/// checks context (`ppid`, `roster_digest`), derives `l = H_BF_omega(tag)`,
/// computes RFC 9380 scalars `H_1(l)` and `H_3(m)`, sums canonical selection weight,
/// and derives signature-byte-independent `CertificateId`.
pub fn verify_certificate_envelope(
  params : Params,
  roster : Roster,
  msg : FramedMessage,
  cert : AggregateSignature,
) -> Result[VerifiedEnvelope, CoreError] {
  if roster.ppid() != params.ppid() ||
    msg.ppid() != params.ppid() ||
    cert.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if msg.roster_digest() != roster.roster_digest() {
    return Err(RosterDigestMismatch)
  }
  let tag = match PunctureTag::from_message(params, msg) {
    Err(e) => return Err(e)
    Ok(t) => t
  }
  let position = match bloom_position_for_selector(params, cert.selector(), tag) {
    Err(e) => return Err(e)
    Ok(p) => p
  }
  let h1_scalar = match hash_h1_scalar(params.ppid(), position) {
    Err(e) => return Err(e)
    Ok(s) => s
  }
  let h3_scalar = match hash_h3_scalar(msg) {
    Err(e) => return Err(e)
    Ok(s) => s
  }
  let total_weight = match cert.selection().total_weight(roster) {
    Err(e) => return Err(e)
    Ok(w) => w
  }
  let certificate_id = match
    CertificateId::compute(params, roster, msg, cert.selection()) {
    Err(e) => return Err(e)
    Ok(cid) => cid
  }
  Ok({ position, h1_scalar, h3_scalar, total_weight, certificate_id })
}
