///|
/// Five-Bone Silverfire Algebraic Data Types (ADTs) for Pixels++ v0.1:
/// - Bone 1: Distinct Carriers (`FqBaseElem`, `FrScalarElem`, `NonZeroFrScalar`,
///   `SecretScalarHandle` with redacted Show/Debug, `BloomPos`, `SlotTag`,
///   `BlockPayload`) + explicit `Set`-map crossings (`can_q_mod_r_setmap`,
///   `hash_to_fr_setmap`, `bloom_pos_setmap`, `slot_projection_pi`) + concrete
///   non-homomorphism witnesses on `F_79 -> F_67`, BLS12-381 `F_q -> F_r`, and `H_BF`.
/// - Bone 2: Prime-Order Subgroup Equalizers (`G1PrimeEqualizer` on `E(F_67)` with
///   cofactor 3, `G2PrimeEqualizer` on `E'(F_{67^2})` with cofactor 237, both with
///   prime subgroup order `r = 19`), `IndividualPubKey` (rejecting `1_G2`) vs
///   `AggregatedPubKey` (permitting `1_G2`), and duplicate-free `DistinctKeySet`.
/// - Bone 3: Typed Products (`SignatureShareProduct`) & Exhaustive Fail-Closed
///   Coproducts (`VerifyOutcome`, `SignOutcome`) with zero bare-boolean collapse.
/// - Bone 4: Canonical Selector Quotient Section (`ValidSelectorSet`,
///   `LiveSelectorChoice`, `SelectorQuotient`, `quotient_proj_q`,
///   `select_min_position`, `select_first_index`) satisfying `q o j = id` and
///   `j o q = normalize`.
/// - Bone 5: Linear Single-Use Position Token (`LinearPositionToken`:
///   `Live -> Consumed -> Erased`, irreversible morphism `Punc_l : 1_l -> bot`)
///   and ordered custody effect rail state machine (`CustodyRailMachine`).

///|
/// Exact BLS12-381 base-field prime `q` (381 bits).
pub fn bls12_381_q() -> @bigint.BigInt {
  4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787N
}

///|
/// Exact BLS12-381 prime-order subgroup scalar prime `r` (255 bits).
pub fn bls12_381_r() -> @bigint.BigInt {
  52435875175126190479447740508185965837690552500527637822603658699938581184513N
}

///|
/// Exact BLS12-381 G1 cofactor `h_1`.
pub fn bls12_381_g1_cofactor() -> @bigint.BigInt {
  76329603384216526031706109802092473003N
}

///|
/// Toy-field oracle base prime `p = 79` and scalar prime `n = 67`
/// matching Silverfire's algebraic skeleton non-homomorphism witness.
pub const TOY_FIELD_P : Int = 79

///|
pub const TOY_FIELD_N : Int = 67

///|
/// Concrete small BLS-style curve family over `F_67` with non-trivial cofactors:
/// - `E(F_67): y^2 = x^3 + 4`, `#E(F_67) = 57 = 3 * 19` (`h_1 = 3`, `r = 19`)
/// - `E'(F_{67^2}): y^2 = x^3 + (4 + u)` (`u^2 = -1`), `#E'(F_{67^2}) = 4503 = 237 * 19`
///   (`h_2 = 237`, `r = 19`).
pub const TOY_BLS_P : Int = 67

///|
pub const TOY_BLS_R : Int = 19

///|
pub const TOY_BLS_H1 : Int = 3

///|
pub const TOY_BLS_H2 : Int = 237

///|
/// Supported Pixels++ Bloom tier sizes (`ell in {480, 14380, 76704}`).
pub const PIXELSPP_ELL_SMALL : UInt = 480U

///|
pub const PIXELSPP_ELL_MEDIUM : UInt = 14380U

///|
pub const PIXELSPP_ELL_LARGE : UInt = 76704U

///|
/// Canonical RFC 9380 and Bloom domain separation tags matching `pixelspp_core`.
pub const DST_H1 : String = "PXP-V1-H1-BLS12381FR-XMD:SHA-256"

///|
pub const DST_H3 : String = "PXP-V1-H3-BLS12381FR-XMD:SHA-256"

///|
pub const DOMAIN_H_BF : String = "PXP-V1-H_BF"

///|
/// Typed error coproduct for algebraic carrier construction and invariants.
#derive(Eq, Debug)
pub(all) enum AlgebraError {
  OutOfFieldRange
  ZeroScalarRejected
  InvalidBloomSize
  BloomPositionOutOfRange
  BloomDrawExhausted
  OffCurvePoint
  NonSubgroupTorsion
  IdentityIndividualKey
  EmptyKeySet
  DuplicateKey
  EmptySelectorSet
  InvalidSelectorIndex
  IllegalLinearCopy
  IllegalLinearReuse
  IllegalResurrection
  RailOrderViolation
  MalformedInput
}

///|
// ---------------------------------------------------------------------------
// Internal deterministic SHA-256 (FIPS 180-4) for pure cross-target Set-maps
// and canonical semantic digests (zero public FixedArray[Byte] exposure).
// ---------------------------------------------------------------------------

///|
fn sha256_k() -> FixedArray[UInt] {
  [
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U,
    0x923f82a4U, 0xab1c5ed5U, 0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U, 0xe49b69c1U, 0xefbe4786U,
    0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U,
    0x06ca6351U, 0x14292967U, 0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U, 0xa2bfe8a1U, 0xa81a664bU,
    0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU,
    0x5b9cca4fU, 0x682e6ff3U, 0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U,
  ]
}

///|
fn rotr32(x : UInt, n : Int) -> UInt {
  (x >> n) | (x << (32 - n))
}

///|
fn sha256_bytes(msg : Bytes) -> Bytes {
  let k = sha256_k()
  let mut h0 = 0x6a09e667U
  let mut h1 = 0xbb67ae85U
  let mut h2 = 0x3c6ef372U
  let mut h3 = 0xa54ff53aU
  let mut h4 = 0x510e527fU
  let mut h5 = 0x9b05688cU
  let mut h6 = 0x1f83d9abU
  let mut h7 = 0x5be0cd19U

  let len = msg.length()
  let rem = (len + 9) % 64
  let padded_len = if rem == 0 { len + 9 } else { len + 9 + (64 - rem) }
  let buf = FixedArray::make(padded_len, b'\x00')
  for i = 0; i < len; i = i + 1 {
    buf[i] = msg[i]
  }
  buf[len] = b'\x80'
  let bit_len : UInt64 = len.to_uint64() * 8UL
  for i = 0; i < 8; i = i + 1 {
    let shift = (7 - i) * 8
    buf[padded_len - 8 + i] = ((bit_len >> shift) & 0xFFUL).to_byte()
  }

  let w = FixedArray::make(64, 0U)
  let mut off = 0
  while off < padded_len {
    for i = 0; i < 16; i = i + 1 {
      let idx = off + i * 4
      w[i] = (buf[idx].to_uint() << 24) |
        (buf[idx + 1].to_uint() << 16) |
        (buf[idx + 2].to_uint() << 8) |
        buf[idx + 3].to_uint()
    }
    for i = 16; i < 64; i = i + 1 {
      let s0 = rotr32(w[i - 15], 7) ^
        rotr32(w[i - 15], 18) ^
        (w[i - 15] >> 3)
      let s1 = rotr32(w[i - 2], 17) ^
        rotr32(w[i - 2], 19) ^
        (w[i - 2] >> 10)
      w[i] = w[i - 16] + s0 + w[i - 7] + s1
    }
    let mut a = h0
    let mut b = h1
    let mut c = h2
    let mut d = h3
    let mut e = h4
    let mut f = h5
    let mut g = h6
    let mut hh = h7
    for i = 0; i < 64; i = i + 1 {
      let s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25)
      let ch = (e & f) ^ (e.lnot() & g)
      let temp1 = hh + s1 + ch + k[i] + w[i]
      let s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22)
      let maj = (a & b) ^ (a & c) ^ (b & c)
      let temp2 = s0 + maj
      hh = g
      g = f
      f = e
      e = d + temp1
      d = c
      c = b
      b = a
      a = temp1 + temp2
    }
    h0 = h0 + a
    h1 = h1 + b
    h2 = h2 + c
    h3 = h3 + d
    h4 = h4 + e
    h5 = h5 + f
    h6 = h6 + g
    h7 = h7 + hh
    off = off + 64
  }

  let out = FixedArray::make(32, b'\x00')
  let hs : FixedArray[UInt] = [h0, h1, h2, h3, h4, h5, h6, h7]
  for i = 0; i < 8; i = i + 1 {
    let v = hs[i]
    out[i * 4] = ((v >> 24) & 0xFFU).to_byte()
    out[i * 4 + 1] = ((v >> 16) & 0xFFU).to_byte()
    out[i * 4 + 2] = ((v >> 8) & 0xFFU).to_byte()
    out[i * 4 + 3] = (v & 0xFFU).to_byte()
  }
  Bytes::from_array(out)
}

///|
fn bytes_to_hex(data : Bytes) -> String {
  let n = data.length()
  let sb = StringBuilder(capacity=n * 2)
  for i = 0; i < n; i = i + 1 {
    let b = data[i].to_int() & 0xFF
    let hi = b >> 4
    let lo = b & 0xF
    sb.write_char(Int::unsafe_to_char(if hi < 10 { 48 + hi } else { 87 + hi }))
    sb.write_char(Int::unsafe_to_char(if lo < 10 { 48 + lo } else { 87 + lo }))
  }
  sb.to_string()
}

///|
fn sha256_hex_string(text : String) -> String {
  bytes_to_hex(sha256_bytes(@utf8.encode(text)))
}

///|
fn concat_bytes(parts : Array[Bytes]) -> Bytes {
  let mut total = 0
  for p in parts {
    total = total + p.length()
  }
  let buf = FixedArray::make(total, b'\x00')
  let mut pos = 0
  for p in parts {
    for i = 0; i < p.length(); i = i + 1 {
      buf[pos] = p[i]
      pos = pos + 1
    }
  }
  Bytes::from_array(buf)
}

///|
fn u32_be_bytes(v : UInt) -> Bytes {
  Bytes::from_array([
    ((v >> 24) & 0xFFU).to_byte(),
    ((v >> 16) & 0xFFU).to_byte(),
    ((v >> 8) & 0xFFU).to_byte(),
    (v & 0xFFU).to_byte(),
  ])
}

///|
fn u64_be_bytes(v : UInt64) -> Bytes {
  Bytes::from_array([
    ((v >> 56) & 0xFFUL).to_byte(),
    ((v >> 48) & 0xFFUL).to_byte(),
    ((v >> 40) & 0xFFUL).to_byte(),
    ((v >> 32) & 0xFFUL).to_byte(),
    ((v >> 24) & 0xFFUL).to_byte(),
    ((v >> 16) & 0xFFUL).to_byte(),
    ((v >> 8) & 0xFFUL).to_byte(),
    (v & 0xFFUL).to_byte(),
  ])
}

///|
fn bytes_be_to_bigint(b : Bytes) -> @bigint.BigInt {
  let mut acc = @bigint.BigInt::from_int(0)
  let base = @bigint.BigInt::from_int(256)
  for i = 0; i < b.length(); i = i + 1 {
    acc = acc * base + @bigint.BigInt::from_int(b[i].to_int() & 0xFF)
  }
  acc
}

///|
fn compare_bytes_unsigned(a : Bytes, b : Bytes) -> Int {
  let n = if a.length() < b.length() { a.length() } else { b.length() }
  for i = 0; i < n; i = i + 1 {
    let ai = a[i].to_int() & 0xFF
    let bi = b[i].to_int() & 0xFF
    if ai < bi {
      return -1
    }
    if ai > bi {
      return 1
    }
  }
  if a.length() < b.length() {
    -1
  } else if a.length() > b.length() {
    1
  } else {
    0
  }
}

///|
// ===========================================================================
// BONE 1: Distinct Carriers & Explicit Set-Map Crossings
// ===========================================================================

///|
/// Opaque BLS12-381 base-field element `x in F_q` (`0 <= x < q`).
#derive(Eq, Debug)
pub struct FqBaseElem {
  priv value : @bigint.BigInt
}

///|
pub fn FqBaseElem::from_bigint(
  v : @bigint.BigInt,
) -> Result[FqBaseElem, AlgebraError] {
  let zero = @bigint.BigInt::from_int(0)
  if v < zero || v >= bls12_381_q() {
    return Err(OutOfFieldRange)
  }
  Ok({ value: v })
}

///|
pub fn FqBaseElem::from_int(v : Int) -> Result[FqBaseElem, AlgebraError] {
  FqBaseElem::from_bigint(@bigint.BigInt::from_int(v))
}

///|
pub fn FqBaseElem::zero() -> FqBaseElem {
  { value: @bigint.BigInt::from_int(0) }
}

///|
pub fn FqBaseElem::one() -> FqBaseElem {
  { value: @bigint.BigInt::from_int(1) }
}

///|
pub fn FqBaseElem::to_bigint(self : FqBaseElem) -> @bigint.BigInt {
  self.value
}

///|
pub fn FqBaseElem::add(self : FqBaseElem, other : FqBaseElem) -> FqBaseElem {
  { value: (self.value + other.value) % bls12_381_q() }
}

///|
pub fn FqBaseElem::sub(self : FqBaseElem, other : FqBaseElem) -> FqBaseElem {
  let q = bls12_381_q()
  let d = self.value - other.value
  { value: if d < @bigint.BigInt::from_int(0) { d + q } else { d } }
}

///|
pub fn FqBaseElem::mul(self : FqBaseElem, other : FqBaseElem) -> FqBaseElem {
  { value: self.value * other.value % bls12_381_q() }
}

///|
pub fn FqBaseElem::neg(self : FqBaseElem) -> FqBaseElem {
  let zero = @bigint.BigInt::from_int(0)
  if self.value == zero {
    self
  } else {
    { value: bls12_381_q() - self.value }
  }
}

///|
/// Opaque BLS12-381 scalar-field element `s in F_r` (`0 <= s < r`).
/// Deliberately omits `#derive(Debug)` and implements redacted `Show`/`Debug`.
#derive(Eq)
pub struct FrScalarElem {
  priv value : @bigint.BigInt
}

///|
pub impl @debug.Debug for FrScalarElem with to_repr(_self) {
  @debug.Repr::ctor("FrScalarElem", [(None, @debug.Repr::string("<redacted>"))])
}

///|
pub impl Show for FrScalarElem with output(_self, logger) {
  logger.write_string("FrScalarElem(<redacted>)")
}

///|
pub fn FrScalarElem::from_bigint(
  v : @bigint.BigInt,
) -> Result[FrScalarElem, AlgebraError] {
  let zero = @bigint.BigInt::from_int(0)
  if v < zero || v >= bls12_381_r() {
    return Err(OutOfFieldRange)
  }
  Ok({ value: v })
}

///|
pub fn FrScalarElem::from_int(v : Int) -> Result[FrScalarElem, AlgebraError] {
  FrScalarElem::from_bigint(@bigint.BigInt::from_int(v))
}

///|
pub fn FrScalarElem::zero() -> FrScalarElem {
  { value: @bigint.BigInt::from_int(0) }
}

///|
pub fn FrScalarElem::one() -> FrScalarElem {
  { value: @bigint.BigInt::from_int(1) }
}

///|
pub fn FrScalarElem::is_zero(self : FrScalarElem) -> Bool {
  self.value == @bigint.BigInt::from_int(0)
}

///|
pub fn FrScalarElem::to_bigint(self : FrScalarElem) -> @bigint.BigInt {
  self.value
}

///|
pub fn FrScalarElem::add(
  self : FrScalarElem,
  other : FrScalarElem,
) -> FrScalarElem {
  { value: (self.value + other.value) % bls12_381_r() }
}

///|
pub fn FrScalarElem::sub(
  self : FrScalarElem,
  other : FrScalarElem,
) -> FrScalarElem {
  let r = bls12_381_r()
  let d = self.value - other.value
  { value: if d < @bigint.BigInt::from_int(0) { d + r } else { d } }
}

///|
pub fn FrScalarElem::mul(
  self : FrScalarElem,
  other : FrScalarElem,
) -> FrScalarElem {
  { value: self.value * other.value % bls12_381_r() }
}

///|
pub fn FrScalarElem::neg(self : FrScalarElem) -> FrScalarElem {
  if self.is_zero() {
    self
  } else {
    { value: bls12_381_r() - self.value }
  }
}

///|
/// Opaque nonzero BLS12-381 scalar `s in F_r*` (`1 <= s < r`).
/// Rejects zero at construction; implements redacted `Show`/`Debug`.
#derive(Eq)
pub struct NonZeroFrScalar {
  priv value : @bigint.BigInt
}

///|
pub impl @debug.Debug for NonZeroFrScalar with to_repr(_self) {
  @debug.Repr::ctor("NonZeroFrScalar", [
    (None, @debug.Repr::string("<redacted>")),
  ])
}

///|
pub impl Show for NonZeroFrScalar with output(_self, logger) {
  logger.write_string("NonZeroFrScalar(<redacted>)")
}

///|
pub fn NonZeroFrScalar::from_bigint(
  v : @bigint.BigInt,
) -> Result[NonZeroFrScalar, AlgebraError] {
  let zero = @bigint.BigInt::from_int(0)
  if v == zero {
    return Err(ZeroScalarRejected)
  }
  if v < zero || v >= bls12_381_r() {
    return Err(OutOfFieldRange)
  }
  Ok({ value: v })
}

///|
pub fn NonZeroFrScalar::from_int(
  v : Int,
) -> Result[NonZeroFrScalar, AlgebraError] {
  NonZeroFrScalar::from_bigint(@bigint.BigInt::from_int(v))
}

///|
pub fn NonZeroFrScalar::from_fr(
  s : FrScalarElem,
) -> Result[NonZeroFrScalar, AlgebraError] {
  if s.is_zero() {
    return Err(ZeroScalarRejected)
  }
  Ok({ value: s.value })
}

///|
pub fn NonZeroFrScalar::one() -> NonZeroFrScalar {
  { value: @bigint.BigInt::from_int(1) }
}

///|
pub fn NonZeroFrScalar::to_fr(self : NonZeroFrScalar) -> FrScalarElem {
  { value: self.value }
}

///|
pub fn NonZeroFrScalar::to_bigint(self : NonZeroFrScalar) -> @bigint.BigInt {
  self.value
}

///|
/// Multiplicative closure of `F_r*` (since `r` is prime, product of two nonzero
/// elements is strictly nonzero mod `r`).
pub fn NonZeroFrScalar::mul(
  self : NonZeroFrScalar,
  other : NonZeroFrScalar,
) -> NonZeroFrScalar {
  { value: self.value * other.value % bls12_381_r() }
}

///|
/// Opaque guarded handle to a secret scalar (`sk` / `eta` / slot trapdoor).
/// ZERO `#derive(Debug)`, ZERO raw byte/integer escape APIs, redacted `Show`/`Debug`.
pub struct SecretScalarHandle {
  priv scalar : NonZeroFrScalar
  priv key_tag : String
}

///|
pub impl @debug.Debug for SecretScalarHandle with to_repr(_self) {
  @debug.Repr::ctor("SecretScalarHandle", [
    (None, @debug.Repr::string("<redacted>")),
  ])
}

///|
pub impl Show for SecretScalarHandle with output(_self, logger) {
  logger.write_string("SecretScalarHandle(<redacted>)")
}

///|
pub fn SecretScalarHandle::seal(
  scalar : NonZeroFrScalar,
  key_tag : String,
) -> SecretScalarHandle {
  { scalar, key_tag }
}

///|
pub fn SecretScalarHandle::key_tag(self : SecretScalarHandle) -> String {
  self.key_tag
}

///|
/// Derive a public commitment in the toy `G_2` prime-order subgroup without
/// exposing the underlying scalar value.
pub fn SecretScalarHandle::derive_public_key_toy(
  self : SecretScalarHandle,
) -> Result[IndividualPubKey, AlgebraError] {
  // Map nonzero scalar into [1..18] via deterministic residue + 1 if divisible by 19
  let rem_bi = self.scalar.value % @bigint.BigInt::from_int(TOY_BLS_R)
  let rem = rem_bi.to_int()
  let k = if rem == 0 { 1 } else { rem }
  let pt = G2PrimeEqualizer::generator().scalar_mul(k)
  IndividualPubKey::from_g2(pt)
}

///|
/// Opaque validated Bloom filter slot position (`0 <= index < ell`).
#derive(Eq, Debug)
pub struct BloomPos {
  priv index : UInt
  priv ell : UInt
}

///|
pub fn BloomPos::new(index : UInt, ell : UInt) -> Result[BloomPos, AlgebraError] {
  if ell == 0U {
    return Err(InvalidBloomSize)
  }
  if index >= ell {
    return Err(BloomPositionOutOfRange)
  }
  Ok({ index, ell })
}

///|
pub fn BloomPos::index(self : BloomPos) -> UInt {
  self.index
}

///|
pub fn BloomPos::ell(self : BloomPos) -> UInt {
  self.ell
}

///|
pub fn BloomPos::compare(self : BloomPos, other : BloomPos) -> Int {
  if self.index < other.index {
    -1
  } else if self.index > other.index {
    1
  } else if self.ell < other.ell {
    -1
  } else if self.ell > other.ell {
    1
  } else {
    0
  }
}

///|
/// Opaque PoS mode-1 slot puncture tag `(epoch, slot)`.
#derive(Eq, Debug)
pub struct SlotTag {
  priv epoch : UInt64
  priv slot : UInt64
}

///|
pub fn SlotTag::new(epoch : UInt64, slot : UInt64) -> SlotTag {
  { epoch, slot }
}

///|
pub fn SlotTag::epoch(self : SlotTag) -> UInt64 {
  self.epoch
}

///|
pub fn SlotTag::slot(self : SlotTag) -> UInt64 {
  self.slot
}

///|
/// Canonical 16-byte big-endian encoding `epoch_be8 || slot_be8` matching
/// `pixelspp_custody::slot_tag_bytes`.
pub fn SlotTag::to_bytes(self : SlotTag) -> Bytes {
  concat_bytes([u64_be_bytes(self.epoch), u64_be_bytes(self.slot)])
}

///|
/// Opaque block payload paired with a `SlotTag` in PoS mode-1 messages.
#derive(Eq, Debug)
pub struct BlockPayload {
  priv body : Bytes
}

///|
pub fn BlockPayload::new(body : Bytes) -> BlockPayload {
  { body, }
}

///|
pub fn BlockPayload::as_bytes(self : BlockPayload) -> Bytes {
  self.body
}

///|
pub fn BlockPayload::length(self : BlockPayload) -> Int {
  self.body.length()
}

///|
/// Explicit `Set`-map crossing `can_q mod r : F_q -> F_r`.
/// Lifts the canonical integer representative in `[0, q)` and reduces mod `r`.
/// Strictly a morphism in `Set`, NEVER a homomorphism in `Grp`/`Ring`/`Field`.
pub fn can_q_mod_r_setmap(x : FqBaseElem) -> FrScalarElem {
  { value: x.value % bls12_381_r() }
}

///|
/// Compute the FIPS 180-4 SHA-256 digest as immutable `Bytes` (32 bytes).
pub fn sha256_digest(msg : Bytes) -> Bytes {
  sha256_bytes(msg)
}

///|
/// RFC 9380 Section 5.3.1 `expand_message_xmd` with SHA-256 (`len_in_bytes = 48`),
/// including Section 5.3.3 oversize DST reduction (`len(dst) > 255`).
fn expand_message_xmd_sha256_48(msg : Bytes, dst : Bytes) -> Bytes {
  let eff_dst = if dst.length() > 255 {
    sha256_bytes(concat_bytes([@utf8.encode("H2C-OVERSIZE-DST-"), dst]))
  } else {
    dst
  }
  let dst_prime = concat_bytes([
    eff_dst,
    Bytes::from_array([(eff_dst.length() & 0xFF).to_byte()]),
  ])
  let z_pad = Bytes::from_array(FixedArray::make(64, b'\x00'))
  // msg_prime = Z_pad(64) || msg || I2OSP(48, 2) || I2OSP(0, 1) || DST_prime
  let msg_prime = concat_bytes([
    z_pad,
    msg,
    Bytes::from_array([b'\x00', b'\x30', b'\x00']),
    dst_prime,
  ])
  let b0 = sha256_bytes(msg_prime)
  // b_1 = H(b_0 || I2OSP(1, 1) || DST_prime)
  let b1 = sha256_bytes(
    concat_bytes([b0, Bytes::from_array([b'\x01']), dst_prime]),
  )
  // b_2 = H((b_0 XOR b_1) || I2OSP(2, 1) || DST_prime)
  let xored = FixedArray::make(32, b'\x00')
  for i = 0; i < 32; i = i + 1 {
    xored[i] = ((b0[i].to_int() ^ b1[i].to_int()) & 0xFF).to_byte()
  }
  let b2 = sha256_bytes(
    concat_bytes([
      Bytes::from_array(xored),
      Bytes::from_array([b'\x02']),
      dst_prime,
    ]),
  )
  let uniform = FixedArray::make(48, b'\x00')
  for i = 0; i < 32; i = i + 1 {
    uniform[i] = b1[i]
  }
  for i = 0; i < 16; i = i + 1 {
    uniform[32 + i] = b2[i]
  }
  Bytes::from_array(uniform)
}

///|
/// Explicit `Set`-map hash-to-scalar `H_domain : Bytes -> F_r` using exact
/// RFC 9380 `expand_message_xmd(SHA-256, 48)` reduced modulo BLS12-381 `r`,
/// matching `pixelspp_core::expand_message_xmd_sha256` and `pixelspp_pub.c::hash_to_fr_xmd`.
pub fn hash_to_fr_setmap(domain : String, msg : Bytes) -> FrScalarElem {
  let uniform = expand_message_xmd_sha256_48(msg, @utf8.encode(domain))
  let v = bytes_be_to_bigint(uniform)
  { value: v % bls12_381_r() }
}

///|
/// Compute `2^256 mod ell` exactly for rejection sampling into `[0, ell)`.
fn two_pow_256_mod_ell(ell : UInt) -> UInt64 {
  let m = ell.to_uint64()
  let mut rem = 1UL % m
  for i = 0; i < 32; i = i + 1 {
    rem = (rem << 8) % m
  }
  rem
}

///|
fn read_u64_be_at(b : Bytes, off : Int) -> UInt64 {
  (b[off].to_uint64() << 56) |
  (b[off + 1].to_uint64() << 48) |
  (b[off + 2].to_uint64() << 40) |
  (b[off + 3].to_uint64() << 32) |
  (b[off + 4].to_uint64() << 24) |
  (b[off + 5].to_uint64() << 16) |
  (b[off + 6].to_uint64() << 8) |
  b[off + 7].to_uint64()
}

///|
/// Explicit `Set`-map Bloom index derivation `H_BF_j : Bytes -> [ell]` using
/// unbiased 256-bit rejection sampling and exact `pixelspp_core::bloom` preimage:
/// `"PXP-V1-H_BF" || salt || u8(j) || u32(a) || u32(len(tag)) || tag`.
pub fn bloom_pos_setmap(
  salt : Bytes,
  ell : UInt,
  j : Int,
  tag : Bytes,
) -> Result[BloomPos, AlgebraError] {
  if ell == 0U {
    return Err(InvalidBloomSize)
  }
  if j < 0 || j > 255 {
    return Err(InvalidSelectorIndex)
  }
  let rem256 = two_pow_256_mod_ell(ell)
  let max64 = 0xFFFF_FFFF_FFFF_FFFFUL
  let m64 = ell.to_uint64()
  let domain_bytes = @utf8.encode(DOMAIN_H_BF)
  let j_byte = Bytes::from_array([(j & 0xFF).to_byte()])
  let tag_len_be = u32_be_bytes(tag.length().reinterpret_as_uint())
  for attempt = 0; attempt < 128; attempt = attempt + 1 {
    let input = concat_bytes([
      domain_bytes,
      salt,
      j_byte,
      u32_be_bytes(attempt.reinterpret_as_uint()),
      tag_len_be,
      tag,
    ])
    let digest = sha256_bytes(input)
    let w0 = read_u64_be_at(digest, 0)
    let w1 = read_u64_be_at(digest, 8)
    let w2 = read_u64_be_at(digest, 16)
    let w3 = read_u64_be_at(digest, 24)
    let rejected = if rem256 > 0UL {
      let low_ceiling = max64 - (rem256 - 1UL)
      w0 == max64 && w1 == max64 && w2 == max64 && w3 >= low_ceiling
    } else {
      false
    }
    if !rejected {
      let mut acc = 0UL
      for i = 0; i < 32; i = i + 1 {
        acc = ((acc << 8) | digest[i].to_uint64()) % m64
      }
      return BloomPos::new(acc.to_uint(), ell)
    }
  }
  Err(BloomDrawExhausted)
}

///|
/// Categorical first projection `pi_slot : (SlotTag, BlockPayload) -> SlotTag`.
/// Factors PoS mode-1 Bloom puncturing as `beta_omega o pi_slot`, proving that
/// equivocating payloads within the same `(epoch, slot)` collide identically
/// onto the exact same `k` Bloom positions!
pub fn slot_projection_pi(msg : (SlotTag, BlockPayload)) -> SlotTag {
  msg.0
}

///|
/// Factored PoS mode-1 Bloom evaluation `beta_omega o pi_slot`.
pub fn pos_bloom_via_slot_projection(
  salt : Bytes,
  ell : UInt,
  j : Int,
  msg : (SlotTag, BlockPayload),
) -> Result[BloomPos, AlgebraError] {
  bloom_pos_setmap(salt, ell, j, slot_projection_pi(msg).to_bytes())
}

///|
/// Concrete algebraic counterexample witnessing that a map `f : A -> B` is NOT
/// a group/monoid homomorphism (`f(a + b) != f(a) + f(b)`), hence lives in `Set`.
#derive(Eq, Debug)
pub(all) struct NonHomomorphismWitness {
  map_name : String
  domain_label : String
  codomain_label : String
  lhs_input_a : String
  lhs_input_b : String
  map_of_sum : String
  sum_of_maps : String
  non_homomorphism_holds : Bool
}

///|
/// Concrete witness on toy fields `F_79 -> F_67`:
/// `(78 + 1) mod 79 = 0 -> 0 mod 67 = 0`, whereas
/// `(78 mod 67) + (1 mod 67) = 11 + 1 = 12 (mod 67) != 0`.
pub fn witness_can_mod_non_hom_toy() -> NonHomomorphismWitness {
  let a = 78
  let b = 1
  let sum_in_p = (a + b) % TOY_FIELD_P
  let map_of_sum = sum_in_p % TOY_FIELD_N
  let sum_of_maps = (a % TOY_FIELD_N + b % TOY_FIELD_N) % TOY_FIELD_N
  {
    map_name: "can_79 mod 67",
    domain_label: "F_79",
    codomain_label: "F_67",
    lhs_input_a: a.to_string(),
    lhs_input_b: b.to_string(),
    map_of_sum: map_of_sum.to_string(),
    sum_of_maps: sum_of_maps.to_string(),
    non_homomorphism_holds: map_of_sum != sum_of_maps,
  }
}

///|
/// Concrete witness on real BLS12-381 fields `F_q -> F_r`:
/// `a = q - 1`, `b = 1` in `F_q`:
/// `can_q_mod_r(a +_q b) = can_q_mod_r(0) = 0`, whereas
/// `can_q_mod_r(a) +_r can_q_mod_r(b) = q mod r != 0`.
pub fn witness_can_q_mod_r_non_hom_bls12_381() -> NonHomomorphismWitness {
  let q_minus_1 = match
    FqBaseElem::from_bigint(bls12_381_q() - @bigint.BigInt::from_int(1)) {
    Ok(v) => v
    Err(_) => abort("unreachable: q - 1 < q")
  }
  let one_q = FqBaseElem::one()
  let map_of_sum = can_q_mod_r_setmap(q_minus_1.add(one_q))
  let sum_of_maps = can_q_mod_r_setmap(q_minus_1).add(can_q_mod_r_setmap(one_q))
  {
    map_name: "can_q mod r",
    domain_label: "F_q (BLS12-381)",
    codomain_label: "F_r (BLS12-381)",
    lhs_input_a: "q - 1",
    lhs_input_b: "1",
    map_of_sum: map_of_sum.to_bigint().to_string(),
    sum_of_maps: sum_of_maps.to_bigint().to_string(),
    non_homomorphism_holds: map_of_sum != sum_of_maps,
  }
}

///|
/// Concrete witness proving `bloom_pos_setmap` (`H_BF_0`) is NOT a monoid
/// homomorphism from `(Bytes, ||)` into `(Z/ell Z, +)`.
pub fn witness_bloom_pos_non_hom(
  salt : Bytes,
  ell : UInt,
) -> Result[NonHomomorphismWitness, AlgebraError] {
  if ell < 2U {
    return Err(InvalidBloomSize)
  }
  let a = @utf8.encode("slot-a")
  let b = @utf8.encode("slot-b")
  let ab = concat_bytes([a, b])
  let pa = match bloom_pos_setmap(salt, ell, 0, a) {
    Ok(v) => v
    Err(e) => return Err(e)
  }
  let pb = match bloom_pos_setmap(salt, ell, 0, b) {
    Ok(v) => v
    Err(e) => return Err(e)
  }
  let pab = match bloom_pos_setmap(salt, ell, 0, ab) {
    Ok(v) => v
    Err(e) => return Err(e)
  }
  let sum_mod_ell = (pa.index() + pb.index()) % ell
  // If an unlikely coincidence occurred on "slot-a"/"slot-b", deterministically try "slot-c"
  if pab.index() != sum_mod_ell {
    return Ok({
      map_name: "H_BF_0",
      domain_label: "Bytes (concat monoid)",
      codomain_label: "Z/" + ell.to_string() + "Z",
      lhs_input_a: "slot-a",
      lhs_input_b: "slot-b",
      map_of_sum: pab.index().to_string(),
      sum_of_maps: sum_mod_ell.to_string(),
      non_homomorphism_holds: true,
    })
  }
  let c = @utf8.encode("slot-c")
  let ac = concat_bytes([a, c])
  let pc = match bloom_pos_setmap(salt, ell, 0, c) {
    Ok(v) => v
    Err(e) => return Err(e)
  }
  let pac = match bloom_pos_setmap(salt, ell, 0, ac) {
    Ok(v) => v
    Err(e) => return Err(e)
  }
  let sum2 = (pa.index() + pc.index()) % ell
  Ok({
    map_name: "H_BF_0",
    domain_label: "Bytes (concat monoid)",
    codomain_label: "Z/" + ell.to_string() + "Z",
    lhs_input_a: "slot-a",
    lhs_input_b: "slot-c",
    map_of_sum: pac.index().to_string(),
    sum_of_maps: sum2.to_string(),
    non_homomorphism_holds: pac.index() != sum2,
  })
}

///|
// ===========================================================================
// BONE 2: Prime-Order Subgroup Equalizers & Distinct-Key Free-Subset Carrier
// ===========================================================================

///|
fn mod_p67(x : Int) -> Int {
  let r = x % TOY_BLS_P
  if r < 0 {
    r + TOY_BLS_P
  } else {
    r
  }
}

///|
fn inv_p67(a : Int) -> Int {
  // Fermat's little theorem: a^(67 - 2) = a^65 mod 67
  let mut base = mod_p67(a)
  let mut exp = TOY_BLS_P - 2
  let mut res = 1
  while exp > 0 {
    if (exp & 1) == 1 {
      res = mod_p67(res * base)
    }
    base = mod_p67(base * base)
    exp = exp >> 1
  }
  res
}

///|
/// Unvalidated candidate point on `E(F_67): y^2 = x^3 + 4` (`#E = 57 = 3 * 19`).
#derive(Eq, Debug)
pub(all) enum RawG1Point {
  Infinity
  Affine(Int, Int)
}

///|
/// Check curve equalizer `y^2 == x^3 + 4 (mod 67)` and canonical coordinates.
pub fn raw_g1_on_curve(pt : RawG1Point) -> Bool {
  match pt {
    Infinity => true
    Affine(x, y) => {
      if x < 0 || x >= TOY_BLS_P || y < 0 || y >= TOY_BLS_P {
        return false
      }
      let lhs = mod_p67(y * y)
      let rhs = mod_p67(mod_p67(mod_p67(x * x) * x) + 4)
      lhs == rhs
    }
  }
}

///|
pub fn raw_g1_neg(pt : RawG1Point) -> RawG1Point {
  match pt {
    Infinity => Infinity
    Affine(x, y) => Affine(x, mod_p67(-y))
  }
}

///|
pub fn raw_g1_add(a : RawG1Point, b : RawG1Point) -> RawG1Point {
  match (a, b) {
    (Infinity, q) => q
    (p, Infinity) => p
    (Affine(x1, y1), Affine(x2, y2)) =>
      if x1 == x2 {
        if mod_p67(y1 + y2) == 0 {
          Infinity
        } else {
          let num = mod_p67(3 * mod_p67(x1 * x1))
          let den = inv_p67(mod_p67(2 * y1))
          let lam = mod_p67(num * den)
          let x3 = mod_p67(mod_p67(lam * lam) - x1 - x2)
          let y3 = mod_p67(mod_p67(lam * mod_p67(x1 - x3)) - y1)
          Affine(x3, y3)
        }
      } else {
        let num = mod_p67(y2 - y1)
        let den = inv_p67(mod_p67(x2 - x1))
        let lam = mod_p67(num * den)
        let x3 = mod_p67(mod_p67(lam * lam) - x1 - x2)
        let y3 = mod_p67(mod_p67(lam * mod_p67(x1 - x3)) - y1)
        Affine(x3, y3)
      }
  }
}

///|
pub fn raw_g1_scalar_mul(k : Int, pt : RawG1Point) -> RawG1Point {
  if k == 0 {
    return RawG1Point::Infinity
  }
  let (n, base) = if k < 0 { (-k, raw_g1_neg(pt)) } else { (k, pt) }
  let mut acc = RawG1Point::Infinity
  let mut cur = base
  let mut rem = n
  while rem > 0 {
    if (rem & 1) == 1 {
      acc = raw_g1_add(acc, cur)
    }
    cur = raw_g1_add(cur, cur)
    rem = rem >> 1
  }
  acc
}

///|
/// Prime-order (`r = 19`) generator `g_1 = (4, 1)` on `E(F_67): y^2 = x^3 + 4`.
pub fn raw_g1_generator() -> RawG1Point {
  Affine(4, 1)
}

///|
/// On-curve cofactor-torsion point `T_1 = (0, 2)` of order `h_1 = 3` (`[19]T_1 != O`).
pub fn raw_g1_cofactor_torsion() -> RawG1Point {
  Affine(0, 2)
}

///|
/// Opaque prime-order subgroup equalizer `G_1 = eq([r], const 1_G1)` on `E(F_q)`.
/// Rejects both off-curve points AND on-curve cofactor-torsion points!
#derive(Eq, Debug)
pub struct G1PrimeEqualizer {
  priv point : RawG1Point
}

///|
pub fn G1PrimeEqualizer::from_raw(
  pt : RawG1Point,
) -> Result[G1PrimeEqualizer, AlgebraError] {
  if !raw_g1_on_curve(pt) {
    return Err(OffCurvePoint)
  }
  // Equalizer condition: [r]P == 1_G1
  if raw_g1_scalar_mul(TOY_BLS_R, pt) != Infinity {
    return Err(NonSubgroupTorsion)
  }
  Ok({ point: pt })
}

///|
pub fn G1PrimeEqualizer::identity() -> G1PrimeEqualizer {
  { point: Infinity }
}

///|
pub fn G1PrimeEqualizer::generator() -> G1PrimeEqualizer {
  { point: raw_g1_generator() }
}

///|
pub fn G1PrimeEqualizer::is_identity(self : G1PrimeEqualizer) -> Bool {
  self.point == Infinity
}

///|
pub fn G1PrimeEqualizer::add(
  self : G1PrimeEqualizer,
  other : G1PrimeEqualizer,
) -> G1PrimeEqualizer {
  { point: raw_g1_add(self.point, other.point) }
}

///|
pub fn G1PrimeEqualizer::neg(self : G1PrimeEqualizer) -> G1PrimeEqualizer {
  { point: raw_g1_neg(self.point) }
}

///|
pub fn G1PrimeEqualizer::scalar_mul(
  self : G1PrimeEqualizer,
  k : Int,
) -> G1PrimeEqualizer {
  { point: raw_g1_scalar_mul(k, self.point) }
}

///|
pub fn G1PrimeEqualizer::to_raw(self : G1PrimeEqualizer) -> RawG1Point {
  self.point
}

///|
/// Quadratic extension field `F_{67^2} = F_67[u] / (u^2 + 1)`.
#derive(Eq, Debug)
pub(all) struct Fp2Elem {
  c0 : Int
  c1 : Int
}

///|
fn fp2_in_range(a : Fp2Elem) -> Bool {
  a.c0 >= 0 && a.c0 < TOY_BLS_P && a.c1 >= 0 && a.c1 < TOY_BLS_P
}

///|
fn fp2_add(a : Fp2Elem, b : Fp2Elem) -> Fp2Elem {
  { c0: mod_p67(a.c0 + b.c0), c1: mod_p67(a.c1 + b.c1) }
}

///|
fn fp2_sub(a : Fp2Elem, b : Fp2Elem) -> Fp2Elem {
  { c0: mod_p67(a.c0 - b.c0), c1: mod_p67(a.c1 - b.c1) }
}

///|
fn fp2_neg(a : Fp2Elem) -> Fp2Elem {
  { c0: mod_p67(-a.c0), c1: mod_p67(-a.c1) }
}

///|
fn fp2_mul(a : Fp2Elem, b : Fp2Elem) -> Fp2Elem {
  {
    c0: mod_p67(a.c0 * b.c0 - a.c1 * b.c1),
    c1: mod_p67(a.c0 * b.c1 + a.c1 * b.c0),
  }
}

///|
fn fp2_inv(a : Fp2Elem) -> Fp2Elem {
  let norm = mod_p67(a.c0 * a.c0 + a.c1 * a.c1)
  let inv_norm = inv_p67(norm)
  { c0: mod_p67(a.c0 * inv_norm), c1: mod_p67(-a.c1 * inv_norm) }
}

///|
/// Unvalidated candidate point on twist curve `E'(F_{67^2}): y^2 = x^3 + (4 + u)`
/// (`#E' = 4503 = 237 * 19`).
#derive(Eq, Debug)
pub(all) enum RawG2Point {
  Infinity
  Affine(Fp2Elem, Fp2Elem)
}

///|
/// Check curve equalizer `y^2 == x^3 + (4 + u)` in `F_{67^2}`.
pub fn raw_g2_on_curve(pt : RawG2Point) -> Bool {
  match pt {
    Infinity => true
    Affine(x, y) => {
      if !fp2_in_range(x) || !fp2_in_range(y) {
        return false
      }
      let lhs = fp2_mul(y, y)
      let x3 = fp2_mul(fp2_mul(x, x), x)
      let rhs = fp2_add(x3, { c0: 4, c1: 1 })
      lhs == rhs
    }
  }
}

///|
pub fn raw_g2_neg(pt : RawG2Point) -> RawG2Point {
  match pt {
    Infinity => Infinity
    Affine(x, y) => Affine(x, fp2_neg(y))
  }
}

///|
pub fn raw_g2_add(a : RawG2Point, b : RawG2Point) -> RawG2Point {
  let zero2 : Fp2Elem = { c0: 0, c1: 0 }
  match (a, b) {
    (Infinity, q) => q
    (p, Infinity) => p
    (Affine(x1, y1), Affine(x2, y2)) =>
      if x1 == x2 {
        if fp2_add(y1, y2) == zero2 {
          Infinity
        } else {
          let three : Fp2Elem = { c0: 3, c1: 0 }
          let two : Fp2Elem = { c0: 2, c1: 0 }
          let num = fp2_mul(three, fp2_mul(x1, x1))
          let den = fp2_inv(fp2_mul(two, y1))
          let lam = fp2_mul(num, den)
          let x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
          let y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
          Affine(x3, y3)
        }
      } else {
        let num = fp2_sub(y2, y1)
        let den = fp2_inv(fp2_sub(x2, x1))
        let lam = fp2_mul(num, den)
        let x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
        let y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
        Affine(x3, y3)
      }
  }
}

///|
pub fn raw_g2_scalar_mul(k : Int, pt : RawG2Point) -> RawG2Point {
  if k == 0 {
    return RawG2Point::Infinity
  }
  let (n, base) = if k < 0 { (-k, raw_g2_neg(pt)) } else { (k, pt) }
  let mut acc = RawG2Point::Infinity
  let mut cur = base
  let mut rem = n
  while rem > 0 {
    if (rem & 1) == 1 {
      acc = raw_g2_add(acc, cur)
    }
    cur = raw_g2_add(cur, cur)
    rem = rem >> 1
  }
  acc
}

///|
/// Prime-order (`r = 19`) generator `g_2` on `E'(F_{67^2}): y^2 = x^3 + (4 + u)`.
pub fn raw_g2_generator() -> RawG2Point {
  Affine({ c0: 35, c1: 13 }, { c0: 48, c1: 33 })
}

///|
/// On-curve cofactor-torsion point `T_2` on `E'(F_{67^2})` (`[237]T_2 = O`, `[19]T_2 != O`).
pub fn raw_g2_cofactor_torsion() -> RawG2Point {
  Affine({ c0: 59, c1: 2 }, { c0: 56, c1: 59 })
}

///|
/// Opaque prime-order subgroup equalizer `G_2 = eq([r], const 1_G2)` on `E'(F_{q^2})`.
/// Rejects off-curve points AND on-curve cofactor-torsion points!
#derive(Eq, Debug)
pub struct G2PrimeEqualizer {
  priv point : RawG2Point
}

///|
pub fn G2PrimeEqualizer::from_raw(
  pt : RawG2Point,
) -> Result[G2PrimeEqualizer, AlgebraError] {
  if !raw_g2_on_curve(pt) {
    return Err(OffCurvePoint)
  }
  if raw_g2_scalar_mul(TOY_BLS_R, pt) != Infinity {
    return Err(NonSubgroupTorsion)
  }
  Ok({ point: pt })
}

///|
pub fn G2PrimeEqualizer::identity() -> G2PrimeEqualizer {
  { point: Infinity }
}

///|
pub fn G2PrimeEqualizer::generator() -> G2PrimeEqualizer {
  { point: raw_g2_generator() }
}

///|
pub fn G2PrimeEqualizer::is_identity(self : G2PrimeEqualizer) -> Bool {
  self.point == Infinity
}

///|
pub fn G2PrimeEqualizer::add(
  self : G2PrimeEqualizer,
  other : G2PrimeEqualizer,
) -> G2PrimeEqualizer {
  { point: raw_g2_add(self.point, other.point) }
}

///|
pub fn G2PrimeEqualizer::neg(self : G2PrimeEqualizer) -> G2PrimeEqualizer {
  { point: raw_g2_neg(self.point) }
}

///|
pub fn G2PrimeEqualizer::scalar_mul(
  self : G2PrimeEqualizer,
  k : Int,
) -> G2PrimeEqualizer {
  { point: raw_g2_scalar_mul(k, self.point) }
}

///|
pub fn G2PrimeEqualizer::to_raw(self : G2PrimeEqualizer) -> RawG2Point {
  self.point
}

///|
/// Deterministic canonical 5-byte serialization of a `G2PrimeEqualizer` element.
pub fn G2PrimeEqualizer::canonical_bytes(self : G2PrimeEqualizer) -> Bytes {
  match self.point {
    Infinity => Bytes::from_array([b'\x00', b'\x00', b'\x00', b'\x00', b'\x00'])
    Affine(x, y) =>
      Bytes::from_array([
        b'\x01',
        (x.c0 & 0xFF).to_byte(),
        (x.c1 & 0xFF).to_byte(),
        (y.c0 & 0xFF).to_byte(),
        (y.c1 & 0xFF).to_byte(),
      ])
  }
}

///|
pub fn G2PrimeEqualizer::compare(
  self : G2PrimeEqualizer,
  other : G2PrimeEqualizer,
) -> Int {
  compare_bytes_unsigned(self.canonical_bytes(), other.canonical_bytes())
}

///|
/// Opaque individual signer public key in `G_2 \ {1_G2}`.
/// Strictly rejects BOTH cofactor-torsion elements AND the identity `1_G2`!
#derive(Eq, Debug)
pub struct IndividualPubKey {
  priv point : G2PrimeEqualizer
}

///|
pub fn IndividualPubKey::from_g2(
  pt : G2PrimeEqualizer,
) -> Result[IndividualPubKey, AlgebraError] {
  if pt.is_identity() {
    return Err(IdentityIndividualKey)
  }
  Ok({ point: pt })
}

///|
pub fn IndividualPubKey::from_raw(
  pt : RawG2Point,
) -> Result[IndividualPubKey, AlgebraError] {
  match G2PrimeEqualizer::from_raw(pt) {
    Err(e) => Err(e)
    Ok(g2) => IndividualPubKey::from_g2(g2)
  }
}

///|
pub fn IndividualPubKey::as_g2(self : IndividualPubKey) -> G2PrimeEqualizer {
  self.point
}

///|
pub fn IndividualPubKey::canonical_bytes(self : IndividualPubKey) -> Bytes {
  self.point.canonical_bytes()
}

///|
pub fn IndividualPubKey::compare(
  self : IndividualPubKey,
  other : IndividualPubKey,
) -> Int {
  self.point.compare(other.point)
}

///|
/// Opaque aggregated public key in `G_2` (including `1_G2`!).
/// Distinct from `IndividualPubKey`: `AggregatedPubKey` MAY be `1_G2`,
/// preserving algebraic group closure and completeness when keys cancel.
#derive(Eq, Debug)
pub struct AggregatedPubKey {
  priv point : G2PrimeEqualizer
}

///|
pub fn AggregatedPubKey::from_g2(pt : G2PrimeEqualizer) -> AggregatedPubKey {
  { point: pt }
}

///|
pub fn AggregatedPubKey::identity() -> AggregatedPubKey {
  { point: G2PrimeEqualizer::identity() }
}

///|
pub fn AggregatedPubKey::is_identity(self : AggregatedPubKey) -> Bool {
  self.point.is_identity()
}

///|
pub fn AggregatedPubKey::as_g2(self : AggregatedPubKey) -> G2PrimeEqualizer {
  self.point
}

///|
pub fn AggregatedPubKey::combine(
  self : AggregatedPubKey,
  other : AggregatedPubKey,
) -> AggregatedPubKey {
  { point: self.point.add(other.point) }
}

///|
/// Opaque duplicate-free non-empty set carrier over `IndividualPubKey`.
/// Enforces `len >= 1` and pairwise distinctness `forall i < j, k_i != k_j`
/// at construction, rejecting `(pk*, pk*)` before `KeyAgg` can ever run!
/// Canonicalized in ascending byte order so set equality is permutation-invariant.
#derive(Eq, Debug)
pub struct DistinctKeySet {
  priv keys : Array[IndividualPubKey]
}

///|
pub fn DistinctKeySet::from_list(
  keys : Array[IndividualPubKey],
) -> Result[DistinctKeySet, AlgebraError] {
  if keys.length() == 0 {
    return Err(EmptyKeySet)
  }
  // Check pairwise distinctness before canonical insertion sort
  let sorted : Array[IndividualPubKey] = []
  for k in keys {
    for existing in sorted {
      if k == existing {
        return Err(DuplicateKey)
      }
    }
    sorted.push(k)
  }
  // Deterministic insertion sort by canonical bytes (free-subset canonical form)
  for i = 1; i < sorted.length(); i = i + 1 {
    let cur = sorted[i]
    let mut j = i - 1
    while j >= 0 && cur.compare(sorted[j]) < 0 {
      sorted[j + 1] = sorted[j]
      j = j - 1
    }
    sorted[j + 1] = cur
  }
  Ok({ keys: sorted })
}

///|
pub fn DistinctKeySet::len(self : DistinctKeySet) -> Int {
  self.keys.length()
}

///|
pub fn DistinctKeySet::keys(self : DistinctKeySet) -> Array[IndividualPubKey] {
  self.keys.copy()
}

///|
pub fn DistinctKeySet::contains(
  self : DistinctKeySet,
  pk : IndividualPubKey,
) -> Bool {
  for k in self.keys {
    if k == pk {
      return true
    }
  }
  false
}

///|
fn distinct_key_set_digest_bytes(keys : Array[IndividualPubKey]) -> Bytes {
  let parts : Array[Bytes] = [@utf8.encode("PXP-KEYSET-V1")]
  for k in keys {
    parts.push(k.canonical_bytes())
  }
  sha256_bytes(concat_bytes(parts))
}

///|
fn key_agg_coeff_toy(roster_hash : Bytes, pk : IndividualPubKey) -> Int {
  let s = hash_to_fr_setmap(
    "PXP-HAGG-V1",
    concat_bytes([roster_hash, pk.canonical_bytes()]),
  )
  // Nonzero scalar in [1..18] for toy subgroup order r = 19
  let rem = (s.to_bigint() % @bigint.BigInt::from_int(TOY_BLS_R - 1)).to_int()
  rem + 1
}

///|
/// Primary Pixels++ `KeyAgg : DistinctKeySet -> AggregatedPubKey`:
/// computes the unweighted plain group product/sum `apk = sum_{pk in S} pk`
/// over the canonical duplicate-free set (matching paper L520 and
/// `pixelspp_pub.c:1358-1362`, where rogue-key defense comes from PoP admission
/// plus pairwise distinctness).
pub fn DistinctKeySet::aggregate_key_agg(
  self : DistinctKeySet,
) -> AggregatedPubKey {
  self.aggregate_plain_sum()
}

///|
/// Plain unweighted group-sum aggregation `sum_{pk in S} pk` (allows `1_G2`
/// when cancelling distinct keys `{pk, -pk}` are summed).
pub fn DistinctKeySet::aggregate_plain_sum(
  self : DistinctKeySet,
) -> AggregatedPubKey {
  let mut acc = G2PrimeEqualizer::identity()
  for k in self.keys {
    acc = acc.add(k.as_g2())
  }
  AggregatedPubKey::from_g2(acc)
}

///|
/// Auxiliary roster-weighted aggregation `sum_{pk in S} [a_pk] pk` (kept only
/// as an auxiliary comparison helper; NOT the primary Pixels++ `KeyAgg` rule).
pub fn DistinctKeySet::aggregate_weighted_aux(
  self : DistinctKeySet,
) -> AggregatedPubKey {
  let rhash = distinct_key_set_digest_bytes(self.keys)
  let mut acc = G2PrimeEqualizer::identity()
  for k in self.keys {
    let coeff = key_agg_coeff_toy(rhash, k)
    acc = acc.add(k.as_g2().scalar_mul(coeff))
  }
  AggregatedPubKey::from_g2(acc)
}

///|
/// Concrete counterexample contrasting duplicate-free unweighted `KeyAgg({pk*}) = pk*`
/// against an unguarded multiset `KeyAgg_multiset((pk*, pk*)) = [2] pk*` with
/// multiplicity 2: returns `(distinct_set_apk, duplicated_multiset_apk)` where
/// `duplicated_multiset_apk == [2] distinct_set_apk != distinct_set_apk`.
pub fn multiset_keyagg_counterexample(
  pk : IndividualPubKey,
) -> (AggregatedPubKey, AggregatedPubKey) {
  let set_single = match DistinctKeySet::from_list([pk]) {
    Ok(s) => s
    Err(_) => abort("unreachable: singleton list is distinct and non-empty")
  }
  let distinct_apk = set_single.aggregate_key_agg()
  // Unguarded multiset sums `pk* + pk* = [2] pk*`!
  let duplicated_apk = distinct_apk.combine(distinct_apk)
  (distinct_apk, duplicated_apk)
}

///|
// ===========================================================================
// BONE 3: Typed Products & Exhaustive Fail-Closed Coproducts
// ===========================================================================

///|
/// Typed product representing a validated Pixels++ signature share:
/// `SignatureShareProduct = G1PrimeEqualizer x G2PrimeEqualizer x Selector x BloomPos x MemberIndex`.
#derive(Eq, Debug)
pub struct SignatureShareProduct {
  priv s1 : G1PrimeEqualizer
  priv s2 : G2PrimeEqualizer
  priv selector : Int
  priv position : BloomPos
  priv member_index : Int
}

///|
pub fn SignatureShareProduct::new(
  s1 : G1PrimeEqualizer,
  s2 : G2PrimeEqualizer,
  selector : Int,
  position : BloomPos,
  member_index : Int,
) -> Result[SignatureShareProduct, AlgebraError] {
  if s1.is_identity() || s2.is_identity() {
    return Err(MalformedInput)
  }
  if selector < 0 || selector > 255 {
    return Err(InvalidSelectorIndex)
  }
  if member_index < 0 {
    return Err(MalformedInput)
  }
  Ok({ s1, s2, selector, position, member_index })
}

///|
/// Universal product mediating morphism `<f1, f2, f3, f4, f5> : Z -> SignatureShareProduct`.
pub fn[Z] SignatureShareProduct::mediate(
  z : Z,
  f1 : (Z) -> G1PrimeEqualizer,
  f2 : (Z) -> G2PrimeEqualizer,
  f3 : (Z) -> Int,
  f4 : (Z) -> BloomPos,
  f5 : (Z) -> Int,
) -> Result[SignatureShareProduct, AlgebraError] {
  SignatureShareProduct::new(f1(z), f2(z), f3(z), f4(z), f5(z))
}

///|
pub fn SignatureShareProduct::s1(
  self : SignatureShareProduct,
) -> G1PrimeEqualizer {
  self.s1
}

///|
pub fn SignatureShareProduct::s2(
  self : SignatureShareProduct,
) -> G2PrimeEqualizer {
  self.s2
}

///|
pub fn SignatureShareProduct::selector(self : SignatureShareProduct) -> Int {
  self.selector
}

///|
pub fn SignatureShareProduct::position(
  self : SignatureShareProduct,
) -> BloomPos {
  self.position
}

///|
pub fn SignatureShareProduct::member_index(self : SignatureShareProduct) -> Int {
  self.member_index
}

///|
/// Exhaustive fail-closed verification coproduct separating acceptance from
/// every distinct structural and algebraic rejection cause (zero bare-boolean collapse).
#derive(Eq, Debug)
pub(all) enum VerifyOutcome {
  Verified
  MalformedWire
  NonSubgroupTorsion
  IdentityIndividualKey
  DuplicateKey
  InvalidPoP
  InvalidSelector
  Punctured
  PairingMismatch
}

///|
pub fn VerifyOutcome::is_verified(self : VerifyOutcome) -> Bool {
  match self {
    Verified => true
    MalformedWire
    | NonSubgroupTorsion
    | IdentityIndividualKey
    | DuplicateKey
    | InvalidPoP
    | InvalidSelector
    | Punctured
    | PairingMismatch => false
  }
}

///|
pub fn VerifyOutcome::label(self : VerifyOutcome) -> String {
  match self {
    Verified => "Verified"
    MalformedWire => "MalformedWire"
    NonSubgroupTorsion => "NonSubgroupTorsion"
    IdentityIndividualKey => "IdentityIndividualKey"
    DuplicateKey => "DuplicateKey"
    InvalidPoP => "InvalidPoP"
    InvalidSelector => "InvalidSelector"
    Punctured => "Punctured"
    PairingMismatch => "PairingMismatch"
  }
}

///|
/// Universal coproduct eliminator `[h_1, ..., h_9] : VerifyOutcome -> T`.
pub fn[T] VerifyOutcome::elim(
  self : VerifyOutcome,
  on_verified : () -> T,
  on_malformed_wire : () -> T,
  on_non_subgroup_torsion : () -> T,
  on_identity_individual_key : () -> T,
  on_duplicate_key : () -> T,
  on_invalid_pop : () -> T,
  on_invalid_selector : () -> T,
  on_punctured : () -> T,
  on_pairing_mismatch : () -> T,
) -> T {
  match self {
    Verified => on_verified()
    MalformedWire => on_malformed_wire()
    NonSubgroupTorsion => on_non_subgroup_torsion()
    IdentityIndividualKey => on_identity_individual_key()
    DuplicateKey => on_duplicate_key()
    InvalidPoP => on_invalid_pop()
    InvalidSelector => on_invalid_selector()
    Punctured => on_punctured()
    PairingMismatch => on_pairing_mismatch()
  }
}

///|
/// Exhaustive fail-closed signing coproduct separating a published
/// `SignatureShareProduct` from every custody refusal cause.
#derive(Eq, Debug)
pub(all) enum SignOutcome {
  Signed(SignatureShareProduct)
  RefusedPunctured
  RefusedFenced
  RefusedSelfVerifyFailed
  RefusedAnchorError
}

///|
pub fn SignOutcome::label(self : SignOutcome) -> String {
  match self {
    Signed(_) => "Signed"
    RefusedPunctured => "RefusedPunctured"
    RefusedFenced => "RefusedFenced"
    RefusedSelfVerifyFailed => "RefusedSelfVerifyFailed"
    RefusedAnchorError => "RefusedAnchorError"
  }
}

///|
/// Universal coproduct eliminator `[h_1, ..., h_5] : SignOutcome -> T`.
pub fn[T] SignOutcome::elim(
  self : SignOutcome,
  on_signed : (SignatureShareProduct) -> T,
  on_refused_punctured : () -> T,
  on_refused_fenced : () -> T,
  on_refused_self_verify_failed : () -> T,
  on_refused_anchor_error : () -> T,
) -> T {
  match self {
    Signed(share) => on_signed(share)
    RefusedPunctured => on_refused_punctured()
    RefusedFenced => on_refused_fenced()
    RefusedSelfVerifyFailed => on_refused_self_verify_failed()
    RefusedAnchorError => on_refused_anchor_error()
  }
}

///|
// ===========================================================================
// BONE 4: Canonical Selector Quotient Section (`q : X ->> Q`, `j : Q -> X`)
// ===========================================================================

///|
/// One unpunctured selector candidate `(j, beta_j(m))` with `0 <= j < k`.
#derive(Eq, Debug)
pub(all) struct SelectorCandidate {
  selector_index : Int
  position : BloomPos
}

///|
/// Opaque non-empty equivalence class of unpunctured selector candidates
/// `X = { (j, beta_j(m)) | j in [0..k), B[beta_j(m)] == 0 }`.
#derive(Eq, Debug)
pub struct ValidSelectorSet {
  priv candidates : Array[SelectorCandidate]
  priv k : Int
  priv ell : UInt
}

///|
/// Construct the non-empty live candidate set from Bloom bitmap `B` (`true` =
/// punctured / occupied, `false` = live / clear) and the `k` Bloom positions.
pub fn ValidSelectorSet::from_bitmap_and_positions(
  bitmap : Array[Bool],
  positions : Array[BloomPos],
) -> Result[ValidSelectorSet, AlgebraError] {
  let ell_int = bitmap.length()
  if ell_int <= 0 {
    return Err(InvalidBloomSize)
  }
  let ell = ell_int.reinterpret_as_uint()
  let k = positions.length()
  if k <= 0 {
    return Err(EmptySelectorSet)
  }
  let live : Array[SelectorCandidate] = []
  for j = 0; j < k; j = j + 1 {
    let pos = positions[j]
    if pos.ell() != ell {
      return Err(InvalidBloomSize)
    }
    let idx = pos.index().reinterpret_as_int()
    if !bitmap[idx] {
      live.push({ selector_index: j, position: pos })
    }
  }
  if live.length() == 0 {
    return Err(EmptySelectorSet)
  }
  Ok({ candidates: live, k, ell })
}

///|
pub fn ValidSelectorSet::len(self : ValidSelectorSet) -> Int {
  self.candidates.length()
}

///|
pub fn ValidSelectorSet::candidates(
  self : ValidSelectorSet,
) -> Array[SelectorCandidate] {
  self.candidates.copy()
}

///|
pub fn ValidSelectorSet::k(self : ValidSelectorSet) -> Int {
  self.k
}

///|
pub fn ValidSelectorSet::ell(self : ValidSelectorSet) -> UInt {
  self.ell
}

///|
pub fn ValidSelectorSet::contains_index(
  self : ValidSelectorSet,
  selector_index : Int,
) -> Bool {
  for c in self.candidates {
    if c.selector_index == selector_index {
      return true
    }
  }
  false
}

///|
/// An element `x in X`: a live selector choice together with its unpunctured
/// candidate equivalence class `ValidSelectorSet`.
#derive(Eq, Debug)
pub struct LiveSelectorChoice {
  priv valid_set : ValidSelectorSet
  priv chosen : SelectorCandidate
}

///|
pub fn LiveSelectorChoice::make(
  valid_set : ValidSelectorSet,
  selector_index : Int,
) -> Result[LiveSelectorChoice, AlgebraError] {
  for c in valid_set.candidates {
    if c.selector_index == selector_index {
      return Ok({ valid_set, chosen: c })
    }
  }
  Err(InvalidSelectorIndex)
}

///|
pub fn LiveSelectorChoice::chosen(
  self : LiveSelectorChoice,
) -> SelectorCandidate {
  self.chosen
}

///|
pub fn LiveSelectorChoice::valid_set(
  self : LiveSelectorChoice,
) -> ValidSelectorSet {
  self.valid_set
}

///|
/// Quotient object `Q = X / ~` identifying all valid unpunctured choices for
/// the same `(B, m)` live candidate set (forgetting arbitrary representative `j`).
#derive(Eq, Debug)
pub struct SelectorQuotient {
  priv eq_class : ValidSelectorSet
}

///|
pub fn SelectorQuotient::from_valid_set(
  valid_set : ValidSelectorSet,
) -> SelectorQuotient {
  { eq_class: valid_set }
}

///|
pub fn SelectorQuotient::valid_set(self : SelectorQuotient) -> ValidSelectorSet {
  self.eq_class
}

///|
/// Quotient projection epimorphism `q : X ->> Q`.
pub fn quotient_proj_q(x : LiveSelectorChoice) -> SelectorQuotient {
  { eq_class: x.valid_set }
}

///|
/// Canonical section `j_min_pos : Q -> X` selecting the lexicographically least
/// `(position.index, selector_index)` (exact Pixels++ production rule matching
/// `custody_engine::select_min_live_position` and `custody_sign_locked`).
/// Satisfies `q(j(cls)) == cls` and `j(q(x)) == normalize_min_position(x)`.
pub fn select_min_position(cls : SelectorQuotient) -> LiveSelectorChoice {
  let cands = cls.eq_class.candidates
  let mut best = cands[0]
  for i = 1; i < cands.length(); i = i + 1 {
    let cur = cands[i]
    if cur.position.index() < best.position.index() ||
      (
        cur.position.index() == best.position.index() &&
        cur.selector_index < best.selector_index
      ) {
      best = cur
    }
  }
  { valid_set: cls.eq_class, chosen: best }
}

///|
/// Canonical section `j_first_idx : Q -> X` selecting the minimum live
/// `selector_index in [0..k)`.
/// Satisfies `q(j(cls)) == cls` and `j(q(x)) == normalize_first_index(x)`.
pub fn select_first_index(cls : SelectorQuotient) -> LiveSelectorChoice {
  let cands = cls.eq_class.candidates
  let mut best = cands[0]
  for i = 1; i < cands.length(); i = i + 1 {
    let cur = cands[i]
    if cur.selector_index < best.selector_index {
      best = cur
    }
  }
  { valid_set: cls.eq_class, chosen: best }
}

///|
/// Idempotent canonicalization `normalize_min_position = j_min_pos o q`.
pub fn normalize_min_position(x : LiveSelectorChoice) -> LiveSelectorChoice {
  select_min_position(quotient_proj_q(x))
}

///|
/// Idempotent canonicalization `normalize_first_index = j_first_index o q`.
pub fn normalize_first_index(x : LiveSelectorChoice) -> LiveSelectorChoice {
  select_first_index(quotient_proj_q(x))
}

///|
// ===========================================================================
// BONE 5: Linear Single-Use Position Token & Substructural Custody Rail
// ===========================================================================

///|
/// One-shot linear lifecycle state for a secret Bloom slot position.
#derive(Eq, Debug)
pub(all) enum TokenState {
  Live
  Consumed
  Erased
}

///|
/// Receipt proving one-shot consumption of a live linear slot token for signing.
#derive(Eq, Debug)
pub struct ConsumedReceipt {
  priv position : BloomPos
  priv generation : UInt64
}

///|
pub fn ConsumedReceipt::position(self : ConsumedReceipt) -> BloomPos {
  self.position
}

///|
pub fn ConsumedReceipt::generation(self : ConsumedReceipt) -> UInt64 {
  self.generation
}

///|
/// Witness of executing the irreversible erasure morphism `Punc_l : 1_l -> bot`.
#derive(Eq, Debug)
pub struct PunctureWitness {
  priv position : BloomPos
  priv generation : UInt64
  priv from_state : TokenState
}

///|
pub fn PunctureWitness::position(self : PunctureWitness) -> BloomPos {
  self.position
}

///|
pub fn PunctureWitness::generation(self : PunctureWitness) -> UInt64 {
  self.generation
}

///|
pub fn PunctureWitness::from_state(self : PunctureWitness) -> TokenState {
  self.from_state
}

///|
/// Linear single-use secret slot position token enforcing `Live -> Consumed -> Erased`.
/// Models the irreversible erasure morphism `Punc_l : 1_l -> bot` with runtime
/// linearity guards rejecting any copy, double-use, or resurrection!
/// Implements redacted `Show`/`Debug` (no secret leakage).
pub struct LinearPositionToken {
  priv position : BloomPos
  priv generation : UInt64
  priv mut state : TokenState
  priv mut use_count : Int
}

///|
pub impl @debug.Debug for LinearPositionToken with to_repr(_self) {
  @debug.Repr::ctor("LinearPositionToken", [
    (None, @debug.Repr::string("<redacted>")),
  ])
}

///|
pub impl Show for LinearPositionToken with output(_self, logger) {
  logger.write_string("LinearPositionToken(<redacted>)")
}

///|
pub fn LinearPositionToken::mint(
  position : BloomPos,
  generation : UInt64,
) -> LinearPositionToken {
  { position, generation, state: Live, use_count: 0 }
}

///|
pub fn LinearPositionToken::position(self : LinearPositionToken) -> BloomPos {
  self.position
}

///|
pub fn LinearPositionToken::generation(self : LinearPositionToken) -> UInt64 {
  self.generation
}

///|
pub fn LinearPositionToken::state(self : LinearPositionToken) -> TokenState {
  self.state
}

///|
pub fn LinearPositionToken::use_count(self : LinearPositionToken) -> Int {
  self.use_count
}

///|
/// Runtime linearity guard: forbids duplicating a `LinearPositionToken` in ANY state.
pub fn LinearPositionToken::try_copy(
  _self : LinearPositionToken,
) -> Result[LinearPositionToken, AlgebraError] {
  Err(IllegalLinearCopy)
}

///|
/// One-shot consumption for signing (`Live -> Consumed`).
/// Rejects reuse of `Consumed` (`IllegalLinearReuse`) and resurrection of
/// `Erased` (`IllegalResurrection`).
pub fn LinearPositionToken::consume_for_sign(
  self : LinearPositionToken,
) -> Result[ConsumedReceipt, AlgebraError] {
  match self.state {
    Live => {
      if self.use_count != 0 {
        return Err(IllegalLinearReuse)
      }
      self.state = Consumed
      self.use_count = self.use_count + 1
      Ok({ position: self.position, generation: self.generation })
    }
    Consumed => Err(IllegalLinearReuse)
    Erased => Err(IllegalResurrection)
  }
}

///|
/// Irreversible erasure morphism `Punc_l : 1_l -> bot` (`Live | Consumed -> Erased`,
/// idempotent once `Erased`).
pub fn LinearPositionToken::puncture_erase(
  self : LinearPositionToken,
) -> PunctureWitness {
  let prev = self.state
  self.state = Erased
  { position: self.position, generation: self.generation, from_state: prev }
}

///|
/// No-resurrection guard: refuses any attempt to transition back to `Live`.
pub fn LinearPositionToken::attempt_resurrect(
  self : LinearPositionToken,
) -> Result[Unit, AlgebraError] {
  match self.state {
    Live => Err(IllegalResurrection)
    Consumed | Erased => Err(IllegalResurrection)
  }
}

///|
/// Ordered stages of the Pixels++ custody effect rail:
/// `Reserve -> Sign -> SelfVerifyQ4 -> WalCommit -> AnchorCommit -> WipeSlot -> Release`.
#derive(Eq, Debug)
pub(all) enum CustodyRailStage {
  Reserve
  Sign
  SelfVerifyQ4
  WalCommit
  AnchorCommit
  WipeSlot
  Release
}

///|
pub fn CustodyRailStage::ordinal(self : CustodyRailStage) -> Int {
  match self {
    Reserve => 0
    Sign => 1
    SelfVerifyQ4 => 2
    WalCommit => 3
    AnchorCommit => 4
    WipeSlot => 5
    Release => 6
  }
}

///|
pub fn CustodyRailStage::label(self : CustodyRailStage) -> String {
  match self {
    Reserve => "Reserve"
    Sign => "Sign"
    SelfVerifyQ4 => "SelfVerifyQ4"
    WalCommit => "WalCommit"
    AnchorCommit => "AnchorCommit"
    WipeSlot => "WipeSlot"
    Release => "Release"
  }
}

///|
/// Runtime substructural effect-rail tracker guaranteeing every custody signing
/// transaction executes all 7 stages in exact strict monotonic order before release.
#derive(Eq, Debug)
pub struct CustodyRailMachine {
  priv mut next_expected : Int
  priv trace : Array[CustodyRailStage]
}

///|
pub fn CustodyRailMachine::new() -> CustodyRailMachine {
  { next_expected: 0, trace: [] }
}

///|
pub fn CustodyRailMachine::advance(
  self : CustodyRailMachine,
  stage : CustodyRailStage,
) -> Result[Unit, AlgebraError] {
  if stage.ordinal() != self.next_expected {
    return Err(RailOrderViolation)
  }
  self.trace.push(stage)
  self.next_expected = self.next_expected + 1
  Ok(())
}

///|
pub fn CustodyRailMachine::is_released(self : CustodyRailMachine) -> Bool {
  self.next_expected == 7
}

///|
pub fn CustodyRailMachine::trace(
  self : CustodyRailMachine,
) -> Array[CustodyRailStage] {
  self.trace.copy()
}
