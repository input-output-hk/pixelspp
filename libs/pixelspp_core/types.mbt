///|
/// Opaque validated fixed-length cryptographic value types for Pixels++ v0.1:
/// `Bytes32`, `Scalar32`, `G1Point` (48-byte compressed non-identity),
/// `G2Point` (96-byte compressed non-identity), `PubKey`, `PoP`, and `KeyRegistration`.

///|
pub const BYTES32_LEN : Int = 32

///|
pub const G1_COMPRESSED_LEN : Int = 48

///|
pub const G2_COMPRESSED_LEN : Int = 96

///|
pub const KEY_REGISTRATION_LEN : Int = 144

///|
/// Opaque immutable 32-byte digest / identifier / seed.
#derive(Debug, Eq)
pub struct Bytes32 {
  priv data : Bytes
}

///|
pub fn Bytes32::zero() -> Bytes32 {
  { data: Bytes::from_array(FixedArray::make(32, b'\x00')) }
}

///|
pub fn Bytes32::from_bytes(src : Bytes) -> Result[Bytes32, CoreError] {
  if src.length() != BYTES32_LEN {
    return Err(InvalidLength)
  }
  Ok({ data: src })
}

///|
pub fn Bytes32::as_bytes(self : Bytes32) -> Bytes {
  self.data
}

///|
/// Unsigned lexicographical byte comparison (`-1`, `0`, or `1`).
pub fn Bytes32::compare(self : Bytes32, other : Bytes32) -> Int {
  compare_bytes_unsigned(self.data, other.data)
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
fn hex_nibble_char(n : Int) -> Char {
  let v = n & 0xF
  if v < 10 {
    Int::unsafe_to_char(48 + v)
  } else {
    Int::unsafe_to_char(87 + v)
  }
}

///|
fn parse_hex_nibble(code : Int) -> Int? {
  if code >= 48 && code <= 57 {
    Some(code - 48)
  } else if code >= 97 && code <= 102 {
    Some(code - 87)
  } else if code >= 65 && code <= 70 {
    Some(code - 55)
  } else {
    None
  }
}

///|
/// Format any `Bytes` as lowercase hexadecimal.
pub fn bytes_to_hex(data : Bytes) -> String {
  let n = data.length()
  let sb = StringBuilder(capacity=n * 2)
  for i = 0; i < n; i = i + 1 {
    let b = data[i].to_int() & 0xFF
    sb.write_char(hex_nibble_char(b >> 4))
    sb.write_char(hex_nibble_char(b & 0xF))
  }
  sb.to_string()
}

///|
/// Decode lowercase or uppercase hexadecimal into `Bytes`.
pub fn hex_to_bytes(hex : String) -> Result[Bytes, CoreError] {
  let n = hex.length()
  if n % 2 != 0 {
    return Err(BadHex)
  }
  let out = FixedArray::make(n / 2, b'\x00')
  for i = 0; i < n / 2; i = i + 1 {
    let hi = match parse_hex_nibble(hex[i * 2].to_int()) {
      Some(v) => v
      None => return Err(BadHex)
    }
    let lo = match parse_hex_nibble(hex[i * 2 + 1].to_int()) {
      Some(v) => v
      None => return Err(BadHex)
    }
    out[i] = ((hi << 4) | lo).to_byte()
  }
  Ok(Bytes::from_array(out))
}

///|
pub fn Bytes32::to_hex(self : Bytes32) -> String {
  bytes_to_hex(self.data)
}

///|
pub fn Bytes32::from_hex(hex : String) -> Result[Bytes32, CoreError] {
  match hex_to_bytes(hex) {
    Err(e) => Err(e)
    Ok(raw) => Bytes32::from_bytes(raw)
  }
}

///|
/// Opaque validated canonical BLS12-381 Fr scalar (`0 <= value < r`, 32 bytes big-endian).
/// Zero is valid for RFC 9380 scalar hashes per Pixels++ v0.1.
#derive(Debug, Eq)
pub struct Scalar32 {
  priv data : Bytes
}

///|
pub fn Scalar32::from_bytes(src : Bytes) -> Result[Scalar32, CoreError] {
  if src.length() != BYTES32_LEN {
    return Err(InvalidLength)
  }
  if !lt_bls12_381_r_bytes(src) {
    return Err(ScalarOutOfRange)
  }
  Ok({ data: src })
}

///|
pub fn Scalar32::as_bytes(self : Scalar32) -> Bytes {
  self.data
}

///|
pub fn Scalar32::to_hex(self : Scalar32) -> String {
  bytes_to_hex(self.data)
}

///|
/// Validate structural canonical BLS12-381 compressed non-identity G1 bytes (48 bytes).
/// Rejects uncompressed encodings, canonical infinity (`0xc0 00..00`), malformed infinity flags,
/// and x-coordinates `>= p`. Full curve and prime-order subgroup checks are additionally enforced
/// at the native `blst` boundary without cofactor clearing.
fn validate_compressed_g1_non_identity(src : Bytes) -> Result[Unit, CoreError] {
  if src.length() != G1_COMPRESSED_LEN {
    return Err(InvalidLength)
  }
  let b0 = src[0].to_int() & 0xFF
  // Bit 7 (0x80) MUST be set (compressed format).
  if (b0 & 0x80) == 0 {
    return Err(InvalidPointEncoding)
  }
  // Bit 6 (0x40) is the infinity flag; identity points are strictly forbidden.
  if (b0 & 0x40) != 0 {
    let mut rest_zero = (b0 & 0x3F) == 0
    for i = 1; i < G1_COMPRESSED_LEN; i = i + 1 {
      if src[i] != b'\x00' {
        rest_zero = false
      }
    }
    if rest_zero {
      return Err(IdentityPoint)
    } else {
      return Err(InvalidPointEncoding)
    }
  }
  // x-coordinate in (b0 & 0x1F) || b[1..47] must be strictly less than p.
  if !lt_bls12_381_p(src, 0, 0x1F) {
    return Err(InvalidPointEncoding)
  }
  Ok(())
}

///|
/// Validate structural canonical BLS12-381 compressed non-identity G2 bytes (96 bytes).
/// Rejects uncompressed encodings, canonical infinity (`0xc0 00..00`), malformed infinity flags,
/// and `c1 >= p` or `c0 >= p`.
fn validate_compressed_g2_non_identity(src : Bytes) -> Result[Unit, CoreError] {
  if src.length() != G2_COMPRESSED_LEN {
    return Err(InvalidLength)
  }
  let b0 = src[0].to_int() & 0xFF
  if (b0 & 0x80) == 0 {
    return Err(InvalidPointEncoding)
  }
  if (b0 & 0x40) != 0 {
    let mut rest_zero = (b0 & 0x3F) == 0
    for i = 1; i < G2_COMPRESSED_LEN; i = i + 1 {
      if src[i] != b'\x00' {
        rest_zero = false
      }
    }
    if rest_zero {
      return Err(IdentityPoint)
    } else {
      return Err(InvalidPointEncoding)
    }
  }
  // c1 = (b0 & 0x1F) || b[1..47] < p, and c0 = b[48..95] < p (enforces top 3 bits of b[48] == 0).
  if !lt_bls12_381_p(src, 0, 0x1F) {
    return Err(InvalidPointEncoding)
  }
  if !lt_bls12_381_p(src, 48, 0xFF) {
    return Err(InvalidPointEncoding)
  }
  Ok(())
}

///|
/// Opaque structurally validated 48-byte compressed non-identity BLS12-381 G1
/// point wire representation.
/// Pure-MoonBit validation enforces canonical ZCash compression flags, non-infinity,
/// and field-modulus bounds (`x < p`); cryptographic curve-equation and prime-order
/// subgroup membership checks (`blst_p1_in_g1`) occur at the native `blst` boundary.
#derive(Debug, Eq)
pub struct G1Point {
  priv data : Bytes
}

///|
pub fn G1Point::from_bytes(src : Bytes) -> Result[G1Point, CoreError] {
  match validate_compressed_g1_non_identity(src) {
    Err(e) => Err(e)
    Ok(_) => Ok({ data: src })
  }
}

///|
pub fn G1Point::as_bytes(self : G1Point) -> Bytes {
  self.data
}

///|
pub fn G1Point::to_hex(self : G1Point) -> String {
  bytes_to_hex(self.data)
}

///|
/// Opaque structurally validated 96-byte compressed non-identity BLS12-381 G2
/// point wire representation.
/// Pure-MoonBit validation enforces canonical ZCash compression flags, non-infinity,
/// and Fp2 field-modulus bounds (`c1 < p`, `c0 < p`); cryptographic curve-equation
/// and prime-order subgroup membership checks (`blst_p2_in_g2`) occur at the native
/// `blst` boundary.
#derive(Debug, Eq)
pub struct G2Point {
  priv data : Bytes
}

///|
pub fn G2Point::from_bytes(src : Bytes) -> Result[G2Point, CoreError] {
  match validate_compressed_g2_non_identity(src) {
    Err(e) => Err(e)
    Ok(_) => Ok({ data: src })
  }
}

///|
pub fn G2Point::as_bytes(self : G2Point) -> Bytes {
  self.data
}

///|
pub fn G2Point::to_hex(self : G2Point) -> String {
  bytes_to_hex(self.data)
}

///|
/// Opaque validated compressed BLS12-381 G2 public key (`pk[96]`).
#derive(Debug, Eq)
pub struct PubKey {
  priv point : G2Point
}

///|
pub fn PubKey::from_bytes(src : Bytes) -> Result[PubKey, CoreError] {
  match G2Point::from_bytes(src) {
    Err(e) => Err(e)
    Ok(point) => Ok({ point, })
  }
}

///|
pub fn PubKey::as_bytes(self : PubKey) -> Bytes {
  self.point.as_bytes()
}

///|
pub fn PubKey::point(self : PubKey) -> G2Point {
  self.point
}

///|
pub fn PubKey::to_hex(self : PubKey) -> String {
  self.point.to_hex()
}

///|
/// Opaque validated compressed BLS12-381 G1 proof of possession (`pop[48]`).
#derive(Debug, Eq)
pub struct PoP {
  priv point : G1Point
}

///|
pub fn PoP::from_bytes(src : Bytes) -> Result[PoP, CoreError] {
  match G1Point::from_bytes(src) {
    Err(e) => Err(e)
    Ok(point) => Ok({ point, })
  }
}

///|
pub fn PoP::as_bytes(self : PoP) -> Bytes {
  self.point.as_bytes()
}

///|
pub fn PoP::point(self : PoP) -> G1Point {
  self.point
}

///|
pub fn PoP::to_hex(self : PoP) -> String {
  self.point.to_hex()
}

///|
/// Key pair registration record: `pk[96] || pop[48]` (exact 144 bytes).
#derive(Debug, Eq)
pub struct KeyRegistration {
  priv pk : PubKey
  priv pop : PoP
}

///|
pub fn KeyRegistration::new(pk : PubKey, pop : PoP) -> KeyRegistration {
  { pk, pop }
}

///|
pub fn KeyRegistration::pk(self : KeyRegistration) -> PubKey {
  self.pk
}

///|
pub fn KeyRegistration::pop(self : KeyRegistration) -> PoP {
  self.pop
}

///|
pub fn KeyRegistration::encode(self : KeyRegistration) -> Bytes {
  let w = ByteWriter::new(KEY_REGISTRATION_LEN)
  w.write_bytes(self.pk.as_bytes())
  w.write_bytes(self.pop.as_bytes())
  w.to_bytes()
}

///|
pub fn KeyRegistration::decode(
  raw : Bytes,
) -> Result[KeyRegistration, CoreError] {
  if raw.length() < KEY_REGISTRATION_LEN {
    return Err(InvalidLength)
  }
  if raw.length() > KEY_REGISTRATION_LEN {
    return Err(TrailingBytes)
  }
  let r = ByteReader::new(raw)
  let pk_bytes = match r.read_exact(G2_COMPRESSED_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let pop_bytes = match r.read_exact(G1_COMPRESSED_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let pk = match PubKey::from_bytes(pk_bytes) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let pop = match PoP::from_bytes(pop_bytes) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  Ok({ pk, pop })
}
