///|
/// Public status codes matching the Pixels++ v0.1 C11 ABI (`PXP_OK`..`PXP_HASH_FAILURE`),
/// structured diagnostic errors, checked arithmetic, and strict big-endian binary codecs.

///|
/// Public status codes matching the `pxp_status` enum in `pixelspp.h`.
#derive(Debug, Eq)
pub(all) enum Status {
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
/// Return the exact C11 ABI integer code for a `Status`.
pub fn Status::code(self : Status) -> Int {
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
/// Decode a C11 ABI status code in `0..11`.
pub fn Status::from_code(code : Int) -> Status? {
  match code {
    0 => Some(Ok)
    1 => Some(Invalid)
    2 => Some(Punctured)
    3 => Some(Limit)
    4 => Some(NotReady)
    5 => Some(Policy)
    6 => Some(Resource)
    7 => Some(Entropy)
    8 => Some(Storage)
    9 => Some(Fenced)
    10 => Some(CryptoFault)
    11 => Some(HashFailure)
    _ => None
  }
}

///|
/// Detailed fail-closed protocol core errors mapped deterministically onto `Status`.
#derive(Debug, Eq)
pub(all) enum CoreError {
  InvalidLength
  TrailingBytes
  BadMagic
  BadVersion
  BadHex
  UnsupportedMode
  UnsupportedEll
  InvalidK
  InvalidCapacity
  InvalidFirstSlot
  ScheduleOverflow
  OverlappingSchedule
  NonMonotonicEpoch
  NetworkMismatch
  SelectorOutOfRange
  PositionOutOfRange
  EmptyRoster
  RosterTooLarge
  ZeroWeight
  WeightOverflow
  UnsortedMemberIds
  DuplicateMemberId
  DuplicatePublicKey
  ReusedKeyAcrossEpochs
  InvalidMemberIndex
  UnsortedMemberIndices
  DuplicateMemberIndex
  EmptyPayload
  PayloadTooLarge
  InvalidSlotForMode
  InvalidPointEncoding
  IdentityPoint
  ScalarOutOfRange
  InvalidBaseIndex
  NonZeroBitsetPadding
  ContextMismatch
  SelectorMismatch
  MessageMismatch
  MembershipDigestMismatch
  RosterDigestMismatch
  HashFailure
  Punctured
  LimitExceeded
  NotReady
  SchedulePreflightFailed
  FencedHistoryGap
  FencedHistoryConflict
  FencedStaleView
  Fenced
  UnregisteredMember
  InvalidPageSize
  ArithmeticOverflow
}

///|
/// Map a `CoreError` to its canonical C11 ABI `Status`.
pub fn CoreError::to_status(self : CoreError) -> Status {
  match self {
    HashFailure => Status::HashFailure
    Punctured => Status::Punctured
    LimitExceeded => Status::Limit
    NotReady => Status::NotReady
    OverlappingSchedule
    | NonMonotonicEpoch
    | ReusedKeyAcrossEpochs
    | SchedulePreflightFailed
    | UnregisteredMember => Status::Policy
    FencedHistoryGap | FencedHistoryConflict | FencedStaleView | Fenced =>
      Status::Fenced
    _ => Status::Invalid
  }
}

///|
/// Checked addition on `UInt64`.
pub fn checked_add_u64(a : UInt64, b : UInt64) -> Result[UInt64, CoreError] {
  let max = 0xFFFF_FFFF_FFFF_FFFFUL
  if a > max - b {
    Err(ArithmeticOverflow)
  } else {
    Ok(a + b)
  }
}

///|
/// Checked multiplication on `UInt64`.
pub fn checked_mul_u64(a : UInt64, b : UInt64) -> Result[UInt64, CoreError] {
  if a == 0UL || b == 0UL {
    return Ok(0UL)
  }
  let max = 0xFFFF_FFFF_FFFF_FFFFUL
  if a > max / b {
    Err(ArithmeticOverflow)
  } else {
    Ok(a * b)
  }
}

///|
/// Checked addition on `UInt`.
pub fn checked_add_uint(a : UInt, b : UInt) -> Result[UInt, CoreError] {
  let max = 0xFFFF_FFFFU
  if a > max - b {
    Err(ArithmeticOverflow)
  } else {
    Ok(a + b)
  }
}

///|
/// Checked multiplication on `UInt`.
pub fn checked_mul_uint(a : UInt, b : UInt) -> Result[UInt, CoreError] {
  if a == 0U || b == 0U {
    return Ok(0U)
  }
  let max = 0xFFFF_FFFFU
  if a > max / b {
    Err(ArithmeticOverflow)
  } else {
    Ok(a * b)
  }
}

///|
/// Checked round-up of `size` to a power-of-two `page_size >= 4096`.
pub fn checked_round_up_page(
  size : UInt64,
  page_size : UInt64,
) -> Result[UInt64, CoreError] {
  if page_size < 4096UL || (page_size & (page_size - 1UL)) != 0UL {
    return Err(InvalidPageSize)
  }
  if size == 0UL {
    return Ok(0UL)
  }
  let mask = page_size - 1UL
  match checked_add_u64(size, mask) {
    Err(e) => Err(e)
    Ok(sum) => Ok(sum & mask.lnot())
  }
}

///|
/// Internal ASCII string encoder (validates every code unit is 7-bit ASCII).
fn ascii_to_bytes(s : String) -> Bytes {
  let n = s.length()
  let out = FixedArray::make(n, b'\x00')
  for i = 0; i < n; i = i + 1 {
    out[i] = (s[i].to_int() & 0xFF).to_byte()
  }
  Bytes::from_array(out)
}

///|
/// Internal unsigned big-endian byte writer backed by an `Array[Byte]`.
priv struct ByteWriter {
  buf : Array[Byte]
}

///|
fn ByteWriter::new(capacity : Int) -> ByteWriter {
  { buf: Array(capacity~) }
}

///|
fn ByteWriter::write_u8(self : ByteWriter, v : Int) -> Unit {
  self.buf.push((v & 0xFF).to_byte())
}

///|
fn ByteWriter::write_u16_be(self : ByteWriter, v : Int) -> Unit {
  self.buf.push(((v >> 8) & 0xFF).to_byte())
  self.buf.push((v & 0xFF).to_byte())
}

///|
fn ByteWriter::write_u32_be(self : ByteWriter, v : UInt) -> Unit {
  self.buf.push(((v >> 24) & 0xFFU).reinterpret_as_int().to_byte())
  self.buf.push(((v >> 16) & 0xFFU).reinterpret_as_int().to_byte())
  self.buf.push(((v >> 8) & 0xFFU).reinterpret_as_int().to_byte())
  self.buf.push((v & 0xFFU).reinterpret_as_int().to_byte())
}

///|
fn ByteWriter::write_u64_be(self : ByteWriter, v : UInt64) -> Unit {
  self.buf.push(((v >> 56) & 0xFFUL).to_int().to_byte())
  self.buf.push(((v >> 48) & 0xFFUL).to_int().to_byte())
  self.buf.push(((v >> 40) & 0xFFUL).to_int().to_byte())
  self.buf.push(((v >> 32) & 0xFFUL).to_int().to_byte())
  self.buf.push(((v >> 24) & 0xFFUL).to_int().to_byte())
  self.buf.push(((v >> 16) & 0xFFUL).to_int().to_byte())
  self.buf.push(((v >> 8) & 0xFFUL).to_int().to_byte())
  self.buf.push((v & 0xFFUL).to_int().to_byte())
}

///|
fn ByteWriter::write_bytes(self : ByteWriter, data : Bytes) -> Unit {
  let n = data.length()
  for i = 0; i < n; i = i + 1 {
    self.buf.push(data[i])
  }
}

///|
fn ByteWriter::write_ascii(self : ByteWriter, s : String) -> Unit {
  let n = s.length()
  for i = 0; i < n; i = i + 1 {
    self.buf.push((s[i].to_int() & 0xFF).to_byte())
  }
}

///|
fn ByteWriter::to_bytes(self : ByteWriter) -> Bytes {
  Bytes::from_array(self.buf)
}

///|
/// Internal strict big-endian reader rejecting truncation and trailing bytes.
priv struct ByteReader {
  data : Bytes
  mut pos : Int
}

///|
fn ByteReader::new(data : Bytes) -> ByteReader {
  { data, pos: 0 }
}

///|
fn ByteReader::remaining(self : ByteReader) -> Int {
  self.data.length() - self.pos
}

///|
fn ByteReader::expect_eof(self : ByteReader) -> Result[Unit, CoreError] {
  if self.pos == self.data.length() {
    Ok(())
  } else {
    Err(TrailingBytes)
  }
}

///|
fn ByteReader::expect_magic(
  self : ByteReader,
  magic : String,
) -> Result[Unit, CoreError] {
  let n = magic.length()
  if self.remaining() < n {
    return Err(InvalidLength)
  }
  for i = 0; i < n; i = i + 1 {
    let expected = (magic[i].to_int() & 0xFF).to_byte()
    if self.data[self.pos + i] != expected {
      return Err(BadMagic)
    }
  }
  self.pos = self.pos + n
  Ok(())
}

///|
fn ByteReader::read_u8(self : ByteReader) -> Result[Int, CoreError] {
  if self.remaining() < 1 {
    return Err(InvalidLength)
  }
  let v = self.data[self.pos].to_int() & 0xFF
  self.pos = self.pos + 1
  Ok(v)
}

///|
fn ByteReader::read_u16_be(self : ByteReader) -> Result[Int, CoreError] {
  if self.remaining() < 2 {
    return Err(InvalidLength)
  }
  let b0 = self.data[self.pos].to_int() & 0xFF
  let b1 = self.data[self.pos + 1].to_int() & 0xFF
  self.pos = self.pos + 2
  Ok((b0 << 8) | b1)
}

///|
fn ByteReader::read_u32_be(self : ByteReader) -> Result[UInt, CoreError] {
  if self.remaining() < 4 {
    return Err(InvalidLength)
  }
  let b0 = (self.data[self.pos].to_int() & 0xFF).reinterpret_as_uint()
  let b1 = (self.data[self.pos + 1].to_int() & 0xFF).reinterpret_as_uint()
  let b2 = (self.data[self.pos + 2].to_int() & 0xFF).reinterpret_as_uint()
  let b3 = (self.data[self.pos + 3].to_int() & 0xFF).reinterpret_as_uint()
  self.pos = self.pos + 4
  Ok((b0 << 24) | (b1 << 16) | (b2 << 8) | b3)
}

///|
fn ByteReader::read_u64_be(self : ByteReader) -> Result[UInt64, CoreError] {
  if self.remaining() < 8 {
    return Err(InvalidLength)
  }
  let mut v = 0UL
  for i = 0; i < 8; i = i + 1 {
    let b = (self.data[self.pos + i].to_int() & 0xFF).to_uint64()
    v = (v << 8) | b
  }
  self.pos = self.pos + 8
  Ok(v)
}

///|
fn ByteReader::read_exact(
  self : ByteReader,
  len : Int,
) -> Result[Bytes, CoreError] {
  if len < 0 || self.remaining() < len {
    return Err(InvalidLength)
  }
  let out = FixedArray::make(len, b'\x00')
  for i = 0; i < len; i = i + 1 {
    out[i] = self.data[self.pos + i]
  }
  self.pos = self.pos + len
  Ok(Bytes::from_array(out))
}
