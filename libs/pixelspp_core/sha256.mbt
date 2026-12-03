///|
/// Self-contained FIPS 180-4 SHA-256, RFC 9380 `expand_message_xmd` (SHA-256),
/// and exact BLS12-381 field/scalar modulus arithmetic (`p`, `r`).
/// Pure portable MoonBit with zero target-specific FFI.

///|
fn rotr32(x : UInt, n : Int) -> UInt {
  (x >> n) | (x << (32 - n))
}

///|
/// Compute the raw 32-byte FIPS 180-4 SHA-256 digest of `data`.
pub fn sha256_bytes(data : Bytes) -> Bytes {
  let k : FixedArray[UInt] = [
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
  let mut h0 = 0x6a09e667U
  let mut h1 = 0xbb67ae85U
  let mut h2 = 0x3c6ef372U
  let mut h3 = 0xa54ff53aU
  let mut h4 = 0x510e527fU
  let mut h5 = 0x9b05688cU
  let mut h6 = 0x1f83d9abU
  let mut h7 = 0x5be0cd19U

  let msg_len = data.length()
  let bit_len = msg_len.to_uint64() * 8UL
  // Padding: 1 byte (0x80) + k zero bytes + 8-byte big-endian bit_len, multiple of 64.
  let rem = (msg_len + 9) % 64
  let pad_zeros = if rem == 0 { 0 } else { 64 - rem }
  let total_len = msg_len + 1 + pad_zeros + 8
  let padded = FixedArray::make(total_len, b'\x00')
  for i = 0; i < msg_len; i = i + 1 {
    padded[i] = data[i]
  }
  padded[msg_len] = b'\x80'
  let len_off = total_len - 8
  for i = 0; i < 8; i = i + 1 {
    let shift = (7 - i) * 8
    padded[len_off + i] = ((bit_len >> shift) & 0xFFUL).to_int().to_byte()
  }

  let w = FixedArray::make(64, 0U)
  let mut block = 0
  while block < total_len {
    for i = 0; i < 16; i = i + 1 {
      let idx = block + i * 4
      let b0 = (padded[idx].to_int() & 0xFF).reinterpret_as_uint()
      let b1 = (padded[idx + 1].to_int() & 0xFF).reinterpret_as_uint()
      let b2 = (padded[idx + 2].to_int() & 0xFF).reinterpret_as_uint()
      let b3 = (padded[idx + 3].to_int() & 0xFF).reinterpret_as_uint()
      w[i] = (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
    }
    for i = 16; i < 64; i = i + 1 {
      let s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3)
      let s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10)
      w[i] = w[i - 16] + s0 + w[i - 7] + s1
    }
    let mut a = h0
    let mut b = h1
    let mut c = h2
    let mut d = h3
    let mut e = h4
    let mut f = h5
    let mut g = h6
    let mut h = h7
    for i = 0; i < 64; i = i + 1 {
      let s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25)
      let ch = (e & f) ^ (e.lnot() & g)
      let temp1 = h + s1 + ch + k[i] + w[i]
      let s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22)
      let maj = (a & b) ^ (a & c) ^ (b & c)
      let temp2 = s0 + maj
      h = g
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
    h7 = h7 + h
    block = block + 64
  }

  let out = FixedArray::make(32, b'\x00')
  let hs : FixedArray[UInt] = [h0, h1, h2, h3, h4, h5, h6, h7]
  for i = 0; i < 8; i = i + 1 {
    let v = hs[i]
    out[i * 4] = ((v >> 24) & 0xFFU).reinterpret_as_int().to_byte()
    out[i * 4 + 1] = ((v >> 16) & 0xFFU).reinterpret_as_int().to_byte()
    out[i * 4 + 2] = ((v >> 8) & 0xFFU).reinterpret_as_int().to_byte()
    out[i * 4 + 3] = (v & 0xFFU).reinterpret_as_int().to_byte()
  }
  Bytes::from_array(out)
}

///|
/// Compute the FIPS 180-4 SHA-256 digest as a validated `Bytes32`.
pub fn sha256(data : Bytes) -> Bytes32 {
  { data: sha256_bytes(data) }
}

///|
/// Compute `SHA256(domain_ascii || body)`.
fn sha256_domain(domain : String, body : Bytes) -> Bytes32 {
  let w = ByteWriter::new(domain.length() + body.length())
  w.write_ascii(domain)
  w.write_bytes(body)
  sha256(w.to_bytes())
}

///|
/// RFC 9380 Section 5.3.1 `expand_message_xmd` with SHA-256 (`b_in_bytes = 32`, `s_in_bytes = 64`).
/// Supports oversize DST reduction per RFC 9380 Section 5.3.3.
pub fn expand_message_xmd_sha256(
  msg : Bytes,
  dst : Bytes,
  len_in_bytes : Int,
) -> Result[Bytes, CoreError] {
  if len_in_bytes < 0 || len_in_bytes > 65535 {
    return Err(InvalidLength)
  }
  let ell = (len_in_bytes + 31) / 32
  if ell > 255 {
    return Err(InvalidLength)
  }
  let eff_dst = if dst.length() > 255 {
    sha256_domain("H2C-OVERSIZE-DST-", dst).as_bytes()
  } else {
    dst
  }
  let dst_len = eff_dst.length()
  let dst_prime_w = ByteWriter::new(dst_len + 1)
  dst_prime_w.write_bytes(eff_dst)
  dst_prime_w.write_u8(dst_len)
  let dst_prime = dst_prime_w.to_bytes()

  // msg_prime = Z_pad(64) || msg || I2OSP(len_in_bytes, 2) || I2OSP(0, 1) || DST_prime
  let mp = ByteWriter::new(64 + msg.length() + 3 + dst_prime.length())
  for i = 0; i < 64; i = i + 1 {
    mp.write_u8(0)
  }
  mp.write_bytes(msg)
  mp.write_u16_be(len_in_bytes)
  mp.write_u8(0)
  mp.write_bytes(dst_prime)
  let b0 = sha256_bytes(mp.to_bytes())

  let out = FixedArray::make(len_in_bytes, b'\x00')
  if ell == 0 {
    return Ok(Bytes::from_array(out))
  }

  // b_1 = H(b_0 || I2OSP(1, 1) || DST_prime)
  let b1_w = ByteWriter::new(32 + 1 + dst_prime.length())
  b1_w.write_bytes(b0)
  b1_w.write_u8(1)
  b1_w.write_bytes(dst_prime)
  let mut bi = sha256_bytes(b1_w.to_bytes())

  let mut written = 0
  let first_copy = if len_in_bytes < 32 { len_in_bytes } else { 32 }
  for j = 0; j < first_copy; j = j + 1 {
    out[j] = bi[j]
  }
  written = first_copy

  for i = 2; i <= ell; i = i + 1 {
    let xored = FixedArray::make(32, b'\x00')
    for j = 0; j < 32; j = j + 1 {
      xored[j] = ((b0[j].to_int() ^ bi[j].to_int()) & 0xFF).to_byte()
    }
    let bi_w = ByteWriter::new(32 + 1 + dst_prime.length())
    bi_w.write_bytes(Bytes::from_array(xored))
    bi_w.write_u8(i)
    bi_w.write_bytes(dst_prime)
    bi = sha256_bytes(bi_w.to_bytes())
    let rem = len_in_bytes - written
    let to_copy = if rem < 32 { rem } else { 32 }
    for j = 0; j < to_copy; j = j + 1 {
      out[written + j] = bi[j]
    }
    written = written + to_copy
  }
  Ok(Bytes::from_array(out))
}

///|
/// BLS12-381 scalar subgroup order `r` in 4 big-endian `UInt64` limbs:
/// `r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`.
const BLS12_381_R3 : UInt64 = 0x73eda753299d7d48UL

///|
const BLS12_381_R2 : UInt64 = 0x3339d80809a1d805UL

///|
const BLS12_381_R1 : UInt64 = 0x53bda402fffe5bfeUL

///|
const BLS12_381_R0 : UInt64 = 0xffffffff00000001UL

///|
/// Check whether 256-bit unsigned integer `(a3, a2, a1, a0) >= r`.
fn ge_bls12_381_r(a3 : UInt64, a2 : UInt64, a1 : UInt64, a0 : UInt64) -> Bool {
  if a3 != BLS12_381_R3 {
    return a3 > BLS12_381_R3
  }
  if a2 != BLS12_381_R2 {
    return a2 > BLS12_381_R2
  }
  if a1 != BLS12_381_R1 {
    return a1 > BLS12_381_R1
  }
  a0 >= BLS12_381_R0
}

///|
/// Exact modular reduction of an unsigned big-endian byte string modulo BLS12-381 `r`.
/// Because `r < 2^255`, `2 * rem + bit < 2 * r < 2^256` never overflows 256 bits.
pub fn reduce_be_bytes_mod_r(be_bytes : Bytes) -> Scalar32 {
  let mut r3 = 0UL
  let mut r2 = 0UL
  let mut r1 = 0UL
  let mut r0 = 0UL
  let n = be_bytes.length()
  for i = 0; i < n; i = i + 1 {
    let byte_val = be_bytes[i].to_int() & 0xFF
    for bit_idx = 7; bit_idx >= 0; bit_idx = bit_idx - 1 {
      let b = ((byte_val >> bit_idx) & 1).to_uint64()
      let n3 = (r3 << 1) | (r2 >> 63)
      let n2 = (r2 << 1) | (r1 >> 63)
      let n1 = (r1 << 1) | (r0 >> 63)
      let n0 = (r0 << 1) | b
      if ge_bls12_381_r(n3, n2, n1, n0) {
        let bw0 = if n0 < BLS12_381_R0 { 1UL } else { 0UL }
        let d0 = n0 - BLS12_381_R0
        let bw1 = if n1 < BLS12_381_R1 || (n1 == BLS12_381_R1 && bw0 == 1UL) {
          1UL
        } else {
          0UL
        }
        let d1 = n1 - BLS12_381_R1 - bw0
        let bw2 = if n2 < BLS12_381_R2 || (n2 == BLS12_381_R2 && bw1 == 1UL) {
          1UL
        } else {
          0UL
        }
        let d2 = n2 - BLS12_381_R2 - bw1
        let d3 = n3 - BLS12_381_R3 - bw2
        r3 = d3
        r2 = d2
        r1 = d1
        r0 = d0
      } else {
        r3 = n3
        r2 = n2
        r1 = n1
        r0 = n0
      }
    }
  }
  let w = ByteWriter::new(32)
  w.write_u64_be(r3)
  w.write_u64_be(r2)
  w.write_u64_be(r1)
  w.write_u64_be(r0)
  { data: w.to_bytes() }
}

///|
/// BLS12-381 base field modulus `p` (48 bytes big-endian):
/// `0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab`.
fn bls12_381_p_bytes() -> FixedArray[Byte] {
  [
    b'\x1a', b'\x01', b'\x11', b'\xea', b'\x39', b'\x7f', b'\xe6', b'\x9a',
    b'\x4b', b'\x1b', b'\xa7', b'\xb6', b'\x43', b'\x4b', b'\xac', b'\xd7',
    b'\x64', b'\x77', b'\x4b', b'\x84', b'\xf3', b'\x85', b'\x12', b'\xbf',
    b'\x67', b'\x30', b'\xd2', b'\xa0', b'\xf6', b'\xb0', b'\xf6', b'\x24',
    b'\x1e', b'\xab', b'\xff', b'\xfe', b'\xb1', b'\x53', b'\xff', b'\xff',
    b'\xb9', b'\xfe', b'\xff', b'\xff', b'\xff', b'\xff', b'\xaa', b'\xab',
  ]
}

///|
/// Return `true` iff the 48-byte big-endian unsigned integer at `data[offset..offset+48]`
/// (with `first_byte_mask` applied to the first byte) is strictly less than BLS12-381 `p`.
fn lt_bls12_381_p(data : Bytes, offset : Int, first_byte_mask : Int) -> Bool {
  let p = bls12_381_p_bytes()
  for i = 0; i < 48; i = i + 1 {
    let raw = data[offset + i].to_int() & 0xFF
    let b = if i == 0 { raw & first_byte_mask } else { raw }
    let pb = p[i].to_int() & 0xFF
    if b < pb {
      return true
    }
    if b > pb {
      return false
    }
  }
  false
}

///|
/// Return `true` iff the 32-byte big-endian unsigned integer is strictly less than BLS12-381 `r`.
fn lt_bls12_381_r_bytes(data : Bytes) -> Bool {
  if data.length() != 32 {
    return false
  }
  let r = ByteReader::new(data)
  let a3 = match r.read_u64_be() {
    Ok(v) => v
    Err(_) => return false
  }
  let a2 = match r.read_u64_be() {
    Ok(v) => v
    Err(_) => return false
  }
  let a1 = match r.read_u64_be() {
    Ok(v) => v
    Err(_) => return false
  }
  let a0 = match r.read_u64_be() {
    Ok(v) => v
    Err(_) => return false
  }
  !(ge_bls12_381_r(a3, a2, a1, a0))
}
