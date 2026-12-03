// Pure portable cryptographic primitives for hoskinson/pixelspp_custody:
// - Bytes32 opaque-length digest/key value
// - FIPS 180-4 SHA-256
// - RFC 2104 HMAC-SHA256
// - RFC 8452 AES-256-GCM-SIV (AES-256 + POLYVAL + CTR + constant-time tag check)
// - Constant-time byte comparison and canonical big-endian encoders/decoders

///|
/// Fixed 32-byte digest / identifier / key-commitment value.
#derive(Debug, Eq)
pub struct Bytes32 {
  priv raw : Bytes
}

///|
pub fn Bytes32::from_bytes(b : Bytes) -> Bytes32? {
  if b.length() != 32 {
    None
  } else {
    Some({ raw: b })
  }
}

///|
pub fn Bytes32::zero() -> Bytes32 {
  { raw: Bytes::make(32, b'\x00') }
}

///|
pub fn Bytes32::to_bytes(self : Bytes32) -> Bytes {
  self.raw
}

///|
pub fn Bytes32::is_zero(self : Bytes32) -> Bool {
  let mut acc : Byte = b'\x00'
  for i = 0; i < 32; i = i + 1 {
    acc = acc | self.raw[i]
  }
  acc == b'\x00'
}

///|
pub fn Bytes32::ct_eq(self : Bytes32, other : Bytes32) -> Bool {
  ct_eq_bytes(self.raw, other.raw)
}

///|
pub fn Bytes32::to_hex(self : Bytes32) -> String {
  bytes_to_hex(self.raw)
}

///|
fn ct_eq_bytes(a : Bytes, b : Bytes) -> Bool {
  if a.length() != b.length() {
    return false
  }
  let mut diff : Byte = b'\x00'
  for i = 0; i < a.length(); i = i + 1 {
    diff = diff | (a[i] ^ b[i])
  }
  diff == b'\x00'
}

///|
#warnings("-unused_value")
fn ct_eq_fixed(a : FixedArray[Byte], b : FixedArray[Byte]) -> Bool {
  if a.length() != b.length() {
    return false
  }
  let mut diff : Byte = b'\x00'
  for i = 0; i < a.length(); i = i + 1 {
    diff = diff | (a[i] ^ b[i])
  }
  diff == b'\x00'
}

///|
fn nibble_to_hex_char(n : Int) -> Char {
  match n {
    0 => '0'
    1 => '1'
    2 => '2'
    3 => '3'
    4 => '4'
    5 => '5'
    6 => '6'
    7 => '7'
    8 => '8'
    9 => '9'
    10 => 'a'
    11 => 'b'
    12 => 'c'
    13 => 'd'
    14 => 'e'
    _ => 'f'
  }
}

///|
fn bytes_to_hex(data : Bytes) -> String {
  let buf = StringBuilder(capacity=data.length() * 2)
  for i = 0; i < data.length(); i = i + 1 {
    let v = data[i].to_int()
    buf.write_char(nibble_to_hex_char((v >> 4) & 0x0f))
    buf.write_char(nibble_to_hex_char(v & 0x0f))
  }
  buf.to_string()
}

///|
#warnings("-unused_value")
fn hex_char_to_nibble(c : UInt16) -> Int? {
  if c >= 48 && c <= 57 {
    Some(c.to_int() - 48)
  } else if c >= 97 && c <= 102 {
    Some(c.to_int() - 87)
  } else if c >= 65 && c <= 70 {
    Some(c.to_int() - 55)
  } else {
    None
  }
}

///|
#warnings("-unused_value")
fn hex_to_bytes(s : String) -> Bytes? {
  let n = s.length()
  if (n & 1) != 0 {
    return None
  }
  let out = FixedArray::make(n / 2, b'\x00')
  for i = 0; i < n / 2; i = i + 1 {
    let hi = match hex_char_to_nibble(s.code_unit_at(i * 2)) {
      Some(v) => v
      None => return None
    }
    let lo = match hex_char_to_nibble(s.code_unit_at(i * 2 + 1)) {
      Some(v) => v
      None => return None
    }
    out[i] = ((hi << 4) | lo).to_byte()
  }
  Some(Bytes::from_array(out))
}

///|
fn ascii_bytes(s : String) -> Bytes {
  @utf8.encode(s)
}

///|
fn push_bytes(dst : Array[Byte], src : Bytes) -> Unit {
  for i = 0; i < src.length(); i = i + 1 {
    dst.push(src[i])
  }
}

///|
fn push_u32_be(dst : Array[Byte], v : UInt32) -> Unit {
  dst.push(((v >> 24) & 0xffU).to_byte())
  dst.push(((v >> 16) & 0xffU).to_byte())
  dst.push(((v >> 8) & 0xffU).to_byte())
  dst.push((v & 0xffU).to_byte())
}

///|
fn push_u64_be(dst : Array[Byte], v : UInt64) -> Unit {
  dst.push(((v >> 56) & 0xffUL).to_byte())
  dst.push(((v >> 48) & 0xffUL).to_byte())
  dst.push(((v >> 40) & 0xffUL).to_byte())
  dst.push(((v >> 32) & 0xffUL).to_byte())
  dst.push(((v >> 24) & 0xffUL).to_byte())
  dst.push(((v >> 16) & 0xffUL).to_byte())
  dst.push(((v >> 8) & 0xffUL).to_byte())
  dst.push((v & 0xffUL).to_byte())
}

///|
fn read_u32_be(src : Bytes, off : Int) -> UInt32 {
  (src[off].to_uint() << 24) |
  (src[off + 1].to_uint() << 16) |
  (src[off + 2].to_uint() << 8) |
  src[off + 3].to_uint()
}

///|
fn read_u64_be(src : Bytes, off : Int) -> UInt64 {
  (src[off].to_uint64() << 56) |
  (src[off + 1].to_uint64() << 48) |
  (src[off + 2].to_uint64() << 40) |
  (src[off + 3].to_uint64() << 32) |
  (src[off + 4].to_uint64() << 24) |
  (src[off + 5].to_uint64() << 16) |
  (src[off + 6].to_uint64() << 8) |
  src[off + 7].to_uint64()
}

///|
fn slice_bytes(src : Bytes, off : Int, len : Int) -> Bytes {
  Bytes::makei(len, fn(i) { src[off + i] })
}

///|
fn bytes_to_fixed(src : Bytes) -> FixedArray[Byte] {
  FixedArray::makei(src.length(), fn(i) { src[i] })
}

///|
let sha256_k : FixedArray[UInt32] = [
  0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U,
  0xab1c5ed5U, 0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU,
  0x9bdc06a7U, 0xc19bf174U, 0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU,
  0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU, 0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
  0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U, 0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU,
  0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U, 0xa2bfe8a1U, 0xa81a664bU,
  0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U, 0x19a4c116U,
  0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
  0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U,
  0xc67178f2U,
]

///|
fn rotr32(x : UInt32, n : Int) -> UInt32 {
  (x >> n) | (x << (32 - n))
}

///|
fn sha256_bytes(data : Bytes) -> Bytes32 {
  let len = data.length()
  let bit_len : UInt64 = len.to_uint64() * 8UL
  let rem = (len + 9) & 63
  let pad_zeros = if rem == 0 { 0 } else { 64 - rem }
  let total = len + 1 + pad_zeros + 8
  let padded = FixedArray::make(total, b'\x00')
  for i = 0; i < len; i = i + 1 {
    padded[i] = data[i]
  }
  padded[len] = b'\x80'
  for i = 0; i < 8; i = i + 1 {
    let shift = (7 - i) * 8
    padded[total - 8 + i] = ((bit_len >> shift) & 0xffUL).to_byte()
  }

  let mut h0 = 0x6a09e667U
  let mut h1 = 0xbb67ae85U
  let mut h2 = 0x3c6ef372U
  let mut h3 = 0xa54ff53aU
  let mut h4 = 0x510e527fU
  let mut h5 = 0x9b05688cU
  let mut h6 = 0x1f83d9abU
  let mut h7 = 0x5be0cd19U

  let w = FixedArray::make(64, 0U)
  let mut off = 0
  while off < total {
    for i = 0; i < 16; i = i + 1 {
      let idx = off + i * 4
      w[i] = (padded[idx].to_uint() << 24) |
        (padded[idx + 1].to_uint() << 16) |
        (padded[idx + 2].to_uint() << 8) |
        padded[idx + 3].to_uint()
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
      let temp1 = h + s1 + ch + sha256_k[i] + w[i]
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
    off = off + 64
  }

  let out = FixedArray::make(32, b'\x00')
  let hs : FixedArray[UInt32] = [h0, h1, h2, h3, h4, h5, h6, h7]
  for i = 0; i < 8; i = i + 1 {
    out[i * 4] = ((hs[i] >> 24) & 0xffU).to_byte()
    out[i * 4 + 1] = ((hs[i] >> 16) & 0xffU).to_byte()
    out[i * 4 + 2] = ((hs[i] >> 8) & 0xffU).to_byte()
    out[i * 4 + 3] = (hs[i] & 0xffU).to_byte()
  }
  { raw: Bytes::from_array(out) }
}

///|
/// Package-private RFC 2104 HMAC-SHA256 wiping all key-derived block copies
/// via `wipe_fixed_bytes_verified` (`pxp_posix_wipe_bytes` on native).
#warnings("-unused_value")
fn hmac_sha256(key : Bytes, msg : Bytes) -> Bytes32? {
  let block_key = FixedArray::make(64, b'\x00')
  let eff_key = if key.length() > 64 { sha256_bytes(key).raw } else { key }
  for i = 0; i < eff_key.length(); i = i + 1 {
    block_key[i] = eff_key[i]
  }
  let inner = FixedArray::make(64 + msg.length(), b'\x00')
  for i = 0; i < 64; i = i + 1 {
    inner[i] = block_key[i] ^ b'\x36'
  }
  for i = 0; i < msg.length(); i = i + 1 {
    inner[64 + i] = msg[i]
  }
  let inner_hash = sha256_bytes(Bytes::from_array(inner)).raw
  let outer = FixedArray::make(64 + 32, b'\x00')
  for i = 0; i < 64; i = i + 1 {
    outer[i] = block_key[i] ^ b'\x5c'
  }
  for i = 0; i < 32; i = i + 1 {
    outer[64 + i] = inner_hash[i]
  }
  let digest = sha256_bytes(Bytes::from_array(outer))
  let w1 = wipe_fixed_bytes_verified(block_key)
  let w2 = wipe_fixed_bytes_verified(inner)
  let w3 = wipe_fixed_bytes_verified(outer)
  if w1 && w2 && w3 {
    Some(digest)
  } else {
    None
  }
}

// ============================================================================
// Pure RFC 8452 AES-256-GCM-SIV
// ============================================================================

///|
#warnings("-unused_value")
let aes_sbox : FixedArray[Byte] = [
  b'\x63', b'\x7c', b'\x77', b'\x7b', b'\xf2', b'\x6b', b'\x6f', b'\xc5',
  b'\x30', b'\x01', b'\x67', b'\x2b', b'\xfe', b'\xd7', b'\xab', b'\x76',
  b'\xca', b'\x82', b'\xc9', b'\x7d', b'\xfa', b'\x59', b'\x47', b'\xf0',
  b'\xad', b'\xd4', b'\xa2', b'\xaf', b'\x9c', b'\xa4', b'\x72', b'\xc0',
  b'\xb7', b'\xfd', b'\x93', b'\x26', b'\x36', b'\x3f', b'\xf7', b'\xcc',
  b'\x34', b'\xa5', b'\xe5', b'\xf1', b'\x71', b'\xd8', b'\x31', b'\x15',
  b'\x04', b'\xc7', b'\x23', b'\xc3', b'\x18', b'\x96', b'\x05', b'\x9a',
  b'\x07', b'\x12', b'\x80', b'\xe2', b'\xeb', b'\x27', b'\xb2', b'\x75',
  b'\x09', b'\x83', b'\x2c', b'\x1a', b'\x1b', b'\x6e', b'\x5a', b'\xa0',
  b'\x52', b'\x3b', b'\xd6', b'\xb3', b'\x29', b'\xe3', b'\x2f', b'\x84',
  b'\x53', b'\xd1', b'\x00', b'\xed', b'\x20', b'\xfc', b'\xb1', b'\x5b',
  b'\x6a', b'\xcb', b'\xbe', b'\x39', b'\x4a', b'\x4c', b'\x58', b'\xcf',
  b'\xd0', b'\xef', b'\xaa', b'\xfb', b'\x43', b'\x4d', b'\x33', b'\x85',
  b'\x45', b'\xf9', b'\x02', b'\x7f', b'\x50', b'\x3c', b'\x9f', b'\xa8',
  b'\x51', b'\xa3', b'\x40', b'\x8f', b'\x92', b'\x9d', b'\x38', b'\xf5',
  b'\xbc', b'\xb6', b'\xda', b'\x21', b'\x10', b'\xff', b'\xf3', b'\xd2',
  b'\xcd', b'\x0c', b'\x13', b'\xec', b'\x5f', b'\x97', b'\x44', b'\x17',
  b'\xc4', b'\xa7', b'\x7e', b'\x3d', b'\x64', b'\x5d', b'\x19', b'\x73',
  b'\x60', b'\x81', b'\x4f', b'\xdc', b'\x22', b'\x2a', b'\x90', b'\x88',
  b'\x46', b'\xee', b'\xb8', b'\x14', b'\xde', b'\x5e', b'\x0b', b'\xdb',
  b'\xe0', b'\x32', b'\x3a', b'\x0a', b'\x49', b'\x06', b'\x24', b'\x5c',
  b'\xc2', b'\xd3', b'\xac', b'\x62', b'\x91', b'\x95', b'\xe4', b'\x79',
  b'\xe7', b'\xc8', b'\x37', b'\x6d', b'\x8d', b'\xd5', b'\x4e', b'\xa9',
  b'\x6c', b'\x56', b'\xf4', b'\xea', b'\x65', b'\x7a', b'\xae', b'\x08',
  b'\xba', b'\x78', b'\x25', b'\x2e', b'\x1c', b'\xa6', b'\xb4', b'\xc6',
  b'\xe8', b'\xdd', b'\x74', b'\x1f', b'\x4b', b'\xbd', b'\x8b', b'\x8a',
  b'\x70', b'\x3e', b'\xb5', b'\x66', b'\x48', b'\x03', b'\xf6', b'\x0e',
  b'\x61', b'\x35', b'\x57', b'\xb9', b'\x86', b'\xc1', b'\x1d', b'\x9e',
  b'\xe1', b'\xf8', b'\x98', b'\x11', b'\x69', b'\xd9', b'\x8e', b'\x94',
  b'\x9b', b'\x1e', b'\x87', b'\xe9', b'\xce', b'\x55', b'\x28', b'\xdf',
  b'\x8c', b'\xa1', b'\x89', b'\x0d', b'\xbf', b'\xe6', b'\x42', b'\x68',
  b'\x41', b'\x99', b'\x2d', b'\x0f', b'\xb0', b'\x54', b'\xbb', b'\x16',
]

///|
#warnings("-unused_value")
let aes_rcon : FixedArray[Byte] = [
  b'\x01', b'\x02', b'\x04', b'\x08', b'\x10', b'\x20', b'\x40',
]

///|
#warnings("-unused_value")
fn aes_xtime(a : Byte) -> Byte {
  let v = a.to_int()
  let hi = (v >> 7) & 1
  (((v << 1) & 0xff) ^ (hi * 0x1b)).to_byte()
}

///|
#warnings("-unused_value")
fn aes256_expand_key_fixed(key : FixedArray[Byte]) -> FixedArray[Byte] {
  // 15 round keys * 16 bytes = 240 bytes
  let rk = FixedArray::make(240, b'\x00')
  for i = 0; i < 32; i = i + 1 {
    rk[i] = key[i]
  }
  let mut rcon_idx = 0
  let mut i = 32
  while i < 240 {
    let mut t0 = rk[i - 4]
    let mut t1 = rk[i - 3]
    let mut t2 = rk[i - 2]
    let mut t3 = rk[i - 1]
    if (i % 32) == 0 {
      let tmp = t0
      t0 = aes_sbox[t1.to_int()] ^ aes_rcon[rcon_idx]
      t1 = aes_sbox[t2.to_int()]
      t2 = aes_sbox[t3.to_int()]
      t3 = aes_sbox[tmp.to_int()]
      rcon_idx = rcon_idx + 1
    } else if (i % 32) == 16 {
      t0 = aes_sbox[t0.to_int()]
      t1 = aes_sbox[t1.to_int()]
      t2 = aes_sbox[t2.to_int()]
      t3 = aes_sbox[t3.to_int()]
    }
    rk[i] = rk[i - 32] ^ t0
    rk[i + 1] = rk[i - 31] ^ t1
    rk[i + 2] = rk[i - 30] ^ t2
    rk[i + 3] = rk[i - 29] ^ t3
    i = i + 4
  }
  rk
}

///|
#warnings("-unused_value")
fn aes256_encrypt_block(
  rk : FixedArray[Byte],
  inp : FixedArray[Byte],
  out : FixedArray[Byte],
) -> Bool {
  let s = FixedArray::make(16, b'\x00')
  for i = 0; i < 16; i = i + 1 {
    s[i] = inp[i] ^ rk[i]
  }
  for round = 1; round <= 14; round = round + 1 {
    // SubBytes
    for i = 0; i < 16; i = i + 1 {
      s[i] = aes_sbox[s[i].to_int()]
    }
    // ShiftRows (column-major state)
    let t1 = s[1]
    s[1] = s[5]
    s[5] = s[9]
    s[9] = s[13]
    s[13] = t1
    let t2 = s[2]
    let t6 = s[6]
    s[2] = s[10]
    s[6] = s[14]
    s[10] = t2
    s[14] = t6
    let t15 = s[15]
    s[15] = s[11]
    s[11] = s[7]
    s[7] = s[3]
    s[3] = t15
    // MixColumns (rounds 1..13)
    if round < 14 {
      for c = 0; c < 4; c = c + 1 {
        let idx = c * 4
        let a0 = s[idx]
        let a1 = s[idx + 1]
        let a2 = s[idx + 2]
        let a3 = s[idx + 3]
        let t = a0 ^ a1 ^ a2 ^ a3
        s[idx] = a0 ^ t ^ aes_xtime(a0 ^ a1)
        s[idx + 1] = a1 ^ t ^ aes_xtime(a1 ^ a2)
        s[idx + 2] = a2 ^ t ^ aes_xtime(a2 ^ a3)
        s[idx + 3] = a3 ^ t ^ aes_xtime(a3 ^ a0)
      }
    }
    // AddRoundKey
    let roff = round * 16
    for i = 0; i < 16; i = i + 1 {
      s[i] = s[i] ^ rk[roff + i]
    }
  }
  for i = 0; i < 16; i = i + 1 {
    out[i] = s[i]
  }
  wipe_fixed_bytes_verified(s)
}

///|
#warnings("-unused_value")
fn byte_reverse_16(src : FixedArray[Byte], dst : FixedArray[Byte]) -> Unit {
  for i = 0; i < 16; i = i + 1 {
    dst[i] = src[15 - i]
  }
}

///|
#warnings("-unused_value")
fn ghash_shift_right_1_and_reduce(v : FixedArray[Byte]) -> Unit {
  let lsb = (v[15].to_int() & 1) != 0
  let mut carry = 0
  for i = 0; i < 16; i = i + 1 {
    let b = v[i].to_int()
    v[i] = (((b >> 1) | (carry << 7)) & 0xff).to_byte()
    carry = b & 1
  }
  if lsb {
    v[0] = v[0] ^ b'\xe1'
  }
}

///|
#warnings("-unused_value")
fn ghash_mul(x : FixedArray[Byte], y : FixedArray[Byte]) -> FixedArray[Byte] {
  let z = FixedArray::make(16, b'\x00')
  let v = FixedArray::makei(16, fn(i) { x[i] })
  for i = 0; i < 16; i = i + 1 {
    let yi = y[i].to_int()
    for bit = 7; bit >= 0; bit = bit - 1 {
      let mask = -((yi >> bit) & 1)
      let mbyte = (mask & 0xff).to_byte()
      for k = 0; k < 16; k = k + 1 {
        z[k] = z[k] ^ (v[k] & mbyte)
      }
      ghash_shift_right_1_and_reduce(v)
    }
  }
  z
}

///|
#warnings("-unused_value")
fn polyval_update(
  s_ghash : FixedArray[Byte],
  h_ghash : FixedArray[Byte],
  block : FixedArray[Byte],
) -> Unit {
  let rev = FixedArray::make(16, b'\x00')
  byte_reverse_16(block, rev)
  for i = 0; i < 16; i = i + 1 {
    s_ghash[i] = s_ghash[i] ^ rev[i]
  }
  let prod = ghash_mul(s_ghash, h_ghash)
  for i = 0; i < 16; i = i + 1 {
    s_ghash[i] = prod[i]
  }
}

///|
#warnings("-unused_value")
fn polyval_compute_fixed(
  auth_key : FixedArray[Byte],
  aad : Bytes,
  plaintext : FixedArray[Byte],
) -> FixedArray[Byte]? {
  let h_ghash = FixedArray::make(16, b'\x00')
  byte_reverse_16(auth_key, h_ghash)
  ghash_shift_right_1_and_reduce(h_ghash)

  let s_ghash = FixedArray::make(16, b'\x00')
  let blk = FixedArray::make(16, b'\x00')

  // Padded AAD blocks
  let mut off = 0
  while off < aad.length() {
    for i = 0; i < 16; i = i + 1 {
      blk[i] = if off + i < aad.length() { aad[off + i] } else { b'\x00' }
    }
    polyval_update(s_ghash, h_ghash, blk)
    off = off + 16
  }

  // Padded plaintext blocks (directly from mutable FixedArray — no Bytes copy!)
  off = 0
  while off < plaintext.length() {
    for i = 0; i < 16; i = i + 1 {
      blk[i] = if off + i < plaintext.length() {
        plaintext[off + i]
      } else {
        b'\x00'
      }
    }
    polyval_update(s_ghash, h_ghash, blk)
    off = off + 16
  }

  // Length block: le64(aad_bits) || le64(pt_bits)
  let aad_bits : UInt64 = aad.length().to_uint64() * 8UL
  let pt_bits : UInt64 = plaintext.length().to_uint64() * 8UL
  for i = 0; i < 8; i = i + 1 {
    blk[i] = ((aad_bits >> (i * 8)) & 0xffUL).to_byte()
    blk[8 + i] = ((pt_bits >> (i * 8)) & 0xffUL).to_byte()
  }
  polyval_update(s_ghash, h_ghash, blk)

  let out = FixedArray::make(16, b'\x00')
  byte_reverse_16(s_ghash, out)
  let w1 = wipe_fixed_bytes_verified(h_ghash)
  let w2 = wipe_fixed_bytes_verified(s_ghash)
  let w3 = wipe_fixed_bytes_verified(blk)
  if w1 && w2 && w3 {
    Some(out)
  } else {
    let w4 = wipe_fixed_bytes_verified(out)
    if w4 {
      None
    } else {
      None
    }
  }
}

///|
#warnings("-unused_value")
fn gcm_siv_derive_keys_fixed(
  key : FixedArray[Byte],
  nonce : Bytes,
) -> (FixedArray[Byte], FixedArray[Byte])? {
  let rk = aes256_expand_key_fixed(key)
  let auth_key = FixedArray::make(16, b'\x00')
  let enc_key = FixedArray::make(32, b'\x00')
  let inp = FixedArray::make(16, b'\x00')
  let out = FixedArray::make(16, b'\x00')
  for i = 0; i < 12; i = i + 1 {
    inp[4 + i] = nonce[i]
  }
  let mut enc_ok = true
  for ctr = 0; ctr < 6; ctr = ctr + 1 {
    inp[0] = (ctr & 0xff).to_byte()
    inp[1] = b'\x00'
    inp[2] = b'\x00'
    inp[3] = b'\x00'
    if !aes256_encrypt_block(rk, inp, out) {
      enc_ok = false
    }
    if ctr < 2 {
      for j = 0; j < 8; j = j + 1 {
        auth_key[ctr * 8 + j] = out[j]
      }
    } else {
      for j = 0; j < 8; j = j + 1 {
        enc_key[(ctr - 2) * 8 + j] = out[j]
      }
    }
  }
  let w1 = wipe_fixed_bytes_verified(rk)
  let w2 = wipe_fixed_bytes_verified(inp)
  let w3 = wipe_fixed_bytes_verified(out)
  if enc_ok && w1 && w2 && w3 {
    Some((auth_key, enc_key))
  } else {
    let w4 = wipe_fixed_bytes_verified(auth_key)
    let w5 = wipe_fixed_bytes_verified(enc_key)
    if w4 && w5 {
      None
    } else {
      None
    }
  }
}

///|
#warnings("-unused_value")
fn gcm_siv_ctr_xor_fixed(
  enc_rk : FixedArray[Byte],
  tag : FixedArray[Byte],
  src : FixedArray[Byte],
) -> FixedArray[Byte]? {
  let out = FixedArray::make(src.length(), b'\x00')
  let ctr = FixedArray::makei(16, fn(i) { tag[i] })
  ctr[15] = ctr[15] | b'\x80'
  let ks = FixedArray::make(16, b'\x00')
  let mut off = 0
  let mut ok = true
  while off < src.length() {
    if !aes256_encrypt_block(enc_rk, ctr, ks) {
      ok = false
    }
    let rem = src.length() - off
    let take = if rem < 16 { rem } else { 16 }
    for j = 0; j < take; j = j + 1 {
      out[off + j] = src[off + j] ^ ks[j]
    }
    // Increment le32 counter in ctr[0..4] mod 2^32
    let c0 = ctr[0].to_uint() |
      (ctr[1].to_uint() << 8) |
      (ctr[2].to_uint() << 16) |
      (ctr[3].to_uint() << 24)
    let c1 = c0 + 1U
    ctr[0] = (c1 & 0xffU).to_byte()
    ctr[1] = ((c1 >> 8) & 0xffU).to_byte()
    ctr[2] = ((c1 >> 16) & 0xffU).to_byte()
    ctr[3] = ((c1 >> 24) & 0xffU).to_byte()
    off = off + 16
  }
  let w1 = wipe_fixed_bytes_verified(ks)
  let w2 = wipe_fixed_bytes_verified(ctr)
  if ok && w1 && w2 {
    Some(out)
  } else {
    let w3 = wipe_fixed_bytes_verified(out)
    if w3 {
      None
    } else {
      None
    }
  }
}

///|
#warnings("-unused_value")
fn gcm_siv_ctr_xor_bytes(
  enc_rk : FixedArray[Byte],
  tag : FixedArray[Byte],
  src : Bytes,
) -> FixedArray[Byte]? {
  let out = FixedArray::make(src.length(), b'\x00')
  let ctr = FixedArray::makei(16, fn(i) { tag[i] })
  ctr[15] = ctr[15] | b'\x80'
  let ks = FixedArray::make(16, b'\x00')
  let mut off = 0
  let mut ok = true
  while off < src.length() {
    if !aes256_encrypt_block(enc_rk, ctr, ks) {
      ok = false
    }
    let rem = src.length() - off
    let take = if rem < 16 { rem } else { 16 }
    for j = 0; j < take; j = j + 1 {
      out[off + j] = src[off + j] ^ ks[j]
    }
    let c0 = ctr[0].to_uint() |
      (ctr[1].to_uint() << 8) |
      (ctr[2].to_uint() << 16) |
      (ctr[3].to_uint() << 24)
    let c1 = c0 + 1U
    ctr[0] = (c1 & 0xffU).to_byte()
    ctr[1] = ((c1 >> 8) & 0xffU).to_byte()
    ctr[2] = ((c1 >> 16) & 0xffU).to_byte()
    ctr[3] = ((c1 >> 24) & 0xffU).to_byte()
    off = off + 16
  }
  let w1 = wipe_fixed_bytes_verified(ks)
  let w2 = wipe_fixed_bytes_verified(ctr)
  if ok && w1 && w2 {
    Some(out)
  } else {
    let w3 = wipe_fixed_bytes_verified(out)
    if w3 {
      None
    } else {
      None
    }
  }
}

///|
/// Package-private RFC 8452 AES-256-GCM-SIV seal over mutable `FixedArray[Byte]`
/// key and plaintext (zero immutable `Bytes` secret copies; all key copies wiped
/// via `pxp_posix_wipe_bytes`).
#warnings("-unused_value")
fn aes256_gcm_siv_seal_fixed(
  key : FixedArray[Byte],
  nonce : Bytes,
  aad : Bytes,
  plaintext : FixedArray[Byte],
) -> (Bytes, Bytes)? {
  if key.length() != 32 || nonce.length() != 12 {
    return None
  }
  let (auth_key, enc_key) = match gcm_siv_derive_keys_fixed(key, nonce) {
    Some(v) => v
    None => return None
  }
  let enc_rk = aes256_expand_key_fixed(enc_key)
  let s = match polyval_compute_fixed(auth_key, aad, plaintext) {
    Some(v) => v
    None => {
      let w1 = wipe_fixed_bytes_verified(auth_key)
      let w2 = wipe_fixed_bytes_verified(enc_key)
      let w3 = wipe_fixed_bytes_verified(enc_rk)
      if w1 && w2 && w3 {
        return None
      }
      return None
    }
  }
  for i = 0; i < 12; i = i + 1 {
    s[i] = s[i] ^ nonce[i]
  }
  s[15] = s[15] & b'\x7f'
  let tag = FixedArray::make(16, b'\x00')
  let tag_ok = aes256_encrypt_block(enc_rk, s, tag)
  let ct_opt = if tag_ok {
    gcm_siv_ctr_xor_fixed(enc_rk, tag, plaintext)
  } else {
    None
  }
  let w1 = wipe_fixed_bytes_verified(auth_key)
  let w2 = wipe_fixed_bytes_verified(enc_key)
  let w3 = wipe_fixed_bytes_verified(enc_rk)
  let w4 = wipe_fixed_bytes_verified(s)
  match ct_opt {
    Some(ct) =>
      if w1 && w2 && w3 && w4 {
        Some((Bytes::from_array(ct), Bytes::from_array(tag)))
      } else {
        None
      }
    None => None
  }
}

///|
/// Package-private RFC 8452 AES-256-GCM-SIV open directly into caller-supplied
/// `out_plaintext` ONLY AFTER `ct_eq_fixed` passes and all key copies are wiped
/// via `pxp_posix_wipe_bytes` (`M-13` / `F-05`).
#warnings("-unused_value")
fn aes256_gcm_siv_open_fixed(
  key : FixedArray[Byte],
  nonce : Bytes,
  aad : Bytes,
  ciphertext : Bytes,
  tag : Bytes,
  out_plaintext : FixedArray[Byte],
) -> Bool {
  if key.length() != 32 ||
    nonce.length() != 12 ||
    tag.length() != 16 ||
    out_plaintext.length() != ciphertext.length() {
    return false
  }
  let (auth_key, enc_key) = match gcm_siv_derive_keys_fixed(key, nonce) {
    Some(v) => v
    None => return false
  }
  let enc_rk = aes256_expand_key_fixed(enc_key)
  let tag_arr = bytes_to_fixed(tag)
  let pt_arr = match gcm_siv_ctr_xor_bytes(enc_rk, tag_arr, ciphertext) {
    Some(p) => p
    None => {
      let w1 = wipe_fixed_bytes_verified(auth_key)
      let w2 = wipe_fixed_bytes_verified(enc_key)
      let w3 = wipe_fixed_bytes_verified(enc_rk)
      let w4 = wipe_fixed_bytes_verified(tag_arr)
      if w1 && w2 && w3 && w4 {
        return false
      }
      return false
    }
  }
  let s = match polyval_compute_fixed(auth_key, aad, pt_arr) {
    Some(v) => v
    None => {
      let w1 = wipe_fixed_bytes_verified(auth_key)
      let w2 = wipe_fixed_bytes_verified(enc_key)
      let w3 = wipe_fixed_bytes_verified(enc_rk)
      let w4 = wipe_fixed_bytes_verified(tag_arr)
      let w5 = wipe_fixed_bytes_verified(pt_arr)
      if w1 && w2 && w3 && w4 && w5 {
        return false
      }
      return false
    }
  }
  for i = 0; i < 12; i = i + 1 {
    s[i] = s[i] ^ nonce[i]
  }
  s[15] = s[15] & b'\x7f'
  let expected_tag = FixedArray::make(16, b'\x00')
  let tag_enc_ok = aes256_encrypt_block(enc_rk, s, expected_tag)
  let tag_match = tag_enc_ok && ct_eq_fixed(tag_arr, expected_tag)
  let w1 = wipe_fixed_bytes_verified(auth_key)
  let w2 = wipe_fixed_bytes_verified(enc_key)
  let w3 = wipe_fixed_bytes_verified(enc_rk)
  let w4 = wipe_fixed_bytes_verified(s)
  let w5 = wipe_fixed_bytes_verified(expected_tag)
  let w6 = wipe_fixed_bytes_verified(tag_arr)
  if tag_match && w1 && w2 && w3 && w4 && w5 && w6 {
    for i = 0; i < pt_arr.length(); i = i + 1 {
      out_plaintext[i] = pt_arr[i]
    }
    if !wipe_fixed_bytes_verified(pt_arr) {
      let w_out = wipe_fixed_bytes_verified(out_plaintext)
      if w_out {
        return false
      }
      return false
    }
    true
  } else {
    let w_pt = wipe_fixed_bytes_verified(pt_arr)
    let w_out = wipe_fixed_bytes_verified(out_plaintext)
    if w_pt && w_out {
      false
    } else {
      false
    }
  }
}

///|
/// Package-private RFC 8452 AES-256-GCM-SIV authenticated encryption (`M-13`).
/// Requires 32-byte `key` and 12-byte `nonce`. Returns `(ciphertext, tag[16])`.
#warnings("-unused_value")
fn aes256_gcm_siv_seal(
  key : Bytes,
  nonce : Bytes,
  aad : Bytes,
  plaintext : Bytes,
) -> (Bytes, Bytes)? {
  if key.length() != 32 || nonce.length() != 12 {
    return None
  }
  let key_arr = bytes_to_fixed(key)
  let pt_arr = bytes_to_fixed(plaintext)
  let res = aes256_gcm_siv_seal_fixed(key_arr, nonce, aad, pt_arr)
  let w1 = wipe_fixed_bytes_verified(key_arr)
  let w2 = wipe_fixed_bytes_verified(pt_arr)
  if w1 && w2 {
    res
  } else {
    None
  }
}

///|
/// Package-private RFC 8452 AES-256-GCM-SIV authenticated decryption (`M-13`, `F-05`):
/// constructs output `Bytes` ONLY AFTER `ct_eq_fixed` passes and wipes all key
/// copies and staging buffers via `pxp_posix_wipe_bytes`.
#warnings("-unused_value")
fn aes256_gcm_siv_open(
  key : Bytes,
  nonce : Bytes,
  aad : Bytes,
  ciphertext : Bytes,
  tag : Bytes,
) -> Bytes? {
  if key.length() != 32 || nonce.length() != 12 || tag.length() != 16 {
    return None
  }
  let key_arr = bytes_to_fixed(key)
  let out_pt = FixedArray::make(ciphertext.length(), b'\x00')
  let ok = aes256_gcm_siv_open_fixed(key_arr, nonce, aad, ciphertext, tag, out_pt)
  let wk = wipe_fixed_bytes_verified(key_arr)
  if ok && wk {
    let pt_bytes = Bytes::from_array(out_pt)
    if !wipe_fixed_bytes_verified(out_pt) {
      return None
    }
    Some(pt_bytes)
  } else {
    let wp = wipe_fixed_bytes_verified(out_pt)
    if wp {
      None
    } else {
      None
    }
  }
}
