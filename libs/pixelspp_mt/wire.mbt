///|
/// Canonical wire serialization and pure MoonBit `PXP-BATCH-v1` SHA-256 digest
/// computation for Pixels++ multicore verification.

///|
fn write_be32_arr(out : Array[Byte], v : UInt) -> Unit {
  out.push(((v >> 24) & 0xFFU).to_byte())
  out.push(((v >> 16) & 0xFFU).to_byte())
  out.push(((v >> 8) & 0xFFU).to_byte())
  out.push((v & 0xFFU).to_byte())
}

///|
fn push_bytes_arr(out : Array[Byte], src : Bytes) -> Unit {
  for i = 0; i < src.length(); i = i + 1 {
    out.push(src[i])
  }
}

///|
/// Validate job bounds and serialize a batch of 1..4096 jobs into the packed
/// native FFI transfer format.
pub fn pack_batch_jobs(jobs : Array[PxmtJob]) -> Result[Bytes, PxmtError] {
  let count = jobs.length()
  if count < 1 || count > PXMT_MAX_BATCH_SIZE {
    return Err(BadBatchSize)
  }
  let mut total_size = 4
  for i = 0; i < count; i = i + 1 {
    let j = jobs[i]
    let plen = j.params.length()
    let rlen = j.roster.length()
    let mlen = j.message.length()
    let clen = j.certificate.length()
    if plen > PXMT_PARAMS_LEN ||
      rlen > PXMT_MAX_ROSTER_LEN ||
      mlen > PXMT_MAX_MSG_LEN ||
      clen > PXMT_MAX_CERT_LEN {
      return Err(BadJobLen)
    }
    let body_len = 16 + plen + rlen + mlen + clen
    if body_len > PXMT_MAX_BODY_LEN {
      return Err(BadJobLen)
    }
    total_size = total_size + body_len
  }
  let out : Array[Byte] = Array(capacity=total_size)
  write_be32_arr(out, count.reinterpret_as_uint())
  for i = 0; i < count; i = i + 1 {
    let j = jobs[i]
    write_be32_arr(out, j.params.length().reinterpret_as_uint())
    push_bytes_arr(out, j.params)
    write_be32_arr(out, j.roster.length().reinterpret_as_uint())
    push_bytes_arr(out, j.roster)
    write_be32_arr(out, j.message.length().reinterpret_as_uint())
    push_bytes_arr(out, j.message)
    write_be32_arr(out, j.certificate.length().reinterpret_as_uint())
    push_bytes_arr(out, j.certificate)
  }
  Ok(Bytes::from_array(out))
}

///|
let k_sha256_pure : FixedArray[UInt] = [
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

///|
fn rotr32(x : UInt, n : Int) -> UInt {
  (x >> n) | (x << (32 - n))
}

///|
/// Pure MoonBit FIPS 180-4 SHA-256 for independent digest verification.
pub fn sha256_bytes(data : Bytes) -> Bytes {
  let msg_len = data.length()
  let bit_len : UInt64 = msg_len.to_uint64() * 8UL
  let pad_len = {
    let rem = (msg_len + 9) % 64
    if rem == 0 {
      msg_len + 9
    } else {
      msg_len + 9 + (64 - rem)
    }
  }
  let buf : FixedArray[Byte] = FixedArray::make(pad_len, b'\x00')
  for i = 0; i < msg_len; i = i + 1 {
    buf[i] = data[i]
  }
  buf[msg_len] = b'\x80'
  for i = 0; i < 8; i = i + 1 {
    buf[pad_len - 8 + i] = ((bit_len >> ((7 - i) * 8)) & 0xFFUL).to_byte()
  }

  let h : FixedArray[UInt] = [
    0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU, 0x510e527fU, 0x9b05688cU,
    0x1f83d9abU, 0x5be0cd19U,
  ]
  let w : FixedArray[UInt] = FixedArray::make(64, 0U)

  let mut blk = 0
  while blk < pad_len {
    for i = 0; i < 16; i = i + 1 {
      let o = blk + i * 4
      w[i] = (buf[o].to_uint() << 24) |
        (buf[o + 1].to_uint() << 16) |
        (buf[o + 2].to_uint() << 8) |
        buf[o + 3].to_uint()
    }
    for i = 16; i < 64; i = i + 1 {
      let s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3)
      let s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10)
      w[i] = w[i - 16] + s0 + w[i - 7] + s1
    }
    let mut a = h[0]
    let mut b = h[1]
    let mut c = h[2]
    let mut d = h[3]
    let mut e = h[4]
    let mut f = h[5]
    let mut g = h[6]
    let mut hh = h[7]
    for i = 0; i < 64; i = i + 1 {
      let s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25)
      let ch = (e & f) ^ (e.lnot() & g)
      let t1 = hh + s1 + ch + k_sha256_pure[i] + w[i]
      let s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22)
      let maj = (a & b) ^ (a & c) ^ (b & c)
      let t2 = s0 + maj
      hh = g
      g = f
      f = e
      e = d + t1
      d = c
      c = b
      b = a
      a = t1 + t2
    }
    h[0] = h[0] + a
    h[1] = h[1] + b
    h[2] = h[2] + c
    h[3] = h[3] + d
    h[4] = h[4] + e
    h[5] = h[5] + f
    h[6] = h[6] + g
    h[7] = h[7] + hh
    blk = blk + 64
  }

  let out : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  for i = 0; i < 8; i = i + 1 {
    out[i * 4] = ((h[i] >> 24) & 0xFFU).to_byte()
    out[i * 4 + 1] = ((h[i] >> 16) & 0xFFU).to_byte()
    out[i * 4 + 2] = ((h[i] >> 8) & 0xFFU).to_byte()
    out[i * 4 + 3] = (h[i] & 0xFFU).to_byte()
  }
  Bytes::from_array(out)
}

///|
/// Pure MoonBit canonical `PXP-BATCH-v1` batch digest & `first_invalid`.
pub fn compute_batch_digest_pure(verdicts : Bytes) -> (UInt, Bytes) {
  let n = verdicts.length()
  let mut first_inv = PXMT_FIRST_INVALID_NONE
  for i = 0; i < n; i = i + 1 {
    if verdicts[i] != PXMT_VERDICT_VALID {
      first_inv = i.reinterpret_as_uint()
      break
    }
  }
  let buf : Array[Byte] = Array(capacity=12 + 4 + n + 4)
  push_bytes_arr(buf, b"PXP-BATCH-v1")
  write_be32_arr(buf, n.reinterpret_as_uint())
  push_bytes_arr(buf, verdicts)
  write_be32_arr(buf, first_inv)
  (first_inv, sha256_bytes(Bytes::from_array(buf)))
}

///|
pub fn bytes_to_hex(data : Bytes) -> String {
  let digits = "0123456789abcdef"
  let buf = StringBuilder()
  for i = 0; i < data.length(); i = i + 1 {
    let v = data[i].to_int()
    let hi = (v >> 4) & 0xF
    let lo = v & 0xF
    buf.write_char(digits.code_unit_at(hi).to_int().unsafe_to_char())
    buf.write_char(digits.code_unit_at(lo).to_int().unsafe_to_char())
  }
  buf.to_string()
}

///|
fn hex_nibble(c : Int) -> Int {
  if c >= 48 && c <= 57 {
    c - 48
  } else if c >= 97 && c <= 102 {
    c - 97 + 10
  } else if c >= 65 && c <= 70 {
    c - 65 + 10
  } else {
    -1
  }
}

///|
pub fn encode_utf8_path(path : String) -> Bytes {
  @utf8.encode(path)
}

///|
pub fn hex_to_bytes(hex : String) -> Bytes {
  let len = hex.length()
  let out : FixedArray[Byte] = FixedArray::make(len / 2, b'\x00')
  for i = 0; i < len / 2; i = i + 1 {
    let hi = hex_nibble(hex.code_unit_at(i * 2).to_int())
    let lo = hex_nibble(hex.code_unit_at(i * 2 + 1).to_int())
    out[i] = ((hi << 4) | lo).to_byte()
  }
  Bytes::from_array(out)
}
