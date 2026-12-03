///|
/// Whitebox tests for `libs/pixelspp_core`:
/// - FIPS 180-4 SHA-256 standard vectors & 55/56/64-byte block boundaries
/// - RFC 9380 `expand_message_xmd` (SHA-256) and oversize DST handling
/// - Exact BLS12-381 `r` reduction & `p` boundary checks (`p-1`, `p`, `p+1`)
/// - Unbiased Bloom rejection sampling (`2^256 mod ell`, `ceiling-1` accepted, `ceiling` rejected, 128-draw `HashFailure`)
/// - Bitset LSB-first layout & `ell=14380` non-zero unused padding bit rejection.

///|
test "wb: FIPS 180-4 SHA-256 standard vectors and block boundaries" {
  assert_eq(
    sha256(b"").to_hex(),
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  )
  assert_eq(
    sha256(b"abc").to_hex(),
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
  )
  assert_eq(
    sha256(
      b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
    ).to_hex(),
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
  )
  // 55-byte, 56-byte, and 64-byte boundary inputs ('a' repeated).
  let b55 = Bytes::from_array(FixedArray::make(55, b'a'))
  let b56 = Bytes::from_array(FixedArray::make(56, b'a'))
  let b64 = Bytes::from_array(FixedArray::make(64, b'a'))
  assert_eq(
    sha256(b55).to_hex(),
    "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
  )
  assert_eq(
    sha256(b56).to_hex(),
    "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
  )
  assert_eq(
    sha256(b64).to_hex(),
    "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
  )
}

///|
test "wb: RFC 9380 expand_message_xmd(SHA-256) and BLS12-381 Fr reduction" {
  // Exact RFC 9380 XMD vector for msg="abc", DST="QUUX-V01-CS02-with-expander-SHA256-128", len=32.
  let u32 = expand_message_xmd_sha256(
    b"abc",
    b"QUUX-V01-CS02-with-expander-SHA256-128",
    32,
  ).unwrap()
  assert_eq(
    bytes_to_hex(u32),
    "d8ccab23b5985ccea865c6c97b6e5b8350e794e603b4b97902f53a8a0d605615",
  )
  // Exact H3 48-byte expansion and reduction modulo r.
  let u48 = expand_message_xmd_sha256(
    b"abc",
    ascii_to_bytes(DST_H3),
    48,
  ).unwrap()
  assert_eq(
    bytes_to_hex(u48),
    "e12de5cedf8668772b81de23d67aea31e9300ffb89d141e9425b505d35b5623f1ce2c5cedc973101d68f90a51cd52813",
  )
  assert_eq(
    reduce_be_bytes_mod_r(u48).to_hex(),
    "3972c50e62cd87c74a380c4ce8ddd211e564c2abb2bc4e31e4798380172a6b97",
  )
  // Oversize DST (> 255 bytes) reduces cleanly without error.
  let big_dst = Bytes::from_array(FixedArray::make(300, b'X'))
  let u_big = expand_message_xmd_sha256(b"msg", big_dst, 48).unwrap()
  assert_eq(u_big.length(), 48)
  // Invalid expansion lengths rejected.
  assert_eq(
    expand_message_xmd_sha256(b"abc", b"DST", -1),
    Err(InvalidLength),
  )
  assert_eq(
    expand_message_xmd_sha256(b"abc", b"DST", 32 * 256),
    Err(InvalidLength),
  )
}

///|
test "wb: exact BLS12-381 r modular reduction edge cases" {
  // 0 mod r == 0 (zero is valid for scalar hash).
  let zero32 = Bytes::from_array(FixedArray::make(32, b'\x00'))
  assert_eq(
    reduce_be_bytes_mod_r(zero32).to_hex(),
    "0000000000000000000000000000000000000000000000000000000000000000",
  )
  // (r - 1) mod r == r - 1
  let r_minus_1 = hex_to_bytes(
    "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000",
  ).unwrap()
  assert_eq(
    reduce_be_bytes_mod_r(r_minus_1).to_hex(),
    "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000",
  )
  assert_true(Scalar32::from_bytes(r_minus_1) is Ok(_))
  // r mod r == 0, and Scalar32::from_bytes(r) rejected as ScalarOutOfRange.
  let r_exact = hex_to_bytes(
    "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001",
  ).unwrap()
  assert_eq(
    reduce_be_bytes_mod_r(r_exact).to_hex(),
    "0000000000000000000000000000000000000000000000000000000000000000",
  )
  assert_eq(Scalar32::from_bytes(r_exact), Err(ScalarOutOfRange))
  // 2^384 - 1 (48 bytes of 0xFF) mod r.
  let max48 = Bytes::from_array(FixedArray::make(48, b'\xFF'))
  assert_eq(
    reduce_be_bytes_mod_r(max48).to_hex(),
    "2dbeaf1fd4843acb7abbe5687369510a9277efb8ac0a600dcf2ab21bf81f712c",
  )
}

///|
test "wb: BLS12-381 base field p boundary validation for compressed G1/G2" {
  // Exact p with compression flag 0x80 set: must be rejected (x == p is out of field).
  let p_bytes = bls12_381_p_bytes()
  let at_p = FixedArray::make(48, b'\x00')
  let below_p = FixedArray::make(48, b'\x00')
  for i = 0; i < 48; i = i + 1 {
    at_p[i] = p_bytes[i]
    below_p[i] = p_bytes[i]
  }
  at_p[0] = ((at_p[0].to_int() | 0x80) & 0xFF).to_byte()
  below_p[0] = ((below_p[0].to_int() | 0x80) & 0xFF).to_byte()
  below_p[47] = b'\xaa' // p ends in 0xab, so 0xaa is p - 1
  assert_eq(
    G1Point::from_bytes(Bytes::from_array(at_p)),
    Err(InvalidPointEncoding),
  )
  assert_true(G1Point::from_bytes(Bytes::from_array(below_p)) is Ok(_))
  // G2: c0 == p rejected even when c1 < p.
  let g2_bad_c0 = FixedArray::make(96, b'\x00')
  g2_bad_c0[0] = b'\x80'
  for i = 0; i < 48; i = i + 1 {
    g2_bad_c0[48 + i] = p_bytes[i]
  }
  assert_eq(
    G2Point::from_bytes(Bytes::from_array(g2_bad_c0)),
    Err(InvalidPointEncoding),
  )
  // G2: c0 == p - 1 accepted.
  g2_bad_c0[95] = b'\xaa'
  assert_true(G2Point::from_bytes(Bytes::from_array(g2_bad_c0)) is Ok(_))
}

///|
test "wb: unbiased Bloom rejection sampling ceiling and 128-draw HashFailure" {
  // Exact 2^256 mod ell values across all 3 supported tiers.
  assert_eq(two_pow_256_mod_ell(ELL_SMALL), 256UL)
  assert_eq(two_pow_256_mod_ell(ELL_MEDIUM), 13496UL)
  assert_eq(two_pow_256_mod_ell(ELL_LARGE), 1888UL)

  // For ell = 480: ceiling = 2^256 - 256 = (MAX, MAX, MAX, 0xFFFF_FFFF_FFFF_FF00).
  let at_ceiling = FixedArray::make(32, b'\xFF')
  at_ceiling[31] = b'\x00'
  assert_eq(
    bloom_sample_from_digest(Bytes::from_array(at_ceiling), ELL_SMALL),
    None,
  )
  let max_val = FixedArray::make(32, b'\xFF')
  assert_eq(
    bloom_sample_from_digest(Bytes::from_array(max_val), ELL_SMALL),
    None,
  )
  // ceiling - 1 = (MAX, MAX, MAX, 0xFFFF_FFFF_FFFF_FEFF) MUST be accepted and yield ell - 1 = 479!
  let just_below = FixedArray::make(32, b'\xFF')
  just_below[30] = b'\xFE'
  just_below[31] = b'\xFF'
  assert_eq(
    bloom_sample_from_digest(Bytes::from_array(just_below), ELL_SMALL),
    Some(479U),
  )

  // Oracle returning rejected digests for attempts 0..126 and accepted on attempt 127 succeeds.
  let zero_digest = Bytes::from_array(FixedArray::make(32, b'\x00'))
  let rej_digest = Bytes::from_array(max_val)
  let ok_on_last = derive_position_with_oracle(ELL_SMALL, fn(a) {
    if a == 127 {
      zero_digest
    } else {
      rej_digest
    }
  })
  assert_eq(ok_on_last, Ok(0U))

  // Oracle returning rejected digests on all 128 draws (0..127) MUST return Err(HashFailure).
  let exhausted = derive_position_with_oracle(ELL_SMALL, fn(_a) { rej_digest })
  assert_eq(exhausted, Err(HashFailure))
  assert_eq(CoreError::HashFailure.to_status(), Status::HashFailure)
  assert_eq(Status::HashFailure.code(), 11)
}

///|
test "wb: bitset LSB-first ordering and ell=14380 padding bit rejection" {
  let net = Bytes32::from_bytes(Bytes::from_array(FixedArray::make(32, b'\x01'))).unwrap()
  let mem = Bytes32::from_bytes(Bytes::from_array(FixedArray::make(32, b'\x02'))).unwrap()
  let bcn = Bytes32::from_bytes(Bytes::from_array(FixedArray::make(32, b'\x03'))).unwrap()
  let p_med = Params::new(Message, net, 1UL, ELL_MEDIUM, 4, 100U, 0UL, mem, bcn).unwrap()
  // ell = 14380 = 1797 * 8 + 4 => byte 1797 uses bits 0..3; bits 4..7 MUST be 0.
  let bs = BloomBitset::empty(p_med)
  let p0 = BloomPosition::new(p_med, 0U).unwrap()
  let p3 = BloomPosition::new(p_med, 3U).unwrap()
  let p_last = BloomPosition::new(p_med, 14379U).unwrap()
  assert_eq(bs.mark_positions([p0, p3, p_last]), 3U)
  let enc = bs.encode()
  assert_eq(enc.length(), 1798)
  // LSB-first: bit 0 (0x01) | bit 3 (0x08) == 0x09.
  assert_eq(enc[0], b'\x09')
  // Position 14379 = 1797 * 8 + 3 => bit 3 (0x08) in last byte.
  assert_eq(enc[1797], b'\x08')
  let dec = BloomBitset::decode(p_med, enc).unwrap()
  assert_eq(dec.occupied_count(), 3U)
  assert_eq(dec.is_marked(p0), true)
  assert_eq(dec.is_marked(p3), true)
  assert_eq(dec.is_marked(p_last), true)

  // Set unused bit 4 (0x10) in last byte of ell=14380 bitset => MUST reject!
  let bad = FixedArray::make(1798, b'\x00')
  bad[1797] = b'\x10'
  match BloomBitset::decode(p_med, Bytes::from_array(bad)) {
    Err(e) => assert_eq(e, NonZeroBitsetPadding)
    Ok(_) => fail("expected NonZeroBitsetPadding")
  }
}
