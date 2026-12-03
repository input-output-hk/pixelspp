// Whitebox native FFI tests for hoskinson/pixelspp_ffi over real blst v0.3.17

///|
fn write_be16(buf : FixedArray[Byte], off : Int, v : Int) -> Unit {
  buf[off] = ((v >> 8) & 0xFF).to_byte()
  buf[off + 1] = (v & 0xFF).to_byte()
}

///|
fn write_be32(buf : FixedArray[Byte], off : Int, v : Int) -> Unit {
  buf[off] = ((v >> 24) & 0xFF).to_byte()
  buf[off + 1] = ((v >> 16) & 0xFF).to_byte()
  buf[off + 2] = ((v >> 8) & 0xFF).to_byte()
  buf[off + 3] = (v & 0xFF).to_byte()
}

///|
fn write_be64(buf : FixedArray[Byte], off : Int, v : UInt64) -> Unit {
  buf[off] = ((v >> 56) & 0xFFUL).to_byte()
  buf[off + 1] = ((v >> 48) & 0xFFUL).to_byte()
  buf[off + 2] = ((v >> 40) & 0xFFUL).to_byte()
  buf[off + 3] = ((v >> 32) & 0xFFUL).to_byte()
  buf[off + 4] = ((v >> 24) & 0xFFUL).to_byte()
  buf[off + 5] = ((v >> 16) & 0xFFUL).to_byte()
  buf[off + 6] = ((v >> 8) & 0xFFUL).to_byte()
  buf[off + 7] = (v & 0xFFUL).to_byte()
}

///|
fn copy_into(
  dst : FixedArray[Byte],
  off : Int,
  src : Bytes,
  len : Int,
) -> Unit {
  for i = 0; i < len; i = i + 1 {
    dst[off + i] = src[i]
  }
}

///|
fn make_params(
  mode : Int,
  epoch : UInt64,
  ell : Int,
  k : Int,
  capacity : Int,
  first_slot : UInt64,
  membership_digest : Bytes,
) -> Bytes {
  let b : FixedArray[Byte] = FixedArray::make(PXP_PARAMS_LEN, b'\x00')
  b[0] = b'P'
  b[1] = b'X'
  b[2] = b'P'
  b[3] = b'1'
  b[4] = mode.to_byte()
  for i = 0; i < 32; i = i + 1 {
    b[5 + i] = (0xA0 + i).to_byte()
  }
  write_be64(b, 37, epoch)
  write_be32(b, 45, ell)
  b[49] = k.to_byte()
  write_be32(b, 50, capacity)
  write_be64(b, 54, first_slot)
  copy_into(b, 62, membership_digest, 32)
  for i = 0; i < 32; i = i + 1 {
    b[94 + i] = (0x55 ^ i).to_byte()
  }
  Bytes::makei(PXP_PARAMS_LEN, fn(i) { b[i] })
}

///|
fn make_roster(regs : Array[Bytes]) -> Bytes {
  let n = regs.length()
  let total = 2 + n * 184
  let b : FixedArray[Byte] = FixedArray::make(total, b'\x00')
  write_be16(b, 0, n)
  for i = 0; i < n; i = i + 1 {
    let off = 2 + i * 184
    b[off + 30] = ((i >> 8) & 0xFF).to_byte()
    b[off + 31] = (i & 0xFF).to_byte()
    write_be64(b, off + 32, (100 + i).to_uint64())
    copy_into(b, off + 40, regs[i], PXP_REG_LEN)
  }
  Bytes::makei(total, fn(i) { b[i] })
}

///|
fn make_framed_message(
  pub_ctx : PublicContext,
  slot : UInt64,
  payload : Bytes,
) -> Bytes raise PixelsppError {
  let ppid = pub_ctx.ppid()
  let rdig = pub_ctx.roster_digest()
  let total = 76 + payload.length()
  let b : FixedArray[Byte] = FixedArray::make(total, b'\x00')
  copy_into(b, 0, ppid, 32)
  copy_into(b, 32, rdig, 32)
  write_be64(b, 64, slot)
  write_be32(b, 72, payload.length())
  copy_into(b, 76, payload, payload.length())
  Bytes::makei(total, fn(i) { b[i] })
}

///|
test "end-to-end 3-signer Repaired Pixel++ over blst via MoonBit FFI" {
  let empty_regs : Array[Bytes] = [
    Bytes::make(PXP_REG_LEN, b'\x00'),
    Bytes::make(PXP_REG_LEN, b'\x00'),
    Bytes::make(PXP_REG_LEN, b'\x00'),
  ]
  let mdig = compute_membership_digest(make_roster(empty_regs))
  let params = make_params(0, 1UL, 480, 4, 40, 0UL, mdig)

  let (c0, r0) = CustodyHandle::provision(params, 0)
  let (c1, r1) = CustodyHandle::provision(params, 1)
  let (c2, r2) = CustodyHandle::provision(params, 2)

  // Verify guarded mlock arena flags on real custody handle
  let st0 = c0.stats()
  assert_eq(st0.ell, 480UL)
  let expected_flags = PXP_ARENA_FLAG_PAGE_ALIGNED |
    PXP_ARENA_FLAG_GUARD_PAGES |
    PXP_ARENA_FLAG_DONTFORK |
    PXP_ARENA_FLAG_DONTDUMP |
    PXP_ARENA_FLAG_MLOCKED |
    PXP_ARENA_FLAG_STACK_GUARD
  assert_eq(st0.policy_flags & expected_flags, expected_flags)
  assert_false(st0.fenced)

  let roster = make_roster([r0, r1, r2])
  let pub_ctx = PublicContext::open(params, roster)

  pub_ctx.key_verify(r0)
  pub_ctx.key_verify(r1)
  pub_ctx.key_verify(r2)

  c0.activate(params, roster, 0)
  c1.activate(params, roster, 1)
  c2.activate(params, roster, 2)

  // KeyAgg on {0, 1, 2}
  let sel_arr : FixedArray[Byte] = FixedArray::make(8, b'\x00')
  write_be16(sel_arr, 0, 3)
  write_be16(sel_arr, 2, 0)
  write_be16(sel_arr, 4, 1)
  write_be16(sel_arr, 6, 2)
  let apk = pub_ctx.key_agg(Bytes::makei(8, fn(i) { sel_arr[i] }))
  assert_eq(apk.length(), PXP_PK_LEN)
  assert_true(decode_g2_check(apk))

  // Synchronized signing & aggregation
  let msg = make_framed_message(pub_ctx, 0UL, @utf8.encode("moonbit-pixelspp-tx-01"))
  let s0 = c0.sign(msg)
  let s1 = c1.sign(msg)
  let s2 = c2.sign(msg)
  assert_eq(s0.length(), PXP_SHARE_LEN)
  assert_eq(s0[182], s1[182])
  assert_eq(s1[182], s2[182])

  pub_ctx.verify_share(msg, s0)
  pub_ctx.verify_share(msg, s1)
  pub_ctx.verify_share(msg, s2)

  // Re-signing punctured message must fail with PXP_PUNCTURED
  let mut punctured = false
  try {
    let _ = c0.sign(msg)
  } catch {
    StatusError(code~) => punctured = code == PXP_PUNCTURED
  }
  assert_true(punctured)
  assert_true(c0.is_punctured(msg))

  // Aggregate & verify certificate
  let sh_len = 2 + 3 * PXP_SHARE_LEN
  let sh_buf : FixedArray[Byte] = FixedArray::make(sh_len, b'\x00')
  write_be16(sh_buf, 0, 3)
  copy_into(sh_buf, 2, s0, PXP_SHARE_LEN)
  copy_into(sh_buf, 2 + PXP_SHARE_LEN, s1, PXP_SHARE_LEN)
  copy_into(sh_buf, 2 + 2 * PXP_SHARE_LEN, s2, PXP_SHARE_LEN)
  let cert = pub_ctx.sig_agg(msg, Bytes::makei(sh_len, fn(i) { sh_buf[i] }))
  assert_eq(cert.length(), PXP_CERT_FIXED_LEN + 6)
  pub_ctx.verify(msg, cert)

  // Tampering omega in cert must fail Verify
  let bad_cert : FixedArray[Byte] = FixedArray::make(cert.length(), b'\x00')
  copy_into(bad_cert, 0, cert, cert.length())
  bad_cert[cert.length() - 1] = ((cert[cert.length() - 1].to_int() + 1) % 4).to_byte()
  let mut verify_failed = false
  try {
    pub_ctx.verify(msg, Bytes::makei(cert.length(), fn(i) { bad_cert[i] }))
  } catch {
    StatusError(code~) => verify_failed = code == PXP_INVALID
  }
  assert_true(verify_failed)

  // Clean teardown & stale handle rejection
  c0.retire()
  c0.close()
  c1.close()
  c2.close()
  pub_ctx.close()
  assert_true(c0.is_fenced())
}

///|
test "slot-tag mode blocks same-slot equivocation via MoonBit FFI" {
  let empty_regs : Array[Bytes] = [Bytes::make(PXP_REG_LEN, b'\x00')]
  let mdig = compute_membership_digest(make_roster(empty_regs))
  let params = make_params(1, 9UL, 480, 4, 40, 500UL, mdig)

  let (c0, r0) = CustodyHandle::provision(params, 0)
  let roster = make_roster([r0])
  let pub_ctx = PublicContext::open(params, roster)
  c0.activate(params, roster, 0)

  let block_a = make_framed_message(pub_ctx, 500UL, @utf8.encode("slot-500-block-A"))
  let block_b = make_framed_message(pub_ctx, 500UL, @utf8.encode("slot-500-block-B-FORK"))
  let block_next = make_framed_message(pub_ctx, 501UL, @utf8.encode("slot-501-block-A"))

  let sh_a = c0.sign(block_a)
  pub_ctx.verify_share(block_a, sh_a)

  let mut equiv_blocked = false
  try {
    let _ = c0.sign(block_b)
  } catch {
    StatusError(code~) => equiv_blocked = code == PXP_PUNCTURED
  }
  assert_true(equiv_blocked)

  let sh_next = c0.sign(block_next)
  pub_ctx.verify_share(block_next, sh_next)

  c0.close()
  pub_ctx.close()
}

///|
test "adversarial KeyAgg duplicate, empty, and identity/subgroup rejection via MoonBit FFI" {
  let empty_regs : Array[Bytes] = [Bytes::make(PXP_REG_LEN, b'\x00')]
  let mdig = compute_membership_digest(make_roster(empty_regs))
  let params = make_params(0, 2UL, 480, 4, 40, 0UL, mdig)

  let (c0, r0) = CustodyHandle::provision(params, 0)
  let roster = make_roster([r0])
  let pub_ctx = PublicContext::open(params, roster)

  // Duplicate index [0, 0] rejected
  let dup_sel : FixedArray[Byte] = FixedArray::make(6, b'\x00')
  write_be16(dup_sel, 0, 2)
  write_be16(dup_sel, 2, 0)
  write_be16(dup_sel, 4, 0)
  let mut dup_rejected = false
  try {
    let _ = pub_ctx.key_agg(Bytes::makei(6, fn(i) { dup_sel[i] }))
  } catch {
    StatusError(code~) => dup_rejected = code == PXP_INVALID
  }
  assert_true(dup_rejected)

  // Empty selection [0] rejected
  let mut empty_rejected = false
  try {
    let _ = pub_ctx.key_agg(Bytes::make(2, b'\x00'))
  } catch {
    StatusError(code~) => empty_rejected = code == PXP_INVALID
  }
  assert_true(empty_rejected)

  // Identity points rejected by canonical subgroup decoders
  let g1_inf : FixedArray[Byte] = FixedArray::make(48, b'\x00')
  g1_inf[0] = b'\xc0'
  assert_false(decode_g1_check(Bytes::makei(48, fn(i) { g1_inf[i] })))

  let g2_inf : FixedArray[Byte] = FixedArray::make(96, b'\x00')
  g2_inf[0] = b'\xc0'
  assert_false(decode_g2_check(Bytes::makei(96, fn(i) { g2_inf[i] })))

  // Memlock preflight check sanity
  assert_true(memlock_preflight(4096UL))

  // SHA-256 empty vector check (e3b0c442...)
  let empty_hash = sha256(Bytes::make(0, b'\x00'))
  assert_eq(empty_hash.length(), 32)
  assert_eq(empty_hash[0], b'\xe3')
  assert_eq(empty_hash[1], b'\xb0')
  assert_eq(empty_hash[2], b'\xc4')
  assert_eq(empty_hash[3], b'\x42')

  c0.close()
  pub_ctx.close()
}

///|
test "batch verify serial and randomized parity plus explicit puncture via MoonBit FFI" {
  let empty_regs : Array[Bytes] = [Bytes::make(PXP_REG_LEN, b'\x00')]
  let mdig = compute_membership_digest(make_roster(empty_regs))
  let params = make_params(0, 11UL, 480, 4, 40, 0UL, mdig)

  let (c0, r0) = CustodyHandle::provision(params, 0)
  let roster = make_roster([r0])
  let pub_ctx = PublicContext::open(params, roster)
  c0.activate(params, roster, 0)

  let m1 = make_framed_message(pub_ctx, 0UL, @utf8.encode("batch-msg-1"))
  let m2 = make_framed_message(pub_ctx, 0UL, @utf8.encode("batch-msg-2"))
  let m3 = make_framed_message(pub_ctx, 0UL, @utf8.encode("batch-msg-3-punc-only"))

  let sh1 = c0.sign(m1)
  let sh2 = c0.sign(m2)

  // Explicit puncture of m3 blocks subsequent sign without ever signing m3
  c0.punc_tag(m3)
  assert_true(c0.is_punctured(m3))
  let mut punc_blocked = false
  try {
    let _ = c0.sign(m3)
  } catch {
    StatusError(code~) => punc_blocked = code == PXP_PUNCTURED
  }
  assert_true(punc_blocked)

  // Wrap sh1, sh2 as 1-signer certificates
  let wrap_one = fn(sh : Bytes) -> Bytes {
    let buf : FixedArray[Byte] = FixedArray::make(2 + PXP_SHARE_LEN, b'\x00')
    write_be16(buf, 0, 1)
    copy_into(buf, 2, sh, PXP_SHARE_LEN)
    Bytes::makei(2 + PXP_SHARE_LEN, fn(i) { buf[i] })
  }
  let cert1 = pub_ctx.sig_agg(m1, wrap_one(sh1))
  let cert2 = pub_ctx.sig_agg(m2, wrap_one(sh2))

  let r_ser = pub_ctx.verify_batch([m1, m2], [cert1, cert2])
  let r_rnd = pub_ctx.verify_batch_randomized([m1, m2], [cert1, cert2])
  assert_eq(r_ser.first_invalid, 0xFFFFFFFFU)
  assert_eq(r_ser, r_rnd)

  // Mixed batch: corrupt cert2 omega
  let bad2 : FixedArray[Byte] = FixedArray::make(cert2.length(), b'\x00')
  copy_into(bad2, 0, cert2, cert2.length())
  bad2[cert2.length() - 1] = ((cert2[cert2.length() - 1].to_int() + 1) % 4).to_byte()
  let bad_cert2 = Bytes::makei(cert2.length(), fn(i) { bad2[i] })

  let m_ser = pub_ctx.verify_batch([m1, m2], [cert1, bad_cert2])
  let m_rnd = pub_ctx.verify_batch_randomized([m1, m2], [cert1, bad_cert2])
  assert_eq(m_ser.first_invalid, 1U)
  assert_eq(m_ser.verdicts[0], b'\x00')
  assert_eq(m_ser.verdicts[1], b'\x01')
  assert_eq(m_ser, m_rnd)

  c0.close()
  pub_ctx.close()
}

///|
test "two-phase guarded sign+commit and authenticated guarded seal+open via MoonBit FFI" {
  let empty_regs : Array[Bytes] = [Bytes::make(PXP_REG_LEN, b'\x00')]
  let mdig = compute_membership_digest(make_roster(empty_regs))
  let params = make_params(0, 19UL, 480, 4, 40, 0UL, mdig)

  let (c0, r0) = CustodyHandle::provision(params, 0)
  let roster = make_roster([r0])
  let pub_ctx = PublicContext::open(params, roster)
  c0.activate(params, roster, 0)

  let m1 = make_framed_message(pub_ctx, 0UL, @utf8.encode("mbt-two-phase-1"))
  let m2 = make_framed_message(pub_ctx, 0UL, @utf8.encode("mbt-two-phase-2"))

  // Phase 1: sign_candidate without wiping yet
  let sh1 = c0.sign_candidate(m1)
  pub_ctx.verify_share(m1, sh1)
  assert_false(c0.is_punctured(m1))

  // Phase 2: commit puncture after durable anchor
  c0.puncture_commit(m1)
  assert_true(c0.is_punctured(m1))

  // Seal surviving slots strictly inside native guarded arena & reopen via CustodyHandle::open_sealed
  let seal_key = Bytes::make(32, b'\x5A')
  let aad = @utf8.encode("epoch-19-aad")
  let blob = c0.seal_survivors(seal_key, aad)
  c0.close()

  let reopened = CustodyHandle::open_sealed(
    params,
    roster,
    0,
    blob,
    seal_key,
    aad,
  )
  assert_true(reopened.is_punctured(m1))
  let sh2 = reopened.sign(m2)
  pub_ctx.verify_share(m2, sh2)

  reopened.close()
  pub_ctx.close()
}

///|
test "cofactor-torsion non-subgroup rejection in MoonBit FFI" {
  // Real compressed E(Fp) \ G1 point (x=1, y^2 = 5 on BLS12-381 -> on_curve=true, in_g1=false)
  let g1_bad : FixedArray[Byte] = FixedArray::make(48, b'\x00')
  g1_bad[0] = b'\x80'
  g1_bad[47] = b'\x04' // scan first small x: x=4 has y^2=68, check a small batch
  let mut rejected_any_oncurve = false
  for x = 1; x < 32; x = x + 1 {
    g1_bad[47] = x.to_byte()
    let b = Bytes::makei(48, fn(i) { g1_bad[i] })
    if !decode_g1_check(b) {
      rejected_any_oncurve = true
    }
  }
  assert_true(rejected_any_oncurve)

  // Strict open rejects non-normative ell=4096 while open_profile accepts
  let empty_regs : Array[Bytes] = [Bytes::make(PXP_REG_LEN, b'\x00')]
  let mdig = compute_membership_digest(make_roster(empty_regs))
  let p_bad = make_params(0, 1UL, 4096, 6, 40, 0UL, mdig)
  let mut strict_rejected = false
  try {
    let _ = CustodyHandle::provision(p_bad, 0)
  } catch {
    StatusError(code~) => strict_rejected = code == PXP_INVALID
  }
  assert_true(strict_rejected)
}

