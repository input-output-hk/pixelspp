///|
/// Portable tests for `hoskinson/pixelspp_mt` wire framing and `PXP-BATCH-v1` digest.

///|
test "portable sha256 and PXP-BATCH-v1 digest determinism" {
  assert_eq(
    bytes_to_hex(sha256_bytes(b"abc")),
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
  )
  let all_ok = Bytes::make(4, PXMT_VERDICT_VALID)
  let (fi_ok, d_ok) = compute_batch_digest_pure(all_ok)
  assert_eq(fi_ok, PXMT_FIRST_INVALID_NONE)
  assert_eq(d_ok.length(), 32)

  let mixed = Bytes::from_array([
    PXMT_VERDICT_VALID, PXMT_VERDICT_VALID, PXMT_VERDICT_INVALID, PXMT_VERDICT_VALID,
  ])
  let (fi_m, d_m) = compute_batch_digest_pure(mixed)
  assert_eq(fi_m, 2U)
  assert_not_eq(d_ok, d_m)
}

///|
test "portable pack_batch_jobs bounds" {
  let empty : Array[PxmtJob] = []
  assert_eq(pack_batch_jobs(empty), Err(BadBatchSize))

  let ok_job : PxmtJob = {
    params: Bytes::make(PXMT_PARAMS_LEN, b'\x01'),
    roster: Bytes::make(10, b'\x02'),
    message: Bytes::make(80, b'\x03'),
    certificate: Bytes::make(185, b'\x04'),
  }
  match pack_batch_jobs([ok_job]) {
    Ok(packed) => assert_eq(packed.length(), 4 + 16 + PXMT_PARAMS_LEN + 10 + 80 + 185)
    Err(e) => fail("unexpected pack error: \{e}")
  }

  let oversized : PxmtJob = {
    params: Bytes::make(PXMT_PARAMS_LEN + 1, b'\x01'),
    roster: b"",
    message: b"",
    certificate: b"",
  }
  assert_eq(pack_batch_jobs([oversized]), Err(BadJobLen))
}
