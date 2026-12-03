///|
/// Whitebox test suite for `hoskinson/pixelspp_mt`:
/// Real BLS12-381 Pixels++ fixtures, pairing-cancellation isolation,
/// W=1..16 deterministic parity against serial verifier, SHA-256 binary
/// pinning, and complete fault/timeout/cancellation/reaping coverage.

///|
#borrow(env_name, rel_path, out_buf)
extern "c" fn ffi_pxmt_resolve_path(
  env_name : Bytes,
  env_len : Int,
  rel_path : Bytes,
  rel_len : Int,
  out_buf : FixedArray[Byte],
  out_cap : Int,
) -> Int = "pxmt_ffi_resolve_path"

///|
fn resolve_test_path(env_name : String, candidates : Array[String]) -> String {
  let env_b = encode_utf8_path(env_name)
  let buf : FixedArray[Byte] = FixedArray::make(1024, b'\x00')
  for i = 0; i < candidates.length(); i = i + 1 {
    let rel_b = encode_utf8_path(candidates[i])
    let n = ffi_pxmt_resolve_path(
      env_b,
      env_b.length(),
      rel_b,
      rel_b.length(),
      buf,
      1024,
    )
    if n > 0 {
      let sb = StringBuilder()
      for j = 0; j < n; j = j + 1 {
        sb.write_char(buf[j].to_int().unsafe_to_char())
      }
      return sb.to_string()
    }
  }
  candidates[0]
}

///|
fn mcw_bin_path() -> String {
  resolve_test_path("PXMT_MCW_BIN", [
    "cmd/pixelspp-mcw/pixelspp-mcw",
    "libs/pixelspp_mt/cmd/pixelspp-mcw/pixelspp-mcw",
  ])
}

///|
fn fault_bin_dir() -> String {
  resolve_test_path("PXMT_FAULT_BIN_DIR", [
    "csrc/build",
    "libs/pixelspp_mt/csrc/build",
  ])
}

///|
const VEC_PARAMS0 : String = "505850310042424242424242424242424242424242424242424242424242424242424242420000000000000001000001e0040000003c0000000000000000361f8d96f5df536e4511c55ba15eabc2564bca1e0d24d4ec27a250e22c789246a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0"

///|
const VEC_ROSTER0 : String = "000401000000000000000000000000000000000000000000000000000000000000010000000000000064b0b5848dc45e39e4bff810fec4abe2178c9c6bc9741d5172e6eb57075b37bd936b8c1f80df7a99f5498936889006580310367964371bd1726568fd9b7ac5501367d94412287a3b744248e651bdd61733d16f2dd1646fad0b6332358b83f00e0b96a4a856ab5c356bf5364aae131f28abb50d3d41ddf42548726f34fcd7043f9471a86d4d7fa4831a0ebdb1cb0b2753630100000000000000000000000000000000000000000000000000000000000002000000000000006eabc4b4871296c3b20304b31f8cd1962f2201e695cf3593cdecd70f05b271a4f318634ffacdcc2d5636ab2978462a110912b86b2acfbd7d36b6d7b488e640ccfac05b1d9d2aa0c4817b3396aee6da2416264ec92717735bd22cf96fa7044c1b7fa36f54704923de17630b8d68369fe857256610b2ee56081d98bb6577716534b51299660b66e4b1a4c1be5a4abe39f46101000000000000000000000000000000000000000000000000000000000000030000000000000078af67447c1a0475ce18218933554554b83905d6d800b1305265e915514432a2942d8a72848e23775973014b47b5ecfc2900d56c99696fb136ad332fee9575d1343d15b32192aa69015d41e82b806676161274a6d3a59e128669530073db53be4d88d2bcd4f5e21a2a87fa49ffaed76678d70921007d609a9736a9a9651e14a34016cf01ef22e3e33aa13a48c93d9bf20801000000000000000000000000000000000000000000000000000000000000040000000000000082876962a381569a19749aebed498bf8d437b5652a3898f079940817623aadb7e7dcda02655a9206eeb41ace5648715b620e742ef0e158190322d488415958a4f2a29e877b940038055b8af327b645d65055cab99d150abe6d926e335bb3178b09a9040fde75e1f9a4ecce4347a9fe3945edd0e2dd2335ff588e2bcf832edac598f588a7bd50c634ef50a0e51c5aadfab5"

///|
const VEC_MSG0 : String = "c0f48e70d12ed8ffa92111cf8c2ea81b3575fe063b73de6c0f8c2f7dcca63f416b3d4c06a16e39b9647e97a92fe8bf9cdfc4c3191334ba47b21c9763393f6215000000000000000000000027706978656c7370702d73696c766572666972652d6d6f6465302d626c6f636b2d7061796c6f6164"

///|
const VEC_CERT0_VALID : String = "50584331c0f48e70d12ed8ffa92111cf8c2ea81b3575fe063b73de6c0f8c2f7dcca63f4100040000000100020003a023e0f73e349269180e78834c93933d4bca3660801f0dc166bb0a0bd0f4d721661f026d0221985e34c1ad816b4da8e28d8b5552f345e6ce4953959e83971a3c3553fd2a62e325765aa733902fc0fe0f9f428a444380970484bcc401c7431fc80f77549815282e8d7ca5a0782397eda59ab94b5c1dff9dc28901f6eddf82c9f9631c62f7ae2a762510580b26cb10896500"

///|
const VEC_CERT0_CANC_A : String = "50584331c0f48e70d12ed8ffa92111cf8c2ea81b3575fe063b73de6c0f8c2f7dcca63f410004000000010002000384c6a7cfee7008ea094ffbbd1a47bbc5349873cc6ecac0dea6d9c696a553df7dcaa55d66135d8dc182df2a9598175db68d8b5552f345e6ce4953959e83971a3c3553fd2a62e325765aa733902fc0fe0f9f428a444380970484bcc401c7431fc80f77549815282e8d7ca5a0782397eda59ab94b5c1dff9dc28901f6eddf82c9f9631c62f7ae2a762510580b26cb10896500"

///|
const VEC_CERT0_CANC_B : String = "50584331c0f48e70d12ed8ffa92111cf8c2ea81b3575fe063b73de6c0f8c2f7dcca63f4100040000000100020003864069496da0f044b575ea373146eb6d51a545431d561e4b276b0ad619f9f7892ef77a8368ceaba262455e4392c734c98d8b5552f345e6ce4953959e83971a3c3553fd2a62e325765aa733902fc0fe0f9f428a444380970484bcc401c7431fc80f77549815282e8d7ca5a0782397eda59ab94b5c1dff9dc28901f6eddf82c9f9631c62f7ae2a762510580b26cb10896500"

///|
const VEC_CERT0_BAD_G1 : String = "50584331c0f48e70d12ed8ffa92111cf8c2ea81b3575fe063b73de6c0f8c2f7dcca63f41000400000001000200038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048d8b5552f345e6ce4953959e83971a3c3553fd2a62e325765aa733902fc0fe0f9f428a444380970484bcc401c7431fc80f77549815282e8d7ca5a0782397eda59ab94b5c1dff9dc28901f6eddf82c9f9631c62f7ae2a762510580b26cb10896500"

///|
const VEC_CERT0_BAD_G2 : String = "50584331c0f48e70d12ed8ffa92111cf8c2ea81b3575fe063b73de6c0f8c2f7dcca63f4100040000000100020003a023e0f73e349269180e78834c93933d4bca3660801f0dc166bb0a0bd0f4d721661f026d0221985e34c1ad816b4da8e280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800"

///|
const VEC_CERT0_BAD_OMEGA : String = "50584331c0f48e70d12ed8ffa92111cf8c2ea81b3575fe063b73de6c0f8c2f7dcca63f4100040000000100020003a023e0f73e349269180e78834c93933d4bca3660801f0dc166bb0a0bd0f4d721661f026d0221985e34c1ad816b4da8e28d8b5552f345e6ce4953959e83971a3c3553fd2a62e325765aa733902fc0fe0f9f428a444380970484bcc401c7431fc80f77549815282e8d7ca5a0782397eda59ab94b5c1dff9dc28901f6eddf82c9f9631c62f7ae2a762510580b26cb10896504"

///|
const VEC_PARAMS1 : String = "5058503101424242424242424242424242424242424242424242424242424242424242424200000000000000070000382c08000000c800000000000003e8aae0691c4a194d93213261c85197ec21114fa2e43f67050c3b69bf522deb3215a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1"

///|
const VEC_ROSTER1 : String = "00040200000000000000000000000000000000000000000000000000000000000001000000000000006483b0b37a565563be97decceccf7821aced210a8a446a952ed289651d60ff3775e9a5b8c5f6976443f3d6c46c303789e8092042e5a5ae4ed57c032f67c31a9d3915a5dd6aa88dfc04cb87877ea1b1363e11afb23f7f1c7dcc656cb57c317f5dd3b833a7aab195f8dd71da37d6f8c95d4e050afbce8189188da7972e22eba2e190e2a6f58b649d4d749daef9b4614cbc7b0200000000000000000000000000000000000000000000000000000000000002000000000000006ea8b0bdb6694712bbe7ce602022b481d07a8e6f57d1afcf1b43b8f6c5689016d641ab184c49ee35ccd1dcb6f3f1da722f119c2b43f791a0068158063240eb599b6ed3f890e6f365fe748e541553a0b3e299c8724ffa9c495605b006eb65b27530884dfe1ce2089f821628df8d6194b6ea7a9609a709b3361d221a57abeb45efad717fcb456213ec22451dd847fdb155cc0200000000000000000000000000000000000000000000000000000000000003000000000000007890504ed9b20f5f02f367e74e2894452a44b6780aa829fbbc733cf1821c79877b90d2be7ae382694282028c376b165e780d7d597d62a75d4088dfef36fceca465ab81b28a11ff67989c4fa50726b67a49c34228a510d6628139245403635b8fe8b822ceac263f47da8f3a53f73f85c2e64146c3140c4fb2c88b33046f8a34d42a0e8b0c3ccd2520e16795eeaf5491c29602000000000000000000000000000000000000000000000000000000000000040000000000000082970e5c955fbd97aef2843b604839bf431d9a50df2284d1cfbac3face605e02361bab7dba7dc0f6a9f29c1eb4e6b97f611892fc02d8775aba2aea452a1ad6ddd30ad9c6592e2c7a96af643747c38e37e568331e7424820ff278c5c86e66e6fdaaad4266cc9effea24bce697d5a9f956316801e8526a85cb5d67c6c216e36f8f5e1376aadcfbeec94d7363e85a65202bc5"

///|
const VEC_MSG1 : String = "12a88a494d511d737d95d42e0eb15d8731597a3353c2f888dabe1688a2736352739f26da21a61381d1faf50b07cbd39281148e2e806554fbe9ae84507702569100000000000003ed00000027706978656c7370702d73696c766572666972652d6d6f6465312d706f732d736c6f742d31303035"

///|
const VEC_CERT1_VALID : String = "5058433112a88a494d511d737d95d42e0eb15d8731597a3353c2f888dabe1688a27363520004000000010002000384679e0e7e5c1f611f212734ab429825b385717422c820b50422caefa508dc406068073fbefe4b60fc7d4c5cb5b7364482ff20db39903a99658ee24f93014d5014b22caa74360f55298158c672c1b71c652e7bf220288d9188e35fed306523e11585ab5ffedd7302d4f43b3e8f0fc351a049c0cc65c71773489ddd54826973ae9445c61c86b1546d44335c95b6a07cf405"

///|
fn build_mixed_test_batch() -> (Array[PxmtJob], Bytes) {
  let p0 = hex_to_bytes(VEC_PARAMS0)
  let r0 = hex_to_bytes(VEC_ROSTER0)
  let m0 = hex_to_bytes(VEC_MSG0)
  let c0_ok = hex_to_bytes(VEC_CERT0_VALID)
  let c0_ca = hex_to_bytes(VEC_CERT0_CANC_A)
  let c0_cb = hex_to_bytes(VEC_CERT0_CANC_B)
  let c0_g1 = hex_to_bytes(VEC_CERT0_BAD_G1)
  let c0_g2 = hex_to_bytes(VEC_CERT0_BAD_G2)
  let c0_om = hex_to_bytes(VEC_CERT0_BAD_OMEGA)
  let p1 = hex_to_bytes(VEC_PARAMS1)
  let r1 = hex_to_bytes(VEC_ROSTER1)
  let m1 = hex_to_bytes(VEC_MSG1)
  let c1_ok = hex_to_bytes(VEC_CERT1_VALID)

  let jobs : Array[PxmtJob] = []
  let expected : Array[Byte] = []
  for i = 0; i < 32; i = i + 1 {
    match i % 8 {
      0 => {
        jobs.push({ params: p0, roster: r0, message: m0, certificate: c0_ok })
        expected.push(PXMT_VERDICT_VALID)
      }
      1 => {
        jobs.push({ params: p1, roster: r1, message: m1, certificate: c1_ok })
        expected.push(PXMT_VERDICT_VALID)
      }
      2 => {
        // Pairing cancellation pair item A (must be rejected)
        jobs.push({ params: p0, roster: r0, message: m0, certificate: c0_ca })
        expected.push(PXMT_VERDICT_INVALID)
      }
      3 => {
        // Pairing cancellation pair item B immediately adjacent (must be rejected)
        jobs.push({ params: p0, roster: r0, message: m0, certificate: c0_cb })
        expected.push(PXMT_VERDICT_INVALID)
      }
      4 => {
        jobs.push({ params: p0, roster: r0, message: m0, certificate: c0_g1 })
        expected.push(PXMT_VERDICT_INVALID)
      }
      5 => {
        jobs.push({ params: p0, roster: r0, message: m0, certificate: c0_g2 })
        expected.push(PXMT_VERDICT_INVALID)
      }
      6 => {
        jobs.push({ params: p0, roster: r0, message: m0, certificate: c0_om })
        expected.push(PXMT_VERDICT_INVALID)
      }
      _ => {
        jobs.push({ params: p0, roster: r0, message: m0, certificate: c0_ok })
        expected.push(PXMT_VERDICT_VALID)
      }
    }
  }
  (jobs, Bytes::from_array(expected))
}

///|
test "pure sha256 and serial bls12-381 verification with cancellation isolation" {
  // FIPS 180-4 "abc" vector
  let abc_hex = bytes_to_hex(sha256_bytes(b"abc"))
  assert_eq(
    abc_hex,
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
  )

  let (jobs, expected) = build_mixed_test_batch()
  let serial_res = match verify_batch_serial(jobs) {
    Ok(r) => r
    Err(e) => fail("serial verify failed: \{e}")
  }
  assert_eq(serial_res.verdicts, expected)
  assert_eq(serial_res.first_invalid, 2U)

  // Cross-check C PXP-BATCH-v1 digest against pure MoonBit digest
  let (pure_fi, pure_dig) = compute_batch_digest_pure(serial_res.verdicts)
  assert_eq(serial_res.first_invalid, pure_fi)
  assert_eq(serial_res.digest, pure_dig)
}

///|
test "W=1..16 deterministic parity, persistent pool reuse, reaping and 0 FD leak" {
  let (jobs, expected) = build_mixed_test_batch()
  let serial_res = match verify_batch_serial(jobs) {
    Ok(r) => r
    Err(e) => fail("serial failed: \{e}")
  }
  assert_eq(serial_res.verdicts, expected)

  let mcw_path = mcw_bin_path()
  let mcw_sha = match sha256_file(mcw_path) {
    Ok(h) => h
    Err(e) => fail("sha256_file failed: \{e}")
  }
  assert_eq(mcw_sha.length(), 32)

  let base_fds = count_open_fds()
  for w = 1; w <= 16; w = w + 1 {
    let pool = match open_pool(mcw_path, mcw_sha, w) {
      Ok(p) => p
      Err(e) => fail("open_pool(W=\{w}) failed: \{e}")
    }
    assert_eq(pool.is_alive(), true)
    assert_eq(pool.worker_count(), w)

    let pids : Array[Int] = []
    for i = 0; i < w; i = i + 1 {
      let pid = pool.worker_pid(i)
      assert_true(pid > 0)
      pids.push(pid)
    }

    // Two consecutive batches on the persistent pool
    for _round = 0; _round < 2; _round = _round + 1 {
      let res = match pool.verify_batch(jobs, 30000L) {
        Ok(r) => r
        Err(e) => fail("verify_batch(W=\{w}) failed: \{e}")
      }
      assert_eq(res, serial_res)
    }

    pool.close()
    for i = 0; i < w; i = i + 1 {
      assert_eq(pid_is_alive(pids[i]), false)
    }
    assert_eq(count_open_fds(), base_fds)
  }
}

///|
test "sha256 binary pin enforcement and path validation" {
  let base_fds = count_open_fds()
  let mcw_path = mcw_bin_path()
  let mcw_sha = match sha256_file(mcw_path) {
    Ok(h) => h
    Err(e) => fail("sha256_file failed: \{e}")
  }

  // Flip a byte in expected SHA-256 -> must fail closed with BadBinHash
  let bad_arr : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  for i = 0; i < 32; i = i + 1 {
    bad_arr[i] = mcw_sha[i]
  }
  bad_arr[0] = (bad_arr[0].to_int() ^ 0xFF).to_byte()
  let bad_sha = Bytes::from_array(bad_arr)

  match open_pool(mcw_path, bad_sha, 2) {
    Err(BadBinHash) => ()
    Ok(p) => {
      p.close()
      fail("expected BadBinHash")
    }
    Err(other) => fail("expected BadBinHash, got \{other}")
  }

  match open_pool("relative/pixelspp-mcw", mcw_sha, 2) {
    Err(BadBinPath) => ()
    Ok(p) => {
      p.close()
      fail("expected BadBinPath")
    }
    Err(other) => fail("expected BadBinPath, got \{other}")
  }

  assert_eq(count_open_fds(), base_fds)
}

///|
test "fault injection: stale, future, duplicate, misassigned, oob, bad verdict/magic, trunc, timeout, cancel, death" {
  let (jobs, _) = build_mixed_test_batch()
  let small_jobs : Array[PxmtJob] = []
  for i = 0; i < 8; i = i + 1 {
    small_jobs.push(jobs[i])
  }

  let base_fds = count_open_fds()
  let fault_dir = fault_bin_dir()
  let fault_sha = match sha256_file("\{fault_dir}/pxmt-fault-worker") {
    Ok(h) => h
    Err(e) => fail("sha256_file fault worker failed: \{e}")
  }

  // 1. Stale reply from previous batch_id MUST be discarded cleanly
  {
    let pool = match open_pool("\{fault_dir}/pxmt-fault-stale", fault_sha, 4) {
      Ok(p) => p
      Err(e) => fail("open stale pool failed: \{e}")
    }
    assert_true(pool.verify_batch(small_jobs, 5000L) is Ok(_))
    assert_true(pool.verify_batch(small_jobs, 5000L) is Ok(_))
    assert_true(pool.stale_discarded() >= 1L)
    pool.close()
    assert_eq(count_open_fds(), base_fds)
  }

  // 2. Protocol violation workers MUST revoke batch, reap all 4 PIDs, deny reuse
  let proto_faults : Array[(String, PxmtError)] = [
    ("future", ProtocolError),
    ("dup", ProtocolError),
    ("misassign", ProtocolError),
    ("oob", ProtocolError),
    ("badverdict", ProtocolError),
    ("badmagic", ProtocolError),
    ("trunc", WorkerDead),
    ("die", WorkerDead),
  ]
  for fi = 0; fi < proto_faults.length(); fi = fi + 1 {
    let (mode, exp_err) = proto_faults[fi]
    let pool = match
      open_pool("\{fault_dir}/pxmt-fault-\{mode}", fault_sha, 4) {
      Ok(p) => p
      Err(e) => fail("open \{mode} pool failed: \{e}")
    }
    let pids = [
      pool.worker_pid(0),
      pool.worker_pid(1),
      pool.worker_pid(2),
      pool.worker_pid(3),
    ]
    match pool.verify_batch(small_jobs, 5000L) {
      Err(e) => assert_eq(e, exp_err)
      Ok(_) => fail("expected \{exp_err} for fault \{mode}")
    }
    assert_eq(pool.is_alive(), false)
    assert_eq(pool.reaped_count(), 4)
    for w = 0; w < 4; w = w + 1 {
      assert_eq(pid_is_alive(pids[w]), false)
    }
    // Reuse of revoked pool MUST fail closed
    assert_eq(pool.verify_batch(small_jobs, 5000L), Err(PoolClosed))
    pool.close()
    assert_eq(count_open_fds(), base_fds)
  }

  // 3. Timeout on slow worker
  {
    let pool = match open_pool("\{fault_dir}/pxmt-fault-slow", fault_sha, 4) {
      Ok(p) => p
      Err(e) => fail("open slow pool failed: \{e}")
    }
    let pids = [
      pool.worker_pid(0),
      pool.worker_pid(1),
      pool.worker_pid(2),
      pool.worker_pid(3),
    ]
    assert_eq(pool.verify_batch(small_jobs, 120L), Err(Timeout))
    assert_eq(pool.is_alive(), false)
    assert_eq(pool.reaped_count(), 4)
    for w = 0; w < 4; w = w + 1 {
      assert_eq(pid_is_alive(pids[w]), false)
    }
    pool.close()
    assert_eq(count_open_fds(), base_fds)
  }

  // 4. Explicit cancellation
  {
    let pool = match open_pool("\{fault_dir}/pxmt-fault-slow", fault_sha, 4) {
      Ok(p) => p
      Err(e) => fail("open cancel pool failed: \{e}")
    }
    let pids = [
      pool.worker_pid(0),
      pool.worker_pid(1),
      pool.worker_pid(2),
      pool.worker_pid(3),
    ]
    assert_eq(pool.cancel(), Ok(()))
    assert_eq(pool.verify_batch(small_jobs, 5000L), Err(Cancelled))
    assert_eq(pool.is_alive(), false)
    assert_eq(pool.reaped_count(), 4)
    for w = 0; w < 4; w = w + 1 {
      assert_eq(pid_is_alive(pids[w]), false)
    }
    pool.close()
    assert_eq(count_open_fds(), base_fds)
  }

  // 5. Real pixelspp-mcw revocation & full reaping on explicit cancellation
  //    (arbitrary-PID kill is gated behind PXMT_TEST_HOOKS in C suite only)
  {
    let mcw_path = mcw_bin_path()
    let mcw_sha = match sha256_file(mcw_path) {
      Ok(h) => h
      Err(e) => fail("sha256_file mcw failed: \{e}")
    }
    let pool = match open_pool(mcw_path, mcw_sha, 4) {
      Ok(p) => p
      Err(e) => fail("open mcw pool failed: \{e}")
    }
    let pids = [
      pool.worker_pid(0),
      pool.worker_pid(1),
      pool.worker_pid(2),
      pool.worker_pid(3),
    ]
    assert_eq(pool.cancel(), Ok(()))
    assert_eq(pool.verify_batch(small_jobs, 5000L), Err(Cancelled))
    assert_eq(pool.is_alive(), false)
    assert_eq(pool.reaped_count(), 4)
    for w = 0; w < 4; w = w + 1 {
      assert_eq(pid_is_alive(pids[w]), false)
    }
    pool.close()
    assert_eq(count_open_fds(), base_fds)
  }

  // 6. Batch size and component length bounds
  {
    let empty : Array[PxmtJob] = []
    assert_eq(verify_batch_serial(empty), Err(BadBatchSize))
    let oversized : Array[PxmtJob] = [
      {
        params: Bytes::make(PXMT_PARAMS_LEN + 1, b'\x00'),
        roster: b"",
        message: b"",
        certificate: b"",
      },
    ]
    assert_eq(verify_batch_serial(oversized), Err(BadJobLen))
  }
}
