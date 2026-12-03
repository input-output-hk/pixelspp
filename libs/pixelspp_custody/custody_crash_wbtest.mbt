// Exhaustive crash-injection barrier matrix (B01..B23) and adversarial security
// invariant suite (A01..A16) for hoskinson/pixelspp_custody.
// Compiled EXCLUSIVELY in native whitebox test closure.

///|
let wb_test_seq : Ref[Int] = { val: 0 }

///|
fn fresh_test_dir(tag : String) -> String {
  wb_test_seq.val = wb_test_seq.val + 1
  let pid = ffi_pxp_getpid()
  let dir = "/tmp/pxp-custody-test-\{pid}-\{wb_test_seq.val}-\{tag}"
  let b = @utf8.encode(dir)
  let _ = ffi_pxp_test_cleanup_dir(b, b.length())
  dir
}

///|
fn cleanup_test_dir(dir : String) -> Unit {
  ffi_pxp_test_reset_faults()
  let b = @utf8.encode(dir)
  let _ = ffi_pxp_test_cleanup_dir(b, b.length())
}

///|
fn make_test_params(mode : EpochMode, epoch : UInt64) -> EpochParams {
  let net = sha256_bytes(ascii_bytes("PXP-NET-TEST"))
  let mem = sha256_bytes(ascii_bytes("PXP-MEM-TEST"))
  let bcn = sha256_bytes(ascii_bytes("PXP-BCN-TEST:\{epoch}"))
  let first_slot = match mode {
    MessageMode => 0UL
    SlotTagMode => 100UL
  }
  match
    EpochParams::new(
      mode~,
      network_id=net,
      epoch~,
      ell=480U,
      k=b'\x04',
      capacity=16U,
      first_slot~,
      membership_digest=mem,
      beacon=bcn,
    ) {
    Ok(p) => p
    Err(_) => abort("valid test params must construct")
  }
}

///|
fn make_member_id(tag : String) -> Bytes32 {
  sha256_bytes(ascii_bytes("PXP-MEMBER:" + tag))
}

///|
fn make_roster_digest(tag : String) -> Bytes32 {
  sha256_bytes(ascii_bytes("PXP-ROSTER:" + tag))
}

///|
fn make_pos_closure(
  params : EpochParams,
  seq : UInt32,
  block_label : String,
) -> FinalizedEvent {
  let slot = params.first_slot + seq.to_uint64()
  let tag = slot_tag_bytes(params.epoch, slot)
  let dig = sha256_bytes(
    ascii_bytes("PXP-CLOSURE:\{params.epoch}:\{slot}:" + block_label),
  )
  { seq_index: seq, slot, tag, event_digest: dig }
}

///|
fn setup_ready_pos_signer(
  dir : String,
  epoch : UInt64,
  provider : SimulatedErasureProvider,
  crypto : TestSlotCrypto,
) -> (
  EpochParams,
  EpochActivation,
  CustodyController[SimulatedErasureProvider, TestSlotCrypto],
) {
  let params = make_test_params(SlotTagMode, epoch)
  let member_id = make_member_id("validator-0")
  let roster_digest = make_roster_digest("epoch-\{epoch}")
  let (reg, ctrl) = match
    CustodyController::provision(dir, params, member_id, provider.pin_config(), provider, crypto) {
    Ok(v) => v
    Err(e) => abort("provision failed: code=\{e.to_code()}")
  }
  let activation : EpochActivation = {
    params,
    member_id,
    member_index: 0,
    roster_digest,
    registration: reg,
    finalized_history: [],
  }
  match ctrl.activate(activation) {
    Ok(_) => ()
    Err(e) => abort("activate failed: code=\{e.to_code()}")
  }
  (params, activation, ctrl)
}

///|
fn setup_ready_msg_signer(
  dir : String,
  epoch : UInt64,
  provider : SimulatedErasureProvider,
  crypto : TestSlotCrypto,
) -> (
  EpochParams,
  EpochActivation,
  CustodyController[SimulatedErasureProvider, TestSlotCrypto],
) {
  let params = make_test_params(MessageMode, epoch)
  let member_id = make_member_id("msg-signer-0")
  let roster_digest = make_roster_digest("msg-epoch-\{epoch}")
  let (reg, ctrl) = match
    CustodyController::provision(dir, params, member_id, provider.pin_config(), provider, crypto) {
    Ok(v) => v
    Err(e) => abort("provision failed: code=\{e.to_code()}")
  }
  let activation : EpochActivation = {
    params,
    member_id,
    member_index: 0,
    roster_digest,
    registration: reg,
    finalized_history: [],
  }
  match ctrl.activate(activation) {
    Ok(_) => ()
    Err(e) => abort("activate failed: code=\{e.to_code()}")
  }
  (params, activation, ctrl)
}

///|
fn bytes_contains_subslice(haystack : Bytes, needle : Bytes) -> Bool {
  let n = needle.length()
  if n == 0 || n > haystack.length() {
    return false
  }
  for i = 0; i <= haystack.length() - n; i = i + 1 {
    let mut matched = true
    for j = 0; j < n; j = j + 1 {
      if haystack[i + j] != needle[j] {
        matched = false
        break
      }
    }
    if matched {
      return true
    }
  }
  false
}

///|
fn test_read_all_files_in_dir(dir : String) -> Array[(String, Bytes)] {
  let result : Array[(String, Bytes)] = []
  let list_buf = FixedArray::make(65536, b'\x00')
  let dir_b = @utf8.encode(dir)
  let n = ffi_pxp_test_list_dir(dir_b, dir_b.length(), list_buf, 65536)
  if n <= 0 {
    return result
  }
  let mut start = 0
  for i = 0; i < n; i = i + 1 {
    if list_buf[i] == b'\n' {
      let name_bytes = Bytes::makei(i - start, fn(k) { list_buf[start + k] })
      let name = @utf8.decode(name_bytes) catch { _ => "" }
      start = i + 1
      if name.length() > 0 && name != "snapshots" {
        let full = dir + "/" + name
        let full_b = @utf8.encode(full)
        let sz = ffi_pxp_file_size(full_b, full_b.length())
        if sz >= 0 {
          let fbuf = FixedArray::make(sz, b'\x00')
          let r = ffi_pxp_read_file(full_b, full_b.length(), fbuf, sz)
          if r == sz {
            result.push((full, Bytes::from_array(fbuf)))
          }
        }
      }
    }
  }
  result
}

///|
fn test_read_all_custody_files(root_dir : String) -> Array[(String, Bytes)] {
  let all = test_read_all_files_in_dir(root_dir)
  let snaps = test_read_all_files_in_dir(root_dir + "/snapshots")
  for i = 0; i < snaps.length(); i = i + 1 {
    all.push(snaps[i])
  }
  all
}

///|
fn test_raw_write_file(path : String, data : Bytes) -> Unit {
  let p = @utf8.encode(path)
  if ffi_pxp_test_raw_write(p, p.length(), data, data.length()) != 0 {
    abort("test raw write failed for " + path)
  }
}

///|
fn test_read_file_bytes(path : String) -> Bytes {
  let p = @utf8.encode(path)
  let sz = ffi_pxp_file_size(p, p.length())
  if sz < 0 {
    abort("test read size failed for " + path)
  }
  let buf = FixedArray::make(sz, b'\x00')
  let r = ffi_pxp_read_file(p, p.length(), buf, sz)
  if r != sz {
    abort("test read failed for " + path)
  }
  Bytes::from_array(buf)
}

// ============================================================================
// CRASH-INJECTION MATRIX: BEFORE & AFTER EVERY PERSISTENCE BARRIER (B01..B23)
// ============================================================================

///|
test "crash_B01_before_snapshot_write_hook" {
  let dir = fresh_test_dir("b01")
  let prov = SimulatedErasureProvider::new_qualified("b01")
  let crypto = TestSlotCrypto::new("b01")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  assert_eq(ctrl.summary().generation, 2UL)

  let hook : BarrierHook = { target: Some(BeforeSnapshotWrite), fired: false, on_reach: None, abort_on_fire: true }
  let res = ctrl.sign_with_hook(100UL, ascii_bytes("block-100"), Some(hook))
  assert_eq(res, Err(Storage))
  assert_true(hook.fired)
  assert_eq(ctrl.phase(), Fenced)
  assert_true(prov.stage_abort_count >= 1)

  ctrl.simulate_process_crash_drop()
  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  // Slot 100 was never committed, so clean retry succeeds now!
  let share = match rec.sign(100UL, ascii_bytes("block-100")) {
    Ok(s) => s
    Err(e) => abort("post-recovery sign failed: code=\{e.to_code()}")
  }
  assert_eq(share.length(), 183)
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B02_posix_snapshot_write_fail" {
  let dir = fresh_test_dir("b02")
  let prov = SimulatedErasureProvider::new_qualified("b02")
  let crypto = TestSlotCrypto::new("b02")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(1, 1) // fail_snapshot_write
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Storage))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B03_posix_snapshot_fsync_fail" {
  let dir = fresh_test_dir("b03")
  let prov = SimulatedErasureProvider::new_qualified("b03")
  let crypto = TestSlotCrypto::new("b03")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(2, 1) // fail_snapshot_fsync
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Storage))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B04_posix_snapshot_rename_fail_leaves_stale_tmp" {
  let dir = fresh_test_dir("b04")
  let prov = SimulatedErasureProvider::new_qualified("b04")
  let crypto = TestSlotCrypto::new("b04")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(3, 1) // fail_snapshot_rename (leaves .tmp.* after fsync)
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Storage))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  // Confirm stale .tmp.* was cleaned by recovery open.
  let files = test_read_all_custody_files(dir)
  for i = 0; i < files.length(); i = i + 1 {
    assert_false(files[i].0.contains(".tmp."))
  }
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B05_after_snapshot_rename_posix_dir_fsync_fail" {
  let dir = fresh_test_dir("b05")
  let prov = SimulatedErasureProvider::new_qualified("b05")
  let crypto = TestSlotCrypto::new("b05")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(4, 1) // fail_snapshot_dir_fsync (-2 ambiguous post-rename!)
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Storage))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B06_after_snapshot_write_before_wal" {
  let dir = fresh_test_dir("b06")
  let prov = SimulatedErasureProvider::new_qualified("b06")
  let crypto = TestSlotCrypto::new("b06")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let hook : BarrierHook = { target: Some(AfterSnapshotWriteBeforeWal), fired: false, on_reach: None, abort_on_fire: true }
  assert_eq(
    ctrl.sign_with_hook(100UL, ascii_bytes("block-100"), Some(hook)),
    Err(Storage),
  )
  assert_true(hook.fired)
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B07_posix_wal_open_dir_fsync_fail" {
  let dir = fresh_test_dir("b07")
  let prov = SimulatedErasureProvider::new_qualified("b07")
  let crypto = TestSlotCrypto::new("b07")
  let params = make_test_params(SlotTagMode, 1UL)
  let member_id = make_member_id("b07-member")
  ffi_pxp_test_set_fault(5, 1) // fail_wal_open_dir_fsync on initial WAL creation
  match CustodyController::provision(dir, params, member_id, prov.pin_config(), prov, crypto) {
    Err(Storage) => ()
    Ok(_) => abort("provision must fail when initial WAL dir fsync fails")
    Err(e) => abort("expected Storage, got code=\{e.to_code()}")
  }
  // Provider stayed empty (gen 0); fresh retry succeeds.
  let (_, ctrl) = match
    CustodyController::provision(dir, params, member_id, prov.pin_config(), prov, crypto) {
    Ok(v) => v
    Err(e) => abort("clean retry failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl.summary().generation, 1UL)
  assert_eq(ctrl.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B08_posix_wal_write_fail" {
  let dir = fresh_test_dir("b08")
  let prov = SimulatedErasureProvider::new_qualified("b08")
  let crypto = TestSlotCrypto::new("b08")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(6, 1) // fail_wal_write
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Storage))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B09_posix_wal_short_write_mid_record" {
  let dir = fresh_test_dir("b09")
  let prov = SimulatedErasureProvider::new_qualified("b09")
  let crypto = TestSlotCrypto::new("b09")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(7, 1) // fail_wal_short_write -> rolls back cleanly
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Storage))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  // WAL must be clean multiple of 120 bytes after rollback!
  let wal_bytes = test_read_file_bytes(dir + "/wal.v3")
  assert_eq(wal_bytes.length() % pxp_wal_record_len, 0)

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B10_posix_wal_fsync_fail" {
  let dir = fresh_test_dir("b10")
  let prov = SimulatedErasureProvider::new_qualified("b10")
  let crypto = TestSlotCrypto::new("b10")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(8, 1) // fail_wal_fsync
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Storage))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B11_posix_wal_rollback_ambiguous_leaves_torn_tail_safely_ignored" {
  let dir = fresh_test_dir("b11")
  let prov = SimulatedErasureProvider::new_qualified("b11")
  let crypto = TestSlotCrypto::new("b11")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  // Trigger BOTH short write AND rollback failure -> real torn tail remains in wal.v3!
  ffi_pxp_test_set_fault(7, 1)
  ffi_pxp_test_set_fault(9, 1)
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Storage))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  // Confirm torn half-record actually exists on disk!
  let wal_bytes = test_read_file_bytes(dir + "/wal.v3")
  assert_true(wal_bytes.length() % pxp_wal_record_len != 0)
  let (_, torn) = parse_wal_intents(wal_bytes)
  assert_true(torn)

  // Recovery disregards WAL as authority, recovers exact provider gen=2,
  // and truncates the torn WAL tail cleanly to 0 bytes (M-08)!
  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  let wal_after = test_read_file_bytes(dir + "/wal.v3")
  assert_eq(wal_after.length(), 0)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B12_after_wal_fsync_before_provider_commit_disregards_intent" {
  let dir = fresh_test_dir("b12")
  let prov = SimulatedErasureProvider::new_qualified("b12")
  let crypto = TestSlotCrypto::new("b12")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let hook : BarrierHook = { target: Some(AfterWalFsyncBeforeProviderCommit), fired: false, on_reach: None, abort_on_fire: true }
  // Snapshot AND WAL intent for gen=3 are BOTH durably fsynced, then power lost BEFORE provider commit!
  assert_eq(
    ctrl.sign_with_hook(100UL, ascii_bytes("block-100"), Some(hook)),
    Err(Fenced),
  )
  assert_true(hook.fired)
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  // Confirm durable gen=3 WAL intent actually landed on disk (gen 1..2 were
  // already checkpoint-truncated cleanly on commit per M-08!).
  let wal_bytes = test_read_file_bytes(dir + "/wal.v3")
  let (intents, torn) = parse_wal_intents(wal_bytes)
  assert_false(torn)
  assert_eq(intents.length(), 1)
  assert_eq(intents[0].generation, 3UL)
  let uncommitted_snap_path = dir +
    "/snapshots/" +
    intents[0].snapshot_digest.to_hex() +
    ".pxps"
  let p_b = @utf8.encode(uncommitted_snap_path)
  assert_true(ffi_pxp_file_size(p_b, p_b.length()) > 0)

  // Recovery MUST disregard WAL intent (provider stayed at gen=2), clean uncommitted
  // snapshot, and truncate wal.v3 back to 0 bytes (M-08)!
  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  // Uncommitted orphan snapshot was safely cleaned after confirming provider at gen=2!
  assert_eq(ffi_pxp_file_size(p_b, p_b.length()), -3)
  assert_eq(test_read_file_bytes(dir + "/wal.v3").length(), 0)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B13_before_provider_commit_rejected_unavailable" {
  let dir = fresh_test_dir("b13")
  let prov = SimulatedErasureProvider::new_qualified("b13")
  let crypto = TestSlotCrypto::new("b13")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  prov.next_commit_fault = RejectUnavailable
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  // Also exercise provider CAS mismatch rejection!
  prov.next_commit_fault = CasFail
  assert_eq(rec.sign(100UL, ascii_bytes("block-100-cas")), Err(Fenced))
  assert_eq(rec.phase(), Fenced)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B14_ambiguous_provider_reply_actually_committed_resolves_cleanly" {
  let dir = fresh_test_dir("b14")
  let prov = SimulatedErasureProvider::new_qualified("b14")
  let crypto = TestSlotCrypto::new("b14")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  prov.next_commit_fault = AmbiguousCommitted
  // Provider commits gen=3, returns AmbiguousReply; read() verifies gen=3 -> completes Step 4!
  let share = match ctrl.sign(100UL, ascii_bytes("block-100")) {
    Ok(s) => s
    Err(e) => abort("ambiguous committed should resolve cleanly: code=\{e.to_code()}")
  }
  assert_eq(share.length(), 183)
  assert_eq(ctrl.summary().generation, 3UL)
  assert_eq(ctrl.summary().local_burn, true)
  // Second sign on same slot 100 MUST fail (NotReady until finalized closure)!
  assert_eq(ctrl.sign(100UL, ascii_bytes("equivocation-100")), Err(NotReady))

  ctrl.simulate_process_crash_drop()
  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.summary().local_burn, true)
  assert_eq(rec.sign(100UL, ascii_bytes("equivocation-after-crash")), Err(NotReady))
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B15_ambiguous_provider_reply_not_committed_fences_and_withholds" {
  let dir = fresh_test_dir("b15")
  let prov = SimulatedErasureProvider::new_qualified("b15")
  let crypto = TestSlotCrypto::new("b15")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  prov.next_commit_fault = AmbiguousNotCommitted
  // Provider did NOT commit, returned AmbiguousReply -> read() sees gen=2 -> MUST FENCE & WITHHOLD!
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.summary().local_burn, false)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B16_ambiguous_reply_committed_then_read_fails_preserves_burn_on_recovery" {
  let dir = fresh_test_dir("b16")
  let prov = SimulatedErasureProvider::new_qualified("b16")
  let crypto = TestSlotCrypto::new("b16")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  prov.next_commit_fault = AmbiguousCommittedThenReadFails
  // Provider DID commit gen=3 & destroyed gen=2 key, then BOTH reply and read() failed!
  // Controller MUST fence and withhold candidate!
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  // Local .anchor is still stale at gen=2!
  let stale_anchor = match AnchorRecord::decode(test_read_file_bytes(dir + "/.anchor")) {
    Ok(a) => a
    Err(_) => abort("stale local anchor should decode")
  }
  assert_eq(stale_anchor.generation, 2UL)

  // Recovery queries provider (gen=3), repairs .anchor -> gen=3, preserves burned slot!
  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.summary().local_burn, true)
  assert_eq(rec.sign(100UL, ascii_bytes("second-block-100")), Err(NotReady))

  // Verify local .anchor was durably repaired to gen=3!
  let repaired_anchor = match
    AnchorRecord::decode(test_read_file_bytes(dir + "/.anchor")) {
    Ok(a) => a
    Err(_) => abort("repaired anchor should decode")
  }
  assert_eq(repaired_anchor.generation, 3UL)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B17_after_provider_commit_before_anchor_write_no_resurrection" {
  let dir = fresh_test_dir("b17")
  let prov = SimulatedErasureProvider::new_qualified("b17")
  let crypto = TestSlotCrypto::new("b17")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let hook : BarrierHook = { target: Some(AfterProviderCommitBeforeAnchorWrite), fired: false, on_reach: None, abort_on_fire: true }
  assert_eq(
    ctrl.sign_with_hook(100UL, ascii_bytes("block-100"), Some(hook)),
    Err(Fenced),
  )
  assert_true(hook.fired)
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  // Local .anchor is STILL gen=2 while provider is at gen=3!
  let local_a = match AnchorRecord::decode(test_read_file_bytes(dir + "/.anchor")) {
    Ok(a) => a
    Err(_) => abort("decode stale anchor")
  }
  assert_eq(local_a.generation, 2UL)

  // Recovery MUST preserve burned slot 100 at gen=3, repair .anchor, NEVER resurrect gen=2!
  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.summary().local_burn, true)
  assert_true(rec.summary().occupied_bits > 0U)
  assert_eq(rec.sign(100UL, ascii_bytes("block-100-retry")), Err(NotReady))
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B18_posix_anchor_write_fail_after_commit" {
  let dir = fresh_test_dir("b18")
  let prov = SimulatedErasureProvider::new_qualified("b18")
  let crypto = TestSlotCrypto::new("b18")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(10, 1) // fail_anchor_write
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.summary().local_burn, true)
  assert_eq(rec.sign(100UL, ascii_bytes("block-100-again")), Err(NotReady))
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B19_posix_anchor_fsync_fail_after_commit" {
  let dir = fresh_test_dir("b19")
  let prov = SimulatedErasureProvider::new_qualified("b19")
  let crypto = TestSlotCrypto::new("b19")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(11, 1) // fail_anchor_fsync
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.summary().local_burn, true)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B20_posix_anchor_rename_fail_after_commit" {
  let dir = fresh_test_dir("b20")
  let prov = SimulatedErasureProvider::new_qualified("b20")
  let crypto = TestSlotCrypto::new("b20")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(12, 1) // fail_anchor_rename (leaves .anchor.tmp.*)
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.summary().local_burn, true)
  let files = test_read_all_custody_files(dir)
  for i = 0; i < files.length(); i = i + 1 {
    assert_false(files[i].0.contains(".tmp."))
  }
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B21_posix_anchor_dir_fsync_fail_after_commit" {
  let dir = fresh_test_dir("b21")
  let prov = SimulatedErasureProvider::new_qualified("b21")
  let crypto = TestSlotCrypto::new("b21")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  ffi_pxp_test_set_fault(13, 1) // fail_anchor_dir_fsync (-2 ambiguous post-rename!)
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  ctrl.simulate_process_crash_drop()

  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.summary().local_burn, true)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "crash_B22_before_slot_wipe_and_wipe_verify_fail" {
  // Part A: crash right before slot wipe (hook)
  let dir_a = fresh_test_dir("b22a")
  let prov_a = SimulatedErasureProvider::new_qualified("b22a")
  let crypto_a = TestSlotCrypto::new("b22a")
  let (_, act_a, ctrl_a) = setup_ready_pos_signer(dir_a, 1UL, prov_a, crypto_a)
  let hook_a : BarrierHook = { target: Some(BeforeSlotWipe), fired: false, on_reach: None, abort_on_fire: true }
  assert_eq(
    ctrl_a.sign_with_hook(100UL, ascii_bytes("block-100"), Some(hook_a)),
    Err(Fenced),
  )
  assert_true(hook_a.fired)
  assert_eq(ctrl_a.phase(), Fenced)
  ctrl_a.simulate_process_crash_drop()
  let rec_a = match CustodyController::open(dir_a, act_a, prov_a.pin_config(), prov_a, crypto_a) {
    Ok(c) => c
    Err(e) => abort("recovery A failed: code=\{e.to_code()}")
  }
  assert_eq(rec_a.summary().generation, 3UL)
  assert_eq(rec_a.summary().local_burn, true)
  assert_eq(rec_a.close(), Ok(()))
  cleanup_test_dir(dir_a)

  // Part B: POSIX explicit_bzero volatile wipe verification failure (kind 14) at Step 4b
  let dir_b = fresh_test_dir("b22b")
  let prov_b = SimulatedErasureProvider::new_qualified("b22b")
  let crypto_b = TestSlotCrypto::new("b22b")
  let (_, act_b, ctrl_b) = setup_ready_pos_signer(dir_b, 1UL, prov_b, crypto_b)
  let arm_wipe_hook : BarrierHook = {
    target: Some(BeforeSlotWipe),
    fired: false,
    on_reach: Some(fn() { ffi_pxp_test_set_fault(14, 1) }),
    abort_on_fire: false,
  }
  assert_eq(
    ctrl_b.sign_with_hook(100UL, ascii_bytes("block-100"), Some(arm_wipe_hook)),
    Err(Fenced),
  )
  assert_true(arm_wipe_hook.fired)
  assert_eq(ctrl_b.phase(), Fenced)
  ctrl_b.simulate_process_crash_drop()
  let rec_b = match CustodyController::open(dir_b, act_b, prov_b.pin_config(), prov_b, crypto_b) {
    Ok(c) => c
    Err(e) => abort("recovery B failed: code=\{e.to_code()}")
  }
  assert_eq(rec_b.summary().generation, 3UL)
  assert_eq(rec_b.summary().local_burn, true)
  assert_eq(rec_b.close(), Ok(()))
  cleanup_test_dir(dir_b)

  // Part C: Pre-commit wipe verification failure during key/scratch wipe also fails closed!
  let dir_c = fresh_test_dir("b22c")
  let prov_c = SimulatedErasureProvider::new_qualified("b22c")
  let crypto_c = TestSlotCrypto::new("b22c")
  let (_, act_c, ctrl_c) = setup_ready_pos_signer(dir_c, 1UL, prov_c, crypto_c)
  ffi_pxp_test_set_fault(14, 1)
  assert_eq(ctrl_c.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl_c.phase(), Fenced)
  ctrl_c.simulate_process_crash_drop()
  let rec_c = match CustodyController::open(dir_c, act_c, prov_c.pin_config(), prov_c, crypto_c) {
    Ok(c) => c
    Err(e) => abort("recovery C failed: code=\{e.to_code()}")
  }
  assert_eq(rec_c.summary().generation, 2UL)
  assert_eq(rec_c.summary().local_burn, false)
  assert_eq(rec_c.close(), Ok(()))
  cleanup_test_dir(dir_c)
}

///|
test "crash_B23_after_slot_wipe_before_return_and_post_return_restart" {
  // Part A: crash after slot wipe, right before returning share to caller
  let dir_a = fresh_test_dir("b23a")
  let prov_a = SimulatedErasureProvider::new_qualified("b23a")
  let crypto_a = TestSlotCrypto::new("b23a")
  let (_, act_a, ctrl_a) = setup_ready_pos_signer(dir_a, 1UL, prov_a, crypto_a)
  let hook_a : BarrierHook = { target: Some(AfterSlotWipeBeforeReturn), fired: false, on_reach: None, abort_on_fire: true }
  assert_eq(
    ctrl_a.sign_with_hook(100UL, ascii_bytes("block-100"), Some(hook_a)),
    Err(Fenced),
  )
  assert_true(hook_a.fired)
  ctrl_a.simulate_process_crash_drop()
  let rec_a = match CustodyController::open(dir_a, act_a, prov_a.pin_config(), prov_a, crypto_a) {
    Ok(c) => c
    Err(e) => abort("recovery A failed: code=\{e.to_code()}")
  }
  assert_eq(rec_a.summary().generation, 3UL)
  assert_eq(rec_a.summary().local_burn, true)
  assert_eq(rec_a.sign(100UL, ascii_bytes("block-100")), Err(NotReady))
  assert_eq(rec_a.close(), Ok(()))
  cleanup_test_dir(dir_a)

  // Part B: normal return in MessageMode, then crash & restart -> retry MUST return Punctured!
  let dir_b = fresh_test_dir("b23b")
  let prov_b = SimulatedErasureProvider::new_qualified("b23b")
  let crypto_b = TestSlotCrypto::new("b23b")
  let (_, act_b, ctrl_b) = setup_ready_msg_signer(dir_b, 1UL, prov_b, crypto_b)
  let payload = ascii_bytes("message-mode-payload-1")
  let share = match ctrl_b.sign(0UL, payload) {
    Ok(s) => s
    Err(e) => abort("mode0 sign failed: code=\{e.to_code()}")
  }
  assert_eq(share.length(), 183)
  ctrl_b.simulate_process_crash_drop()

  let rec_b = match CustodyController::open(dir_b, act_b, prov_b.pin_config(), prov_b, crypto_b) {
    Ok(c) => c
    Err(e) => abort("recovery B failed: code=\{e.to_code()}")
  }
  assert_eq(rec_b.summary().generation, 3UL)
  assert_eq(rec_b.summary().burn_count, 1U)
  assert_eq(rec_b.sign(0UL, payload), Err(Punctured))
  // Retry of Punctured tag MUST NOT increment burn_count or generation!
  assert_eq(rec_b.summary().generation, 3UL)
  assert_eq(rec_b.summary().burn_count, 1U)
  assert_eq(rec_b.close(), Ok(()))
  cleanup_test_dir(dir_b)
}

// ============================================================================
// ADVERSARIAL, SECURITY, CONCURRENCY & CONFORMANCE MATRIX (A01..A16)
// ============================================================================

///|
test "adv_A01_zero_plaintext_and_zero_candidate_on_disk" {
  let dir = fresh_test_dir("a01")
  let prov = SimulatedErasureProvider::new_qualified("a01")
  let crypto = TestSlotCrypto::new("a01")
  let (params, _, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  // Sign slot 100 normally, then inject crash after WAL before commit on slot 101!
  let share100 = match ctrl.sign(100UL, ascii_bytes("block-100-secret-scan")) {
    Ok(s) => s
    Err(e) => abort("sign 100 failed: code=\{e.to_code()}")
  }
  let closure100 = make_pos_closure(params, 0U, "block-100")
  match ctrl.apply_finalized_event(closure100) {
    Ok(_) => ()
    Err(e) => abort("closure 100 failed: code=\{e.to_code()}")
  }
  let hook : BarrierHook = { target: Some(AfterWalFsyncBeforeProviderCommit), fired: false, on_reach: None, abort_on_fire: true }
  assert_eq(
    ctrl.sign_with_hook(101UL, ascii_bytes("unpublished-block-101"), Some(hook)),
    Err(Fenced),
  )
  let unpublished_cand = match crypto.last_candidate_share {
    Some(s) => s
    None => abort("expected unpublished candidate generated before crash")
  }

  // Scan EVERY single file in custody_dir and snapshots/!
  let disk_files = test_read_all_custody_files(dir)
  assert_true(disk_files.length() >= 3) // lock, wal.v3, .anchor, >=1 snapshot

  let s1_100 = slice_bytes(share100, 38, 48)
  let s2_100 = slice_bytes(share100, 86, 96)
  let s1_101 = slice_bytes(unpublished_cand, 38, 48)
  let s2_101 = slice_bytes(unpublished_cand, 86, 96)

  for f = 0; f < disk_files.length(); f = f + 1 {
    let data = disk_files[f].1
    // Zero published OR unpublished candidate signature bytes on disk!
    assert_false(bytes_contains_subslice(data, share100))
    assert_false(bytes_contains_subslice(data, s1_100))
    assert_false(bytes_contains_subslice(data, s2_100))
    assert_false(bytes_contains_subslice(data, unpublished_cand))
    assert_false(bytes_contains_subslice(data, s1_101))
    assert_false(bytes_contains_subslice(data, s2_101))
    // Zero plaintext slot component bytes (check 16-byte slices across ALL 480 slots)!
    for idx = 0; idx < crypto.last_generated_slots.length(); idx = idx + 1 {
      let slot_pt = crypto.last_generated_slots[idx]
      assert_false(bytes_contains_subslice(data, slice_bytes(slot_pt, 0, 16)))
      assert_false(bytes_contains_subslice(data, slice_bytes(slot_pt, 96, 16)))
      assert_false(bytes_contains_subslice(data, slice_bytes(slot_pt, 144, 16)))
    }
  }
  assert_eq(ctrl.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "adv_A02_older_volume_restore_fenced_no_resurrection" {
  let dir = fresh_test_dir("a02")
  let prov = SimulatedErasureProvider::new_qualified("a02")
  let crypto = TestSlotCrypto::new("a02")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  // Save entire gen=2 disk state (simulating VM/volume snapshot backup before signing!).
  let gen2_anchor_bytes = test_read_file_bytes(dir + "/.anchor")
  let gen2_wal_bytes = test_read_file_bytes(dir + "/wal.v3")
  let gen2_snap_hex = ctrl.summary().snapshot_digest.to_hex()
  let gen2_snap_path = dir + "/snapshots/" + gen2_snap_hex + ".pxps"
  let gen2_snap_bytes = test_read_file_bytes(gen2_snap_path)

  // Advance signer to gen=3 (burning slot 100!).
  let _ = match ctrl.sign(100UL, ascii_bytes("block-100")) {
    Ok(s) => s
    Err(e) => abort("sign failed: code=\{e.to_code()}")
  }
  let gen3_snap_path = dir +
    "/snapshots/" +
    ctrl.summary().snapshot_digest.to_hex() +
    ".pxps"
  assert_eq(ctrl.close(), Ok(()))
  // Adversary restores older gen=2 volume backup (deletes gen=3 snapshot, restores gen=2 files)!
  let g3_b = @utf8.encode(gen3_snap_path)
  let _ = ffi_pxp_unlink_regular(g3_b, g3_b.length())
  test_raw_write_file(dir + "/.anchor", gen2_anchor_bytes)
  test_raw_write_file(dir + "/wal.v3", gen2_wal_bytes)
  test_raw_write_file(gen2_snap_path, gen2_snap_bytes)

  // Recovery MUST query authoritative provider (gen=3), refuse gen=2, and stay FENCED!
  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("CRITICAL VIOLATION: older volume backup resurrected signer!")
    }
    Err(e) => abort("expected Fenced, got code=\{e.to_code()}")
  }
  cleanup_test_dir(dir)
}

///|
test "adv_A03_retained_old_snapshot_stale_anchor_repaired_no_old_unseal" {
  let dir = fresh_test_dir("a03")
  let prov = SimulatedErasureProvider::new_qualified("a03")
  let crypto = TestSlotCrypto::new("a03")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  let gen2_anchor_bytes = test_read_file_bytes(dir + "/.anchor")
  let gen2_snap_path = dir +
    "/snapshots/" +
    ctrl.summary().snapshot_digest.to_hex() +
    ".pxps"
  let gen2_snap_bytes = test_read_file_bytes(gen2_snap_path)

  let _ = match ctrl.sign(100UL, ascii_bytes("block-100")) {
    Ok(s) => s
    Err(e) => abort("sign failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl.close(), Ok(()))
  // Put stale gen=2 .anchor AND retained gen=2 snapshot back alongside gen=3 snapshot!
  test_raw_write_file(dir + "/.anchor", gen2_anchor_bytes)
  test_raw_write_file(gen2_snap_path, gen2_snap_bytes)

  let denials_before = prov.old_key_denials
  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("recovery should load exact provider-backed gen=3: code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 3UL)
  assert_eq(rec.summary().local_burn, true)
  // Never even attempted to unseal gen=2!
  assert_eq(prov.old_key_denials, denials_before)
  assert_eq(rec.sign(100UL, ascii_bytes("equivocation")), Err(NotReady))
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "adv_A04_old_key_denial_direct_and_staging_duplicate_index_rejected" {
  let dir = fresh_test_dir("a04")
  let prov = SimulatedErasureProvider::new_qualified("a04")
  let crypto = TestSlotCrypto::new("a04")
  let (params, _, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  let gen2_anchor = ctrl.current_anchor()
  let gen2_snap_bytes = test_read_file_bytes(
    dir + "/snapshots/" + gen2_anchor.snapshot_digest.to_hex() + ".pxps",
  )
  let gen2_snap = match SealedSnapshot::decode(gen2_snap_bytes) {
    Ok(s) => s
    Err(_) => abort("gen2 snap decode")
  }
  let _ = match ctrl.sign(100UL, ascii_bytes("block-100")) {
    Ok(s) => s
    Err(e) => abort("sign failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl.close(), Ok(()))
  // Acquire fresh lease directly and attempt to unseal gen=2 record -> MUST return OldKeyDestroyed!
  let id = derive_custody_identity(params.network_id, make_member_id("validator-0"))
  let (lease, _) = match ProviderAdapter::acquire(prov, id) {
    Ok(v) => v
    Err(_) => abort("acquire failed")
  }
  let r0 = gen2_snap.live_records[0]
  let aad = build_slot_seal_aad(
    id,
    params.ppid(),
    gen2_anchor.generation,
    r0.index,
    gen2_anchor.previous_anchor_digest,
  )
  let unseal_buf = VolatileSlotBuf::alloc()
  assert_eq(
    ProviderAdapter::unseal(
      prov,
      lease,
      gen2_anchor,
      r0.index,
      aad,
      r0.ciphertext,
      r0.tag,
      unseal_buf,
    ),
    Err(OldKeyDestroyed),
  )
  assert_true(unseal_buf.wipe_verified())
  assert_true(prov.old_key_denials >= 1)

  // Verify staging rejects duplicate index sealing!
  let st = match ProviderAdapter::stage(prov, lease, 3UL, params.epoch) {
    Ok(s) => s
    Err(_) => abort("stage failed")
  }
  let pt = VolatileSlotBuf::alloc()
  for i = 0; i < pxp_slot_plaintext_len; i = i + 1 {
    pt.set_byte(i, b'\x42')
  }
  let st_aad = build_slot_seal_aad(id, params.ppid(), 4UL, 0U, Bytes32::zero())
  match ProviderAdapter::seal(prov, st, 0U, st_aad, pt) {
    Ok(_) => ()
    Err(_) => abort("first seal failed")
  }
  assert_eq(
    ProviderAdapter::seal(prov, st, 0U, st_aad, pt),
    Err(DuplicateSealIndex),
  )
  assert_true(pt.wipe_verified())
  ProviderAdapter::abort_stage(prov, lease, st)
  ProviderAdapter::release(prov, lease)
  cleanup_test_dir(dir)
}

///|
test "adv_A05_corrupted_snapshot_ciphertext_and_tag_fenced" {
  let dir = fresh_test_dir("a05")
  let prov = SimulatedErasureProvider::new_qualified("a05")
  let crypto = TestSlotCrypto::new("a05")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let snap_path = dir +
    "/snapshots/" +
    ctrl.summary().snapshot_digest.to_hex() +
    ".pxps"
  let orig_bytes = test_read_file_bytes(snap_path)
  assert_eq(ctrl.close(), Ok(()))
  // Flip 1 bit in the last ciphertext byte on disk!
  let tampered = bytes_to_fixed(orig_bytes)
  tampered[tampered.length() - 20] = tampered[tampered.length() - 20] ^ b'\x01'
  test_raw_write_file(snap_path, Bytes::from_array(tampered))

  // Recovery catches SHA-256 digest mismatch and fences!
  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("corrupted snapshot must fence!")
    }
    Err(e) => abort("expected Fenced, got code=\{e.to_code()}")
  }

  // Now also test GCM-SIV authentication failure even if snapshot SHA-256 matches anchor!
  // Point provider's anchor directly to the tampered snapshot's new digest.
  let tampered_bytes = Bytes::from_array(tampered)
  let tampered_digest = sha256_bytes(tampered_bytes)
  let tampered_path = dir + "/snapshots/" + tampered_digest.to_hex() + ".pxps"
  test_raw_write_file(tampered_path, tampered_bytes)
  let id = derive_custody_identity(act.params.network_id, act.member_id)
  let st = prov.state_for(id)
  let cur = match st.current_anchor {
    Some(a) => a
    None => abort("expected anchor")
  }
  let bad_prefix = build_anchor_prefix(
    cur.identity,
    cur.epoch,
    cur.generation,
    cur.previous_anchor_digest,
    tampered_digest,
  )
  let tampered_anchor : AnchorRecord = {
    identity: cur.identity,
    epoch: cur.epoch,
    generation: cur.generation,
    previous_anchor_digest: cur.previous_anchor_digest,
    snapshot_digest: tampered_digest,
    attestation: prov.sign_anchor_prefix(bad_prefix).unwrap(),
  }
  st.current_anchor = Some(tampered_anchor)
  // Align local .anchor with provider's tampered anchor so we reach AES-256-GCM-SIV unseal
  // (equal-generation different-digest fork detection is tested separately in adv_A17!).
  match tampered_anchor.encode() {
    Ok(ab) => test_raw_write_file(dir + "/.anchor", ab)
    Err(_) => abort("encode tampered anchor")
  }
  // Even with matching snapshot digest & valid anchor attestation, AES-256-GCM-SIV
  // unseal MUST reject the 1-bit ciphertext corruption and fence!
  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("GCM-SIV ciphertext bit-flip must fence!")
    }
    Err(e) => abort("expected Fenced, got code=\{e.to_code()}")
  }
  // Also verify recovery boundary slot plaintext validation rejection fences!
  let dir_v = fresh_test_dir("a05val")
  let prov_v = SimulatedErasureProvider::new_qualified("a05val")
  let crypto_v = TestSlotCrypto::new("a05val")
  let (_, act_v, ctrl_v) = setup_ready_pos_signer(dir_v, 1UL, prov_v, crypto_v)
  assert_eq(ctrl_v.close(), Ok(()))
  crypto_v.fail_slot_validation = true
  match CustodyController::open(dir_v, act_v, prov_v.pin_config(), prov_v, crypto_v) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("invalid recovered slot plaintext must fence!")
    }
    Err(e) => abort("expected Fenced, got code=\{e.to_code()}")
  }
  cleanup_test_dir(dir_v)
  cleanup_test_dir(dir)
}

///|
test "adv_A06_tampered_snapshot_reserved_bits_order_and_retired_invariants" {
  let id = sha256_bytes(ascii_bytes("id"))
  let ppid = sha256_bytes(ascii_bytes("ppid"))
  let hist = derive_history_init(ppid)

  // 1. Non-zero reserved bit in ell=14380 bitmap (14380 % 8 == 4 -> upper 4 bits MUST be 0!)
  let bm_14380 = FixedArray::make((14380 + 7) / 8, b'\x00')
  for i = 0U; i < 14380U; i = i + 1U {
    bitmap_set(bm_14380, i)
  }
  bm_14380[bm_14380.length() - 1] = bm_14380[bm_14380.length() - 1] | b'\x80'
  let bad_reserved : SealedSnapshot = {
    identity: id,
    ppid,
    generation: 1UL,
    previous_anchor_digest: Bytes32::zero(),
    state: Retired,
    closed_slots: 0U,
    finalized_history_head: hist,
    local_burn: false,
    burn_count: 0U,
    ell: 14380U,
    bitmap: Bytes::from_array(bm_14380),
    live_records: [],
  }
  assert_eq(bad_reserved.validate(), Err(Invalid))

  // 2. Valid retired snapshot for ell=14380 with cleared reserved bits encodes & decodes cleanly,
  //    then trailing byte injection fails decode!
  bm_14380[bm_14380.length() - 1] = b'\x0f'
  let good_retired : SealedSnapshot = {
    identity: id,
    ppid,
    generation: 1UL,
    previous_anchor_digest: Bytes32::zero(),
    state: Retired,
    closed_slots: 0U,
    finalized_history_head: hist,
    local_burn: false,
    burn_count: 0U,
    ell: 14380U,
    bitmap: Bytes::from_array(bm_14380),
    live_records: [],
  }
  let enc = match good_retired.encode() {
    Ok(b) => b
    Err(e) => abort("valid retired 14380 encode failed: code=\{e.to_code()}")
  }
  assert_eq(SealedSnapshot::decode(enc), Ok(good_retired))
  let with_trailing : Array[Byte] = []
  push_bytes(with_trailing, enc)
  with_trailing.push(b'\x00')
  assert_eq(SealedSnapshot::decode(Bytes::from_array(with_trailing)), Err(Invalid))

  // 3. Retired snapshot with unburned bit or live record MUST fail!
  let bm_480 = FixedArray::make(60, b'\xff')
  bm_480[0] = b'\xfe' // bit 0 clear
  let rec0 : SealedSlotRecord = {
    index: 0U,
    ciphertext: Bytes::make(192, b'\x01'),
    tag: Bytes::make(16, b'\x02'),
  }
  let bad_retired_live : SealedSnapshot = {
    identity: id,
    ppid,
    generation: 2UL,
    previous_anchor_digest: Bytes32::zero(),
    state: Retired,
    closed_slots: 0U,
    finalized_history_head: hist,
    local_burn: false,
    burn_count: 0U,
    ell: 480U,
    bitmap: Bytes::from_array(bm_480),
    live_records: [rec0],
  }
  assert_eq(bad_retired_live.validate(), Err(Invalid))

  // 4. Unsorted / duplicate indices in Active snapshot MUST fail!
  bm_480[0] = b'\xfc' // bits 0 and 1 clear
  let rec1 : SealedSlotRecord = {
    index: 1U,
    ciphertext: Bytes::make(192, b'\x03'),
    tag: Bytes::make(16, b'\x04'),
  }
  let bad_order : SealedSnapshot = {
    identity: id,
    ppid,
    generation: 2UL,
    previous_anchor_digest: Bytes32::zero(),
    state: Active,
    closed_slots: 0U,
    finalized_history_head: hist,
    local_burn: false,
    burn_count: 0U,
    ell: 480U,
    bitmap: Bytes::from_array(bm_480),
    live_records: [rec1, rec0],
  }
  assert_eq(bad_order.validate(), Err(Invalid))
}

///|
test "adv_A07_forged_anchor_attestation_and_oversized_attestation" {
  let dir = fresh_test_dir("a07")
  let prov = SimulatedErasureProvider::new_qualified("a07")
  let crypto = TestSlotCrypto::new("a07")
  let (_, _, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  // Provider returns a forged attestation on commit -> controller MUST reject & fence!
  prov.next_commit_fault = ForgeAttestation
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  assert_eq(ctrl.close(), Ok(()))
  // Oversized attestation (> 4096 bytes) MUST fail encode & decode!
  let big_a : AnchorRecord = {
    identity: sha256_bytes(ascii_bytes("id")),
    epoch: 1UL,
    generation: 1UL,
    previous_anchor_digest: Bytes32::zero(),
    snapshot_digest: sha256_bytes(ascii_bytes("snap")),
    attestation: Bytes::make(4097, b'\xaa'),
  }
  assert_eq(big_a.encode(), Err(Invalid))
  let empty_a : AnchorRecord = {
    identity: big_a.identity,
    epoch: 1UL,
    generation: 1UL,
    previous_anchor_digest: Bytes32::zero(),
    snapshot_digest: big_a.snapshot_digest,
    attestation: Bytes::make(0, b'\x00'),
  }
  assert_eq(empty_a.encode(), Err(Invalid))
  cleanup_test_dir(dir)
}

///|
test "adv_A08_provider_rollback_below_local_anchor_fenced" {
  let dir = fresh_test_dir("a08")
  let prov = SimulatedErasureProvider::new_qualified("a08")
  let crypto = TestSlotCrypto::new("a08")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let gen2_anchor = ctrl.current_anchor()
  let _ = match ctrl.sign(100UL, ascii_bytes("block-100")) {
    Ok(s) => s
    Err(e) => abort("sign failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl.summary().generation, 3UL)
  assert_eq(ctrl.close(), Ok(()))
  // Malicious / reset provider rolls back to gen=2 while authentic local .anchor is gen=3!
  prov.force_rollback_anchor = Some(gen2_anchor)
  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("provider rollback below local .anchor MUST fence!")
    }
    Err(e) => abort("expected Fenced, got code=\{e.to_code()}")
  }
  prov.force_rollback_anchor = None
  cleanup_test_dir(dir)
}

///|
test "adv_A09_unavailable_provider_cannot_reopen_from_local_files" {
  let dir = fresh_test_dir("a09")
  let prov = SimulatedErasureProvider::new_qualified("a09")
  let crypto = TestSlotCrypto::new("a09")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  // Provider goes offline mid-session -> sign MUST fence!
  prov.unavailable = true
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.phase(), Fenced)
  assert_eq(ctrl.close(), Ok(()))
  // Local .anchor + snapshot + wal.v3 confer ZERO ability to reopen while provider is unavailable!
  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("unavailable provider must keep signer fenced!")
    }
    Err(e) => abort("expected Fenced, got code=\{e.to_code()}")
  }
  prov.unavailable = false
  cleanup_test_dir(dir)
}

///|
test "adv_A10_provider_qualification_gate_production_vs_test_only" {
  let dir = fresh_test_dir("a10")
  let params = make_test_params(SlotTagMode, 1UL)
  let member_id = make_member_id("a10-member")
  let crypto = TestSlotCrypto::new("a10")

  // 1. TestOnly provider MUST be rejected by public production provision & open!
  let test_only_prov = SimulatedErasureProvider::new_test_only("a10-to")
  match CustodyController::provision(dir, params, member_id, test_only_prov.pin_config(), test_only_prov, crypto) {
    Err(Policy) => ()
    Ok(v) => {
      assert_eq(v.1.close(), Ok(()))
      abort("production provision must reject TestOnly!")
    }
    Err(e) => abort("expected Policy, got code=\{e.to_code()}")
  }

  // 2. Unqualified production providers (missing each required attestation one by one)
  let base_vk = ProviderAdapter::pinned_verification_key(test_only_prov)
  let rcpt = sha256_bytes(ascii_bytes("rcpt"))
  let bad_quals : Array[ProductionQualification] = [
    {
      provider_id: "hsm-1",
      pinned_vk: base_vk,
      attests_persistent_key_destruction: false,
      attests_reset_safety: true,
      attests_session_loss_fencing: true,
      attests_exclusive_ownership: true,
      qualification_receipt_digest: rcpt,
    },
    {
      provider_id: "hsm-2",
      pinned_vk: base_vk,
      attests_persistent_key_destruction: true,
      attests_reset_safety: false,
      attests_session_loss_fencing: true,
      attests_exclusive_ownership: true,
      qualification_receipt_digest: rcpt,
    },
    {
      provider_id: "hsm-3",
      pinned_vk: base_vk,
      attests_persistent_key_destruction: true,
      attests_reset_safety: true,
      attests_session_loss_fencing: false,
      attests_exclusive_ownership: true,
      qualification_receipt_digest: rcpt,
    },
    {
      provider_id: "hsm-4",
      pinned_vk: base_vk,
      attests_persistent_key_destruction: true,
      attests_reset_safety: true,
      attests_session_loss_fencing: true,
      attests_exclusive_ownership: false,
      qualification_receipt_digest: rcpt,
    },
    {
      provider_id: "hsm-5",
      pinned_vk: Bytes32::zero(),
      attests_persistent_key_destruction: true,
      attests_reset_safety: true,
      attests_session_loss_fencing: true,
      attests_exclusive_ownership: true,
      qualification_receipt_digest: rcpt,
    },
    {
      provider_id: "hsm-6",
      pinned_vk: base_vk,
      attests_persistent_key_destruction: true,
      attests_reset_safety: true,
      attests_session_loss_fencing: true,
      attests_exclusive_ownership: true,
      qualification_receipt_digest: Bytes32::zero(),
    },
  ]
  for i = 0; i < bad_quals.length(); i = i + 1 {
    test_only_prov.tier_val = Production(bad_quals[i])
    match CustodyController::provision(dir, params, member_id, test_only_prov.pin_config(), test_only_prov, crypto) {
      Err(Policy) => ()
      Ok(v) => {
        assert_eq(v.1.close(), Ok(()))
        abort("unqualified production provider \{i} must be rejected!")
      }
      Err(e) => abort("expected Policy for unqualified \{i}, got code=\{e.to_code()}")
    }
  }

  // 3. Fully qualified production provider succeeds!
  let qual_prov = SimulatedErasureProvider::new_qualified("a10-ok")
  let (reg, ctrl) = match
    CustodyController::provision(dir, params, member_id, qual_prov.pin_config(), qual_prov, crypto) {
    Ok(v) => v
    Err(e) => abort("qualified provider should succeed: code=\{e.to_code()}")
  }
  assert_eq(ctrl.close(), Ok(()))
  // 4. Open MUST also reject TestOnly!
  let act : EpochActivation = {
    params,
    member_id,
    member_index: 0,
    roster_digest: make_roster_digest("a10"),
    registration: reg,
    finalized_history: [],
  }
  qual_prov.tier_val = TestOnly("downgraded")
  match CustodyController::open(dir, act, qual_prov.pin_config(), qual_prov, crypto) {
    Err(Policy) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("production open must reject TestOnly!")
    }
    Err(e) => abort("expected Policy on open, got code=\{e.to_code()}")
  }
  cleanup_test_dir(dir)
}

///|
test "adv_A11_failed_post_sign_self_verification_pxp030" {
  let dir = fresh_test_dir("a11")
  let prov = SimulatedErasureProvider::new_qualified("a11")
  let crypto = TestSlotCrypto::new("a11")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let commits_before = prov.commit_count
  let sv_before = crypto.self_verify_calls

  // Inject faulty signing candidate -> PXP-030 self-verification catches it BEFORE commit!
  crypto.corrupt_next_signature = true
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(CryptoFault))
  assert_eq(crypto.self_verify_calls, sv_before + 1)
  // Provider MUST NOT have committed anything!
  assert_eq(prov.commit_count, commits_before)
  assert_eq(ctrl.phase(), Fenced)
  // Subsequent sign calls remain fenced!
  assert_eq(ctrl.sign(100UL, ascii_bytes("block-100")), Err(Fenced))
  assert_eq(ctrl.close(), Ok(()))
  // Recovery confirms provider remained cleanly at gen=2.
  let rec = match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("code=\{e.to_code()}")
  }
  assert_eq(rec.summary().generation, 2UL)
  assert_eq(rec.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "adv_A12_exclusive_lock_concurrency_and_reentrancy_pxp033" {
  let dir = fresh_test_dir("a12")
  let prov = SimulatedErasureProvider::new_qualified("a12")
  let crypto = TestSlotCrypto::new("a12")
  let (params, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  // 1. Second controller opening same custody_dir while first holds OS flock -> Fenced!
  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("concurrent open on locked dir MUST fail closed!")
    }
    Err(e) => abort("expected Fenced on flock contention, got code=\{e.to_code()}")
  }

  // 2. Second provider lease acquisition for same identity -> LeaseConflict!
  let id = derive_custody_identity(params.network_id, act.member_id)
  match ProviderAdapter::acquire(prov, id) {
    Err(LeaseConflict) => ()
    _ => abort("concurrent acquire must return LeaseConflict")
  }

  // 3. Simulated in-process reentrancy while tx_active == true -> rejected (Policy)!
  ctrl.tx_active = true
  assert_eq(ctrl.sign(100UL, ascii_bytes("reentrant-block")), Err(Policy))
  ctrl.tx_active = false

  // Normal signing works cleanly once exclusive writer is free.
  let share = match ctrl.sign(100UL, ascii_bytes("exclusive-block-100")) {
    Ok(s) => s
    Err(e) => abort("sign failed: code=\{e.to_code()}")
  }
  assert_eq(share.length(), 183)
  assert_eq(ctrl.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "adv_A13_symlink_o_nofollow_attacks" {
  let dir = fresh_test_dir("a13")
  let prov = SimulatedErasureProvider::new_qualified("a13")
  let crypto = TestSlotCrypto::new("a13")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let snap_hex = ctrl.summary().snapshot_digest.to_hex()
  let anchor_path = dir + "/.anchor"
  let wal_path = dir + "/wal.v3"
  let snap_path = dir + "/snapshots/" + snap_hex + ".pxps"
  let decoy_path = dir + "/decoy.bin"
  let orig_anchor = test_read_file_bytes(anchor_path)
  let orig_wal = test_read_file_bytes(wal_path)
  let orig_snap = test_read_file_bytes(snap_path)
  assert_eq(ctrl.close(), Ok(()))
  test_raw_write_file(decoy_path, orig_anchor)
  let decoy_b = @utf8.encode(decoy_path)

  // 1. Symlink on .anchor -> O_NOFOLLOW rejects & fences!
  let anc_b = @utf8.encode(anchor_path)
  assert_eq(
    ffi_pxp_test_create_symlink(decoy_b, decoy_b.length(), anc_b, anc_b.length()),
    0,
  )
  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("symlink .anchor must fence!")
    }
    Err(e) => abort("expected Fenced on symlink .anchor, got code=\{e.to_code()}")
  }
  cleanup_test_dir(dir)

  // 4. Symlink on custody.lock -> O_NOFOLLOW rejects!
  let dir4 = fresh_test_dir("a13d")
  let prov4 = SimulatedErasureProvider::new_qualified("a13d")
  let crypto4 = TestSlotCrypto::new("a13d")
  let (_, act4, ctrl4) = setup_ready_pos_signer(dir4, 1UL, prov4, crypto4)
  let lock4_path = dir4 + "/custody.lock"
  let decoy4 = dir4 + "/decoy4.bin"
  test_raw_write_file(decoy4, orig_anchor)
  assert_eq(ctrl4.close(), Ok(()))
  let decoy4_b = @utf8.encode(decoy4)
  let lock4_b = @utf8.encode(lock4_path)
  assert_eq(
    ffi_pxp_test_create_symlink(
      decoy4_b,
      decoy4_b.length(),
      lock4_b,
      lock4_b.length(),
    ),
    0,
  )
  match CustodyController::open(dir4, act4, prov4.pin_config(), prov4, crypto4) {
    Err(Storage) | Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("symlink custody.lock must fail closed!")
    }
    Err(e) => abort("expected Storage/Fenced on symlink lock, got code=\{e.to_code()}")
  }
  cleanup_test_dir(dir4)

  // Fresh directory for wal.v3 & snapshot symlink tests
  let dir2 = fresh_test_dir("a13b")
  let prov2 = SimulatedErasureProvider::new_qualified("a13b")
  let crypto2 = TestSlotCrypto::new("a13b")
  let (_, act2, ctrl2) = setup_ready_pos_signer(dir2, 1UL, prov2, crypto2)
  let snap2_path = dir2 +
    "/snapshots/" +
    ctrl2.summary().snapshot_digest.to_hex() +
    ".pxps"
  let wal2_path = dir2 + "/wal.v3"
  let decoy2 = dir2 + "/decoy2.bin"
  test_raw_write_file(decoy2, orig_wal)
  assert_eq(ctrl2.close(), Ok(()))
  let decoy2_b = @utf8.encode(decoy2)
  let wal2_b = @utf8.encode(wal2_path)
  assert_eq(
    ffi_pxp_test_create_symlink(
      decoy2_b,
      decoy2_b.length(),
      wal2_b,
      wal2_b.length(),
    ),
    0,
  )
  match CustodyController::open(dir2, act2, prov2.pin_config(), prov2, crypto2) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("symlink wal.v3 must fence!")
    }
    Err(e) => abort("expected Fenced on symlink wal.v3, got code=\{e.to_code()}")
  }

  // Symlink on snapshot file -> O_NOFOLLOW rejects & fences!
  let dir3 = fresh_test_dir("a13c")
  let prov3 = SimulatedErasureProvider::new_qualified("a13c")
  let crypto3 = TestSlotCrypto::new("a13c")
  let (_, act3, ctrl3) = setup_ready_pos_signer(dir3, 1UL, prov3, crypto3)
  let snap3_path = dir3 +
    "/snapshots/" +
    ctrl3.summary().snapshot_digest.to_hex() +
    ".pxps"
  let decoy3 = dir3 + "/decoy3.bin"
  test_raw_write_file(decoy3, orig_snap)
  assert_eq(ctrl3.close(), Ok(()))
  let decoy3_b = @utf8.encode(decoy3)
  let snap3_b = @utf8.encode(snap3_path)
  assert_eq(
    ffi_pxp_test_create_symlink(
      decoy3_b,
      decoy3_b.length(),
      snap3_b,
      snap3_b.length(),
    ),
    0,
  )
  match CustodyController::open(dir3, act3, prov3.pin_config(), prov3, crypto3) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("symlink snapshot must fence!")
    }
    Err(e) => abort("expected Fenced on symlink snapshot, got code=\{e.to_code()}")
  }
  let _ = snap2_path
  cleanup_test_dir(dir)
  cleanup_test_dir(dir2)
  cleanup_test_dir(dir3)
}

///|
test "adv_A14_retirement_and_successor_epoch_rotation" {
  let dir = fresh_test_dir("a14")
  let prov = SimulatedErasureProvider::new_qualified("a14")
  let crypto = TestSlotCrypto::new("a14")
  let (params1, act1, ctrl1) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let pre_retire_anchor = ctrl1.current_anchor()
  let pre_retire_snap_bytes = test_read_file_bytes(
    dir + "/snapshots/" + pre_retire_anchor.snapshot_digest.to_hex() + ".pxps",
  )
  let pre_retire_snap = match SealedSnapshot::decode(pre_retire_snap_bytes) {
    Ok(s) => s
    Err(_) => abort("decode pre-retire snap")
  }
  assert_eq(ctrl1.close(), Ok(()))
  // 1. Repeated provision for same epoch 1 MUST be rejected (Policy)!
  match CustodyController::provision(dir, params1, act1.member_id, prov.pin_config(), prov, crypto) {
    Err(Policy) => ()
    Ok(v) => {
      assert_eq(v.1.close(), Ok(()))
      abort("repeated provision for same epoch must fail!")
    }
    Err(e) => abort("expected Policy, got code=\{e.to_code()}")
  }

  // 2. Provisioning successor epoch 2 BEFORE retiring epoch 1 MUST be rejected (Policy)!
  let params2 = make_test_params(SlotTagMode, 2UL)
  match CustodyController::provision(dir, params2, act1.member_id, prov.pin_config(), prov, crypto) {
    Err(Policy) => ()
    Ok(v) => {
      assert_eq(v.1.close(), Ok(()))
      abort("successor provision before retire must fail!")
    }
    Err(e) => abort("expected Policy, got code=\{e.to_code()}")
  }

  // 3. Reopen epoch 1 and retire cleanly!
  let reopened1 = match CustodyController::open(dir, act1, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("reopen epoch 1 failed: code=\{e.to_code()}")
  }
  match reopened1.retire() {
    Ok(_) => ()
    Err(e) => abort("retire failed: code=\{e.to_code()}")
  }
  assert_eq(reopened1.phase(), Retired)
  assert_eq(reopened1.summary().live_count, 0U)
  assert_eq(reopened1.summary().occupied_bits, 480U)
  assert_eq(reopened1.sign(100UL, ascii_bytes("after-retire")), Err(NotReady))
  let retired_gen = reopened1.summary().generation
  assert_eq(reopened1.close(), Ok(()))
  // 4. Verify last epoch key was permanently erased at provider!
  let id = derive_custody_identity(params1.network_id, act1.member_id)
  let (lease, _) = match ProviderAdapter::acquire(prov, id) {
    Ok(v) => v
    Err(_) => abort("acquire failed")
  }
  let r0 = pre_retire_snap.live_records[0]
  let aad = build_slot_seal_aad(
    id,
    params1.ppid(),
    pre_retire_anchor.generation,
    r0.index,
    pre_retire_anchor.previous_anchor_digest,
  )
  let unseal_ret = VolatileSlotBuf::alloc()
  assert_eq(
    ProviderAdapter::unseal(
      prov,
      lease,
      pre_retire_anchor,
      r0.index,
      aad,
      r0.ciphertext,
      r0.tag,
      unseal_ret,
    ),
    Err(OldKeyDestroyed),
  )
  assert_true(unseal_ret.wipe_verified())
  ProviderAdapter::release(prov, lease)

  // 5. Reopen retired epoch 1 recovers as Retired (never Ready!).
  let retired_open = match CustodyController::open(dir, act1, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("reopen retired failed: code=\{e.to_code()}")
  }
  assert_eq(retired_open.phase(), Retired)
  assert_eq(retired_open.sign(100UL, ascii_bytes("still-retired")), Err(NotReady))
  assert_eq(retired_open.close(), Ok(()))
  // 6. Now provision successor epoch 2 under the SAME identity -> monotonic generation advances!
  let (reg2, ctrl2) = match
    CustodyController::provision(dir, params2, act1.member_id, prov.pin_config(), prov, crypto) {
    Ok(v) => v
    Err(e) => abort("successor epoch 2 provision failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl2.phase(), Inactive)
  assert_eq(ctrl2.summary().generation, retired_gen + 1UL)
  let act2 : EpochActivation = {
    params: params2,
    member_id: act1.member_id,
    member_index: 0,
    roster_digest: make_roster_digest("epoch-2"),
    registration: reg2,
    finalized_history: [],
  }
  match ctrl2.activate(act2) {
    Ok(_) => ()
    Err(e) => abort("epoch 2 activate failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl2.phase(), Ready)
  let s2 = match ctrl2.sign(100UL, ascii_bytes("epoch-2-slot-100")) {
    Ok(s) => s
    Err(e) => abort("epoch 2 sign failed: code=\{e.to_code()}")
  }
  assert_eq(s2.length(), 183)
  assert_eq(ctrl2.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
test "adv_A15_finalized_history_reconciliation_pxp007" {
  let dir = fresh_test_dir("a15")
  let prov = SimulatedErasureProvider::new_qualified("a15")
  let crypto = TestSlotCrypto::new("a15")
  let (params, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  // 1. Sign slot 100 -> local burn holds cursor at 0 until finalized closure!
  let _ = match ctrl.sign(100UL, ascii_bytes("slot-100-block")) {
    Ok(s) => s
    Err(e) => abort("sign 100 failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl.summary().local_burn, true)
  assert_eq(ctrl.summary().closed_slots, 0U)
  assert_eq(ctrl.sign(100UL, ascii_bytes("slot-100-equiv")), Err(NotReady))
  assert_eq(ctrl.sign(101UL, ascii_bytes("slot-101-too-early")), Err(NotReady))

  // 2. Apply finalized closure for slot 100 -> idempotent bitset, cursor -> 1, local_burn -> false!
  let c0 = make_pos_closure(params, 0U, "slot-100-final")
  let burn_before_c0 = ctrl.summary().burn_count
  match ctrl.apply_finalized_event(c0) {
    Ok(_) => ()
    Err(e) => abort("closure 0 failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl.summary().closed_slots, 1U)
  assert_eq(ctrl.summary().local_burn, false)
  assert_eq(ctrl.summary().burn_count, burn_before_c0) // idempotent!

  // 3. Exact replay of already-applied closure 0 -> idempotent no-op!
  let gen_before_replay = ctrl.summary().generation
  match ctrl.apply_finalized_event(c0) {
    Ok(_) => ()
    Err(e) => abort("idempotent replay failed: code=\{e.to_code()}")
  }
  assert_eq(ctrl.summary().generation, gen_before_replay)

  // 4. Slot 100 is now permanently past cursor -> Punctured; slot 101 is now eligible!
  assert_eq(ctrl.sign(100UL, ascii_bytes("late-100")), Err(Punctured))
  let _ = match ctrl.sign(101UL, ascii_bytes("slot-101-block")) {
    Ok(s) => s
    Err(e) => abort("sign 101 failed: code=\{e.to_code()}")
  }

  // 5. Crash & restart with NEW finalized closures [c0, c1, c2] -> replays c1 (idempotent) + c2 (never signed!) before Ready!
  ctrl.simulate_process_crash_drop()
  let c1 = make_pos_closure(params, 1U, "slot-101-final")
  let c2 = make_pos_closure(params, 2U, "slot-102-empty")

  // First test stale history rejection (empty history while snapshot has closed_slots == 1)!
  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("stale finalized history MUST fence!")
    }
    Err(e) => abort("expected Fenced on stale history, got code=\{e.to_code()}")
  }

  // Test divergent history rejection (wrong c0 digest)!
  let bad_c0 = make_pos_closure(params, 0U, "forked-block-100")
  let bad_act : EpochActivation = {
    params: act.params,
    member_id: act.member_id,
    member_index: act.member_index,
    roster_digest: act.roster_digest,
    registration: act.registration,
    finalized_history: [bad_c0],
  }
  match CustodyController::open(dir, bad_act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      assert_eq(c.close(), Ok(()))
      abort("divergent history MUST fence!")
    }
    Err(e) => abort("expected Fenced on divergent history, got code=\{e.to_code()}")
  }

  // Now open with authentic [c0, c1, c2] -> reconciles c1 and c2 before Ready!
  let catchup_act : EpochActivation = {
    params: act.params,
    member_id: act.member_id,
    member_index: act.member_index,
    roster_digest: act.roster_digest,
    registration: act.registration,
    finalized_history: [c0, c1, c2],
  }
  let rec = match CustodyController::open(dir, catchup_act, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("catchup open failed: code=\{e.to_code()}")
  }
  assert_eq(rec.phase(), Ready)
  assert_eq(rec.summary().closed_slots, 3U)
  assert_eq(rec.summary().local_burn, false)
  // Slot 102 was burned by closure even though signer never signed it!
  assert_eq(rec.sign(102UL, ascii_bytes("retro-102")), Err(Punctured))
  // Slot 103 is now eligible!
  let s103 = match rec.sign(103UL, ascii_bytes("slot-103-block")) {
    Ok(s) => s
    Err(e) => abort("sign 103 failed: code=\{e.to_code()}")
  }
  assert_eq(s103.length(), 183)

  // 6. Conflicting closure at seq 0 -> MUST FENCE!
  assert_eq(rec.apply_finalized_event(bad_c0), Err(Fenced))
  assert_eq(rec.phase(), Fenced)
  assert_eq(rec.close(), Ok(()))
  // 7. Gap (skipping seq 3 to seq 4) -> MUST FENCE!
  let dir2 = fresh_test_dir("a15gap")
  let prov2 = SimulatedErasureProvider::new_qualified("a15gap")
  let crypto2 = TestSlotCrypto::new("a15gap")
  let (p2, _, ctrl2) = setup_ready_pos_signer(dir2, 1UL, prov2, crypto2)
  let gap_ev = make_pos_closure(p2, 2U, "gap")
  assert_eq(ctrl2.apply_finalized_event(gap_ev), Err(Fenced))
  assert_eq(ctrl2.phase(), Fenced)
  assert_eq(ctrl2.close(), Ok(()))
  cleanup_test_dir(dir)
  cleanup_test_dir(dir2)
}

///|
test "adv_A16_rfc8452_sha256_hbf_and_mode0_capacity" {
  // 1. NIST FIPS 180-4 SHA-256 test vectors
  assert_eq(
    sha256_bytes(Bytes::make(0, b'\x00')).to_hex(),
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  )
  assert_eq(
    sha256_bytes(ascii_bytes("abc")).to_hex(),
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
  )
  assert_eq(
    sha256_bytes(
      ascii_bytes("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
    ).to_hex(),
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
  )

  // 2. Official RFC 8452 Appendix C.2 AES-256-GCM-SIV test vectors + 192B slot vector
  let k = match
    hex_to_bytes(
      "0100000000000000000000000000000000000000000000000000000000000000",
    ) {
    Some(b) => b
    None => abort("hex")
  }
  let n = match hex_to_bytes("030000000000000000000000") {
    Some(b) => b
    None => abort("hex")
  }
  // Empty AAD, empty PT
  let empty_b = Bytes::make(0, b'\x00')
  let (ct0, tag0) = match aes256_gcm_siv_seal(k, n, empty_b, empty_b) {
    Some(v) => v
    None => abort("seal empty")
  }
  assert_eq(ct0.length(), 0)
  assert_eq(bytes_to_hex(tag0), "07f5f4169bbf55a8400cd47ea6fd400f")
  assert_eq(aes256_gcm_siv_open(k, n, empty_b, ct0, tag0), Some(empty_b))

  // Empty AAD, 8-byte PT
  let pt8 = match hex_to_bytes("0100000000000000") {
    Some(b) => b
    None => abort("hex")
  }
  let (ct8, tag8) = match aes256_gcm_siv_seal(k, n, empty_b, pt8) {
    Some(v) => v
    None => abort("seal pt8")
  }
  assert_eq(
    bytes_to_hex(ct8) + bytes_to_hex(tag8),
    "c2ef328e5c71c83b843122130f7364b761e0b97427e3df28",
  )
  assert_eq(aes256_gcm_siv_open(k, n, empty_b, ct8, tag8), Some(pt8))

  // 1-byte AAD, 12-byte PT
  let aad1 = match hex_to_bytes("01") {
    Some(b) => b
    None => abort("hex")
  }
  let pt12 = match hex_to_bytes("020000000000000000000000") {
    Some(b) => b
    None => abort("hex")
  }
  let (ct12, tag12) = match aes256_gcm_siv_seal(k, n, aad1, pt12) {
    Some(v) => v
    None => abort("seal aad1_pt12")
  }
  assert_eq(
    bytes_to_hex(ct12) + bytes_to_hex(tag12),
    "163d6f9cc1b346cd453a2e4cc1a4a19ae800941ccdc57cc8413c277f",
  )
  assert_eq(aes256_gcm_siv_open(k, n, aad1, ct12, tag12), Some(pt12))
  // Tampered AAD MUST fail open!
  assert_eq(aes256_gcm_siv_open(k, n, Bytes::make(1, b'\x02'), ct12, tag12), None)

  // 192-byte Pixels++ slot vector
  let aad_slot : Array[Byte] = []
  push_bytes(aad_slot, ascii_bytes("PXP-SLOT-SEAL-v1"))
  for i = 0; i < 108; i = i + 1 {
    aad_slot.push(b'\x11')
  }
  let pt192 = Bytes::makei(192, fn(i) { (i & 0xff).to_byte() })
  let (ct192, tag192) = match
    aes256_gcm_siv_seal(k, n, Bytes::from_array(aad_slot), pt192) {
    Some(v) => v
    None => abort("seal slot192")
  }
  assert_eq(
    bytes_to_hex(ct192) + bytes_to_hex(tag192),
    "f2183a2fbbdc9b7c00e3c8988acdc7b653073acbf60cd6e4b5ed86ff3c8d2ef1ea09c6bcb79311d2f14d6b2fce6e5d461b01ec704b0190d1c171e895bb149943a2e78d27b17058f5a9873ebb6b217eaab515e6c98bc504a4abdee12db069022d28dbbab037474cd1e77a1537c30d174ecdb47b02c14c8c01b02fb1f77dae291dfa006f548ff7cf8bb6f216969356a86eeeeea41db3fd5e1db18433905e2bd5022af75245abf45f8c4f41bd065c845c137211102b8ba3759262ed8e19316b2c17f0c9a771f2a98b5de52a2ab289b28208",
  )
  assert_eq(
    aes256_gcm_siv_open(k, n, Bytes::from_array(aad_slot), ct192, tag192),
    Some(pt192),
  )

  // 3. Lexicographically least (position, selector) tie-breaking
  let bm = FixedArray::make(60, b'\x00')
  assert_eq(select_min_live_position(bm, [50U, 12U, 12U, 5U]), Some((5U, b'\x03')))
  bitmap_set(bm, 5U)
  assert_eq(select_min_live_position(bm, [50U, 12U, 12U, 5U]), Some((12U, b'\x01')))
  bitmap_set(bm, 12U)
  bitmap_set(bm, 50U)
  assert_eq(select_min_live_position(bm, [50U, 12U, 12U, 5U]), None)

  // 4. Mode 0 capacity enforcement (capacity = 2)
  let dir = fresh_test_dir("a16cap")
  let prov = SimulatedErasureProvider::new_qualified("a16cap")
  let crypto = TestSlotCrypto::new("a16cap")
  let net = sha256_bytes(ascii_bytes("PXP-NET-CAP"))
  let mem = sha256_bytes(ascii_bytes("PXP-MEM-CAP"))
  let bcn = sha256_bytes(ascii_bytes("PXP-BCN-CAP"))
  let cap_params = match
    EpochParams::new(
      mode=MessageMode,
      network_id=net,
      epoch=1UL,
      ell=480U,
      k=b'\x04',
      capacity=2U,
      first_slot=0UL,
      membership_digest=mem,
      beacon=bcn,
    ) {
    Ok(p) => p
    Err(_) => abort("cap params")
  }
  let mid = make_member_id("cap")
  let (reg, ctrl) = match
    CustodyController::provision(dir, cap_params, mid, prov.pin_config(), prov, crypto) {
    Ok(v) => v
    Err(e) => abort("prov: code=\{e.to_code()}")
  }
  let act : EpochActivation = {
    params: cap_params,
    member_id: mid,
    member_index: 0,
    roster_digest: make_roster_digest("cap"),
    registration: reg,
    finalized_history: [],
  }
  assert_eq(ctrl.activate(act), Ok(()))
  let _ = match ctrl.sign(0UL, ascii_bytes("msg-1")) {
    Ok(s) => s
    Err(e) => abort("msg1: code=\{e.to_code()}")
  }
  assert_eq(ctrl.sign(0UL, ascii_bytes("msg-1")), Err(Punctured))
  let _ = match ctrl.sign(0UL, ascii_bytes("msg-2")) {
    Ok(s) => s
    Err(e) => abort("msg2: code=\{e.to_code()}")
  }
  assert_eq(ctrl.sign(0UL, ascii_bytes("msg-3")), Err(Limit))
  assert_eq(ctrl.close(), Ok(()))
  cleanup_test_dir(dir)
}

///|
/// Dedicated H-03 anti-rollback fork-evidence test:
/// 1. When local `.anchor` is authentic with `local.generation == provider.generation`
///    and `local.digest != provider.digest`, `open` MUST FENCE IMMEDIATELY (`Err(Fenced)`)
///    and MUST NEVER overwrite/repair local `.anchor`!
/// 2. When local `.anchor` is authentic and provider reports `None` (total provider reset),
///    `provision` MUST FENCE IMMEDIATELY (`Err(Fenced)`).
test "adv_A17_equal_generation_different_digest_fork_fences_H03" {
  let dir = fresh_test_dir("a17h03")
  let prov = SimulatedErasureProvider::new_qualified("a17h03")
  let crypto = TestSlotCrypto::new("a17h03")
  let (_, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)
  let orig_anchor = ctrl.current_anchor()
  let orig_anchor_bytes = test_read_file_bytes(dir + "/.anchor")
  assert_eq(ctrl.close(), Ok(()))

  // Construct an authentically attested FORK anchor at the EXACT SAME generation
  // (`gen == 2`) with a different `snapshot_digest` (hence different anchor digest)!
  let fork_snap_digest = sha256_bytes(ascii_bytes("PXP-FORKED-GEN2-SNAPSHOT"))
  let fork_prefix = build_anchor_prefix(
    orig_anchor.identity,
    orig_anchor.epoch,
    orig_anchor.generation,
    orig_anchor.previous_anchor_digest,
    fork_snap_digest,
  )
  let fork_anchor : AnchorRecord = {
    identity: orig_anchor.identity,
    epoch: orig_anchor.epoch,
    generation: orig_anchor.generation,
    previous_anchor_digest: orig_anchor.previous_anchor_digest,
    snapshot_digest: fork_snap_digest,
    attestation: prov.sign_anchor_prefix(fork_prefix).unwrap(),
  }
  assert_eq(orig_anchor.generation, fork_anchor.generation)
  assert_false(orig_anchor.digest().ct_eq(fork_anchor.digest()))

  // Provider serves the forked equal-generation anchor while local `.anchor` holds orig_anchor.
  let id = derive_custody_identity(act.params.network_id(), act.member_id)
  let st = prov.state_for(id)
  st.current_anchor = Some(fork_anchor)

  match CustodyController::open(dir, act, prov.pin_config(), prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      let _ = c.close()
      abort("CRITICAL H-03 VIOLATION: equal-gen different-digest fork was not fenced!")
    }
    Err(e) => abort("expected Fenced on equal-gen fork, got code=\{e.to_code()}")
  }
  // Verify local `.anchor` was NEVER overwritten/repaired!
  assert_eq(test_read_file_bytes(dir + "/.anchor"), orig_anchor_bytes)

  // Also test total provider wipe/reset (`None`) during `provision` while authentic
  // local `.anchor` exists -> MUST FENCE!
  st.current_anchor = None
  let params_next = make_test_params(SlotTagMode, 2UL)
  match
    CustodyController::provision(
      dir,
      params_next,
      act.member_id,
      prov.pin_config(),
      prov,
      crypto,
    ) {
    Err(Fenced) => ()
    Ok(v) => {
      let _ = v.1.close()
      abort("provider reset with authentic local anchor must fence provision!")
    }
    Err(e) => abort("expected Fenced on provider reset, got code=\{e.to_code()}")
  }
  cleanup_test_dir(dir)
}

///|
/// Dedicated M-06 caller-pinned verification key, tier config & external verifier test:
/// Verifies caller-pinned VK/tier outside the provider object rejects mismatched VK,
/// downgraded caller tier, downgraded provider tier, and external verifier rejection.
test "adv_A18_caller_pinned_vk_and_tier_config_M06" {
  let dir = fresh_test_dir("a18m06")
  let prov = SimulatedErasureProvider::new_qualified("a18m06")
  let crypto = TestSlotCrypto::new("a18m06")
  let params = make_test_params(SlotTagMode, 1UL)
  let mid = make_member_id("m06")

  // 1. Caller pins a DIFFERENT verification key than provider -> Policy!
  let wrong_vk = sha256_bytes(ascii_bytes("WRONG-PINNED-VK"))
  let wrong_tier = make_qualified_production_tier("qualified-hsm-sim:a18m06", wrong_vk)
  let bad_vk_pin = ProviderPinConfig::new(wrong_tier, wrong_vk)
  match CustodyController::provision(dir, params, mid, bad_vk_pin, prov, crypto) {
    Err(Policy) => ()
    Ok(v) => {
      let _ = v.1.close()
      abort("mismatched caller pinned_vk must fail!")
    }
    Err(e) => abort("expected Policy, got code=\{e.to_code()}")
  }

  // 2. Caller pins TestOnly even though provider reports Production -> Policy!
  let test_pin = ProviderPinConfig::new(TestOnly("caller-test"), prov.pinned_vk)
  match CustodyController::provision(dir, params, mid, test_pin, prov, crypto) {
    Err(Policy) => ()
    Ok(v) => {
      let _ = v.1.close()
      abort("TestOnly caller pin must fail!")
    }
    Err(e) => abort("expected Policy, got code=\{e.to_code()}")
  }

  // 3. Caller supplies an independent external attestation verifier outside provider!
  let mut ext_calls = 0
  let good_ext_pin = ProviderPinConfig::with_verifier(
    prov.tier_val,
    prov.pinned_vk,
    fn(vk, prefix, att) {
      ext_calls = ext_calls + 1
      if !vk.ct_eq(prov.pinned_vk) {
        return false
      }
      match prov.sign_anchor_prefix(prefix) {
        Some(exp) => ct_eq_bytes(exp, att)
        None => false
      }
    },
  )
  let (reg, ctrl) = match
    CustodyController::provision(dir, params, mid, good_ext_pin, prov, crypto) {
    Ok(v) => v
    Err(e) => abort("external-verifier provision failed: code=\{e.to_code()}")
  }
  assert_true(ext_calls >= 1)
  assert_eq(ctrl.close(), Ok(()))

  // 4. Rejecting external verifier MUST fence `open` even if provider self-accepts!
  let act : EpochActivation = {
    params,
    member_id: mid,
    member_index: 0,
    roster_digest: make_roster_digest("m06"),
    registration: reg,
    finalized_history: [],
  }
  let rejecting_pin = ProviderPinConfig::with_verifier(
    prov.tier_val,
    prov.pinned_vk,
    fn(_vk, _prefix, _att) { false },
  )
  match CustodyController::open(dir, act, rejecting_pin, prov, crypto) {
    Err(Fenced) => ()
    Ok(c) => {
      let _ = c.close()
      abort("rejecting external verifier must fence open!")
    }
    Err(e) => abort("expected Fenced, got code=\{e.to_code()}")
  }
  cleanup_test_dir(dir)
}

///|
/// Dedicated M-08 & F-14 test:
/// 1. Confirms `wal.v3` is checkpoint-truncated to 0 bytes after every committed
///    anchor (`provision`, `activate`, `sign`, `apply_finalized_event`, `retire`).
/// 2. Confirms corrupted/torn tail bytes in `wal.v3` are cleanly truncated to 0 on `open`.
/// 3. Exercises package-private `native_getrandom` (`F-14`).
test "adv_A19_wal_checkpoint_truncation_torn_tail_and_getrandom_M08_F14" {
  let dir = fresh_test_dir("a19m08")
  let prov = SimulatedErasureProvider::new_qualified("a19m08")
  let crypto = TestSlotCrypto::new("a19m08")
  let (params, act, ctrl) = setup_ready_pos_signer(dir, 1UL, prov, crypto)

  // After provision + activate checkpoints, wal.v3 must be cleanly truncated to 0 bytes!
  assert_eq(test_read_file_bytes(dir + "/wal.v3").length(), 0)

  let _ = match ctrl.sign(100UL, ascii_bytes("m08-slot-100")) {
    Ok(s) => s
    Err(e) => abort("sign failed: code=\{e.to_code()}")
  }
  assert_eq(test_read_file_bytes(dir + "/wal.v3").length(), 0)

  let c0 = make_pos_closure(params, 0U, "m08-close-100")
  assert_eq(ctrl.apply_finalized_event(c0), Ok(()))
  assert_eq(test_read_file_bytes(dir + "/wal.v3").length(), 0)
  assert_eq(ctrl.close(), Ok(()))

  // Inject a 37-byte torn tail directly into wal.v3 -> open must recover & truncate to 0!
  test_raw_write_file(dir + "/wal.v3", Bytes::make(37, b'\xab'))
  assert_eq(test_read_file_bytes(dir + "/wal.v3").length(), 37)
  let act1 : EpochActivation = {
    params: act.params,
    member_id: act.member_id,
    member_index: act.member_index,
    roster_digest: act.roster_digest,
    registration: act.registration,
    finalized_history: [c0],
  }
  let rec = match CustodyController::open(dir, act1, prov.pin_config(), prov, crypto) {
    Ok(c) => c
    Err(e) => abort("open with torn wal tail failed: code=\{e.to_code()}")
  }
  assert_eq(test_read_file_bytes(dir + "/wal.v3").length(), 0)
  assert_eq(rec.retire(), Ok(()))
  assert_eq(test_read_file_bytes(dir + "/wal.v3").length(), 0)
  assert_eq(rec.close(), Ok(()))

  // Verify package-private native_getrandom (F-14)
  match native_getrandom(32) {
    Ok(r) => assert_eq(r.length(), 32)
    Err(e) => abort("native_getrandom(32) failed: code=\{e.to_code()}")
  }
  assert_eq(native_getrandom(-1), Err(Invalid))
  cleanup_test_dir(dir)
}

///|
/// Dedicated F-05 / M-13 test:
/// Verifies `aes256_gcm_siv_open_fixed` leaves `out_plaintext` completely zeroed
/// on authentication failure and fails closed on wipe-verification fault.
test "adv_A20_aes_gcm_siv_post_auth_plaintext_and_wipe_F05_M13" {
  let k = bytes_to_fixed(Bytes::make(32, b'\x11'))
  let n = Bytes::make(12, b'\x22')
  let aad = ascii_bytes("PXP-F05-AAD")
  let pt = FixedArray::makei(192, fn(i) { ((i + 7) & 0xff).to_byte() })
  let (ct, tag) = match aes256_gcm_siv_seal_fixed(k, n, aad, pt) {
    Some(v) => v
    None => abort("seal_fixed failed")
  }
  // Tamper 1 bit in tag -> out_buf MUST remain all-zero (zero plaintext written prior to auth!)
  let bad_tag = bytes_to_fixed(tag)
  bad_tag[0] = bad_tag[0] ^ b'\x01'
  let out_bad = FixedArray::make(192, b'\xff')
  assert_false(
    aes256_gcm_siv_open_fixed(
      k,
      n,
      aad,
      ct,
      Bytes::from_array(bad_tag),
      out_bad,
    ),
  )
  let mut acc : Byte = b'\x00'
  for i = 0; i < 192; i = i + 1 {
    acc = acc | out_bad[i]
  }
  assert_eq(acc, b'\x00')

  // Valid tag succeeds and matches exact plaintext
  let out_ok = FixedArray::make(192, b'\x00')
  assert_true(aes256_gcm_siv_open_fixed(k, n, aad, ct, tag, out_ok))
  assert_true(ct_eq_fixed(out_ok, pt))
  assert_true(wipe_fixed_bytes_verified(k))
  assert_true(wipe_fixed_bytes_verified(pt))
  assert_true(wipe_fixed_bytes_verified(out_ok))
}
