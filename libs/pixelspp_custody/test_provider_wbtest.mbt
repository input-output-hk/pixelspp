// Test-only external erasure provider and deterministic guarded-arena slot
// crypto mock executor (`F-02`: strictly compiled ONLY in native whitebox test
// builds; completely absent from production library objects and pkg.generated.mbti).

///|
extern "c" fn ffi_pxp_getpid() -> Int32 = "pxp_posix_getpid"

///|
extern "c" fn ffi_pxp_test_reset_faults() -> Unit = "pxp_posix_test_reset_faults"

///|
extern "c" fn ffi_pxp_test_set_fault(fault_kind : Int32, count : Int32) -> Unit = "pxp_posix_test_set_fault"

///|
#borrow(target, linkp)
extern "c" fn ffi_pxp_test_create_symlink(
  target : Bytes,
  target_len : Int32,
  linkp : Bytes,
  link_len : Int32,
) -> Int32 = "pxp_posix_test_create_symlink"

///|
#borrow(path, data)
extern "c" fn ffi_pxp_test_raw_write(
  path : Bytes,
  path_len : Int32,
  data : Bytes,
  data_len : Int32,
) -> Int32 = "pxp_posix_test_raw_write"

///|
#borrow(dir_path, out_buf)
extern "c" fn ffi_pxp_test_list_dir(
  dir_path : Bytes,
  dir_len : Int32,
  out_buf : FixedArray[Byte],
  cap : Int32,
) -> Int32 = "pxp_posix_test_list_dir"

///|
#borrow(dir_path)
extern "c" fn ffi_pxp_test_cleanup_dir(
  dir_path : Bytes,
  dir_len : Int32,
) -> Int32 = "pxp_posix_test_cleanup_dir"

///|
fn push_u16_be(dst : Array[Byte], v : UInt16) -> Unit {
  let x = v.to_int()
  dst.push(((x >> 8) & 0xff).to_byte())
  dst.push((x & 0xff).to_byte())
}

///|
enum SimCommitFault {
  NoFault
  RejectUnavailable
  AmbiguousCommitted
  AmbiguousNotCommitted
  AmbiguousCommittedThenReadFails
  ForgeAttestation
  CasFail
}

///|
struct SimStage {
  handle : ProviderStagingHandle
  stage_key : FixedArray[Byte]
  sealed_indices : Map[UInt32, Bool]
}

///|
struct SimIdentityState {
  mut active_lease : ProviderLease?
  mut current_anchor : AnchorRecord?
  mut active_key : FixedArray[Byte]?
  mut active_stage : SimStage?
}

///|
struct SimulatedErasureProvider {
  mut tier_val : ProviderTier
  attest_key : Bytes
  pinned_vk : Bytes32
  mut next_lease_id : UInt64
  mut next_staging_id : UInt64
  mut key_counter : UInt64
  states : Map[String, SimIdentityState]
  mut unavailable : Bool
  mut next_commit_fault : SimCommitFault
  mut fail_next_read : Bool
  mut force_rollback_anchor : AnchorRecord?
  mut old_key_denials : Int
  mut commit_count : Int
  mut unseal_count : Int
  mut stage_abort_count : Int
}

///|
fn make_qualified_production_tier(
  provider_id : String,
  pinned_vk : Bytes32,
) -> ProviderTier {
  Production({
    provider_id,
    pinned_vk,
    attests_persistent_key_destruction: true,
    attests_reset_safety: true,
    attests_session_loss_fencing: true,
    attests_exclusive_ownership: true,
    qualification_receipt_digest: sha256_bytes(
      ascii_bytes("PXP-QUAL-RECEIPT:" + provider_id),
    ),
  })
}

///|
fn SimulatedErasureProvider::new_test_only(
  seed_label : String,
) -> SimulatedErasureProvider {
  let attest_key = sha256_bytes(ascii_bytes("PXP-SIM-ATTEST:" + seed_label)).to_bytes()
  let pinned_vk = sha256_bytes(ascii_bytes("PXP-SIM-VK:" + seed_label))
  {
    tier_val: TestOnly("sim-test-only:" + seed_label),
    attest_key,
    pinned_vk,
    next_lease_id: 1UL,
    next_staging_id: 1UL,
    key_counter: 1UL,
    states: {},
    unavailable: false,
    next_commit_fault: NoFault,
    fail_next_read: false,
    force_rollback_anchor: None,
    old_key_denials: 0,
    commit_count: 0,
    unseal_count: 0,
    stage_abort_count: 0,
  }
}

///|
fn SimulatedErasureProvider::new_qualified(
  seed_label : String,
) -> SimulatedErasureProvider {
  let p = SimulatedErasureProvider::new_test_only(seed_label)
  p.tier_val = make_qualified_production_tier(
    "qualified-hsm-sim:" + seed_label,
    p.pinned_vk,
  )
  p
}

///|
/// Caller-pinned configuration matching this simulated provider (`M-06`).
fn SimulatedErasureProvider::pin_config(
  self : SimulatedErasureProvider,
) -> ProviderPinConfig {
  ProviderPinConfig::new(self.tier_val, self.pinned_vk)
}

///|
fn SimulatedErasureProvider::state_for(
  self : SimulatedErasureProvider,
  identity : Bytes32,
) -> SimIdentityState {
  let k = identity.to_hex()
  match self.states.get(k) {
    Some(st) => st
    None => {
      let st : SimIdentityState = {
        active_lease: None,
        current_anchor: None,
        active_key: None,
        active_stage: None,
      }
      self.states.set(k, st)
      st
    }
  }
}

///|
fn SimulatedErasureProvider::derive_stage_key(
  self : SimulatedErasureProvider,
  identity : Bytes32,
  gen : UInt64,
) -> FixedArray[Byte] {
  self.key_counter = self.key_counter + 1UL
  let buf : Array[Byte] = []
  push_bytes(buf, ascii_bytes("PXP-SIM-GENKEY-v1"))
  push_bytes(buf, self.attest_key)
  push_bytes(buf, identity.to_bytes())
  push_u64_be(buf, gen)
  push_u64_be(buf, self.key_counter)
  bytes_to_fixed(sha256_bytes(Bytes::from_array(buf)).to_bytes())
}

///|
fn SimulatedErasureProvider::sign_anchor_prefix(
  self : SimulatedErasureProvider,
  prefix : Bytes,
) -> Bytes? {
  match hmac_sha256(self.attest_key, prefix) {
    Some(d) => Some(d.to_bytes())
    None => None
  }
}

///|
fn SimulatedErasureProvider::check_lease(
  self : SimulatedErasureProvider,
  lease : ProviderLease,
) -> SimIdentityState? {
  let st = self.state_for(lease.identity())
  match st.active_lease {
    Some(cur) =>
      if cur.lease_id() == lease.lease_id() &&
        cur.identity().ct_eq(lease.identity()) {
        Some(st)
      } else {
        None
      }
    None => None
  }
}

///|
impl ProviderAdapter for SimulatedErasureProvider with tier(self) {
  self.tier_val
}

///|
impl ProviderAdapter for SimulatedErasureProvider with pinned_verification_key(
  self,
) {
  self.pinned_vk
}

///|
impl ProviderAdapter for SimulatedErasureProvider with verify_attestation(
  self,
  pinned_vk,
  anchor_prefix,
  attestation,
) {
  if !pinned_vk.ct_eq(self.pinned_vk) {
    return false
  }
  if anchor_prefix.length() != pxp_anchor_prefix_len ||
    attestation.length() != 32 {
    return false
  }
  match self.sign_anchor_prefix(anchor_prefix) {
    Some(expected) => ct_eq_bytes(expected, attestation)
    None => false
  }
}

///|
impl ProviderAdapter for SimulatedErasureProvider with acquire(self, identity) {
  if self.unavailable {
    return Err(Unavailable)
  }
  let st = self.state_for(identity)
  match st.active_lease {
    Some(_) => return Err(LeaseConflict)
    None => ()
  }
  let lid = self.next_lease_id
  self.next_lease_id = self.next_lease_id + 1UL
  let lease = ProviderLease::issue(lid, identity, 1UL)
  st.active_lease = Some(lease)
  let reported_anchor = match self.force_rollback_anchor {
    Some(rb) => Some(rb)
    None => st.current_anchor
  }
  Ok((lease, reported_anchor))
}

///|
fn zero_sim_key(k : FixedArray[Byte]) -> Unit {
  if !wipe_fixed_bytes_verified(k) {
    for i = 0; i < k.length(); i = i + 1 {
      k[i] = b'\x00'
    }
  }
}

///|
impl ProviderAdapter for SimulatedErasureProvider with release(self, lease) {
  match self.check_lease(lease) {
    Some(st) => {
      match st.active_stage {
        Some(sg) => {
          zero_sim_key(sg.stage_key)
          st.active_stage = None
        }
        None => ()
      }
      st.active_lease = None
    }
    None => ()
  }
}

///|
impl ProviderAdapter for SimulatedErasureProvider with stage(
  self,
  lease,
  old_generation,
  epoch,
) {
  if self.unavailable {
    return Err(Unavailable)
  }
  let st = match self.check_lease(lease) {
    Some(s) => s
    None => return Err(LeaseLost)
  }
  let cur_gen = match st.current_anchor {
    Some(a) => a.generation
    None => 0UL
  }
  if old_generation != cur_gen {
    return Err(CasMismatch)
  }
  if old_generation == 0xffff_ffff_ffff_ffffUL {
    return Err(GenerationOverflow)
  }
  match st.active_stage {
    Some(prev_sg) => {
      zero_sim_key(prev_sg.stage_key)
      st.active_stage = None
    }
    None => ()
  }
  let next_gen = old_generation + 1UL
  let sid = self.next_staging_id
  self.next_staging_id = self.next_staging_id + 1UL
  let handle = ProviderStagingHandle::issue(
    sid,
    lease.lease_id(),
    lease.identity(),
    next_gen,
    epoch,
  )
  let sk = self.derive_stage_key(lease.identity(), next_gen)
  st.active_stage = Some({ handle, stage_key: sk, sealed_indices: {} })
  Ok(handle)
}

///|
impl ProviderAdapter for SimulatedErasureProvider with abort_stage(
  self,
  lease,
  staging,
) {
  match self.check_lease(lease) {
    Some(st) =>
      match st.active_stage {
        Some(sg) =>
          if sg.handle.staging_id() == staging.staging_id() {
            zero_sim_key(sg.stage_key)
            st.active_stage = None
            self.stage_abort_count = self.stage_abort_count + 1
          }
        None => ()
      }
    None => ()
  }
}

///|
impl ProviderAdapter for SimulatedErasureProvider with seal(
  self,
  staging,
  index,
  aad,
  plaintext_buf,
) {
  if self.unavailable {
    return Err(Unavailable)
  }
  if plaintext_buf.length() != pxp_slot_plaintext_len || aad.length() != 124 {
    return Err(InvalidRequest)
  }
  let st = self.state_for(staging.identity())
  let sg = match st.active_stage {
    Some(s) =>
      if s.handle.staging_id() == staging.staging_id() &&
        s.handle.lease_id() == staging.lease_id() {
        s
      } else {
        return Err(LeaseLost)
      }
    None => return Err(LeaseLost)
  }
  if sg.sealed_indices.contains(index) {
    return Err(DuplicateSealIndex)
  }
  sg.sealed_indices.set(index, true)
  let nonce = build_slot_seal_nonce(index)
  match
    aes256_gcm_siv_seal_fixed(sg.stage_key, nonce, aad, plaintext_buf.buf) {
    Some((ct, tag)) => Ok((ct, tag))
    None => Err(InvalidRequest)
  }
}

///|
impl ProviderAdapter for SimulatedErasureProvider with unseal(
  self,
  lease,
  anchor,
  index,
  aad,
  ciphertext_192,
  tag_16,
  out_buf,
) {
  if self.unavailable {
    return Err(Unavailable)
  }
  if ciphertext_192.length() != pxp_slot_plaintext_len ||
    out_buf.length() != pxp_slot_plaintext_len {
    return Err(InvalidRequest)
  }
  let st = match self.check_lease(lease) {
    Some(s) => s
    None => return Err(LeaseLost)
  }
  let cur_anchor = match st.current_anchor {
    Some(a) => a
    None => {
      self.old_key_denials = self.old_key_denials + 1
      return Err(OldKeyDestroyed)
    }
  }
  if anchor.generation != cur_anchor.generation ||
    !anchor.snapshot_digest.ct_eq(cur_anchor.snapshot_digest) ||
    !anchor.digest().ct_eq(cur_anchor.digest()) {
    self.old_key_denials = self.old_key_denials + 1
    return Err(OldKeyDestroyed)
  }
  let key = match st.active_key {
    Some(k) => k
    None => {
      self.old_key_denials = self.old_key_denials + 1
      return Err(OldKeyDestroyed)
    }
  }
  self.unseal_count = self.unseal_count + 1
  let nonce = build_slot_seal_nonce(index)
  if aes256_gcm_siv_open_fixed(
      key,
      nonce,
      aad,
      ciphertext_192,
      tag_16,
      out_buf.buf,
    ) {
    Ok(())
  } else {
    Err(AuthFailed)
  }
}

///|
fn SimulatedErasureProvider::do_commit_internal(
  self : SimulatedErasureProvider,
  lease : ProviderLease,
  staging : ProviderStagingHandle,
  previous_anchor_digest : Bytes32,
  new_anchor_prefix : Bytes,
  is_retire : Bool,
) -> Result[AnchorRecord, ProviderError] {
  if self.unavailable {
    return Err(Unavailable)
  }
  let fault = self.next_commit_fault
  self.next_commit_fault = NoFault
  match fault {
    RejectUnavailable => return Err(Unavailable)
    AmbiguousNotCommitted => return Err(AmbiguousReply)
    CasFail => return Err(CasMismatch)
    _ => ()
  }
  let st = match self.check_lease(lease) {
    Some(s) => s
    None => return Err(LeaseLost)
  }
  let sg = match st.active_stage {
    Some(s) =>
      if s.handle.staging_id() == staging.staging_id() &&
        s.handle.lease_id() == staging.lease_id() {
        s
      } else {
        return Err(LeaseLost)
      }
    None => return Err(LeaseLost)
  }
  if new_anchor_prefix.length() != pxp_anchor_prefix_len {
    return Err(InvalidRequest)
  }
  let (expected_prev, expected_gen) = match st.current_anchor {
    None => (Bytes32::zero(), 1UL)
    Some(cur) => (cur.digest(), cur.generation + 1UL)
  }
  if !previous_anchor_digest.ct_eq(expected_prev) ||
    sg.handle.generation() != expected_gen {
    return Err(CasMismatch)
  }
  let pfx_identity = match
    Bytes32::from_bytes(slice_bytes(new_anchor_prefix, 8, 32)) {
    Some(v) => v
    None => return Err(InvalidRequest)
  }
  let pfx_epoch = read_u64_be(new_anchor_prefix, 40)
  let pfx_gen = read_u64_be(new_anchor_prefix, 48)
  let pfx_prev = match
    Bytes32::from_bytes(slice_bytes(new_anchor_prefix, 56, 32)) {
    Some(v) => v
    None => return Err(InvalidRequest)
  }
  let pfx_snap = match
    Bytes32::from_bytes(slice_bytes(new_anchor_prefix, 88, 32)) {
    Some(v) => v
    None => return Err(InvalidRequest)
  }
  if !pfx_identity.ct_eq(lease.identity()) ||
    pfx_gen != expected_gen ||
    !pfx_prev.ct_eq(expected_prev) {
    return Err(CasMismatch)
  }

  let att = match fault {
    ForgeAttestation => Bytes::make(32, b'\xde')
    _ =>
      match self.sign_anchor_prefix(new_anchor_prefix) {
        Some(a) => a
        None => return Err(AuthFailed)
      }
  }
  let new_anchor : AnchorRecord = {
    identity: pfx_identity,
    epoch: pfx_epoch,
    generation: pfx_gen,
    previous_anchor_digest: pfx_prev,
    snapshot_digest: pfx_snap,
    attestation: att,
  }

  match st.active_key {
    Some(old_k) => {
      zero_sim_key(old_k)
      st.active_key = None
    }
    None => ()
  }
  if is_retire {
    zero_sim_key(sg.stage_key)
    st.active_key = None
  } else {
    st.active_key = Some(sg.stage_key)
  }
  st.active_stage = None
  st.current_anchor = Some(new_anchor)
  self.commit_count = self.commit_count + 1

  match fault {
    AmbiguousCommitted => Err(AmbiguousReply)
    AmbiguousCommittedThenReadFails => {
      self.fail_next_read = true
      Err(AmbiguousReply)
    }
    _ => Ok(new_anchor)
  }
}

///|
impl ProviderAdapter for SimulatedErasureProvider with commit(
  self,
  lease,
  staging,
  previous_anchor_digest,
  new_anchor_prefix,
) {
  self.do_commit_internal(
    lease, staging, previous_anchor_digest, new_anchor_prefix, false,
  )
}

///|
impl ProviderAdapter for SimulatedErasureProvider with retire(
  self,
  lease,
  staging,
  previous_anchor_digest,
  new_anchor_prefix,
) {
  self.do_commit_internal(
    lease, staging, previous_anchor_digest, new_anchor_prefix, true,
  )
}

///|
impl ProviderAdapter for SimulatedErasureProvider with read(self, lease) {
  if self.unavailable {
    return Err(Unavailable)
  }
  if self.fail_next_read {
    self.fail_next_read = false
    return Err(Unavailable)
  }
  let st = match self.check_lease(lease) {
    Some(s) => s
    None => return Err(LeaseLost)
  }
  match self.force_rollback_anchor {
    Some(rb) => Ok(Some(rb))
    None => Ok(st.current_anchor)
  }
}

// ============================================================================
// Test-Only Guarded-Arena Mock SlotCryptoExecutor (`F-02`: strictly `_wbtest.mbt`)
// Stores live 192-byte slots inside `FixedArray[Byte]` arenas wiped via
// `pxp_posix_wipe_bytes` (zero production exposure; matches guarded C11 contract).
// ============================================================================

///|
struct TestSlotCrypto {
  master_seed : Bytes32
  mut next_arena_id : UInt64
  arenas : Map[UInt64, Array[FixedArray[Byte]?]]
  mut corrupt_next_signature : Bool
  mut fail_next_entropy : Bool
  mut fail_slot_validation : Bool
  mut self_verify_calls : Int
  mut last_generated_slots : Array[Bytes]
  mut last_candidate_share : Bytes?
}

///|
fn TestSlotCrypto::new(label : String) -> TestSlotCrypto {
  {
    master_seed: sha256_bytes(ascii_bytes("PXP-TEST-CRYPTO:" + label)),
    next_arena_id: 1UL,
    arenas: {},
    corrupt_next_signature: false,
    fail_next_entropy: false,
    fail_slot_validation: false,
    self_verify_calls: 0,
    last_generated_slots: [],
    last_candidate_share: None,
  }
}

///|
fn derive_test_pk_and_pop(
  master_seed : Bytes32,
  ppid : Bytes32,
) -> RegistrationRecord {
  let out : Array[Byte] = Array(capacity=144)
  for blk = 0U; blk < 5U; blk = blk + 1U {
    let inp : Array[Byte] = []
    push_bytes(inp, ascii_bytes("PXP-TEST-REG"))
    push_bytes(inp, master_seed.to_bytes())
    push_bytes(inp, ppid.to_bytes())
    push_u32_be(inp, blk)
    let h = sha256_bytes(Bytes::from_array(inp)).to_bytes()
    for i = 0; i < 32 && out.length() < 144; i = i + 1 {
      out.push(h[i])
    }
  }
  match RegistrationRecord::from_bytes(Bytes::from_array(out)) {
    Some(r) => r
    None => abort("registration must be 144 bytes")
  }
}

///|
fn fill_test_slot_triple(
  master_seed : Bytes32,
  ppid : Bytes32,
  pk_bytes : Bytes,
  idx : UInt32,
) -> FixedArray[Byte] {
  let out = FixedArray::make(pxp_slot_plaintext_len, b'\x00')
  out[0] = b'S'
  out[1] = b'L'
  out[2] = b'T'
  out[3] = b'P'
  out[4] = ((idx >> 24) & 0xffU).to_byte()
  out[5] = ((idx >> 16) & 0xffU).to_byte()
  out[6] = ((idx >> 8) & 0xffU).to_byte()
  out[7] = (idx & 0xffU).to_byte()
  let mut pos = 8
  for blk = 0U; blk < 6U; blk = blk + 1U {
    let inp : Array[Byte] = []
    push_bytes(inp, ascii_bytes("PXP-TEST-SLOT-SECRET"))
    push_bytes(inp, master_seed.to_bytes())
    push_bytes(inp, ppid.to_bytes())
    push_bytes(inp, pk_bytes)
    push_u32_be(inp, idx)
    push_u32_be(inp, blk)
    let h = sha256_bytes(Bytes::from_array(inp)).to_bytes()
    for i = 0; i < 32 && pos < pxp_slot_plaintext_len; i = i + 1 {
      out[pos] = h[i]
      pos = pos + 1
    }
  }
  out
}

///|
fn compute_test_share_components(
  ppid : Bytes32,
  roster_digest : Bytes32,
  member_index : UInt16,
  reg : RegistrationRecord,
  selector : Byte,
  framed_message : Bytes,
) -> (Bytes, Bytes) {
  let s1 : Array[Byte] = Array(capacity=48)
  let s2 : Array[Byte] = Array(capacity=96)
  for blk = 0U; blk < 5U; blk = blk + 1U {
    let inp : Array[Byte] = []
    push_bytes(inp, ascii_bytes("PXP-TEST-SHARE-SIG"))
    push_bytes(inp, ppid.to_bytes())
    push_bytes(inp, roster_digest.to_bytes())
    push_u16_be(inp, member_index)
    push_bytes(inp, reg.pk_bytes())
    inp.push(selector)
    push_bytes(inp, framed_message)
    push_u32_be(inp, blk)
    let h = sha256_bytes(Bytes::from_array(inp)).to_bytes()
    for i = 0; i < 32; i = i + 1 {
      if s1.length() < 48 {
        s1.push(h[i])
      } else if s2.length() < 96 {
        s2.push(h[i])
      }
    }
  }
  (Bytes::from_array(s1), Bytes::from_array(s2))
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with generate_epoch_arena(
  self,
  params,
) {
  if self.fail_next_entropy {
    self.fail_next_entropy = false
    return Err(Entropy)
  }
  let ppid = params.ppid()
  let reg = derive_test_pk_and_pop(self.master_seed, ppid)
  let ell_int = params.ell().reinterpret_as_int()
  let arena_slots : Array[FixedArray[Byte]?] = Array(capacity=ell_int)
  let needles : Array[Bytes] = Array(capacity=ell_int)
  for i = 0; i < ell_int; i = i + 1 {
    let fixed_slot = fill_test_slot_triple(
      self.master_seed,
      ppid,
      reg.pk_bytes(),
      i.reinterpret_as_uint(),
    )
    // Test-only copy strictly inside _wbtest.mbt for adv_A01 full-disk leak scan
    needles.push(Bytes::from_array(fixed_slot))
    arena_slots.push(Some(fixed_slot))
  }
  let aid = self.next_arena_id
  self.next_arena_id = self.next_arena_id + 1UL
  self.arenas.set(aid, arena_slots)
  self.last_generated_slots = needles
  Ok((reg, SlotArenaHandle::new(aid, ppid, params.ell())))
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with create_recovery_arena(
  self,
  params,
) {
  let ell_int = params.ell().reinterpret_as_int()
  let arena_slots : Array[FixedArray[Byte]?] = Array::make(ell_int, None)
  let aid = self.next_arena_id
  self.next_arena_id = self.next_arena_id + 1UL
  self.arenas.set(aid, arena_slots)
  Ok(SlotArenaHandle::new(aid, params.ppid(), params.ell()))
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with load_slot_verified(
  self,
  arena,
  _params,
  slot_index,
  slot_buf,
) {
  if self.fail_slot_validation {
    return Err(CryptoFault)
  }
  if slot_buf.length() != pxp_slot_plaintext_len {
    return Err(CryptoFault)
  }
  let b = slot_buf.buf
  let wire_idx = (b[4].to_uint() << 24) |
    (b[5].to_uint() << 16) |
    (b[6].to_uint() << 8) |
    b[7].to_uint()
  if b[0] != b'S' ||
    b[1] != b'L' ||
    b[2] != b'T' ||
    b[3] != b'P' ||
    wire_idx != slot_index {
    return Err(CryptoFault)
  }
  let slots = match self.arenas.get(arena.arena_id()) {
    Some(s) => s
    None => return Err(Fenced)
  }
  let idx_i = slot_index.reinterpret_as_int()
  if idx_i < 0 || idx_i >= slots.length() {
    return Err(Invalid)
  }
  let copy = FixedArray::makei(pxp_slot_plaintext_len, fn(i) { b[i] })
  slots[idx_i] = Some(copy)
  Ok(())
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with export_slot_for_seal(
  self,
  arena,
  slot_index,
  out_buf,
) {
  if out_buf.length() != pxp_slot_plaintext_len {
    return Err(Invalid)
  }
  let slots = match self.arenas.get(arena.arena_id()) {
    Some(s) => s
    None => return Err(Fenced)
  }
  let idx_i = slot_index.reinterpret_as_int()
  if idx_i < 0 || idx_i >= slots.length() {
    return Err(Invalid)
  }
  match slots[idx_i] {
    Some(src) => {
      for i = 0; i < pxp_slot_plaintext_len; i = i + 1 {
        out_buf.buf[i] = src[i]
      }
      Ok(())
    }
    None => Err(Fenced)
  }
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with registration_matches_arena(
  self,
  arena,
  params,
  reg,
  live_indices,
) {
  let ppid = params.ppid()
  let expected_reg = derive_test_pk_and_pop(self.master_seed, ppid)
  if reg != expected_reg {
    return false
  }
  let slots = match self.arenas.get(arena.arena_id()) {
    Some(s) => s
    None => return false
  }
  for i = 0; i < live_indices.length(); i = i + 1 {
    let idx = live_indices[i]
    let idx_i = idx.reinterpret_as_int()
    if idx_i < 0 || idx_i >= slots.length() {
      return false
    }
    match slots[idx_i] {
      None => return false
      Some(actual) => {
        let expected = fill_test_slot_triple(
          self.master_seed,
          ppid,
          reg.pk_bytes(),
          idx,
        )
        let ok = ct_eq_fixed(actual, expected)
        if !wipe_fixed_bytes_verified(expected) || !ok {
          return false
        }
      }
    }
  }
  true
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with sign_candidate(
  self,
  arena,
  params,
  roster_digest,
  member_index,
  reg,
  slot_index,
  selector,
  framed_message,
  out_share_buf,
) {
  if self.fail_next_entropy {
    self.fail_next_entropy = false
    return Err(Entropy)
  }
  if out_share_buf.length() != pxp_share_wire_len {
    return Err(CryptoFault)
  }
  let slots = match self.arenas.get(arena.arena_id()) {
    Some(s) => s
    None => return Err(Fenced)
  }
  let idx_i = slot_index.reinterpret_as_int()
  if idx_i < 0 || idx_i >= slots.length() {
    return Err(Fenced)
  }
  let slot_arr = match slots[idx_i] {
    Some(a) => a
    None => return Err(Fenced)
  }
  let ppid = params.ppid()
  let expected_slot = fill_test_slot_triple(
    self.master_seed,
    ppid,
    reg.pk_bytes(),
    slot_index,
  )
  let slot_match = ct_eq_fixed(slot_arr, expected_slot)
  if !wipe_fixed_bytes_verified(expected_slot) {
    return Err(Fenced)
  }
  if !slot_match {
    return Err(CryptoFault)
  }
  let (s1, s2) = compute_test_share_components(
    ppid, roster_digest, member_index, reg, selector, framed_message,
  )
  let dst = out_share_buf.buf
  dst[0] = b'P'
  dst[1] = b'X'
  dst[2] = b'S'
  dst[3] = b'1'
  let ppid_b = ppid.to_bytes()
  for i = 0; i < 32; i = i + 1 {
    dst[4 + i] = ppid_b[i]
  }
  let midx = member_index.to_int()
  dst[36] = ((midx >> 8) & 0xff).to_byte()
  dst[37] = (midx & 0xff).to_byte()
  for i = 0; i < 48; i = i + 1 {
    dst[38 + i] = s1[i]
  }
  if self.corrupt_next_signature {
    self.corrupt_next_signature = false
    dst[38] = dst[38] ^ b'\xff'
  }
  for i = 0; i < 96; i = i + 1 {
    dst[86 + i] = s2[i]
  }
  dst[182] = selector
  // Test-only needle capture strictly inside _wbtest.mbt for adv_A01 disk scan
  self.last_candidate_share = Some(Bytes::from_array(dst))
  Ok(())
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with self_verify_candidate(
  self,
  params,
  roster_digest,
  member_index,
  reg,
  framed_message,
  candidate_share_buf,
) {
  self.self_verify_calls = self.self_verify_calls + 1
  if candidate_share_buf.length() != pxp_share_wire_len {
    return false
  }
  let b = candidate_share_buf.buf
  if b[0] != b'P' || b[1] != b'X' || b[2] != b'S' || b[3] != b'1' {
    return false
  }
  let ppid = params.ppid()
  let ppid_b = ppid.to_bytes()
  let mut diff_ppid : Byte = b'\x00'
  for i = 0; i < 32; i = i + 1 {
    diff_ppid = diff_ppid | (b[4 + i] ^ ppid_b[i])
  }
  if diff_ppid != b'\x00' {
    return false
  }
  let wire_midx = (b[36].to_int() << 8) | b[37].to_int()
  if wire_midx != member_index.to_int() {
    return false
  }
  let selector = b[182]
  if selector.to_uint() >= params.k().to_uint() {
    return false
  }
  let (exp_s1, exp_s2) = compute_test_share_components(
    ppid, roster_digest, member_index, reg, selector, framed_message,
  )
  let mut diff_sig : Byte = b'\x00'
  for i = 0; i < 48; i = i + 1 {
    diff_sig = diff_sig | (b[38 + i] ^ exp_s1[i])
  }
  for i = 0; i < 96; i = i + 1 {
    diff_sig = diff_sig | (b[86 + i] ^ exp_s2[i])
  }
  diff_sig == b'\x00'
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with wipe_slot(
  self,
  arena,
  slot_index,
) {
  let slots = match self.arenas.get(arena.arena_id()) {
    Some(s) => s
    None => return false
  }
  let idx_i = slot_index.reinterpret_as_int()
  if idx_i < 0 || idx_i >= slots.length() {
    return false
  }
  match slots[idx_i] {
    Some(buf) => {
      let ok = wipe_fixed_bytes_verified(buf)
      slots[idx_i] = None
      ok
    }
    None => true
  }
}

///|
impl SlotCryptoExecutor for TestSlotCrypto with wipe_arena(self, arena) {
  let slots = match self.arenas.get(arena.arena_id()) {
    Some(s) => s
    None => return true
  }
  let mut all_ok = true
  for i = 0; i < slots.length(); i = i + 1 {
    match slots[i] {
      Some(buf) => {
        if !wipe_fixed_bytes_verified(buf) {
          all_ok = false
        }
        slots[i] = None
      }
      None => ()
    }
  }
  all_ok
}
