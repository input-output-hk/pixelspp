// Authenticated durable custody state machine for hoskinson/pixelspp_custody.
//
// Enforces:
// - Caller-pinned provider verification key & tier qualification gate (`M-06`, PXP-031)
// - Opaque guarded-arena slot storage with zero managed-heap `Bytes` secret residue (`C-01`, `F-01`, `F-02`)
// - Exclusive OS flock + provider lease + single-writer tx_active guard (PXP-033)
// - Staged wal.v3 intent + immutable sealed PXPS v3 snapshot + authenticated .anchor
// - WAL checkpoint truncation & recovery torn-tail truncation (`M-08`)
// - Strict 5-step puncture-before-return with PXP-030 post-sign self-verification (PXP-012)
// - Zero plaintext slot components or unpublished candidate signatures on disk (PXP-014)
// - Authoritative provider-anchored crash recovery with equal-gen fork & rollback fencing (`H-03`, PXP-013)
// - Authenticated finalized history reconciliation & replay before Ready (PXP-007)
// - Zero silent discards on wipe verification, snapshot unlink, or descriptor close (`F-06`, `L-02`)

///|
/// Package-private barrier points for whitebox crash-injection testing.
/// Never exported in `pkg.generated.mbti`.
#warnings("-unused_constructor")
priv enum BarrierPoint {
  BeforeSnapshotWrite
  AfterSnapshotWriteBeforeWal
  BeforeWalWrite
  AfterWalFsyncBeforeProviderCommit
  BeforeProviderCommit
  AfterProviderCommitBeforeAnchorWrite
  BeforeSlotWipe
  AfterSlotWipeBeforeReturn
}

///|
/// Package-private barrier hook used strictly by native whitebox crash tests.
#warnings("-struct_never_constructed")
priv struct BarrierHook {
  target : BarrierPoint?
  mut fired : Bool
  on_reach : (() -> Unit)?
  abort_on_fire : Bool
}

///|
fn check_barrier_hook(hook : BarrierHook?, pt : BarrierPoint) -> Bool {
  match hook {
    None => false
    Some(h) =>
      match h.target {
        Some(t) =>
          if barrier_eq(t, pt) && !h.fired {
            h.fired = true
            match h.on_reach {
              Some(cb) => cb()
              None => ()
            }
            h.abort_on_fire
          } else {
            false
          }
        None => false
      }
  }
}

///|
fn barrier_eq(a : BarrierPoint, b : BarrierPoint) -> Bool {
  match (a, b) {
    (BeforeSnapshotWrite, BeforeSnapshotWrite) => true
    (AfterSnapshotWriteBeforeWal, AfterSnapshotWriteBeforeWal) => true
    (BeforeWalWrite, BeforeWalWrite) => true
    (AfterWalFsyncBeforeProviderCommit, AfterWalFsyncBeforeProviderCommit) => true
    (BeforeProviderCommit, BeforeProviderCommit) => true
    (AfterProviderCommitBeforeAnchorWrite, AfterProviderCommitBeforeAnchorWrite) =>
      true
    (BeforeSlotWipe, BeforeSlotWipe) => true
    (AfterSlotWipeBeforeReturn, AfterSlotWipeBeforeReturn) => true
    _ => false
  }
}

///|
/// Durable authenticated custody controller managing one signer identity and epoch.
/// References all live secret slot triples strictly through the opaque executor
/// `SlotArenaHandle` (zero immutable `Bytes` secret residue on the managed heap).
pub struct CustodyController[P, C] {
  priv params : EpochParams
  priv identity : Bytes32
  priv ppid : Bytes32
  priv member_id : Bytes32
  priv mut member_index : UInt16
  priv mut roster_digest : Bytes32
  priv registration : RegistrationRecord
  priv pin : ProviderPinConfig
  priv store : PosixCustodyStore
  priv provider : P
  priv crypto : C
  priv lease : ProviderLease
  priv arena : SlotArenaHandle
  priv mut phase : CustodyPhase
  priv mut tx_active : Bool
  priv mut anchor : AnchorRecord
  priv mut closed_slots : UInt32
  priv mut finalized_history_head : Bytes32
  priv mut applied_event_digests : Array[Bytes32]
  priv mut local_burn : Bool
  priv mut burn_count : UInt32
  priv bitmap : FixedArray[Byte]
  priv mut lease_released : Bool
}

///|
/// Validates caller-pinned provider configuration against the production gate
/// and confirms the provider object matches the caller-pinned tier & VK (`M-06`).
fn[P : ProviderAdapter] verify_provider_pin_and_tier(
  pin : ProviderPinConfig,
  provider : P,
) -> Result[ProductionQualification, CustodyStatus] {
  let pin_q = match pin.check_production_gate() {
    Ok(q) => q
    Err(e) => return Err(e)
  }
  let prov_q = match provider.tier().check_production_gate() {
    Ok(q) => q
    Err(e) => return Err(e)
  }
  if prov_q != pin_q {
    return Err(Policy)
  }
  if !provider.pinned_verification_key().ct_eq(pin.pinned_vk()) {
    return Err(Policy)
  }
  Ok(pin_q)
}

///|
fn[P : ProviderAdapter] verify_anchor_authentic(
  pin : ProviderPinConfig,
  provider : P,
  expected_identity : Bytes32,
  anchor : AnchorRecord,
) -> Bool {
  if !anchor.identity.ct_eq(expected_identity) {
    return false
  }
  let alen = anchor.attestation.length()
  if alen < 1 || alen > pxp_max_attestation_len {
    return false
  }
  let pinned_vk = pin.pinned_vk()
  if pinned_vk.is_zero() || !provider.pinned_verification_key().ct_eq(pinned_vk) {
    return false
  }
  let prefix = anchor.prefix_bytes()
  if !pin.verify_external(prefix, anchor.attestation) {
    return false
  }
  provider.verify_attestation(pinned_vk, prefix, anchor.attestation)
}

///|
fn[P : ProviderAdapter] verify_committed_anchor(
  pin : ProviderPinConfig,
  provider : P,
  expected_identity : Bytes32,
  expected_epoch : UInt64,
  expected_gen : UInt64,
  expected_prev_digest : Bytes32,
  expected_snap_digest : Bytes32,
  anchor : AnchorRecord,
) -> Bool {
  if !verify_anchor_authentic(pin, provider, expected_identity, anchor) {
    return false
  }
  anchor.epoch == expected_epoch &&
  anchor.generation == expected_gen &&
  anchor.previous_anchor_digest.ct_eq(expected_prev_digest) &&
  anchor.snapshot_digest.ct_eq(expected_snap_digest)
}

///|
/// Releases lease and closes store on failure before an arena exists;
/// escalates to `Fenced` if store close fails (`F-06` / `L-02`).
fn[P : ProviderAdapter] cleanup_lease_store(
  provider : P,
  lease : ProviderLease,
  store : PosixCustodyStore,
  status : CustodyStatus,
) -> CustodyStatus {
  provider.release(lease)
  match store.close() {
    Ok(_) => status
    Err(_) => Fenced
  }
}

///|
/// Wipes arena, releases lease, and closes store on failure; escalates to
/// `Fenced` if either wipe verification or descriptor close fails (`F-06` / `L-02`).
fn[P : ProviderAdapter, C : SlotCryptoExecutor] cleanup_arena_lease_store(
  provider : P,
  lease : ProviderLease,
  store : PosixCustodyStore,
  crypto : C,
  arena : SlotArenaHandle,
  status : CustodyStatus,
) -> CustodyStatus {
  let wipe_ok = crypto.wipe_arena(arena)
  provider.release(lease)
  let close_res = store.close()
  if !wipe_ok {
    return Fenced
  }
  match close_res {
    Ok(_) => status
    Err(_) => Fenced
  }
}

///|
/// Marks controller Fenced and wipes all live slots in the executor arena.
/// Returns `true` iff verified zeroization succeeded (`F-06`).
fn[P, C : SlotCryptoExecutor] CustodyController::fence_and_wipe(
  self : CustodyController[P, C],
) -> Bool {
  self.phase = Fenced
  self.crypto.wipe_arena(self.arena)
}

///|
/// Public read-only summary of current custody state (zero secret exposure).
pub fn[P, C] CustodyController::summary(
  self : CustodyController[P, C],
) -> CustodySnapshotSummary {
  let occ = bitmap_occupied_count(self.bitmap, self.params.ell())
  {
    phase: self.phase,
    identity: self.identity,
    ppid: self.ppid,
    epoch: self.params.epoch(),
    generation: self.anchor.generation,
    anchor_digest: self.anchor.digest(),
    snapshot_digest: self.anchor.snapshot_digest,
    closed_slots: self.closed_slots,
    finalized_history_head: self.finalized_history_head,
    local_burn: self.local_burn,
    burn_count: self.burn_count,
    occupied_bits: occ,
    live_count: self.params.ell() - occ,
  }
}

///|
pub fn[P, C] CustodyController::phase(
  self : CustodyController[P, C],
) -> CustodyPhase {
  self.phase
}

///|
pub fn[P, C] CustodyController::registration(
  self : CustodyController[P, C],
) -> RegistrationRecord {
  self.registration
}

///|
pub fn[P, C] CustodyController::current_anchor(
  self : CustodyController[P, C],
) -> AnchorRecord {
  self.anchor
}

///|
/// Gracefully wipes all volatile slot storage in the guarded arena, releases
/// provider lease, and closes POSIX locks/descriptors, propagating any wipe or
/// descriptor close failure fail-closed (`F-06`, `L-02`).
pub fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::close(
  self : CustodyController[P, C],
) -> Result[Unit, CustodyStatus] {
  let wipe_ok = self.crypto.wipe_arena(self.arena)
  if self.phase != Retired {
    self.phase = Fenced
  }
  if !self.lease_released {
    self.lease_released = true
    self.provider.release(self.lease)
  }
  let store_res = self.store.close()
  if !wipe_ok {
    self.phase = Fenced
    return Err(Fenced)
  }
  store_res
}

///|
/// Package-private simulated abrupt crash teardown for crash-injection tests:
/// drops volatile arena slots and releases OS lock & provider lease immediately
/// WITHOUT mutating any disk files or provider state.
#warnings("-unused_value")
fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::simulate_process_crash_drop(
  self : CustodyController[P, C],
) -> Unit {
  self.phase = Fenced
  if !self.crypto.wipe_arena(self.arena) {
    self.phase = Fenced
  }
  if !self.lease_released {
    self.lease_released = true
    self.provider.release(self.lease)
  }
  match self.store.close() {
    Ok(_) => ()
    Err(_) => self.phase = Fenced
  }
}

///|
/// Production provisioning entry point (`design.md` lines 161, 219; `M-06`, PXP-031).
/// Enforces caller-pinned production provider qualification gate fail-closed;
/// refuses `TestOnly`, unqualified production providers, or pin mismatches.
/// Checks local `.anchor` against provider reset/rollback/fork evidence (`H-03`).
/// Commits initial Inactive (state=0) sealed snapshot, truncates WAL (`M-08`),
/// and returns public registration plus an Inactive handle.
pub fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::provision(
  custody_dir : String,
  params : EpochParams,
  member_id : Bytes32,
  pin : ProviderPinConfig,
  provider : P,
  crypto : C,
) -> Result[(RegistrationRecord, CustodyController[P, C]), CustodyStatus] {
  match verify_provider_pin_and_tier(pin, provider) {
    Err(e) => return Err(e)
    Ok(_) => ()
  }

  // Exact PoS schedule preflight before allocating or touching provider.
  match preflight_pos_schedule(params) {
    Err(e) => return Err(e)
    Ok(_) => ()
  }

  let identity = derive_custody_identity(params.network_id(), member_id)
  let ppid = params.ppid()

  let store = match PosixCustodyStore::open_exclusive(custody_dir) {
    Ok(s) => s
    Err(e) => return Err(e)
  }

  let (lease, existing_anchor_opt) = match provider.acquire(identity) {
    Ok(v) => v
    Err(LeaseConflict) =>
      match store.close() {
        Ok(_) | Err(_) => return Err(Fenced)
      }
    Err(_) =>
      match store.close() {
        Ok(_) | Err(_) => return Err(Fenced)
      }
  }

  // Cross-check local `.anchor` against provider to detect provider wipe/reset,
  // rollback, or equal-generation fork equivocation even during provisioning (`H-03`).
  match store.read_anchor_optional() {
    Err(_) => return Err(cleanup_lease_store(provider, lease, store, Fenced))
    Ok(None) => ()
    Ok(Some(local_bytes)) =>
      match AnchorRecord::decode(local_bytes) {
        Err(_) => ()
        Ok(local_a) =>
          if verify_anchor_authentic(pin, provider, identity, local_a) {
            match existing_anchor_opt {
              None =>
                // Provider returned empty state despite an authentic local anchor -> reset!
                return Err(cleanup_lease_store(provider, lease, store, Fenced))
              Some(prev_anchor) =>
                if local_a.generation > prev_anchor.generation ||
                  local_a.epoch > prev_anchor.epoch ||
                  (local_a.generation == prev_anchor.generation &&
                  !local_a.digest().ct_eq(prev_anchor.digest())) {
                  return Err(cleanup_lease_store(provider, lease, store, Fenced))
                }
            }
          }
      }
  }

  // Check monotonic epoch lineage & forbid repeated provisioning for same epoch
  // or unretired active epoch (design.md lines 161, 193, 219).
  let (old_gen, prev_anchor_digest) = match existing_anchor_opt {
    None => (0UL, Bytes32::zero())
    Some(prev_anchor) => {
      if !verify_anchor_authentic(pin, provider, identity, prev_anchor) {
        return Err(cleanup_lease_store(provider, lease, store, Fenced))
      }
      if prev_anchor.generation == 0UL {
        return Err(cleanup_lease_store(provider, lease, store, Fenced))
      }
      if prev_anchor.epoch >= params.epoch() {
        return Err(cleanup_lease_store(provider, lease, store, Policy))
      }
      // Verify prior epoch snapshot is explicitly Retired before provisioning successor.
      let prev_snap_bytes = match
        store.read_immutable_snapshot(prev_anchor.snapshot_digest) {
        Ok(b) => b
        Err(_) => return Err(cleanup_lease_store(provider, lease, store, Fenced))
      }
      if !sha256_bytes(prev_snap_bytes).ct_eq(prev_anchor.snapshot_digest) {
        return Err(cleanup_lease_store(provider, lease, store, Fenced))
      }
      match SealedSnapshot::decode(prev_snap_bytes) {
        Ok(ps) =>
          if ps.state != Retired {
            return Err(cleanup_lease_store(provider, lease, store, Policy))
          }
        Err(_) => return Err(cleanup_lease_store(provider, lease, store, Fenced))
      }
      if prev_anchor.generation == 0xffff_ffff_ffff_ffffUL {
        return Err(cleanup_lease_store(provider, lease, store, Limit))
      }
      (prev_anchor.generation, prev_anchor.digest())
    }
  }

  let (reg, arena) = match crypto.generate_epoch_arena(params) {
    Ok(v) => v
    Err(e) => return Err(cleanup_lease_store(provider, lease, store, e))
  }
  if arena.ell() != params.ell() || !arena.ppid().ct_eq(ppid) {
    return Err(
      cleanup_arena_lease_store(
        provider, lease, store, crypto, arena, CryptoFault,
      ),
    )
  }

  let ell_int = params.ell().reinterpret_as_int()
  let next_gen = old_gen + 1UL
  let staging = match provider.stage(lease, old_gen, params.epoch()) {
    Ok(st) => st
    Err(_) =>
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
  }

  let slot_scratch = VolatileSlotBuf::alloc()
  let sealed_records : Array[SealedSlotRecord] = Array(capacity=ell_int)
  for i = 0; i < ell_int; i = i + 1 {
    let idx = i.reinterpret_as_uint()
    match crypto.export_slot_for_seal(arena, idx, slot_scratch) {
      Ok(_) => ()
      Err(e) => {
        provider.abort_stage(lease, staging)
        let scratch_ok = slot_scratch.wipe_verified()
        let final_err = if scratch_ok { e } else { Fenced }
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, final_err,
          ),
        )
      }
    }
    let aad = build_slot_seal_aad(
      identity,
      ppid,
      next_gen,
      idx,
      prev_anchor_digest,
    )
    let seal_res = provider.seal(staging, idx, aad, slot_scratch)
    if !slot_scratch.wipe_verified() {
      provider.abort_stage(lease, staging)
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
    }
    match seal_res {
      Ok((ct, tag)) => sealed_records.push({ index: idx, ciphertext: ct, tag })
      Err(_) => {
        provider.abort_stage(lease, staging)
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
      }
    }
  }

  let bitmap = FixedArray::make(params.bitmap_len(), b'\x00')
  let history_init = derive_history_init(ppid)
  let snap : SealedSnapshot = {
    identity,
    ppid,
    generation: next_gen,
    previous_anchor_digest: prev_anchor_digest,
    state: Inactive,
    closed_slots: 0U,
    finalized_history_head: history_init,
    local_burn: false,
    burn_count: 0U,
    ell: params.ell(),
    bitmap: Bytes::from_array(bitmap),
    live_records: sealed_records,
  }
  let snap_bytes = match snap.encode() {
    Ok(b) => b
    Err(e) => {
      provider.abort_stage(lease, staging)
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, e),
      )
    }
  }
  let snap_digest = sha256_bytes(snap_bytes)

  match store.write_immutable_snapshot(snap_digest, snap_bytes) {
    Committed => ()
    DefinitePreBarrier | AmbiguousPostBarrier => {
      provider.abort_stage(lease, staging)
      return Err(
        cleanup_arena_lease_store(
          provider, lease, store, crypto, arena, Storage,
        ),
      )
    }
  }

  let wal_rec : WalIntentRecord = {
    identity,
    epoch: params.epoch(),
    generation: next_gen,
    previous_anchor_digest: prev_anchor_digest,
    snapshot_digest: snap_digest,
  }
  match store.append_wal_intent(wal_rec.encode()) {
    Committed => ()
    DefinitePreBarrier | AmbiguousPostBarrier => {
      provider.abort_stage(lease, staging)
      return Err(
        cleanup_arena_lease_store(
          provider, lease, store, crypto, arena, Storage,
        ),
      )
    }
  }

  let anchor_prefix = build_anchor_prefix(
    identity,
    params.epoch(),
    next_gen,
    prev_anchor_digest,
    snap_digest,
  )
  let committed_anchor = match
    commit_or_resolve(
      pin,
      provider,
      lease,
      staging,
      identity,
      params.epoch(),
      next_gen,
      prev_anchor_digest,
      snap_digest,
      anchor_prefix,
      false,
    ) {
    Ok(a) => a
    Err(e) =>
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, e),
      )
  }

  let anchor_bytes = match committed_anchor.encode() {
    Ok(b) => b
    Err(_) =>
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
  }
  match store.write_anchor(anchor_bytes) {
    Committed => ()
    DefinitePreBarrier | AmbiguousPostBarrier =>
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
  }

  // Checkpoint WAL truncation after durable `.anchor` install (`M-08`).
  match store.truncate_wal(0) {
    Ok(_) => ()
    Err(_) =>
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
  }

  let ctrl : CustodyController[P, C] = {
    params,
    identity,
    ppid,
    member_id,
    member_index: 0,
    roster_digest: Bytes32::zero(),
    registration: reg,
    pin,
    store,
    provider,
    crypto,
    lease,
    arena,
    phase: Inactive,
    tx_active: false,
    anchor: committed_anchor,
    closed_slots: 0U,
    finalized_history_head: history_init,
    applied_event_digests: [],
    local_burn: false,
    burn_count: 0U,
    bitmap,
    lease_released: false,
  }
  Ok((reg, ctrl))
}

///|
/// Shared provider commit + ambiguous-reply resolution helper (Step 3).
fn[P : ProviderAdapter] commit_or_resolve(
  pin : ProviderPinConfig,
  provider : P,
  lease : ProviderLease,
  staging : ProviderStagingHandle,
  identity : Bytes32,
  epoch : UInt64,
  next_gen : UInt64,
  prev_anchor_digest : Bytes32,
  snap_digest : Bytes32,
  anchor_prefix : Bytes,
  is_retire : Bool,
) -> Result[AnchorRecord, CustodyStatus] {
  let res = if is_retire {
    provider.retire(lease, staging, prev_anchor_digest, anchor_prefix)
  } else {
    provider.commit(lease, staging, prev_anchor_digest, anchor_prefix)
  }
  match res {
    Ok(a) =>
      if verify_committed_anchor(
        pin, provider, identity, epoch, next_gen, prev_anchor_digest, snap_digest,
        a,
      ) {
        Ok(a)
      } else {
        Err(Fenced)
      }
    Err(AmbiguousReply) =>
      // Resolve via authoritative replay-resistant provider read (design.md line 215).
      match provider.read(lease) {
        Ok(Some(a)) =>
          if verify_committed_anchor(
            pin, provider, identity, epoch, next_gen, prev_anchor_digest, snap_digest,
            a,
          ) {
            Ok(a)
          } else {
            // Did not commit our exact snapshot (either stayed at old anchor or diverged).
            provider.abort_stage(lease, staging)
            Err(Fenced)
          }
        Ok(None) | Err(_) => {
          provider.abort_stage(lease, staging)
          Err(Fenced)
        }
      }
    Err(_) => {
      provider.abort_stage(lease, staging)
      Err(Fenced)
    }
  }
}

///|
/// Validates an ordered finalized history sequence against epoch parameters and
/// computes its bitmap, history head, and burn count.
fn validate_and_apply_history_slice(
  params : EpochParams,
  start_closed : UInt32,
  start_head : Bytes32,
  start_burn_count : UInt32,
  start_bitmap : FixedArray[Byte],
  events : Array[FinalizedEvent],
  start_idx : Int,
) -> Result[(UInt32, Bytes32, UInt32, FixedArray[Byte], Array[UInt32]), CustodyStatus] {
  let bm = FixedArray::makei(start_bitmap.length(), fn(i) { start_bitmap[i] })
  let mut closed = start_closed
  let mut head = start_head
  let mut burns = start_burn_count
  let newly_burned : Array[UInt32] = []
  let max_occ = params.max_occupied()

  for i = start_idx; i < events.length(); i = i + 1 {
    let ev = events[i]
    if ev.seq_index != closed {
      return Err(Fenced)
    }
    match params.mode() {
      SlotTagMode => {
        if closed >= params.capacity() {
          return Err(Limit)
        }
        let expected_slot = params.first_slot() + closed.to_uint64()
        if ev.slot != expected_slot {
          return Err(Fenced)
        }
        let expected_tag = slot_tag_bytes(params.epoch(), expected_slot)
        if !ct_eq_bytes(ev.tag, expected_tag) {
          return Err(Fenced)
        }
      }
      MessageMode => {
        if ev.slot != 0UL || ev.tag.length() < 77 {
          return Err(Fenced)
        }
      }
    }
    let positions = match eval_all_positions(params, ev.tag) {
      Ok(p) => p
      Err(e) => return Err(e)
    }
    let mut added_live = false
    for j = 0; j < positions.length(); j = j + 1 {
      let pos = positions[j]
      if !bitmap_get(bm, pos) {
        bitmap_set(bm, pos)
        newly_burned.push(pos)
        added_live = true
      }
    }
    if added_live {
      if burns >= params.capacity() {
        return Err(Limit)
      }
      burns = burns + 1U
    }
    if bitmap_occupied_count(bm, params.ell()) > max_occ {
      return Err(Limit)
    }
    head = derive_history_step(head, ev.event_digest)
    closed = closed + 1U
  }
  Ok((closed, head, burns, bm, newly_burned))
}

///|
/// Activates an Inactive provisioned handle after roster enrollment (design.md
/// lines 161, 219; PXP-007). Verifies enrolled registration matches the live
/// arena slots by index, reconciles authenticated finalized closures in order,
/// commits the Active snapshot atomically, wipes burned slots, and enters Ready.
pub fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::activate(
  self : CustodyController[P, C],
  activation : EpochActivation,
) -> Result[Unit, CustodyStatus] {
  if self.phase != Inactive {
    return Err(if self.phase == Fenced { Fenced } else { Policy })
  }
  if self.tx_active {
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Fenced)
  }
  self.tx_active = true
  let res = self.activate_locked(activation)
  self.tx_active = false
  res
}

///|
fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::activate_locked(
  self : CustodyController[P, C],
  activation : EpochActivation,
) -> Result[Unit, CustodyStatus] {
  match self.store.verify_lock() {
    Err(_) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
    Ok(_) => ()
  }
  if activation.params != self.params ||
    !activation.member_id.ct_eq(self.member_id) ||
    activation.registration != self.registration {
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Policy)
  }
  // Confirm authoritative provider anchor still matches our inactive anchor.
  match self.provider.read(self.lease) {
    Ok(Some(auth)) =>
      if !verify_anchor_authentic(self.pin, self.provider, self.identity, auth) ||
        auth.generation != self.anchor.generation ||
        !auth.digest().ct_eq(self.anchor.digest()) {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        return Err(Fenced)
      }
    _ => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }
  // Verify enrolled public registration matches all live arena slots by index (zero Bytes copy).
  let ell_int = self.params.ell().reinterpret_as_int()
  let live_indices : Array[UInt32] = Array(capacity=ell_int)
  for i = 0; i < ell_int; i = i + 1 {
    let idx = i.reinterpret_as_uint()
    if !bitmap_get(self.bitmap, idx) {
      live_indices.push(idx)
    }
  }
  if !self.crypto.registration_matches_arena(
    self.arena,
    self.params,
    activation.registration,
    live_indices,
  ) {
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(CryptoFault)
  }

  // Reconcile initial authenticated finalized history before enabling Ready (PXP-007).
  let (next_closed, next_head, next_burns, next_bm, newly_burned) = match
    validate_and_apply_history_slice(
      self.params,
      0U,
      self.finalized_history_head,
      0U,
      self.bitmap,
      activation.finalized_history,
      0,
    ) {
    Ok(v) => v
    Err(e) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(e)
    }
  }

  match
    self.commit_state_transition(
      Active,
      next_closed,
      next_head,
      false,
      next_burns,
      next_bm,
      newly_burned,
      false,
      None,
    ) {
    Err(e) => return Err(e)
    Ok(_) => ()
  }

  self.member_index = activation.member_index
  self.roster_digest = activation.roster_digest
  self.applied_event_digests = []
  for i = 0; i < activation.finalized_history.length(); i = i + 1 {
    self.applied_event_digests.push(activation.finalized_history[i].event_digest)
  }
  self.phase = Ready
  Ok(())
}

///|
/// Shared durable state transition (Steps 2–4: stage survivors only through
/// transient wiped `VolatileSlotBuf`, snapshot atomic write+fsync+renameat+dirfsync,
/// WAL intent append+fsync, atomic provider CAS commit + ambiguous resolution,
/// local .anchor atomic install, verified volatile zeroization of newly erased
/// arena slots & scratch buffer, old snapshot unlink, and WAL checkpoint truncate).
fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::commit_state_transition(
  self : CustodyController[P, C],
  next_state : SnapshotState,
  next_closed : UInt32,
  next_head : Bytes32,
  next_local_burn : Bool,
  next_burn_count : UInt32,
  next_bitmap : FixedArray[Byte],
  newly_burned_indices : Array[UInt32],
  is_retire : Bool,
  hook : BarrierHook?,
) -> Result[Unit, CustodyStatus] {
  if self.anchor.generation == 0xffff_ffff_ffff_ffffUL {
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Limit)
  }
  let old_gen = self.anchor.generation
  let next_gen = old_gen + 1UL
  let prev_anchor_digest = self.anchor.digest()
  let old_snap_digest = self.anchor.snapshot_digest

  // Step 2a: stage fresh provider key
  let staging = match
    self.provider.stage(self.lease, old_gen, self.params.epoch()) {
    Ok(st) => st
    Err(_) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }

  // Step 2b: seal SURVIVORS ONLY via transient wiped VolatileSlotBuf
  // (strictly ascending, clear bits only; zero records on retire; zero Bytes secret copies)
  let slot_scratch = VolatileSlotBuf::alloc()
  let ell_int = self.params.ell().reinterpret_as_int()
  let sealed_records : Array[SealedSlotRecord] = []
  if !is_retire {
    for i = 0; i < ell_int; i = i + 1 {
      let idx = i.reinterpret_as_uint()
      if !bitmap_get(next_bitmap, idx) {
        match self.crypto.export_slot_for_seal(self.arena, idx, slot_scratch) {
          Ok(_) => ()
          Err(_) => {
            self.provider.abort_stage(self.lease, staging)
            let sw = slot_scratch.wipe_verified()
            let aw = self.fence_and_wipe()
            if !sw || !aw {
              return Err(Fenced)
            }
            return Err(Fenced)
          }
        }
        let aad = build_slot_seal_aad(
          self.identity,
          self.ppid,
          next_gen,
          idx,
          prev_anchor_digest,
        )
        let seal_res = self.provider.seal(staging, idx, aad, slot_scratch)
        if !slot_scratch.wipe_verified() {
          self.provider.abort_stage(self.lease, staging)
          if !self.fence_and_wipe() {
            return Err(Fenced)
          }
          return Err(Fenced)
        }
        match seal_res {
          Ok((ct, tag)) => sealed_records.push({ index: idx, ciphertext: ct, tag })
          Err(_) => {
            self.provider.abort_stage(self.lease, staging)
            if !self.fence_and_wipe() {
              return Err(Fenced)
            }
            return Err(Fenced)
          }
        }
      }
    }
  }

  let snap : SealedSnapshot = {
    identity: self.identity,
    ppid: self.ppid,
    generation: next_gen,
    previous_anchor_digest: prev_anchor_digest,
    state: next_state,
    closed_slots: next_closed,
    finalized_history_head: next_head,
    local_burn: next_local_burn,
    burn_count: next_burn_count,
    ell: self.params.ell(),
    bitmap: Bytes::from_array(next_bitmap),
    live_records: sealed_records,
  }
  let snap_bytes = match snap.encode() {
    Ok(b) => b
    Err(e) => {
      self.provider.abort_stage(self.lease, staging)
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(e)
    }
  }
  let snap_digest = sha256_bytes(snap_bytes)

  // Barrier: BeforeSnapshotWrite
  if check_barrier_hook(hook, BeforeSnapshotWrite) {
    self.provider.abort_stage(self.lease, staging)
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Storage)
  }

  // Step 2c: write immutable snapshot atomically (temp -> fsync -> renameat -> dirfsync)
  match self.store.write_immutable_snapshot(snap_digest, snap_bytes) {
    Committed => ()
    DefinitePreBarrier | AmbiguousPostBarrier => {
      self.provider.abort_stage(self.lease, staging)
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Storage)
    }
  }

  // Barrier: AfterSnapshotWriteBeforeWal / BeforeWalWrite
  if check_barrier_hook(hook, AfterSnapshotWriteBeforeWal) ||
    check_barrier_hook(hook, BeforeWalWrite) {
    self.provider.abort_stage(self.lease, staging)
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Storage)
  }

  // Step 2d: append & fsync wal.v3 intent (metadata + snapshot_digest only!)
  let wal_rec : WalIntentRecord = {
    identity: self.identity,
    epoch: self.params.epoch(),
    generation: next_gen,
    previous_anchor_digest: prev_anchor_digest,
    snapshot_digest: snap_digest,
  }
  match self.store.append_wal_intent(wal_rec.encode()) {
    Committed => ()
    DefinitePreBarrier | AmbiguousPostBarrier => {
      self.provider.abort_stage(self.lease, staging)
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Storage)
    }
  }

  // Barrier: AfterWalFsyncBeforeProviderCommit / BeforeProviderCommit
  if check_barrier_hook(hook, AfterWalFsyncBeforeProviderCommit) ||
    check_barrier_hook(hook, BeforeProviderCommit) {
    self.provider.abort_stage(self.lease, staging)
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Fenced)
  }

  // Step 3: atomic provider CAS commit + old-key erasure (+ ambiguous resolution)
  let anchor_prefix = build_anchor_prefix(
    self.identity,
    self.params.epoch(),
    next_gen,
    prev_anchor_digest,
    snap_digest,
  )
  let committed_anchor = match
    commit_or_resolve(
      self.pin,
      self.provider,
      self.lease,
      staging,
      self.identity,
      self.params.epoch(),
      next_gen,
      prev_anchor_digest,
      snap_digest,
      anchor_prefix,
      is_retire,
    ) {
    Ok(a) => a
    Err(e) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(e)
    }
  }

  // POINT OF NO RETURN: provider committed next_gen & revoked old generation key!
  // Any subsequent failure consumes the burn, wipes volatile memory, and fences!

  // Barrier: AfterProviderCommitBeforeAnchorWrite
  if check_barrier_hook(hook, AfterProviderCommitBeforeAnchorWrite) {
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Fenced)
  }

  // Step 4a: replace local .anchor atomically
  let anchor_bytes = match committed_anchor.encode() {
    Ok(b) => b
    Err(_) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }
  match self.store.write_anchor(anchor_bytes) {
    Committed => ()
    DefinitePreBarrier | AmbiguousPostBarrier => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }

  // Barrier: BeforeSlotWipe
  if check_barrier_hook(hook, BeforeSlotWipe) {
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Fenced)
  }

  // Step 4b: update in-memory state and wipe EVERY newly punctured slot inside
  // the guarded arena plus the transient transfer buffer with explicit_bzero +
  // volatile readback verification!
  for i = 0; i < self.bitmap.length(); i = i + 1 {
    self.bitmap[i] = next_bitmap[i]
  }
  self.anchor = committed_anchor
  self.closed_slots = next_closed
  self.finalized_history_head = next_head
  self.local_burn = next_local_burn
  self.burn_count = next_burn_count

  let mut wipe_ok = true
  let buf = slot_scratch.buf
  if !wipe_fixed_bytes_verified(buf) {
    wipe_ok = false
  }
  if is_retire {
    if !self.crypto.wipe_arena(self.arena) {
      wipe_ok = false
    }
  } else {
    for i = 0; i < newly_burned_indices.length(); i = i + 1 {
      let idx = newly_burned_indices[i]
      if !self.crypto.wipe_slot(self.arena, idx) {
        wipe_ok = false
      }
    }
  }
  if !wipe_ok {
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Fenced)
  }

  // Checkpoint cleanup: unlink superseded old sealed snapshot only AFTER
  // confirmation of the new durable local .anchor (design.md line 219; F-06/L-02).
  if !old_snap_digest.ct_eq(snap_digest) {
    if !self.store.unlink_snapshot(old_snap_digest) {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }

  // Checkpoint WAL truncation after durable `.anchor` commit (`M-08`).
  match self.store.truncate_wal(0) {
    Ok(_) => ()
    Err(_) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }

  Ok(())
}

///|
/// Strict 5-step puncture-before-return signing transaction (design.md lines
/// 211-217; PXP-010, PXP-012, PXP-030, PXP-033).
/// Signs strictly by opaque arena handle & slot index, verifies candidate share
/// in volatile memory without allocating `Bytes`, commits durable puncture +
/// verified zeroization, and copies out the 183-byte share ONLY at Step 5.
pub fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::sign(
  self : CustodyController[P, C],
  slot : UInt64,
  payload : Bytes,
) -> Result[Bytes, CustodyStatus] {
  self.sign_internal(slot, payload, None)
}

///|
/// Package-private signing entry point accepting a whitebox crash-injection hook.
#warnings("-unused_value")
fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::sign_with_hook(
  self : CustodyController[P, C],
  slot : UInt64,
  payload : Bytes,
  hook : BarrierHook?,
) -> Result[Bytes, CustodyStatus] {
  self.sign_internal(slot, payload, hook)
}

///|
fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::sign_internal(
  self : CustodyController[P, C],
  slot : UInt64,
  payload : Bytes,
  hook : BarrierHook?,
) -> Result[Bytes, CustodyStatus] {
  if self.phase == Fenced {
    return Err(Fenced)
  }
  if self.phase != Ready {
    return Err(NotReady)
  }
  // PXP-033: exclusive single-writer guard.
  if self.tx_active {
    return Err(Policy)
  }
  self.tx_active = true
  let res = self.sign_locked(slot, payload, hook)
  self.tx_active = false
  res
}

///|
fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::sign_locked(
  self : CustodyController[P, C],
  slot : UInt64,
  payload : Bytes,
  hook : BarrierHook?,
) -> Result[Bytes, CustodyStatus] {
  // Step 1a: verify OS exclusive lock ownership and confirm provider anchor.
  match self.store.verify_lock() {
    Err(_) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
    Ok(_) => ()
  }
  match self.provider.read(self.lease) {
    Ok(Some(auth)) =>
      if !verify_anchor_authentic(self.pin, self.provider, self.identity, auth) ||
        auth.epoch != self.params.epoch() ||
        auth.generation != self.anchor.generation ||
        !auth.digest().ct_eq(self.anchor.digest()) {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        return Err(Fenced)
      }
    _ => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }

  // Step 1b: validate canonical framing and mode-specific eligibility rules.
  let framed_msg = match
    frame_message(self.params, self.roster_digest, slot, payload) {
    Ok(m) => m
    Err(e) => return Err(e)
  }
  let (tag, next_local_burn) = match self.params.mode() {
    MessageMode => (framed_msg, false)
    SlotTagMode => {
      if self.closed_slots >= self.params.capacity() {
        return Err(Limit)
      }
      let next_eligible = self.params.first_slot() +
        self.closed_slots.to_uint64()
      if slot < next_eligible {
        return Err(Punctured)
      }
      if slot > next_eligible {
        return Err(NotReady)
      }
      if self.local_burn {
        // Already locally burned for this slot; hold until authenticated closure.
        return Err(NotReady)
      }
      (slot_tag_bytes(self.params.epoch(), slot), true)
    }
  }

  // Step 1c: evaluate k independent Bloom positions and choose lowest live (pos, omega).
  let positions = match eval_all_positions(self.params, tag) {
    Ok(p) => p
    Err(e) => return Err(e)
  }
  let (chosen_pos, chosen_sel) = match
    select_min_live_position(self.bitmap, positions) {
    Some(v) => v
    None => return Err(Punctured)
  }

  // Check burn capacity and occupancy ceiling before mutating anything.
  if self.burn_count >= self.params.capacity() {
    return Err(Limit)
  }
  let next_bm = FixedArray::makei(self.bitmap.length(), fn(i) { self.bitmap[i] })
  let newly_burned : Array[UInt32] = []
  for i = 0; i < positions.length(); i = i + 1 {
    let p = positions[i]
    if !bitmap_get(next_bm, p) {
      bitmap_set(next_bm, p)
      newly_burned.push(p)
    }
  }
  if bitmap_occupied_count(next_bm, self.params.ell()) >
    self.params.max_occupied() {
    return Err(Limit)
  }
  let next_burn_count = self.burn_count + 1U

  // Step 1d: sign strictly by opaque arena handle + slot index into volatile buffer
  // (zero secret `Bytes` residue, zero unpublished candidate `Bytes` copy).
  let cand_holder = VolatileShareBuf::alloc()
  match
    self.crypto.sign_candidate(
      self.arena,
      self.params,
      self.roster_digest,
      self.member_index,
      self.registration,
      chosen_pos,
      chosen_sel,
      framed_msg,
      cand_holder,
    ) {
    Ok(_) => ()
    Err(e) => {
      let cw = cand_holder.wipe_verified()
      if e == CryptoFault || e == Entropy || !cw {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        if !cw {
          return Err(Fenced)
        }
      }
      return Err(e)
    }
  }

  // Step 1e (PXP-030): mandatory post-sign self-verification under locally pinned
  // registered public key directly on volatile buffer BEFORE staging/committing!
  if !self.crypto.self_verify_candidate(
    self.params,
    self.roster_digest,
    self.member_index,
    self.registration,
    framed_msg,
    cand_holder,
  ) {
    let cw = cand_holder.wipe_verified()
    let aw = self.fence_and_wipe()
    if !cw || !aw {
      return Err(Fenced)
    }
    return Err(CryptoFault)
  }

  // Steps 2–4: durable snapshot -> WAL -> provider commit -> .anchor -> slot wipe -> WAL truncate
  match
    self.commit_state_transition(
      Active,
      self.closed_slots,
      self.finalized_history_head,
      next_local_burn,
      next_burn_count,
      next_bm,
      newly_burned,
      false,
      hook,
    ) {
    Err(e) => {
      if !cand_holder.wipe_verified() {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        return Err(Fenced)
      }
      return Err(e)
    }
    Ok(_) => ()
  }

  // Barrier: AfterSlotWipeBeforeReturn
  if check_barrier_hook(hook, AfterSlotWipeBeforeReturn) {
    let cw = cand_holder.wipe_verified()
    let aw = self.fence_and_wipe()
    if !cw || !aw {
      return Err(Fenced)
    }
    return Err(Fenced)
  }

  // Step 5: copy candidate out ONLY after Step 4 confirmed, then zeroize retained copy!
  let volatile_cand = cand_holder.buf
  let published_share = Bytes::from_array(volatile_cand)
  if !wipe_fixed_bytes_verified(volatile_cand) {
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Fenced)
  }
  Ok(published_share)
}

///|
/// Applies one authenticated finalized closure (PoS mode 1) or authenticated
/// ordered message-puncture stream event (mode 0) (`PXP-007`, `design.md` lines
/// 107-109, 219).
pub fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::apply_finalized_event(
  self : CustodyController[P, C],
  event : FinalizedEvent,
) -> Result[Unit, CustodyStatus] {
  if self.phase == Fenced {
    return Err(Fenced)
  }
  if self.phase != Ready {
    return Err(NotReady)
  }
  if self.tx_active {
    return Err(Policy)
  }
  self.tx_active = true
  let res = self.apply_finalized_event_locked(event)
  self.tx_active = false
  res
}

///|
fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::apply_finalized_event_locked(
  self : CustodyController[P, C],
  event : FinalizedEvent,
) -> Result[Unit, CustodyStatus] {
  match self.store.verify_lock() {
    Err(_) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
    Ok(_) => ()
  }
  // Confirm authoritative provider anchor before mutating.
  match self.provider.read(self.lease) {
    Ok(Some(auth)) =>
      if !verify_anchor_authentic(self.pin, self.provider, self.identity, auth) ||
        auth.epoch != self.params.epoch() ||
        auth.generation != self.anchor.generation ||
        !auth.digest().ct_eq(self.anchor.digest()) {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        return Err(Fenced)
      }
    _ => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }

  // Check replay on anchored prefix vs gap vs next event.
  if event.seq_index < self.closed_slots {
    let idx = event.seq_index.reinterpret_as_int()
    if idx < self.applied_event_digests.length() &&
      self.applied_event_digests[idx].ct_eq(event.event_digest) {
      // Exact replay of already-applied finalized closure -> idempotent no-op.
      return Ok(())
    } else {
      // Conflicting closure on anchored prefix -> FENCE!
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }
  if event.seq_index > self.closed_slots {
    // Gap in finalized history -> FENCE!
    if !self.fence_and_wipe() {
      return Err(Fenced)
    }
    return Err(Fenced)
  }

  // Validate slot & tag for the next sequential finalized event.
  match self.params.mode() {
    SlotTagMode => {
      if self.closed_slots >= self.params.capacity() {
        return Err(Limit)
      }
      let expected_slot = self.params.first_slot() +
        self.closed_slots.to_uint64()
      if event.slot != expected_slot {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        return Err(Fenced)
      }
      let expected_tag = slot_tag_bytes(self.params.epoch(), expected_slot)
      if !ct_eq_bytes(event.tag, expected_tag) {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        return Err(Fenced)
      }
    }
    MessageMode =>
      if event.slot != 0UL || event.tag.length() < 77 {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        return Err(Fenced)
      }
  }

  let positions = match eval_all_positions(self.params, event.tag) {
    Ok(p) => p
    Err(e) => return Err(e)
  }
  let next_bm = FixedArray::makei(self.bitmap.length(), fn(i) { self.bitmap[i] })
  let newly_burned : Array[UInt32] = []
  let mut added_live = false
  for i = 0; i < positions.length(); i = i + 1 {
    let p = positions[i]
    if !bitmap_get(next_bm, p) {
      bitmap_set(next_bm, p)
      newly_burned.push(p)
      added_live = true
    }
  }
  let next_burn_count = if added_live {
    if self.burn_count >= self.params.capacity() {
      return Err(Limit)
    }
    self.burn_count + 1U
  } else {
    self.burn_count
  }
  if bitmap_occupied_count(next_bm, self.params.ell()) >
    self.params.max_occupied() {
    return Err(Limit)
  }

  let next_closed = self.closed_slots + 1U
  let next_head = derive_history_step(
    self.finalized_history_head,
    event.event_digest,
  )
  match
    self.commit_state_transition(
      Active,
      next_closed,
      next_head,
      false,
      next_burn_count,
      next_bm,
      newly_burned,
      false,
      None,
    ) {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  self.applied_event_digests.push(event.event_digest)
  Ok(())
}

///|
/// Explicitly retires the epoch (`design.md` lines 193, 207, 219):
/// commits an empty terminal snapshot (`state=2`, all bits burned, zero live
/// records), permanently erases the last epoch key at the provider, installs
/// `.anchor`, truncates WAL, and wipes the entire guarded arena.
pub fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::retire(
  self : CustodyController[P, C],
) -> Result[Unit, CustodyStatus] {
  if self.phase == Fenced {
    return Err(Fenced)
  }
  if self.phase == Retired {
    return Ok(())
  }
  if self.tx_active {
    return Err(Policy)
  }
  self.tx_active = true
  let res = self.retire_locked()
  self.tx_active = false
  res
}

///|
fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::retire_locked(
  self : CustodyController[P, C],
) -> Result[Unit, CustodyStatus] {
  match self.store.verify_lock() {
    Err(_) => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
    Ok(_) => ()
  }
  match self.provider.read(self.lease) {
    Ok(Some(auth)) =>
      if !verify_anchor_authentic(self.pin, self.provider, self.identity, auth) ||
        auth.epoch != self.params.epoch() ||
        auth.generation != self.anchor.generation ||
        !auth.digest().ct_eq(self.anchor.digest()) {
        if !self.fence_and_wipe() {
          return Err(Fenced)
        }
        return Err(Fenced)
      }
    _ => {
      if !self.fence_and_wipe() {
        return Err(Fenced)
      }
      return Err(Fenced)
    }
  }

  // Retired bitmap: all ell bits set (1), reserved trailing padding bits remain 0!
  let retired_bm = FixedArray::make(self.params.bitmap_len(), b'\x00')
  for i = 0U; i < self.params.ell(); i = i + 1U {
    bitmap_set(retired_bm, i)
  }
  match
    self.commit_state_transition(
      Retired,
      self.closed_slots,
      self.finalized_history_head,
      false,
      self.burn_count,
      retired_bm,
      [],
      true,
      None,
    ) {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  self.phase = Retired
  Ok(())
}

///|
/// Production crash-safe startup recovery (`design.md` line 223; `H-03`, `M-06`,
/// `M-08`, PXP-007, PXP-013, PXP-014, PXP-031).
/// - Enforces caller-pinned production provider qualification & VK fail-closed
/// - Never provisions (returns `NotReady` if provider has no anchor)
/// - Trusts ONLY the authoritative authenticated provider anchor
/// - FENCES immediately on provider rollback (`local.gen > auth.gen`), epoch
///   rollback (`local.epoch > auth.epoch`), equal-generation fork equivocation
///   (`local.gen == auth.gen && local.digest != auth.digest`), or adjacent
///   hash-chain fork (`local.gen + 1 == auth.gen && auth.prev != local.digest`)
/// - Unseals live slots directly through transient wiped `VolatileSlotBuf` into
///   the opaque executor arena (zero managed-heap `Bytes` secret residue)
/// - Repairs strictly older/missing local `.anchor` from verified provider state
/// - Cleans confirmed-uncommitted snapshots and truncates WAL / torn tails (`M-08`)
/// - Replays any newly finalized closures beyond anchored cursor before Ready
pub fn[P : ProviderAdapter, C : SlotCryptoExecutor] CustodyController::open(
  custody_dir : String,
  activation : EpochActivation,
  pin : ProviderPinConfig,
  provider : P,
  crypto : C,
) -> Result[CustodyController[P, C], CustodyStatus] {
  match verify_provider_pin_and_tier(pin, provider) {
    Err(e) => return Err(e)
    Ok(_) => ()
  }

  let params = activation.params
  match preflight_pos_schedule(params) {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let identity = derive_custody_identity(params.network_id(), activation.member_id)
  let ppid = params.ppid()

  let store = match PosixCustodyStore::open_exclusive(custody_dir) {
    Ok(s) => s
    Err(e) => return Err(e)
  }

  let (lease, auth_opt) = match provider.acquire(identity) {
    Ok(v) => v
    Err(_) =>
      match store.close() {
        Ok(_) | Err(_) => return Err(Fenced)
      }
  }

  // Open NEVER provisions (design.md line 161).
  let auth_anchor = match auth_opt {
    Some(a) => a
    None => return Err(cleanup_lease_store(provider, lease, store, NotReady))
  }

  // Authenticate authoritative provider anchor under caller-pinned VK.
  if !verify_anchor_authentic(pin, provider, identity, auth_anchor) ||
    auth_anchor.generation == 0UL ||
    auth_anchor.epoch != params.epoch() {
    return Err(cleanup_lease_store(provider, lease, store, Fenced))
  }

  // Inspect local `.anchor` if present (`H-03` anti-rollback & fork detection):
  // - Symlink / I/O error -> FENCE!
  // - Authentic local.generation > auth.generation -> provider rollback -> FENCE!
  // - Authentic local.epoch > auth.epoch -> epoch rollback -> FENCE!
  // - Authentic local.generation == auth.generation && local.digest != auth.digest ->
  //   FORK / EQUIVOCATION EVIDENCE -> FENCE IMMEDIATELY (NEVER overwrite/repair)!
  // - Authentic local.generation + 1 == auth.generation &&
  //   auth.previous_anchor_digest != local.digest -> chain fork -> FENCE!
  // - Missing, corrupted, or strictly older (< auth.generation) -> repair ONLY
  //   after exact provider-backed snapshot verification succeeds!
  let mut needs_anchor_repair = false
  match store.read_anchor_optional() {
    Err(_) => return Err(cleanup_lease_store(provider, lease, store, Fenced))
    Ok(None) => needs_anchor_repair = true
    Ok(Some(local_bytes)) =>
      match AnchorRecord::decode(local_bytes) {
        Err(_) => needs_anchor_repair = true
        Ok(local_a) =>
          if verify_anchor_authentic(pin, provider, identity, local_a) {
            if local_a.generation > auth_anchor.generation ||
              local_a.epoch > auth_anchor.epoch {
              return Err(cleanup_lease_store(provider, lease, store, Fenced))
            }
            if local_a.generation == auth_anchor.generation {
              if !local_a.digest().ct_eq(auth_anchor.digest()) {
                // H-03: equal-generation different-digest authentic anchor is
                // cryptographic fork/equivocation evidence -> FENCE immediately!
                return Err(cleanup_lease_store(provider, lease, store, Fenced))
              }
              if !ct_eq_bytes(local_a.attestation, auth_anchor.attestation) {
                needs_anchor_repair = true
              }
            } else {
              // Strictly older authentic local anchor (local.gen < auth.gen).
              if local_a.generation + 1UL == auth_anchor.generation &&
                !auth_anchor.previous_anchor_digest.ct_eq(local_a.digest()) {
                return Err(cleanup_lease_store(provider, lease, store, Fenced))
              }
              needs_anchor_repair = true
            }
          } else {
            needs_anchor_repair = true
          }
      }
  }

  // Read the exact snapshot named by the authoritative provider anchor.
  let snap_bytes = match
    store.read_immutable_snapshot(auth_anchor.snapshot_digest) {
    Ok(b) => b
    Err(_) => return Err(cleanup_lease_store(provider, lease, store, Fenced))
  }
  if !sha256_bytes(snap_bytes).ct_eq(auth_anchor.snapshot_digest) {
    return Err(cleanup_lease_store(provider, lease, store, Fenced))
  }
  let snap = match SealedSnapshot::decode(snap_bytes) {
    Ok(s) => s
    Err(_) => return Err(cleanup_lease_store(provider, lease, store, Fenced))
  }

  // Cross-authenticate snapshot metadata against authoritative provider anchor & manifest.
  if !snap.identity.ct_eq(identity) ||
    !snap.ppid.ct_eq(ppid) ||
    snap.generation != auth_anchor.generation ||
    !snap.previous_anchor_digest.ct_eq(auth_anchor.previous_anchor_digest) ||
    snap.ell != params.ell() {
    return Err(cleanup_lease_store(provider, lease, store, Fenced))
  }
  match params.mode() {
    MessageMode =>
      if snap.local_burn {
        return Err(cleanup_lease_store(provider, lease, store, Fenced))
      }
    SlotTagMode => ()
  }

  // Inspect wal.v3 purely for safe cleanup of confirmed-uncommitted snapshots
  // and detection of stale/torn entries to truncate after recovery (`M-08`);
  // wal.v3 NEVER grants recovery authority (design.md lines 209, 223).
  let mut needs_wal_truncate = false
  match store.read_wal_optional() {
    Err(_) =>
      // Symlink or unreadable wal.v3 -> fence!
      return Err(cleanup_lease_store(provider, lease, store, Fenced))
    Ok(None) => ()
    Ok(Some(wal_bytes)) => {
      if wal_bytes.length() > 0 {
        needs_wal_truncate = true
      }
      let (intents, _torn) = parse_wal_intents(wal_bytes)
      for i = 0; i < intents.length(); i = i + 1 {
        let intent = intents[i]
        if intent.identity.ct_eq(identity) &&
          intent.generation > auth_anchor.generation &&
          !intent.snapshot_digest.ct_eq(auth_anchor.snapshot_digest) {
          // Confirmed uncommitted by authoritative provider -> unlink fail-closed!
          if !store.unlink_snapshot(intent.snapshot_digest) {
            return Err(cleanup_lease_store(provider, lease, store, Fenced))
          }
        }
      }
    }
  }

  // Allocate executor recovery arena and unseal EVERY live slot record directly
  // through a transient wiped `VolatileSlotBuf` (zero `Bytes` secret residue).
  let arena = match crypto.create_recovery_arena(params) {
    Ok(a) => a
    Err(_) => return Err(cleanup_lease_store(provider, lease, store, Fenced))
  }
  if arena.ell() != params.ell() || !arena.ppid().ct_eq(ppid) {
    return Err(
      cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
    )
  }

  let slot_scratch = VolatileSlotBuf::alloc()
  for i = 0; i < snap.live_records.length(); i = i + 1 {
    let rec = snap.live_records[i]
    let aad = build_slot_seal_aad(
      identity,
      ppid,
      auth_anchor.generation,
      rec.index,
      auth_anchor.previous_anchor_digest,
    )
    match
      provider.unseal(
        lease,
        auth_anchor,
        rec.index,
        aad,
        rec.ciphertext,
        rec.tag,
        slot_scratch,
      ) {
      Ok(_) => ()
      Err(_) => {
        let sw = slot_scratch.wipe_verified()
        let err_st : CustodyStatus = if sw { Fenced } else { Fenced }
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, err_st,
          ),
        )
      }
    }
    let load_res = crypto.load_slot_verified(arena, params, rec.index, slot_scratch)
    if !slot_scratch.wipe_verified() {
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
    }
    match load_res {
      Ok(_) => ()
      Err(_) =>
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
    }
  }

  // Validate bitmap, occupancy/burn bounds & finalized history prefix (PXP-007).
  let snap_bm = bytes_to_fixed(snap.bitmap)
  let closed_int = snap.closed_slots.reinterpret_as_int()
  if snap.state != Retired {
    if snap.burn_count > params.capacity() ||
      bitmap_occupied_count(snap_bm, params.ell()) > params.max_occupied() {
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
    }
    if snap.state == Inactive {
      if snap.closed_slots != 0U ||
        snap.burn_count != 0U ||
        !snap.finalized_history_head.ct_eq(derive_history_init(ppid)) {
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
      }
    }
    if activation.finalized_history.length() < closed_int {
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
    }
    let empty_bm = FixedArray::make(params.bitmap_len(), b'\x00')
    let prefix_events : Array[FinalizedEvent] = Array(capacity=closed_int)
    for i = 0; i < closed_int; i = i + 1 {
      prefix_events.push(activation.finalized_history[i])
    }
    let (_, expected_head, _, expected_prefix_bm, _) = match
      validate_and_apply_history_slice(
        params,
        0U,
        derive_history_init(ppid),
        0U,
        empty_bm,
        prefix_events,
        0,
      ) {
      Ok(v) => v
      Err(_) =>
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
    }
    if !expected_head.ct_eq(snap.finalized_history_head) {
      return Err(
        cleanup_arena_lease_store(provider, lease, store, crypto, arena, Fenced),
      )
    }
    for pos = 0U; pos < params.ell(); pos = pos + 1U {
      if bitmap_get(expected_prefix_bm, pos) && !bitmap_get(snap_bm, pos) {
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
      }
    }
    match params.mode() {
      SlotTagMode =>
        if snap.local_burn {
          if snap.closed_slots >= params.capacity() {
            return Err(
              cleanup_arena_lease_store(
                provider, lease, store, crypto, arena, Fenced,
              ),
            )
          }
          let cur_slot = params.first_slot() + snap.closed_slots.to_uint64()
          let cur_tag = slot_tag_bytes(params.epoch(), cur_slot)
          match eval_all_positions(params, cur_tag) {
            Err(_) =>
              return Err(
                cleanup_arena_lease_store(
                  provider, lease, store, crypto, arena, Fenced,
                ),
              )
            Ok(pos_list) =>
              for j = 0; j < pos_list.length(); j = j + 1 {
                if !bitmap_get(snap_bm, pos_list[j]) {
                  return Err(
                    cleanup_arena_lease_store(
                      provider, lease, store, crypto, arena, Fenced,
                    ),
                  )
                }
              }
          }
        }
      MessageMode => ()
    }
    // Verify live arena slots belong to the declared enrolled registration (by index only).
    if snap.live_records.length() > 0 {
      let live_indices : Array[UInt32] = Array(
        capacity=snap.live_records.length(),
      )
      for i = 0; i < snap.live_records.length(); i = i + 1 {
        live_indices.push(snap.live_records[i].index)
      }
      if !crypto.registration_matches_arena(
        arena,
        params,
        activation.registration,
        live_indices,
      ) {
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
      }
    }
  }

  // Repair missing or strictly older local `.anchor` from verified provider state.
  if needs_anchor_repair {
    let auth_bytes = match auth_anchor.encode() {
      Ok(b) => b
      Err(_) =>
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
    }
    match store.write_anchor(auth_bytes) {
      Committed => ()
      DefinitePreBarrier | AmbiguousPostBarrier =>
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
    }
  }

  // Truncate stale WAL records and any torn WAL tail cleanly on recovery (`M-08`).
  if needs_wal_truncate {
    match store.truncate_wal(0) {
      Ok(_) => ()
      Err(_) =>
        return Err(
          cleanup_arena_lease_store(
            provider, lease, store, crypto, arena, Fenced,
          ),
        )
    }
  }

  let applied_digests : Array[Bytes32] = Array(capacity=closed_int)
  for i = 0; i < closed_int && i < activation.finalized_history.length(); i = i + 1 {
    applied_digests.push(activation.finalized_history[i].event_digest)
  }

  let initial_phase : CustodyPhase = match snap.state {
    Inactive => Inactive
    Active => Ready
    Retired => Retired
  }

  let ctrl : CustodyController[P, C] = {
    params,
    identity,
    ppid,
    member_id: activation.member_id,
    member_index: activation.member_index,
    roster_digest: activation.roster_digest,
    registration: activation.registration,
    pin,
    store,
    provider,
    crypto,
    lease,
    arena,
    phase: initial_phase,
    tx_active: false,
    anchor: auth_anchor,
    closed_slots: snap.closed_slots,
    finalized_history_head: snap.finalized_history_head,
    applied_event_digests: applied_digests,
    local_burn: snap.local_burn,
    burn_count: snap.burn_count,
    bitmap: snap_bm,
    lease_released: false,
  }

  // Replay any newly finalized closures strictly beyond `closed_slots` BEFORE
  // enabling Ready for signing (design.md line 223, PXP-007).
  if ctrl.phase == Ready && activation.finalized_history.length() > closed_int {
    for i = closed_int; i < activation.finalized_history.length(); i = i + 1 {
      match ctrl.apply_finalized_event(activation.finalized_history[i]) {
        Ok(_) => ()
        Err(e) =>
          match ctrl.close() {
            Ok(_) => return Err(e)
            Err(_) => return Err(Fenced)
          }
      }
    }
  }

  Ok(ctrl)
}
