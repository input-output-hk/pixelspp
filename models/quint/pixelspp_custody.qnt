// Formal Quint custody protocol model for Repaired Pixels++ (Silverfire Cell 5).
//
// Requirements mapped:
//   PXP-006 (capacity, occupancy & slot eligibility)
//   PXP-007 (authenticated finalized history prefix reconciliation)
//   PXP-012 (puncture commit & anchor attestation before signature release)
//   PXP-013 (fail-closed recovery; no stale snapshot resurrection)
//   PXP-014 (durable cryptographic erasure; old-key destruction & survivor-only snapshots)
//   PXP-021 (slot-tag exclusion across conflicting payloads at the same (epoch, slot))
//   PXP-029 (authenticated epoch manifest & distinct PoP roster admission)
//   PXP-031 (external erasure anchor & authenticated finality trust boundaries)
//   PXP-033 (exclusive writer transaction ownership)
//
// Production barrier correspondence:
//   BARRIER_EXCLUSIVE_LEASE          -> provider acquire(identity) + custody writer lock
//   BARRIER_FINALIZED_PREFIX_FENCE   -> consensus adapter prefix reconciliation before Ready
//   BARRIER_SLOT_TAG_CHECK           -> canonical (epoch, slot) Bloom selector & occupancy check
//   BARRIER_SELF_VERIFY_AND_STAGE    -> local self-verify + stage(lease) + seal survivors + fsync/rename/dir-fsync
//   BARRIER_WAL_V3_INTENT_FSYNC      -> intent-only wal.v3 append + fsync (no plaintext, no authority)
//   BARRIER_PROVIDER_COMMIT          -> atomic provider CAS commit + old generation key destruction
//   BARRIER_LOCAL_ANCHOR_AND_WIPE    -> local .anchor atomic replace + explicit_bzero volatile slot wipe
//   BARRIER_RELEASE_CANDIDATE        -> release signature only after commit, anchor, and wipe
//   BARRIER_RECOVERY_ANCHOR_CHECK    -> startup volatile clear + authoritative provider anchor check & unseal
//   BARRIER_RETIRE_EPOCH             -> empty terminal snapshot commit + last epoch key destruction
//
// Trust boundaries (explicit NonUpgradableEvidence premises, abstracted as opaque operations):
//   - ExternalErasureAnchor: monotonic provider CAS & irreversible old-key destruction
//   - AuthenticatedFinality: authentic, ordered, non-equivocating finalized slot closures
//   - Cryptography: opaque authenticated sealing/signing/self-verification
//
// What this model does NOT cover:
//   - BLS12-381 arithmetic, RFC 9380 hashing, or ROM security reductions (covered in Lean 4)
//   - POSIX mmap/mlock/MADV_DONTFORK page geometry (covered in moon prove & native tests)

module pixelspp_custody_core {
  // Single-fault mutation switches (all false in the clean specification `pixelspp_custody`).
  const MUT_DROP_COMMIT: bool        // PXP-DROP-COMMIT
  const MUT_DROP_ANCHOR: bool        // PXP-DROP-ANCHOR
  const MUT_DROP_SLOT_TAG: bool      // PXP-DROP-SLOT-TAG
  const MUT_RETAIN_KEY: bool         // PXP-MUT-RETAIN-KEY
  const MUT_LOST_ERASE: bool         // PXP-MUT-LOST-ERASE
  const MUT_STALE_HISTORY: bool      // PXP-MUT-STALE-HISTORY
  const MUT_OWNER: bool              // PXP-MUT-OWNER

  // Bounded finite domain: 2 writers, 3 PoS slots, 2 conflicting payloads per slot, ell=6, k=2.
  pure val EPOCH_ID: int = 1
  pure val WRITERS: Set[int] = Set(1, 2)
  pure val MAX_SLOTS: int = 3
  pure val SLOTS: Set[int] = Set(0, 1, 2)
  pure val PAYLOADS: Set[int] = Set(10, 20)
  pure val CAPACITY: int = 3
  pure val ALL_POSITIONS: Set[int] = Set(0, 1, 2, 3, 4, 5)

  type Anchor = {
    gen: int,
    prev_gen: int,
    epoch: int,
    snap_id: int,
  }

  type SnapKind = SnapInactive | SnapActive | SnapRetired

  type Snapshot = {
    snap_id: int,
    gen: int,
    prev_gen: int,
    epoch: int,
    kind: SnapKind,
    closed_slots: int,
    local_burn_slot: int,
    burn_count: int,
    burned_slots: Set[int],
    burned_positions: Set[int],
    live_positions: Set[int],
    sealed_with_key: int,
  }

  // Intent-only wal.v3 record: carries no plaintext, no secret key, and no unpublished signature.
  type WalRecord = {
    gen: int,
    prev_gen: int,
    epoch: int,
    snap_id: int,
  }

  type ProviderState = {
    current_anchor: Anchor,
    live_keys: Set[int],
    lease_holders: Set[int],
    available: bool,
    ambiguous_pending_gen: int,
  }

  type DiskState = {
    next_snap_id: int,
    snapshots: int -> Snapshot,
    committed_snaps: Set[int],
    wal_v3: Set[WalRecord],
    local_anchor: Anchor,
  }

  type CustodyPhase = Ready | InTx | Syncing | Fenced | Retired
  type TxStage = TxIdle | TxStaged | TxCommittedAndWiped

  type PendingTx = {
    slot: int,
    payload: int,
    positions: Set[int],
    staged_gen: int,
    staged_snap_id: int,
    self_verified: bool,
  }

  type PublishedSig = {
    epoch: int,
    slot: int,
    payload: int,
    commit_gen: int,
    commit_snap_id: int,
  }

  type CustodyState = {
    phase: CustodyPhase,
    epoch_manifest_auth: bool,
    roster_distinct_valid: bool,
    loaded_gen: int,
    loaded_snap_id: int,
    live_arena_positions: Set[int],
    active_writers: Set[int],
    writer_stage: int -> TxStage,
    writer_tx: int -> PendingTx,
    reconciled_cursor: int,
    local_burn_slot: int,
    reconstructed_burned: bool,
    published_sigs: Set[PublishedSig],
    // Reachability witness flags (monotonic observations; never read in guards).
    w_crashed_before_commit: bool,
    w_crashed_after_commit: bool,
    w_recovered_cleanly: bool,
    w_ambiguous_resolved: bool,
    w_empty_closure_reconciled: bool,
  }

  type ConsensusState = {
    observed_finalized_head: int,
    divergent_alert: bool,
  }

  pure val EMPTY_TX: PendingTx = {
    slot: -1,
    payload: 0,
    positions: Set(),
    staged_gen: 0,
    staged_snap_id: 0,
    self_verified: false,
  }

  // Canonical Bloom positions derived strictly from (epoch, slot) in slot-tag mode.
  // Under PXP-DROP-SLOT-TAG, conflicting payload 20 derives distinct positions instead.
  pure def canonicalSlotPositions(sl: int): Set[int] =
    Set(2 * sl, 2 * sl + 1)

  pure def requestPositions(sl: int, payload: int): Set[int] =
    if (MUT_DROP_SLOT_TAG and payload == 20)
      Set((2 * sl + 2) % 6, (2 * sl + 3) % 6)
    else
      canonicalSlotPositions(sl)

  var provider: ProviderState
  var disk: DiskState
  var custody: CustodyState
  var consensus: ConsensusState

  // --------------------------------------------------------------------------
  // Pure guards & transition helpers
  // --------------------------------------------------------------------------

  pure def canBeginSignTx(
    p: ProviderState,
    d: DiskState,
    c: CustodyState,
    k: ConsensusState,
    w: int,
    sl: int,
    payload: int
  ): bool = {
    val curSnap = d.snapshots.get(p.current_anchor.snap_id)
    val reqPos = requestPositions(sl, payload)
    val leaseOk =
      if (MUT_OWNER)
        (c.phase == Ready or c.phase == InTx)
      else
        (c.phase == Ready and c.active_writers == Set() and p.lease_holders == Set())
    val slotTagOk =
      if (MUT_DROP_SLOT_TAG)
        // Mutant drops canonical same-slot exclusion & local_burn check, checking only
        // whether the payload-dependent positions are still live in the arena.
        reqPos.intersect(c.live_arena_positions).size() > 0
      else
        and {
          c.local_burn_slot == -1,
          not(curSnap.burned_slots.contains(sl)),
          reqPos.intersect(c.live_arena_positions).size() > 0,
        }
    and {
      p.available,
      c.epoch_manifest_auth,
      c.roster_distinct_valid,
      not(k.divergent_alert),
      c.writer_stage.get(w) == TxIdle,
      leaseOk,
      sl == c.reconciled_cursor,
      sl >= 0 and sl < MAX_SLOTS,
      curSnap.burn_count < CAPACITY,
      slotTagOk,
    }
  }

  pure def canProviderCommit(
    p: ProviderState,
    c: CustodyState,
    w: int
  ): bool = {
    val tx = c.writer_tx.get(w)
    and {
      p.available,
      c.phase == InTx,
      c.active_writers.contains(w),
      c.writer_stage.get(w) == TxStaged,
      tx.self_verified,
      tx.staged_gen == p.current_anchor.gen + 1,
    }
  }

  pure def canPublishRelease(c: CustodyState, w: int): bool =
    and {
      c.phase == InTx,
      c.active_writers.contains(w),
      if (MUT_DROP_COMMIT)
        (c.writer_stage.get(w) == TxStaged or c.writer_stage.get(w) == TxCommittedAndWiped)
      else
        c.writer_stage.get(w) == TxCommittedAndWiped,
    }

  pure def canRecoverSnap(
    p: ProviderState,
    d: DiskState,
    c: CustodyState,
    k: ConsensusState,
    snap_id: int
  ): bool = {
    val hasSnap = d.snapshots.keys().contains(snap_id)
    and {
      c.phase == Fenced,
      p.available,
      not(k.divergent_alert),
      hasSnap,
      d.snapshots.get(snap_id).kind == SnapActive,
      if (MUT_DROP_ANCHOR)
        // Mutant ignores provider anchor comparison and accepts any previously committed or local_anchor snapshot.
        (snap_id == d.local_anchor.snap_id or d.committed_snaps.contains(snap_id))
      else
        and {
          snap_id == p.current_anchor.snap_id,
          d.snapshots.get(snap_id).gen == p.current_anchor.gen,
          p.live_keys.contains(d.snapshots.get(snap_id).sealed_with_key),
        },
    }
  }

  pure def canReconcileClosure(
    p: ProviderState,
    d: DiskState,
    c: CustodyState,
    k: ConsensusState
  ): bool = {
    val curSnap = d.snapshots.get(p.current_anchor.snap_id)
    val slotToClose = c.reconciled_cursor
    val alreadyBurned = curSnap.burned_slots.contains(slotToClose)
    and {
      p.available,
      not(k.divergent_alert),
      c.phase == Syncing,
      c.active_writers == Set(),
      p.lease_holders == Set(),
      slotToClose < k.observed_finalized_head,
      slotToClose < MAX_SLOTS,
      alreadyBurned or curSnap.burn_count < CAPACITY,
    }
  }

  pure def canEnableReady(
    p: ProviderState,
    c: CustodyState,
    k: ConsensusState
  ): bool =
    and {
      p.available,
      c.phase == Syncing,
      c.active_writers == Set(),
      p.lease_holders == Set(),
      c.epoch_manifest_auth,
      c.roster_distinct_valid,
      not(k.divergent_alert),
      if (MUT_STALE_HISTORY)
        true
      else
        c.reconciled_cursor == k.observed_finalized_head,
    }

  // --------------------------------------------------------------------------
  // Initialization (clean admitted enrolled & activated epoch, generation 1)
  // --------------------------------------------------------------------------

  action init: bool = {
    val initSnap: Snapshot = {
      snap_id: 1,
      gen: 1,
      prev_gen: 0,
      epoch: EPOCH_ID,
      kind: SnapActive,
      closed_slots: 0,
      local_burn_slot: -1,
      burn_count: 0,
      burned_slots: Set(),
      burned_positions: Set(),
      live_positions: ALL_POSITIONS,
      sealed_with_key: 1,
    }
    val initAnchor: Anchor = {
      gen: 1,
      prev_gen: 0,
      epoch: EPOCH_ID,
      snap_id: 1,
    }
    all {
      provider' = {
        current_anchor: initAnchor,
        live_keys: Set(1),
        lease_holders: Set(),
        available: true,
        ambiguous_pending_gen: 0,
      },
      disk' = {
        next_snap_id: 2,
        snapshots: Map(1 -> initSnap),
        committed_snaps: Set(1),
        wal_v3: Set(),
        local_anchor: initAnchor,
      },
      custody' = {
        phase: Ready,
        epoch_manifest_auth: true,
        roster_distinct_valid: true,
        loaded_gen: 1,
        loaded_snap_id: 1,
        live_arena_positions: ALL_POSITIONS,
        active_writers: Set(),
        writer_stage: WRITERS.mapBy(_ => TxIdle),
        writer_tx: WRITERS.mapBy(_ => EMPTY_TX),
        reconciled_cursor: 0,
        local_burn_slot: -1,
        reconstructed_burned: false,
        published_sigs: Set(),
        w_crashed_before_commit: false,
        w_crashed_after_commit: false,
        w_recovered_cleanly: false,
        w_ambiguous_resolved: false,
        w_empty_closure_reconciled: false,
      },
      consensus' = {
        observed_finalized_head: 0,
        divergent_alert: false,
      },
    }
  }

  // --------------------------------------------------------------------------
  // Guarded transitions mapped to production barriers
  // --------------------------------------------------------------------------

  // BARRIER_EXCLUSIVE_LEASE + BARRIER_SLOT_TAG_CHECK + BARRIER_SELF_VERIFY_AND_STAGE + BARRIER_WAL_V3_INTENT_FSYNC
  action begin_sign_tx(w: int, sl: int, payload: int): bool = {
    val curSnap = disk.snapshots.get(provider.current_anchor.snap_id)
    val reqPos = requestPositions(sl, payload)
    val nextGen = provider.current_anchor.gen + 1
    val nextSnapId = disk.next_snap_id
    val survivors =
      if (MUT_LOST_ERASE) curSnap.live_positions
      else curSnap.live_positions.exclude(reqPos)
    val stagedSnap: Snapshot = {
      snap_id: nextSnapId,
      gen: nextGen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      kind: SnapActive,
      closed_slots: curSnap.closed_slots,
      local_burn_slot: sl,
      burn_count: curSnap.burn_count + 1,
      burned_slots: curSnap.burned_slots.union(Set(sl)),
      burned_positions: curSnap.burned_positions.union(reqPos),
      live_positions: survivors,
      sealed_with_key: nextGen,
    }
    val walRec: WalRecord = {
      gen: nextGen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      snap_id: nextSnapId,
    }
    val tx: PendingTx = {
      slot: sl,
      payload: payload,
      positions: reqPos,
      staged_gen: nextGen,
      staged_snap_id: nextSnapId,
      self_verified: true,
    }
    all {
      canBeginSignTx(provider, disk, custody, consensus, w, sl, payload),
      provider' = {
        ...provider,
        lease_holders: provider.lease_holders.union(Set(w)),
      },
      disk' = {
        ...disk,
        next_snap_id: nextSnapId + 1,
        snapshots: disk.snapshots.put(nextSnapId, stagedSnap),
        wal_v3: disk.wal_v3.union(Set(walRec)),
      },
      custody' = {
        ...custody,
        phase: InTx,
        active_writers: custody.active_writers.union(Set(w)),
        writer_stage: custody.writer_stage.put(w, TxStaged),
        writer_tx: custody.writer_tx.put(w, tx),
      },
      consensus' = consensus,
    }
  }

  // BARRIER_PROVIDER_COMMIT + BARRIER_LOCAL_ANCHOR_AND_WIPE
  action provider_commit_and_wipe(w: int): bool = {
    val tx = custody.writer_tx.get(w)
    val newAnchor: Anchor = {
      gen: tx.staged_gen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      snap_id: tx.staged_snap_id,
    }
    val nextKeys =
      if (MUT_RETAIN_KEY) provider.live_keys.union(Set(tx.staged_gen))
      else Set(tx.staged_gen)
    all {
      canProviderCommit(provider, custody, w),
      provider' = {
        ...provider,
        current_anchor: newAnchor,
        live_keys: nextKeys,
        ambiguous_pending_gen: 0,
      },
      disk' = {
        ...disk,
        committed_snaps: disk.committed_snaps.union(Set(tx.staged_snap_id)),
        local_anchor: newAnchor,
      },
      custody' = {
        ...custody,
        loaded_gen: tx.staged_gen,
        loaded_snap_id: tx.staged_snap_id,
        live_arena_positions: custody.live_arena_positions.exclude(tx.positions),
        local_burn_slot: tx.slot,
        writer_stage: custody.writer_stage.put(w, TxCommittedAndWiped),
      },
      consensus' = consensus,
    }
  }

  // Power loss AFTER BARRIER_PROVIDER_COMMIT and BEFORE BARRIER_LOCAL_ANCHOR_AND_WIPE / release.
  // Leaves stale local .anchor on disk while provider has committed and revoked the old key.
  action provider_commit_then_crash(w: int): bool = {
    val tx = custody.writer_tx.get(w)
    val newAnchor: Anchor = {
      gen: tx.staged_gen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      snap_id: tx.staged_snap_id,
    }
    val nextKeys =
      if (MUT_RETAIN_KEY) provider.live_keys.union(Set(tx.staged_gen))
      else Set(tx.staged_gen)
    all {
      canProviderCommit(provider, custody, w),
      provider' = {
        ...provider,
        current_anchor: newAnchor,
        live_keys: nextKeys,
        lease_holders: Set(),
        ambiguous_pending_gen: tx.staged_gen,
      },
      disk' = {
        ...disk,
        committed_snaps: disk.committed_snaps.union(Set(tx.staged_snap_id)),
        // local_anchor intentionally NOT updated before crash!
      },
      custody' = {
        ...custody,
        phase: Fenced,
        loaded_gen: 0,
        loaded_snap_id: 0,
        live_arena_positions: Set(),
        active_writers: Set(),
        writer_stage: WRITERS.mapBy(_ => TxIdle),
        writer_tx: WRITERS.mapBy(_ => EMPTY_TX),
        w_crashed_after_commit: true,
      },
      consensus' = consensus,
    }
  }

  // BARRIER_RELEASE_CANDIDATE
  action publish_release(w: int): bool = {
    val tx = custody.writer_tx.get(w)
    val pubSig: PublishedSig = {
      epoch: EPOCH_ID,
      slot: tx.slot,
      payload: tx.payload,
      commit_gen: tx.staged_gen,
      commit_snap_id: tx.staged_snap_id,
    }
    val remWriters = custody.active_writers.exclude(Set(w))
    val nextPhase =
      if (remWriters.size() > 0) InTx
      else if (custody.reconciled_cursor == consensus.observed_finalized_head) Ready
      else Syncing
    all {
      canPublishRelease(custody, w),
      provider' = {
        ...provider,
        lease_holders: provider.lease_holders.exclude(Set(w)),
      },
      disk' = disk,
      custody' = {
        ...custody,
        phase: nextPhase,
        active_writers: remWriters,
        writer_stage: custody.writer_stage.put(w, TxIdle),
        writer_tx: custody.writer_tx.put(w, EMPTY_TX),
        published_sigs: custody.published_sigs.union(Set(pubSig)),
      },
      consensus' = consensus,
    }
  }

  // Pre-commit abort (e.g., storage or provider staging fault before commit): releases no signature.
  action abort_tx_before_commit(w: int): bool = {
    val remWriters = custody.active_writers.exclude(Set(w))
    val nextPhase =
      if (remWriters.size() > 0) InTx
      else if (custody.reconciled_cursor == consensus.observed_finalized_head) Ready
      else Syncing
    all {
      custody.phase == InTx,
      custody.active_writers.contains(w),
      custody.writer_stage.get(w) == TxStaged,
      provider' = {
        ...provider,
        lease_holders: provider.lease_holders.exclude(Set(w)),
      },
      disk' = disk,
      custody' = {
        ...custody,
        phase: nextPhase,
        active_writers: remWriters,
        writer_stage: custody.writer_stage.put(w, TxIdle),
        writer_tx: custody.writer_tx.put(w, EMPTY_TX),
      },
      consensus' = consensus,
    }
  }

  // Host crash / power loss before provider commit (or while idle/syncing).
  // Clears all volatile secret memory and leaves any uncommitted wal.v3 / staged snapshot without authority.
  action crash_host: bool = all {
    custody.phase != Fenced and custody.phase != Retired,
    provider' = {
      ...provider,
      lease_holders: Set(),
    },
    disk' = disk,
    custody' = {
      ...custody,
      phase: Fenced,
      loaded_gen: 0,
      loaded_snap_id: 0,
      live_arena_positions: Set(),
      active_writers: Set(),
      writer_stage: WRITERS.mapBy(_ => TxIdle),
      writer_tx: WRITERS.mapBy(_ => EMPTY_TX),
      w_crashed_before_commit: custody.w_crashed_before_commit or (custody.phase == InTx),
    },
    consensus' = consensus,
  }

  // BARRIER_RECOVERY_ANCHOR_CHECK: unseal only the exact provider-anchored snapshot and repair local .anchor.
  action recover_from_provider(snap_id: int): bool = {
    val snap = disk.snapshots.get(snap_id)
    val nextPhase =
      if (MUT_STALE_HISTORY) Ready
      else if (snap.closed_slots == consensus.observed_finalized_head) Ready
      else Syncing
    val repairedAnchor =
      if (MUT_DROP_ANCHOR) disk.local_anchor
      else provider.current_anchor
    all {
      canRecoverSnap(provider, disk, custody, consensus, snap_id),
      provider' = {
        ...provider,
        ambiguous_pending_gen: 0,
      },
      disk' = {
        ...disk,
        local_anchor: repairedAnchor,
      },
      custody' = {
        ...custody,
        phase: nextPhase,
        loaded_gen: snap.gen,
        loaded_snap_id: snap.snap_id,
        live_arena_positions: snap.live_positions,
        reconciled_cursor: snap.closed_slots,
        local_burn_slot: snap.local_burn_slot,
        w_recovered_cleanly: true,
        w_ambiguous_resolved: custody.w_ambiguous_resolved or (provider.ambiguous_pending_gen > 0),
      },
      consensus' = consensus,
    }
  }

  // Authenticated consensus finality observes closure of the next slot (block or empty slot).
  // Immediately holds a Ready signer outside Ready (in Syncing) until closure is durably reconciled.
  action observe_finalized_closure: bool = all {
    consensus.observed_finalized_head < MAX_SLOTS,
    not(consensus.divergent_alert),
    custody.phase != Retired,
    provider' = provider,
    disk' = disk,
    custody' = {
      ...custody,
      phase: if (custody.phase == Ready) Syncing else custody.phase,
    },
    consensus' = {
      ...consensus,
      observed_finalized_head: consensus.observed_finalized_head + 1,
    },
  }

  // BARRIER_FINALIZED_PREFIX_FENCE + BARRIER_PROVIDER_COMMIT for finalized slot closure.
  action reconcile_finalized_closure: bool = {
    val curSnap = disk.snapshots.get(provider.current_anchor.snap_id)
    val slotToClose = custody.reconciled_cursor
    val slotPos = canonicalSlotPositions(slotToClose)
    val alreadyBurned = curSnap.burned_slots.contains(slotToClose)
    val nextGen = provider.current_anchor.gen + 1
    val nextSnapId = disk.next_snap_id
    val nextLive =
      if (MUT_LOST_ERASE) curSnap.live_positions
      else curSnap.live_positions.exclude(slotPos)
    val nextSnap: Snapshot = {
      snap_id: nextSnapId,
      gen: nextGen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      kind: SnapActive,
      closed_slots: slotToClose + 1,
      local_burn_slot: -1,
      burn_count: if (alreadyBurned) curSnap.burn_count else curSnap.burn_count + 1,
      burned_slots: curSnap.burned_slots.union(Set(slotToClose)),
      burned_positions: curSnap.burned_positions.union(slotPos),
      live_positions: nextLive,
      sealed_with_key: nextGen,
    }
    val newAnchor: Anchor = {
      gen: nextGen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      snap_id: nextSnapId,
    }
    val walRec: WalRecord = {
      gen: nextGen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      snap_id: nextSnapId,
    }
    val nextKeys =
      if (MUT_RETAIN_KEY) provider.live_keys.union(Set(nextGen))
      else Set(nextGen)
    all {
      canReconcileClosure(provider, disk, custody, consensus),
      provider' = {
        ...provider,
        current_anchor: newAnchor,
        live_keys: nextKeys,
        ambiguous_pending_gen: 0,
      },
      disk' = {
        ...disk,
        next_snap_id: nextSnapId + 1,
        snapshots: disk.snapshots.put(nextSnapId, nextSnap),
        committed_snaps: disk.committed_snaps.union(Set(nextSnapId)),
        wal_v3: disk.wal_v3.union(Set(walRec)),
        local_anchor: newAnchor,
      },
      custody' = {
        ...custody,
        loaded_gen: nextGen,
        loaded_snap_id: nextSnapId,
        live_arena_positions: nextLive,
        reconciled_cursor: slotToClose + 1,
        local_burn_slot: -1,
        w_empty_closure_reconciled: custody.w_empty_closure_reconciled or not(alreadyBurned),
      },
      consensus' = consensus,
    }
  }

  // BARRIER_FINALIZED_PREFIX_FENCE: enable Ready only once reconciled_cursor == observed_finalized_head.
  action enable_ready_barrier: bool = all {
    canEnableReady(provider, custody, consensus),
    provider' = provider,
    disk' = disk,
    custody' = { ...custody, phase: Ready },
    consensus' = consensus,
  }

  // BARRIER_RETIRE_EPOCH: commit empty terminal snapshot and destroy the last epoch key.
  action retire_epoch: bool = {
    val curSnap = disk.snapshots.get(provider.current_anchor.snap_id)
    val nextGen = provider.current_anchor.gen + 1
    val nextSnapId = disk.next_snap_id
    val retiredSnap: Snapshot = {
      snap_id: nextSnapId,
      gen: nextGen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      kind: SnapRetired,
      closed_slots: curSnap.closed_slots,
      local_burn_slot: -1,
      burn_count: curSnap.burn_count,
      burned_slots: SLOTS,
      burned_positions: ALL_POSITIONS,
      live_positions: Set(),
      sealed_with_key: nextGen,
    }
    val newAnchor: Anchor = {
      gen: nextGen,
      prev_gen: provider.current_anchor.gen,
      epoch: EPOCH_ID,
      snap_id: nextSnapId,
    }
    all {
      provider.available,
      custody.phase == Ready,
      custody.active_writers == Set(),
      provider.lease_holders == Set(),
      provider' = {
        ...provider,
        current_anchor: newAnchor,
        live_keys: if (MUT_RETAIN_KEY) provider.live_keys else Set(),
        ambiguous_pending_gen: 0,
      },
      disk' = {
        ...disk,
        next_snap_id: nextSnapId + 1,
        snapshots: disk.snapshots.put(nextSnapId, retiredSnap),
        committed_snaps: disk.committed_snaps.union(Set(nextSnapId)),
        local_anchor: newAnchor,
      },
      custody' = {
        ...custody,
        phase: Retired,
        loaded_gen: 0,
        loaded_snap_id: 0,
        live_arena_positions: Set(),
        local_burn_slot: -1,
      },
      consensus' = consensus,
    }
  }

  // Adversarial unseal probe on a superseded snapshot if its old protection key survived.
  // Disabled in the clean model (because provider.live_keys destroys old keys on commit);
  // enabled under PXP-MUT-RETAIN-KEY to demonstrate burned-component reconstruction.
  action probe_unseal_superseded_key(snap_id: int): bool = all {
    disk.snapshots.keys().contains(snap_id),
    disk.snapshots.get(snap_id).gen < provider.current_anchor.gen,
    provider.live_keys.contains(disk.snapshots.get(snap_id).sealed_with_key),
    disk.snapshots.get(snap_id).live_positions.intersect(
      disk.snapshots.get(provider.current_anchor.snap_id).burned_positions
    ).size() > 0,
    provider' = provider,
    disk' = disk,
    custody' = { ...custody, reconstructed_burned: true },
    consensus' = consensus,
  }

  action step: bool = any {
    {
      nondet w = WRITERS.oneOf()
      nondet payload = PAYLOADS.oneOf()
      begin_sign_tx(w, custody.reconciled_cursor, payload)
    },
    {
      nondet w = WRITERS.oneOf()
      provider_commit_and_wipe(w)
    },
    {
      nondet w = WRITERS.oneOf()
      provider_commit_then_crash(w)
    },
    {
      nondet w = WRITERS.oneOf()
      publish_release(w)
    },
    {
      nondet w = WRITERS.oneOf()
      abort_tx_before_commit(w)
    },
    crash_host,
    {
      nondet snap_id = disk.snapshots.keys().oneOf()
      recover_from_provider(snap_id)
    },
    observe_finalized_closure,
    reconcile_finalized_closure,
    enable_ready_barrier,
    retire_epoch,
    {
      nondet snap_id = disk.snapshots.keys().oneOf()
      probe_unseal_superseded_key(snap_id)
    },
  }

  // --------------------------------------------------------------------------
  // Safety invariants (5 required custody invariants)
  // --------------------------------------------------------------------------

  // 1. PXP-012: Every published signature follows an irreversible provider commit,
  //    survivor-only snapshot exclusion, and volatile wipe of the burned slot positions.
  val inv_publish_after_burn: bool =
    custody.published_sigs.forall(sig => and {
      sig.commit_gen > 1,
      sig.commit_gen <= provider.current_anchor.gen,
      disk.committed_snaps.contains(sig.commit_snap_id),
      disk.snapshots.keys().contains(sig.commit_snap_id),
      disk.snapshots.get(sig.commit_snap_id).gen == sig.commit_gen,
      disk.snapshots.get(sig.commit_snap_id).burned_slots.contains(sig.slot),
      disk.snapshots.get(sig.commit_snap_id).live_positions.intersect(
        canonicalSlotPositions(sig.slot)
      ) == Set(),
      (custody.loaded_gen >= sig.commit_gen) implies
        (custody.live_arena_positions.intersect(canonicalSlotPositions(sig.slot)) == Set()),
    })

  // 2. PXP-013, PXP-014, PXP-031: Unseal only at the authoritative active provider anchor;
  //    no old protection keys survive commit; no burned component is retained or reconstructed.
  val inv_unseal_only_at_active_anchor: bool = {
    val activeSnap = disk.snapshots.get(provider.current_anchor.snap_id)
    and {
      // Loaded volatile state MUST match the exact active provider anchor.
      (custody.loaded_gen > 0) implies and {
        custody.loaded_gen == provider.current_anchor.gen,
        custody.loaded_snap_id == provider.current_anchor.snap_id,
        disk.snapshots.get(custody.loaded_snap_id).gen == provider.current_anchor.gen,
        custody.live_arena_positions == activeSnap.live_positions,
      },
      // Old protection keys MUST be destroyed upon commit (kills PXP-MUT-RETAIN-KEY).
      provider.live_keys.forall(k => k >= provider.current_anchor.gen),
      not(custody.reconstructed_burned),
      // Active committed snapshot MUST NOT retain any burned position (kills PXP-MUT-LOST-ERASE).
      activeSnap.live_positions.intersect(activeSnap.burned_positions) == Set(),
    }
  }

  // 3. PXP-021, PXP-006: Same-slot tag exclusion across conflicting payloads.
  val inv_same_slot_exclusion: bool = {
    val activeSnap = disk.snapshots.get(provider.current_anchor.snap_id)
    and {
      custody.published_sigs.forall(s1 =>
        custody.published_sigs.forall(s2 =>
          (s1.epoch == s2.epoch and s1.slot == s2.slot) implies s1.payload == s2.payload
        )
      ),
      // No staged signing request may target a slot already burned or already published.
      WRITERS.forall(w =>
        (custody.writer_stage.get(w) == TxStaged) implies and {
          not(activeSnap.burned_slots.contains(custody.writer_tx.get(w).slot)),
          custody.published_sigs.forall(ps => ps.slot != custody.writer_tx.get(w).slot),
        }
      ),
    }
  }

  // 4. PXP-007, PXP-029, PXP-006: Ready requires authenticated manifest/roster, complete
  //    reconciled finalized prefix, and occupancy within capacity.
  val inv_authenticated_prefix: bool = {
    val activeSnap = disk.snapshots.get(provider.current_anchor.snap_id)
    (custody.phase == Ready) implies and {
      custody.epoch_manifest_auth,
      custody.roster_distinct_valid,
      not(consensus.divergent_alert),
      custody.reconciled_cursor == consensus.observed_finalized_head,
      custody.reconciled_cursor == activeSnap.closed_slots,
      SLOTS.forall(s => (s < custody.reconciled_cursor) implies activeSnap.burned_slots.contains(s)),
      activeSnap.burn_count <= CAPACITY,
    }
  }

  // 5. PXP-033: Exclusive writer ownership over live secret state and provider lease.
  val inv_exclusive_writer: bool = and {
    custody.active_writers.size() <= 1,
    provider.lease_holders.size() <= 1,
    custody.active_writers.subseteq(provider.lease_holders),
  }

  val inv_all: bool = and {
    inv_publish_after_burn,
    inv_unseal_only_at_active_anchor,
    inv_same_slot_exclusion,
    inv_authenticated_prefix,
    inv_exclusive_writer,
  }

  // --------------------------------------------------------------------------
  // Reachable clean witnesses (verified > 0 traces under `quint run`)
  // --------------------------------------------------------------------------

  val w_signed_and_published: bool =
    custody.published_sigs.size() >= 1 and custody.phase == Ready

  val w_finalized_and_next_slot_signed: bool =
    custody.published_sigs.exists(s => s.slot == 1) and custody.reconciled_cursor >= 1

  val w_crash_before_commit_recovered: bool =
    custody.w_crashed_before_commit and custody.w_recovered_cleanly and custody.phase == Ready

  val w_crash_after_commit_recovered: bool =
    custody.w_crashed_after_commit and custody.w_ambiguous_resolved and custody.phase == Ready

  val w_empty_closure_reconciled: bool =
    custody.w_empty_closure_reconciled and custody.phase == Ready

  val w_epoch_retired: bool =
    custody.phase == Retired and provider.live_keys == Set() and custody.live_arena_positions == Set()
}

// ============================================================================
// Clean specification module (all mutations disabled)
// ============================================================================
module pixelspp_custody {
  import pixelspp_custody_core(
    MUT_DROP_COMMIT = false,
    MUT_DROP_ANCHOR = false,
    MUT_DROP_SLOT_TAG = false,
    MUT_RETAIN_KEY = false,
    MUT_LOST_ERASE = false,
    MUT_STALE_HISTORY = false,
    MUT_OWNER = false,
  ).*

  // Deterministic scenario tests (invoked via `quint test`).
  run cleanSignFinalizeNextSlotTest = {
    init
      .then(begin_sign_tx(1, 0, 10))
      .then(provider_commit_and_wipe(1))
      .then(publish_release(1))
      .expect(inv_all and w_signed_and_published)
      .then(observe_finalized_closure)
      .expect(custody.phase == Syncing and inv_all)
      .then(reconcile_finalized_closure)
      .then(enable_ready_barrier)
      .expect(custody.phase == Ready and custody.reconciled_cursor == 1 and inv_all)
      .then(begin_sign_tx(2, 1, 20))
      .then(provider_commit_and_wipe(2))
      .then(publish_release(2))
      .expect(inv_all and w_finalized_and_next_slot_signed)
  }

  run crashBeforeAndAfterCommitRecoveryTest = {
    init
      .then(begin_sign_tx(1, 0, 10))
      .then(crash_host)
      .expect(custody.phase == Fenced and custody.published_sigs == Set() and inv_all)
      .then(recover_from_provider(1))
      .expect(w_crash_before_commit_recovered and inv_all)
      .then(begin_sign_tx(1, 0, 10))
      .then(provider_commit_then_crash(1))
      .expect(custody.phase == Fenced and disk.local_anchor.gen == 1 and provider.current_anchor.gen == 2 and inv_all)
      .then(recover_from_provider(3))
      .expect(w_crash_after_commit_recovered and disk.local_anchor.gen == 2 and custody.published_sigs == Set() and inv_all)
  }

  run emptyClosureAndRetireTest = {
    init
      .then(observe_finalized_closure)
      .then(reconcile_finalized_closure)
      .then(enable_ready_barrier)
      .expect(w_empty_closure_reconciled and custody.reconciled_cursor == 1 and inv_all)
      .then(retire_epoch)
      .expect(w_epoch_retired and inv_all)
  }
}

// ============================================================================
// Adversarial single-fault custody mutant modules (each killed in <= 5 steps!)
// ============================================================================

// Mutant 1: PXP-DROP-COMMIT -> violates inv_publish_after_burn in 2 steps.
module pxp_drop_commit {
  import pixelspp_custody_core(
    MUT_DROP_COMMIT = true,
    MUT_DROP_ANCHOR = false,
    MUT_DROP_SLOT_TAG = false,
    MUT_RETAIN_KEY = false,
    MUT_LOST_ERASE = false,
    MUT_STALE_HISTORY = false,
    MUT_OWNER = false,
  ).*

  run killDropCommitTest = {
    init
      .then(begin_sign_tx(1, 0, 10))
      .then(publish_release(1))
      .expect(not(inv_publish_after_burn))
  }
}

// Mutant 2: PXP-DROP-ANCHOR -> violates inv_unseal_only_at_active_anchor in 3 steps.
module pxp_drop_anchor {
  import pixelspp_custody_core(
    MUT_DROP_COMMIT = false,
    MUT_DROP_ANCHOR = true,
    MUT_DROP_SLOT_TAG = false,
    MUT_RETAIN_KEY = false,
    MUT_LOST_ERASE = false,
    MUT_STALE_HISTORY = false,
    MUT_OWNER = false,
  ).*

  run killDropAnchorTest = {
    init
      .then(begin_sign_tx(1, 0, 10))
      .then(provider_commit_then_crash(1))
      .then(recover_from_provider(1))
      .expect(not(inv_unseal_only_at_active_anchor))
  }
}

// Mutant 3: PXP-DROP-SLOT-TAG -> violates inv_same_slot_exclusion in 4 steps.
module pxp_drop_slot_tag {
  import pixelspp_custody_core(
    MUT_DROP_COMMIT = false,
    MUT_DROP_ANCHOR = false,
    MUT_DROP_SLOT_TAG = true,
    MUT_RETAIN_KEY = false,
    MUT_LOST_ERASE = false,
    MUT_STALE_HISTORY = false,
    MUT_OWNER = false,
  ).*

  run killDropSlotTagTest = {
    init
      .then(begin_sign_tx(1, 0, 10))
      .then(provider_commit_and_wipe(1))
      .then(publish_release(1))
      .then(begin_sign_tx(1, 0, 20))
      .expect(not(inv_same_slot_exclusion))
  }
}

// Mutant 4: PXP-MUT-RETAIN-KEY -> violates inv_unseal_only_at_active_anchor in 2 steps
// (and reconstructs burned component at step 3).
module pxp_mut_retain_key {
  import pixelspp_custody_core(
    MUT_DROP_COMMIT = false,
    MUT_DROP_ANCHOR = false,
    MUT_DROP_SLOT_TAG = false,
    MUT_RETAIN_KEY = true,
    MUT_LOST_ERASE = false,
    MUT_STALE_HISTORY = false,
    MUT_OWNER = false,
  ).*

  run killRetainKeyTest = {
    init
      .then(begin_sign_tx(1, 0, 10))
      .then(provider_commit_and_wipe(1))
      .expect(not(inv_unseal_only_at_active_anchor))
      .then(probe_unseal_superseded_key(1))
      .expect(custody.reconstructed_burned and not(inv_unseal_only_at_active_anchor))
  }
}

// Mutant 5: PXP-MUT-LOST-ERASE -> violates inv_unseal_only_at_active_anchor in 2 steps.
module pxp_mut_lost_erase {
  import pixelspp_custody_core(
    MUT_DROP_COMMIT = false,
    MUT_DROP_ANCHOR = false,
    MUT_DROP_SLOT_TAG = false,
    MUT_RETAIN_KEY = false,
    MUT_LOST_ERASE = true,
    MUT_STALE_HISTORY = false,
    MUT_OWNER = false,
  ).*

  run killLostEraseTest = {
    init
      .then(begin_sign_tx(1, 0, 10))
      .then(provider_commit_and_wipe(1))
      .expect(not(inv_unseal_only_at_active_anchor))
  }
}

// Mutant 6: PXP-MUT-STALE-HISTORY -> violates inv_authenticated_prefix in 2 steps.
module pxp_mut_stale_history {
  import pixelspp_custody_core(
    MUT_DROP_COMMIT = false,
    MUT_DROP_ANCHOR = false,
    MUT_DROP_SLOT_TAG = false,
    MUT_RETAIN_KEY = false,
    MUT_LOST_ERASE = false,
    MUT_STALE_HISTORY = true,
    MUT_OWNER = false,
  ).*

  run killStaleHistoryTest = {
    init
      .then(observe_finalized_closure)
      .then(enable_ready_barrier)
      .expect(not(inv_authenticated_prefix))
  }
}

// Mutant 7: PXP-MUT-OWNER -> violates inv_exclusive_writer in 2 steps.
module pxp_mut_owner {
  import pixelspp_custody_core(
    MUT_DROP_COMMIT = false,
    MUT_DROP_ANCHOR = false,
    MUT_DROP_SLOT_TAG = false,
    MUT_RETAIN_KEY = false,
    MUT_LOST_ERASE = false,
    MUT_STALE_HISTORY = false,
    MUT_OWNER = true,
  ).*

  run killOwnerTest = {
    init
      .then(begin_sign_tx(1, 0, 10))
      .then(begin_sign_tx(2, 0, 20))
      .expect(not(inv_exclusive_writer))
  }
}
