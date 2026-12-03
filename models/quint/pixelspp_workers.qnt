// Formal Quint verify-only worker coordinator model for Repaired Pixels++ (Silverfire Cell 5).
//
// Requirements mapped:
//   PXP-015 (verify-only pixelspp-mcw posix_spawn/exec & clean nm -a secret-symbol boundary)
//   PXP-016 (serial-equivalent input-ordered batch verdicts for W=1..16 or whole-batch error)
//   PXP-026 (ticket-fence monotonicity, assignment/duplicate/epoch checks, fail-closed abort & waitpid reaping)
//   PXP-034 (independent per-job pairing equations with input-order adjudication)
//
// Production barrier correspondence:
//   BARRIER_POSIX_SPAWN_VERIFY_ONLY  -> posix_spawn + exec verify-only pixelspp-mcw, fd-3 socket, clean nm -a
//   BARRIER_ADVANCE_BATCH_TICKET     -> checked monotonic u64 batch_id increment
//   BARRIER_IPC_PXMS_SEND            -> exact framed PXMR/PXMS reply transport
//   BARRIER_IPC_TICKET_ASSIGN_CHECK  -> exact batch_id, worker==slot%W, Assigned->Complete once, verdict in {0,1}
//   BARRIER_DISCARD_STALE_EPOCH      -> discard complete reply with batch_id < active_batch_id without mutating live batch
//   BARRIER_REJECT_FUTURE_EPOCH      -> revoke whole batch on future batch_id reply
//   BARRIER_CHECK_WORKER_ASSIGNMENT  -> revoke whole batch on reply from unassigned worker
//   BARRIER_CHECK_SINGLE_COMPLETION  -> revoke whole batch on duplicate reply for already-Complete slot
//   BARRIER_WORKER_DEATH_REVOKE      -> detect EOF/crash -> revoke batch, close sockets, no partial publish
//   BARRIER_DEADLINE_CANCEL_REVOKE   -> batch cancellation or monotonic deadline timeout -> revoke whole batch
//   BARRIER_KILL_AND_WAITPID_REAP    -> close sockets, terminate alive workers (Alive->Zombie), waitpid reap (Zombie->Reaped)
//   BARRIER_QUIESCENT_ERROR_RETURN   -> confirm all workers Reaped & sockets closed before terminal error return
//   BARRIER_CANONICAL_ORDER_COMMIT   -> merge verdicts in strict input order 0..N-1 & compute first_invalid
//
// Trust boundaries (explicit NonUpgradableEvidence premises):
//   - OsKernelIsolation: POSIX process address-space isolation, fd cloexec, waitpid semantics
//   - VerifyOnlyLinkClosure: nm -a secret-symbol audit verified before spawning workers

module pixelspp_workers_core {
  // Single-fault worker mutation switches (all false in the clean specification `pixelspp_workers`).
  // Instantiates the PXP-MUT-WORKER family separately for assignment, duplicate, epoch, reaping, and partial death commit.
  const MUT_SKIP_ASSIGNMENT_CHECK: bool   // PXP-MUT-WORKER (reply assignment)
  const MUT_SKIP_DUPLICATE_CHECK: bool    // PXP-MUT-WORKER (duplicate reply)
  const MUT_SKIP_EPOCH_CHECK: bool        // PXP-MUT-WORKER (stale/future epoch)
  const MUT_SKIP_REAP_CHECK: bool         // PXP-MUT-WORKER (waitpid quiescence/reaping)
  const MUT_ALLOW_PARTIAL_ON_DEATH: bool  // PXP-MUT-WORKER (partial/fail-open commit on worker death)

  pure val NUM_WORKERS: int = 2
  pure val WORKERS: Set[int] = Set(0, 1)
  pure val NUM_JOBS: int = 3
  pure val SLOTS: Set[int] = Set(0, 1, 2)
  pure val MAX_BATCH_ID: int = 6

  pure val VERDICT_NONE: int = -1
  pure val VERDICT_VALID: int = 0
  pure val VERDICT_INVALID: int = 1
  pure val FIRST_INVALID_NONE: int = -1

  type WorkerState = Alive | Zombie | Reaped
  type SlotStatus = Poison | Assigned | Complete
  type BatchStatus = Active | Revoking | Committed | ReturnedError

  type SlotEntry = {
    status: SlotStatus,
    verdict: int,
    admitted_batch: int,
    admitted_worker: int,
    admitted_count: int,
  }

  type IpcReply = {
    batch_id: int,
    worker: int,
    slot: int,
    verdict: int,
  }

  type CommittedBatch = {
    batch_id: int,
    verdicts: List[int],
    first_invalid: int,
  }

  type CoordinatorState = {
    verify_only_audited: bool,
    active_batch_id: int,
    max_dispatched_batch_id: int,
    batch_status: BatchStatus,
    batch_had_fault: bool,
    stale_or_bad_admitted: bool,
    workers: int -> WorkerState,
    sockets_open: int -> bool,
    slots: int -> SlotEntry,
    ipc_replies: Set[IpcReply],
    committed_batches: Set[CommittedBatch],
    // Reachability witness flags (monotonic observations; never read in guards).
    w_out_of_order_committed: bool,
    w_out_of_order_seen: bool,
    w_stale_discarded: bool,
    w_death_seen: bool,
    w_death_reaped: bool,
    w_cancel_seen: bool,
    w_cancel_reaped: bool,
    w_pool_respawned: bool,
  }

  // Deterministic serial verification ground truth per (batch_id, slot), covering
  // mixed valid/invalid positions and all-valid batches (batch_id % 4 == 0).
  pure def serialOracleVerdict(batch_id: int, slot: int): int =
    if (batch_id % 4 == 0) VERDICT_VALID
    else if ((batch_id + slot) % 3 == 2) VERDICT_INVALID
    else VERDICT_VALID

  pure def expectedFirstInvalid(batch_id: int): int = {
    val v0 = serialOracleVerdict(batch_id, 0)
    val v1 = serialOracleVerdict(batch_id, 1)
    val v2 = serialOracleVerdict(batch_id, 2)
    if (v0 == VERDICT_INVALID) 0
    else if (v1 == VERDICT_INVALID) 1
    else if (v2 == VERDICT_INVALID) 2
    else FIRST_INVALID_NONE
  }

  pure def computeFirstInvalid(v0: int, v1: int, v2: int): int =
    if (v0 == VERDICT_INVALID) 0
    else if (v1 == VERDICT_INVALID) 1
    else if (v2 == VERDICT_INVALID) 2
    else FIRST_INVALID_NONE

  pure def assignedWorker(slot: int): int =
    slot % NUM_WORKERS

  pure def initAssignedSlots: int -> SlotEntry =
    SLOTS.mapBy(_ => {
      status: Assigned,
      verdict: VERDICT_NONE,
      admitted_batch: 0,
      admitted_worker: -1,
      admitted_count: 0,
    })

  var coord: CoordinatorState

  // --------------------------------------------------------------------------
  // Pure guards
  // --------------------------------------------------------------------------

  pure def allWorkersReaped(c: CoordinatorState): bool =
    WORKERS.forall(w => c.workers.get(w) == Reaped and not(c.sockets_open.get(w)))

  pure def allSlotsComplete(c: CoordinatorState): bool =
    SLOTS.forall(i => c.slots.get(i).status == Complete)

  // --------------------------------------------------------------------------
  // Initialization (clean spawned verify-only pool, batch 1 dispatched, plus
  // one stale batch-0 IPC frame on the persistent socket)
  // --------------------------------------------------------------------------

  action init: bool = all {
    coord' = {
      verify_only_audited: true,
      active_batch_id: 1,
      max_dispatched_batch_id: 1,
      batch_status: Active,
      batch_had_fault: false,
      stale_or_bad_admitted: false,
      workers: WORKERS.mapBy(_ => Alive),
      sockets_open: WORKERS.mapBy(_ => true),
      slots: initAssignedSlots,
      ipc_replies: Set({ batch_id: 0, worker: 0, slot: 0, verdict: VERDICT_INVALID }),
      committed_batches: Set(),
      w_out_of_order_committed: false,
      w_out_of_order_seen: false,
      w_stale_discarded: false,
      w_death_seen: false,
      w_death_reaped: false,
      w_cancel_seen: false,
      w_cancel_reaped: false,
      w_pool_respawned: false,
    },
  }

  // --------------------------------------------------------------------------
  // Guarded transitions mapped to production worker barriers
  // --------------------------------------------------------------------------

  // BARRIER_IPC_PXMS_SEND: Alive assigned worker produces exact independent pairing verdict.
  action worker_reply_valid(w: int, slot: int): bool = {
    val msg: IpcReply = {
      batch_id: coord.active_batch_id,
      worker: w,
      slot: slot,
      verdict: serialOracleVerdict(coord.active_batch_id, slot),
    }
    all {
      coord.verify_only_audited,
      coord.batch_status == Active,
      coord.workers.get(w) == Alive,
      coord.sockets_open.get(w),
      slot >= 0 and slot < NUM_JOBS,
      w == assignedWorker(slot),
      coord.slots.get(slot).status == Assigned,
      not(coord.ipc_replies.contains(msg)),
      coord' = {
        ...coord,
        ipc_replies: coord.ipc_replies.union(Set(msg)),
      },
    }
  }

  // BARRIER_IPC_TICKET_ASSIGN_CHECK: Coordinator validates and admits a genuine current-batch reply.
  action receive_valid_reply(msg: IpcReply): bool = {
    val entry: SlotEntry = {
      status: Complete,
      verdict: msg.verdict,
      admitted_batch: msg.batch_id,
      admitted_worker: msg.worker,
      admitted_count: coord.slots.get(msg.slot).admitted_count + 1,
    }
    val outOfOrder =
      (msg.slot > 0 and coord.slots.get(0).status != Complete) or
      (msg.slot == 2 and coord.slots.get(1).status != Complete)
    all {
      coord.batch_status == Active,
      coord.ipc_replies.contains(msg),
      msg.batch_id == coord.active_batch_id,
      msg.slot >= 0 and msg.slot < NUM_JOBS,
      msg.worker == assignedWorker(msg.slot),
      coord.sockets_open.get(msg.worker),
      coord.slots.get(msg.slot).status == Assigned,
      msg.verdict == VERDICT_VALID or msg.verdict == VERDICT_INVALID,
      coord' = {
        ...coord,
        slots: coord.slots.put(msg.slot, entry),
        ipc_replies: coord.ipc_replies.exclude(Set(msg)),
        w_out_of_order_seen: coord.w_out_of_order_seen or outOfOrder,
      },
    }
  }

  // BARRIER_DISCARD_STALE_EPOCH: Complete reply from an earlier batch_id < active_batch_id.
  // Clean: discard without changing live batch.
  // Under MUT_SKIP_EPOCH_CHECK: erroneously admit stale reply into live batch slot table!
  action receive_stale_reply(msg: IpcReply): bool = all {
    coord.batch_status == Active,
    coord.ipc_replies.contains(msg),
    msg.batch_id < coord.active_batch_id,
    msg.slot >= 0 and msg.slot < NUM_JOBS,
    msg.verdict == VERDICT_VALID or msg.verdict == VERDICT_INVALID,
    if (MUT_SKIP_EPOCH_CHECK)
      coord' = {
        ...coord,
        slots: coord.slots.put(msg.slot, {
          status: Complete,
          verdict: msg.verdict,
          admitted_batch: msg.batch_id,
          admitted_worker: msg.worker,
          admitted_count: coord.slots.get(msg.slot).admitted_count + 1,
        }),
        ipc_replies: coord.ipc_replies.exclude(Set(msg)),
        stale_or_bad_admitted: true,
      }
    else
      coord' = {
        ...coord,
        ipc_replies: coord.ipc_replies.exclude(Set(msg)),
        w_stale_discarded: true,
      },
  }

  // BARRIER_REJECT_FUTURE_EPOCH: Reply carrying future batch_id > active_batch_id.
  // Clean: revoke entire batch and close sockets.
  // Under MUT_SKIP_EPOCH_CHECK: erroneously admit future-epoch reply!
  action receive_future_epoch_reply(w: int, slot: int): bool = all {
    coord.batch_status == Active,
    coord.workers.get(w) == Alive,
    coord.sockets_open.get(w),
    slot >= 0 and slot < NUM_JOBS,
    if (MUT_SKIP_EPOCH_CHECK)
      coord' = {
        ...coord,
        slots: coord.slots.put(slot, {
          status: Complete,
          verdict: VERDICT_VALID,
          admitted_batch: coord.active_batch_id + 1,
          admitted_worker: w,
          admitted_count: coord.slots.get(slot).admitted_count + 1,
        }),
        stale_or_bad_admitted: true,
      }
    else
      coord' = {
        ...coord,
        batch_status: Revoking,
        batch_had_fault: true,
        sockets_open: WORKERS.mapBy(_ => false),
      },
  }

  // BARRIER_CHECK_WORKER_ASSIGNMENT: Reply sent by wrong worker (w != slot % NUM_WORKERS).
  // Clean: revoke entire batch and close sockets.
  // Under MUT_SKIP_ASSIGNMENT_CHECK: erroneously admit misassigned reply!
  action receive_misassigned_reply(w: int, slot: int): bool = all {
    coord.batch_status == Active,
    coord.workers.get(w) == Alive,
    coord.sockets_open.get(w),
    slot >= 0 and slot < NUM_JOBS,
    w != assignedWorker(slot),
    if (MUT_SKIP_ASSIGNMENT_CHECK)
      coord' = {
        ...coord,
        slots: coord.slots.put(slot, {
          status: Complete,
          verdict: VERDICT_VALID,
          admitted_batch: coord.active_batch_id,
          admitted_worker: w,
          admitted_count: coord.slots.get(slot).admitted_count + 1,
        }),
        stale_or_bad_admitted: true,
      }
    else
      coord' = {
        ...coord,
        batch_status: Revoking,
        batch_had_fault: true,
        sockets_open: WORKERS.mapBy(_ => false),
      },
  }

  // BARRIER_CHECK_SINGLE_COMPLETION: Duplicate reply for a slot that is already Complete.
  // Clean: revoke entire batch and close sockets.
  // Under MUT_SKIP_DUPLICATE_CHECK: erroneously overwrite/admit duplicate reply!
  action receive_duplicate_reply(w: int, slot: int): bool = all {
    coord.batch_status == Active,
    coord.workers.get(w) == Alive,
    coord.sockets_open.get(w),
    slot >= 0 and slot < NUM_JOBS,
    w == assignedWorker(slot),
    coord.slots.get(slot).status == Complete,
    if (MUT_SKIP_DUPLICATE_CHECK)
      coord' = {
        ...coord,
        slots: coord.slots.put(slot, {
          status: Complete,
          verdict: VERDICT_INVALID,
          admitted_batch: coord.active_batch_id,
          admitted_worker: w,
          admitted_count: coord.slots.get(slot).admitted_count + 1,
        }),
        stale_or_bad_admitted: true,
      }
    else
      coord' = {
        ...coord,
        batch_status: Revoking,
        batch_had_fault: true,
        sockets_open: WORKERS.mapBy(_ => false),
      },
  }

  // BARRIER_WORKER_DEATH_REVOKE: Assigned worker crashes/exits -> Zombie + whole-batch revoke.
  action worker_dies(w: int): bool = all {
    coord.batch_status == Active,
    coord.workers.get(w) == Alive,
    coord' = {
      ...coord,
      workers: coord.workers.put(w, Zombie),
      sockets_open: WORKERS.mapBy(_ => false),
      batch_status: Revoking,
      batch_had_fault: true,
      w_death_seen: true,
    },
  }

  // BARRIER_DEADLINE_CANCEL_REVOKE: Cancellation or monotonic deadline timeout revokes whole batch.
  action cancel_or_timeout_batch: bool = all {
    coord.batch_status == Active,
    coord' = {
      ...coord,
      sockets_open: WORKERS.mapBy(_ => false),
      batch_status: Revoking,
      batch_had_fault: true,
      w_cancel_seen: true,
    },
  }

  // BARRIER_KILL_AND_WAITPID_REAP (phase 1): Terminate alive worker during revocation -> Zombie.
  action terminate_worker(w: int): bool = all {
    coord.batch_status == Revoking,
    coord.workers.get(w) == Alive,
    coord' = {
      ...coord,
      workers: coord.workers.put(w, Zombie),
      sockets_open: coord.sockets_open.put(w, false),
    },
  }

  // BARRIER_KILL_AND_WAITPID_REAP (phase 2): Reap Zombie worker via waitpid -> Reaped.
  action waitpid_reap_worker(w: int): bool = all {
    coord.batch_status == Revoking,
    coord.workers.get(w) == Zombie,
    coord' = {
      ...coord,
      workers: coord.workers.put(w, Reaped),
      sockets_open: coord.sockets_open.put(w, false),
    },
  }

  // BARRIER_QUIESCENT_ERROR_RETURN: Return terminal whole-batch error only after every worker is Reaped.
  action finish_revoked_error: bool = all {
    coord.batch_status == Revoking,
    if (MUT_SKIP_REAP_CHECK) true else allWorkersReaped(coord),
    coord' = {
      ...coord,
      batch_status: ReturnedError,
      ipc_replies: Set(),
      w_death_reaped: coord.w_death_reaped or coord.w_death_seen,
      w_cancel_reaped: coord.w_cancel_reaped or coord.w_cancel_seen,
    },
  }

  // BARRIER_CANONICAL_ORDER_COMMIT: Commit batch verdicts in exact input order 0..NUM_JOBS-1.
  action commit_batch: bool = {
    val v0 = if (coord.slots.get(0).status == Complete) coord.slots.get(0).verdict else VERDICT_INVALID
    val v1 = if (coord.slots.get(1).status == Complete) coord.slots.get(1).verdict else VERDICT_INVALID
    val v2 = if (coord.slots.get(2).status == Complete) coord.slots.get(2).verdict else VERDICT_INVALID
    val committed: CommittedBatch = {
      batch_id: coord.active_batch_id,
      verdicts: List(v0, v1, v2),
      first_invalid: computeFirstInvalid(v0, v1, v2),
    }
    val guardOk =
      if (MUT_ALLOW_PARTIAL_ON_DEATH)
        ((coord.batch_status == Active and allSlotsComplete(coord)) or
         (coord.batch_status == Revoking and coord.batch_had_fault))
      else
        and {
          coord.batch_status == Active,
          not(coord.batch_had_fault),
          WORKERS.forall(w => coord.workers.get(w) == Alive),
          allSlotsComplete(coord),
        }
    all {
      guardOk,
      coord' = {
        ...coord,
        batch_status: Committed,
        committed_batches: coord.committed_batches.union(Set(committed)),
        w_out_of_order_committed: coord.w_out_of_order_committed or coord.w_out_of_order_seen,
      },
    }
  }

  // BARRIER_POSIX_SPAWN_VERIFY_ONLY + BARRIER_ADVANCE_BATCH_TICKET:
  // Start next batch with strictly monotonic batch_id; respawn verify-only pool if prior batch errored.
  action dispatch_next_batch: bool = {
    val fromError = coord.batch_status == ReturnedError
    val nextId = coord.active_batch_id + 1
    // On a persistent pool after a committed batch, a delayed stale reply from the previous batch
    // may still arrive on the wire; model this conservatively by allowing an old-epoch frame in flight.
    val lingeringStale =
      if (fromError) Set()
      else coord.ipc_replies.union(Set({ batch_id: coord.active_batch_id, worker: 0, slot: 0, verdict: VERDICT_VALID }))
    all {
      coord.active_batch_id < MAX_BATCH_ID,
      coord.batch_status == Committed or (fromError and allWorkersReaped(coord)),
      coord' = {
        ...coord,
        verify_only_audited: true,
        active_batch_id: nextId,
        max_dispatched_batch_id: nextId,
        batch_status: Active,
        batch_had_fault: false,
        workers: if (fromError) WORKERS.mapBy(_ => Alive) else coord.workers,
        sockets_open: if (fromError) WORKERS.mapBy(_ => true) else coord.sockets_open,
        slots: initAssignedSlots,
        ipc_replies: lingeringStale,
        w_out_of_order_seen: false,
        w_pool_respawned: coord.w_pool_respawned or fromError,
      },
    }
  }

  action step_fault_injection: bool = any {
    {
      nondet w = WORKERS.oneOf()
      nondet slot = SLOTS.oneOf()
      receive_future_epoch_reply(w, slot)
    },
    {
      nondet w = WORKERS.oneOf()
      nondet slot = SLOTS.oneOf()
      receive_misassigned_reply(w, slot)
    },
    {
      nondet slot = SLOTS.oneOf()
      receive_duplicate_reply(assignedWorker(slot), slot)
    },
    {
      nondet w = WORKERS.oneOf()
      worker_dies(w)
    },
    cancel_or_timeout_batch,
  }

  action step: bool = any {
    {
      nondet slot = SLOTS.oneOf()
      worker_reply_valid(assignedWorker(slot), slot)
    },
    all {
      coord.ipc_replies.size() > 0,
      {
        nondet msg = coord.ipc_replies.oneOf()
        receive_valid_reply(msg)
      },
    },
    all {
      coord.ipc_replies.size() > 0,
      {
        nondet msg = coord.ipc_replies.oneOf()
        receive_stale_reply(msg)
      },
    },
    commit_batch,
    dispatch_next_batch,
    step_fault_injection,
    {
      nondet w = WORKERS.oneOf()
      terminate_worker(w)
    },
    {
      nondet w = WORKERS.oneOf()
      waitpid_reap_worker(w)
    },
    finish_revoked_error,
  }

  // --------------------------------------------------------------------------
  // Safety invariants (4 required worker invariants)
  // --------------------------------------------------------------------------

  // 1. PXP-016, PXP-026: No stale/future epoch, misassigned worker, duplicate, or invalid-code
  //    reply is ever admitted into the active batch's slot table.
  val inv_no_stale_reply_admitted: bool = and {
    not(coord.stale_or_bad_admitted),
    SLOTS.forall(i => {
      val e = coord.slots.get(i)
      (e.status == Complete) implies and {
        e.admitted_batch == coord.active_batch_id,
        e.admitted_worker == assignedWorker(i),
        e.admitted_count == 1,
        e.verdict == VERDICT_VALID or e.verdict == VERDICT_INVALID,
      }
    }),
  }

  // 2. PXP-016, PXP-026: Worker death, cancellation, timeout, or protocol error fails closed —
  //    no partial or faulted batch is ever committed.
  val inv_worker_death_fail_closed: bool = and {
    (coord.batch_status == Committed) implies and {
      not(coord.batch_had_fault),
      WORKERS.forall(w => coord.workers.get(w) == Alive),
      allSlotsComplete(coord),
    },
    coord.batch_had_fault implies and {
      coord.batch_status != Committed,
      coord.committed_batches.forall(b => b.batch_id != coord.active_batch_id),
    },
  }

  // 3. PXP-026: Zero zombie or live workers remain after reaping / upon terminal error return.
  val inv_no_zombie_workers_after_reap: bool =
    (coord.batch_status == ReturnedError) implies allWorkersReaped(coord)

  // 4. PXP-016, PXP-034: Every committed batch matches exact serial verification verdicts in
  //    strict input order 0..NUM_JOBS-1 and exact first_invalid index, independent of completion order.
  val inv_deterministic_verdict_order: bool =
    coord.committed_batches.forall(b => and {
      b.verdicts.length() == NUM_JOBS,
      b.verdicts.nth(0) == serialOracleVerdict(b.batch_id, 0),
      b.verdicts.nth(1) == serialOracleVerdict(b.batch_id, 1),
      b.verdicts.nth(2) == serialOracleVerdict(b.batch_id, 2),
      b.first_invalid == expectedFirstInvalid(b.batch_id),
    })

  val inv_all: bool = and {
    inv_no_stale_reply_admitted,
    inv_worker_death_fail_closed,
    inv_no_zombie_workers_after_reap,
    inv_deterministic_verdict_order,
  }

  // --------------------------------------------------------------------------
  // Reachable clean witnesses (verified > 0 traces under `quint run`)
  // --------------------------------------------------------------------------

  val w_committed_out_of_order: bool =
    coord.w_out_of_order_committed and coord.committed_batches.size() >= 1

  val w_stale_discarded_and_committed: bool =
    coord.w_stale_discarded and coord.committed_batches.size() >= 1

  val w_worker_death_reaped_and_respawned: bool =
    coord.w_death_reaped and coord.w_pool_respawned

  val w_cancel_or_timeout_reaped: bool =
    coord.w_cancel_reaped and coord.batch_status == ReturnedError

  val w_monotonic_multi_batch_committed: bool =
    coord.active_batch_id >= 2 and coord.committed_batches.size() >= 2
}

// ============================================================================
// Clean specification module (all mutations disabled)
// ============================================================================
module pixelspp_workers {
  import pixelspp_workers_core(
    MUT_SKIP_ASSIGNMENT_CHECK = false,
    MUT_SKIP_DUPLICATE_CHECK = false,
    MUT_SKIP_EPOCH_CHECK = false,
    MUT_SKIP_REAP_CHECK = false,
    MUT_ALLOW_PARTIAL_ON_DEATH = false,
  ).*

  // Deterministic scenario tests (invoked via `quint test`).
  run reorderedCompletionAndStaleDiscardTest = {
    init
      // Discard stale batch-0 reply without disturbing live batch 1
      .then(receive_stale_reply({ batch_id: 0, worker: 0, slot: 0, verdict: VERDICT_INVALID }))
      .expect(coord.w_stale_discarded and inv_all)
      // Complete slots in reverse order 2, 1, 0
      .then(worker_reply_valid(0, 2))
      .then(receive_valid_reply({ batch_id: 1, worker: 0, slot: 2, verdict: VERDICT_VALID }))
      .then(worker_reply_valid(1, 1))
      .then(receive_valid_reply({ batch_id: 1, worker: 1, slot: 1, verdict: VERDICT_INVALID }))
      .then(worker_reply_valid(0, 0))
      .then(receive_valid_reply({ batch_id: 1, worker: 0, slot: 0, verdict: VERDICT_VALID }))
      .then(commit_batch)
      .expect(w_committed_out_of_order and w_stale_discarded_and_committed and inv_all)
  }

  run workerDeathRevokeReapRespawnTest = {
    init
      .then(worker_reply_valid(0, 0))
      .then(receive_valid_reply({ batch_id: 1, worker: 0, slot: 0, verdict: VERDICT_VALID }))
      .then(worker_dies(1))
      .expect(coord.batch_status == Revoking and inv_all)
      .then(terminate_worker(0))
      .then(waitpid_reap_worker(0))
      .then(waitpid_reap_worker(1))
      .then(finish_revoked_error)
      .expect(coord.batch_status == ReturnedError and allWorkersReaped(coord) and inv_all)
      .then(dispatch_next_batch)
      .expect(coord.active_batch_id == 2 and w_worker_death_reaped_and_respawned and inv_all)
  }

  run cancelTimeoutReapTest = {
    init
      .then(cancel_or_timeout_batch)
      .then(terminate_worker(0))
      .then(terminate_worker(1))
      .then(waitpid_reap_worker(0))
      .then(waitpid_reap_worker(1))
      .then(finish_revoked_error)
      .expect(w_cancel_or_timeout_reaped and inv_all)
  }
}

// ============================================================================
// Adversarial PXP-MUT-WORKER mutant modules (each killed in <= 5 steps!)
// ============================================================================

// Worker Mutant 1: reply assignment check removed -> violates inv_no_stale_reply_admitted in 1 step.
module pxp_mut_worker_assignment {
  import pixelspp_workers_core(
    MUT_SKIP_ASSIGNMENT_CHECK = true,
    MUT_SKIP_DUPLICATE_CHECK = false,
    MUT_SKIP_EPOCH_CHECK = false,
    MUT_SKIP_REAP_CHECK = false,
    MUT_ALLOW_PARTIAL_ON_DEATH = false,
  ).*

  run killWorkerAssignmentTest = {
    init
      .then(receive_misassigned_reply(1, 0))
      .expect(not(inv_no_stale_reply_admitted))
  }
}

// Worker Mutant 2: duplicate reply check removed -> violates inv_no_stale_reply_admitted in 3 steps.
module pxp_mut_worker_duplicate {
  import pixelspp_workers_core(
    MUT_SKIP_ASSIGNMENT_CHECK = false,
    MUT_SKIP_DUPLICATE_CHECK = true,
    MUT_SKIP_EPOCH_CHECK = false,
    MUT_SKIP_REAP_CHECK = false,
    MUT_ALLOW_PARTIAL_ON_DEATH = false,
  ).*

  run killWorkerDuplicateTest = {
    init
      .then(worker_reply_valid(0, 0))
      .then(receive_valid_reply({ batch_id: 1, worker: 0, slot: 0, verdict: VERDICT_VALID }))
      .then(receive_duplicate_reply(0, 0))
      .expect(not(inv_no_stale_reply_admitted))
  }
}

// Worker Mutant 3: stale/future epoch check removed -> violates inv_no_stale_reply_admitted in 1 step.
module pxp_mut_worker_epoch {
  import pixelspp_workers_core(
    MUT_SKIP_ASSIGNMENT_CHECK = false,
    MUT_SKIP_DUPLICATE_CHECK = false,
    MUT_SKIP_EPOCH_CHECK = true,
    MUT_SKIP_REAP_CHECK = false,
    MUT_ALLOW_PARTIAL_ON_DEATH = false,
  ).*

  run killWorkerEpochTest = {
    init
      .then(receive_stale_reply({ batch_id: 0, worker: 0, slot: 0, verdict: VERDICT_INVALID }))
      .expect(not(inv_no_stale_reply_admitted))
  }
}

// Worker Mutant 4: waitpid reaping quiescence check removed -> violates inv_no_zombie_workers_after_reap in 2 steps.
module pxp_mut_worker_reap {
  import pixelspp_workers_core(
    MUT_SKIP_ASSIGNMENT_CHECK = false,
    MUT_SKIP_DUPLICATE_CHECK = false,
    MUT_SKIP_EPOCH_CHECK = false,
    MUT_SKIP_REAP_CHECK = true,
    MUT_ALLOW_PARTIAL_ON_DEATH = false,
  ).*

  run killWorkerReapTest = {
    init
      .then(worker_dies(0))
      .then(finish_revoked_error)
      .expect(not(inv_no_zombie_workers_after_reap))
  }
}

// Worker Mutant 5: fail-open partial commit on worker death -> violates inv_worker_death_fail_closed in 2 steps.
module pxp_mut_worker_death_publish {
  import pixelspp_workers_core(
    MUT_SKIP_ASSIGNMENT_CHECK = false,
    MUT_SKIP_DUPLICATE_CHECK = false,
    MUT_SKIP_EPOCH_CHECK = false,
    MUT_SKIP_REAP_CHECK = false,
    MUT_ALLOW_PARTIAL_ON_DEATH = true,
  ).*

  run killWorkerDeathPublishTest = {
    init
      .then(worker_dies(0))
      .then(commit_batch)
      .expect(not(inv_worker_death_fail_closed))
  }
}
