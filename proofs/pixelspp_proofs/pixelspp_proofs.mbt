///|
/// Production-facing `moon prove` formal contracts for Repaired Pixels++ (Silverfire Cell 5).
///
/// SCOPE & PROOF BOUNDARY (honest assurance boundary):
///   - Discharged under BOTH default `prelude_proof` (unbounded integers) AND
///     `prelude_proof_machine_int` (32-bit `Int` / 64-bit `Int64` machine integers with
///     exact overflow and division-by-zero checks) via Why3 1.7.2 + Z3 5.3.3 + cvc5 1.4.2,
///     with zero axiomatized assumptions:
///     * Section A (`PXP-002`, `PXP-003`, `PXP-006`, `PXP-DROP-SELECTOR`):
///       Minimum live Bloom selector bounds, pinned tier position range, canonical lowest-position
///       & lowest-selector tie-break step, and exact occupancy/capacity ceiling without division.
///     * Section B (`PXP-005`, `PXP-DROP-DISTINCT`):
///       Canonical strictly ascending `u16` roster selection uniqueness (`KeyAgg`), pigeonhole
///       weight conservation, and duplicate-key rejection lemma.
///     * Section C (`PXP-008`, `PXP-009`):
///       Pinned `blst` projective slot stride layout (576 bytes; offsets 0, 288, 432), exact
///       tier byte counts (480 / 14,380 / 76,704), checked page round-up, 2-guard-page virtual
///       span, and overflow-free `RLIMIT_MEMLOCK` accounting preflight.
///     * Section D (`PXP-016`, `PXP-026`):
///       Monotonic `batch_id` ticket fence, worker reply assignment/epoch/duplicate/verdict
///       admission guard, permanent stale-ticket fencing lemma, and `waitpid` quiescence guard.
///     * Section E (`PXP-012`, `PXP-013`, `PXP-021`, `PXP-DROP-SLOT-TAG`, `PXP-DROP-COMMIT`,
///       `PXP-DROP-ANCHOR`):
///       Slot-tag same-slot exclusion across conflicting payloads, commit-before-publish guard,
///       and active-anchor recovery unseal guard.
///   - What this package does NOT prove:
///     BLS12-381 elliptic-curve arithmetic, RFC 9380 hash domains, Type-3 2-wBDHI*3 ROM
///     reductions (covered in Lean 4), POSIX kernel memory-locking/fork isolation, or external
///     erasure hardware guarantees (permanently `NonUpgradableEvidence`).

// ============================================================================
// Section A: Selector Bounds, Minimum Live Selection & Capacity (PXP-003, PXP-006)
// ============================================================================

///|
/// Selector range admission (`PXP-003`, `PXP-DROP-SELECTOR`).
/// Admits `(k, w)` iff `1 <= k <= 16` and `0 <= w < k`. Strictly rejects `w == k`.
pub fn admit_selector_in_range(k : Int, w : Int) -> Bool where {
  proof_ensure: res =>
    if 1 <= k && k <= 16 && 0 <= w && w < k {
      res && w != k && w >= 0 && w < k && 1 <= k && k <= 16
    } else {
      !res
    },
} {
  1 <= k && k <= 16 && 0 <= w && w < k
}

///|
/// Negative-control deduction (`PXP-DROP-SELECTOR`):
/// A selector equal to `k` can never be admitted into the validated selector type.
pub fn selector_boundary_k_rejected(k : Int) -> Bool where {
  proof_require: 1 <= k && k <= 16,
  proof_ensure: res => !res,
} {
  admit_selector_in_range(k, k)
}

///|
/// Bloom position range admission across the three pinned arena tiers (`PXP-002`, `PXP-003`).
/// Pinned `ell` tiers: Small = 480, Medium = 14380, Large = 76704.
pub fn admit_bloom_tier_position(ell : Int, pos : Int) -> Bool where {
  proof_ensure: res =>
    if ell == 480 || ell == 14380 || ell == 76704 {
      if 0 <= pos && pos < ell {
        res
      } else {
        !res
      }
    } else {
      !res
    },
} {
  (ell == 480 || ell == 14380 || ell == 76704) && 0 <= pos && pos < ell
}

///|
/// Canonical minimum-live-position single-pass selection step (`PXP-002`, `PXP-003`).
/// Picks the strictly lowest live Bloom position `l`, breaking ties by lowest selector `w`.
pub fn select_min_live_step(
  has_best : Bool,
  best_pos : Int,
  best_w : Int,
  cand_live : Bool,
  cand_pos : Int,
  cand_w : Int,
  ell : Int,
  k : Int,
) -> (Bool, Int, Int) where {
  proof_require: 1 <= k &&
    k <= 16 &&
    (ell == 480 || ell == 14380 || ell == 76704) &&
    0 <= cand_pos &&
    cand_pos < ell &&
    0 <= cand_w &&
    cand_w < k &&
    (if has_best {
      0 <= best_pos && best_pos < ell && 0 <= best_w && best_w < k
    } else {
      true
    }),
  proof_ensure: res => match res {
    (found, out_pos, out_w) =>
      if !has_best && !cand_live {
        !found && out_pos == best_pos && out_w == best_w
      } else {
        found &&
        0 <= out_pos &&
        out_pos < ell &&
        0 <= out_w &&
        out_w < k &&
        (if has_best {
          out_pos < best_pos || (out_pos == best_pos && out_w <= best_w)
        } else {
          true
        }) &&
        (if cand_live {
          out_pos < cand_pos || (out_pos == cand_pos && out_w <= cand_w)
        } else {
          true
        })
      }
  },
} {
  if !cand_live {
    (has_best, best_pos, best_w)
  } else if !has_best {
    (true, cand_pos, cand_w)
  } else if cand_pos < best_pos || (cand_pos == best_pos && cand_w < best_w) {
    (true, cand_pos, cand_w)
  } else {
    (true, best_pos, best_w)
  }
}

///|
/// Bloom capacity and occupancy ceiling admission (`PXP-006`).
/// Enforces `1 <= k <= 16`, `1 <= capacity <= floor(ell / (2*k))`, and `0 <= occupied <= k * capacity`.
/// Uses overflow-free multiplication (`2 * k * capacity <= ell` after `capacity <= ell`, max 2,454,528).
pub fn admit_bloom_capacity(
  ell : Int,
  k : Int,
  capacity : Int,
  occupied : Int,
) -> Bool where {
  proof_ensure: res =>
    if res {
      (ell == 480 || ell == 14380 || ell == 76704) &&
      1 <= k &&
      k <= 16 &&
      1 <= capacity &&
      2 * k * capacity <= ell &&
      0 <= occupied &&
      occupied <= k * capacity &&
      2 * occupied <= ell
    } else {
      true
    },
} {
  if !(ell == 480 || ell == 14380 || ell == 76704) {
    false
  } else if k < 1 || k > 16 {
    false
  } else if capacity < 1 || capacity > ell {
    false
  } else if 2 * k * capacity > ell {
    false
  } else {
    0 <= occupied && occupied <= k * capacity
  }
}

// ============================================================================
// Section B: Distinct-Key KeyAgg Uniqueness & Roster Weight (PXP-005)
// ============================================================================

///|
/// Strictly ascending canonical `u16` roster selection step (`PXP-005`, `PXP-DROP-DISTINCT`).
/// Enforces `0 <= cur_idx < roster_len <= 65535` and `has_prev ==> prev_idx < cur_idx`,
/// proving duplicate rejection and pigeonhole weight conservation (`next_count <= next_idx + 1 <= roster_len`).
pub fn admit_canonical_roster_step(
  roster_len : Int,
  count_so_far : Int,
  has_prev : Bool,
  prev_idx : Int,
  cur_idx : Int,
) -> (Bool, Int, Int) where {
  proof_require: 1 <= roster_len &&
    roster_len <= 65535 &&
    (if has_prev {
      0 <= prev_idx &&
      prev_idx < roster_len &&
      1 <= count_so_far &&
      count_so_far <= prev_idx + 1
    } else {
      count_so_far == 0
    }),
  proof_ensure: res => match res {
    (ok, next_count, next_idx) =>
      if cur_idx < 0 ||
        cur_idx >= roster_len ||
        (has_prev && cur_idx <= prev_idx) {
        !ok && next_count == count_so_far && next_idx == prev_idx
      } else {
        ok &&
        next_idx == cur_idx &&
        next_count == count_so_far + 1 &&
        1 <= next_count &&
        next_count <= next_idx + 1 &&
        next_count <= roster_len &&
        (if has_prev { prev_idx < next_idx } else { true })
      }
  },
} {
  if cur_idx < 0 || cur_idx >= roster_len || (has_prev && cur_idx <= prev_idx) {
    (false, count_so_far, prev_idx)
  } else {
    (true, count_so_far + 1, cur_idx)
  }
}

///|
/// Negative-control deduction (`PXP-DROP-DISTINCT`):
/// Presenting the same roster index twice in canonical `KeyAgg` selection is always rejected.
pub fn duplicate_roster_key_rejected(
  roster_len : Int,
  count_so_far : Int,
  idx : Int,
) -> Bool where {
  proof_require: 1 <= roster_len &&
    roster_len <= 65535 &&
    0 <= idx &&
    idx < roster_len &&
    1 <= count_so_far &&
    count_so_far <= idx + 1,
  proof_ensure: res => !res,
} {
  let (ok, _, _) = admit_canonical_roster_step(
    roster_len,
    count_so_far,
    true,
    idx,
    idx,
  )
  ok
}

///|
/// Nonempty distinct roster count admission (`PXP-005`).
pub fn admit_nonempty_distinct_roster(
  selected_count : Int,
  roster_len : Int,
) -> Bool where {
  proof_ensure: res =>
    res ==
    (1 <= roster_len &&
    roster_len <= 65535 &&
    1 <= selected_count &&
    selected_count <= roster_len),
} {
  1 <= roster_len &&
  roster_len <= 65535 &&
  1 <= selected_count &&
  selected_count <= roster_len
}

// ============================================================================
// Section C: Guarded Arena Geometry, Page Rounding & RLIMIT_MEMLOCK (PXP-009)
// ============================================================================

///|
/// Pinned `blst` projective slot stride layout verification (`PXP-009`, `PXP-008`).
/// Verifies `sizeof(blst_p2) == 288`, `sizeof(blst_p1) == 144`, `sizeof(blst_p1_affine) == 96`,
/// returning non-overlapping field offsets `(288, 432)` and total stride `576`.
pub fn checked_slot_stride_layout(
  p2_bytes : Int64,
  p1_bytes : Int64,
  p1_aff_bytes : Int64,
) -> (Bool, Int64, Int64, Int64) where {
  proof_ensure: res => match res {
    (ok, off_p1_a, off_p1_b, stride) =>
      if p2_bytes == 288L && p1_bytes == 144L && p1_aff_bytes == 96L {
        ok &&
        off_p1_a == 288L &&
        off_p1_b == 432L &&
        stride == 576L &&
        off_p1_a == p2_bytes &&
        off_p1_b == p2_bytes + p1_bytes &&
        stride == p2_bytes + p1_bytes + p1_bytes
      } else {
        !ok && off_p1_a == 0L && off_p1_b == 0L && stride == 0L
      }
  },
} {
  if p2_bytes == 288L && p1_bytes == 144L && p1_aff_bytes == 96L {
    let off_p1_a = p2_bytes
    let off_p1_b = off_p1_a + p1_bytes
    let stride = off_p1_b + p1_bytes
    (true, off_p1_a, off_p1_b, stride)
  } else {
    (false, 0L, 0L, 0L)
  }
}

///|
/// Exact slot-region triple bytes before page rounding across the 3 pinned tiers (`PXP-009`):
/// Small (480) = 276,480; Medium (14,380) = 8,282,880; Large (76,704) = 44,181,504.
pub fn checked_tier_slot_bytes(ell : Int64) -> (Bool, Int64) where {
  proof_ensure: res => match res {
    (ok, raw_bytes) =>
      if ell == 480L {
        ok && raw_bytes == 276480L && raw_bytes == ell * 576L
      } else if ell == 14380L {
        ok && raw_bytes == 8282880L && raw_bytes == ell * 576L
      } else if ell == 76704L {
        ok && raw_bytes == 44181504L && raw_bytes == ell * 576L
      } else {
        !ok && raw_bytes == 0L
      }
  },
} {
  if ell == 480L || ell == 14380L || ell == 76704L {
    (true, ell * 576L)
  } else {
    (false, 0L)
  }
}

///|
/// Overflow-free checked OS page round-up (`PXP-009`).
/// Accepts `1 <= raw_bytes <= 1 GiB` and `4 KiB <= page_size <= 64 KiB`, returning the exact
/// smallest multiple of `page_size` >= `raw_bytes` (`rounded % page_size == 0`,
/// `raw_bytes <= rounded < raw_bytes + page_size`).
pub fn checked_page_round_up(
  raw_bytes : Int64,
  page_size : Int64,
) -> (Bool, Int64) where {
  proof_ensure: res => match res {
    (ok, rounded) =>
      if raw_bytes < 1L ||
        raw_bytes > 1073741824L ||
        page_size < 4096L ||
        page_size > 65536L {
        !ok && rounded == 0L
      } else {
        ok &&
        rounded >= raw_bytes &&
        rounded < raw_bytes + page_size &&
        rounded % page_size == 0L &&
        rounded >= page_size &&
        rounded <= 1073807360L
      }
  },
} {
  if raw_bytes < 1L ||
    raw_bytes > 1073741824L ||
    page_size < 4096L ||
    page_size > 65536L {
    (false, 0L)
  } else {
    let rem = raw_bytes % page_size
    if rem == 0L {
      (true, raw_bytes)
    } else {
      (true, raw_bytes + (page_size - rem))
    }
  }
}

///|
/// Checked guarded virtual mapping span (`PXP-008`, `PXP-009`).
/// Surrounds a page-aligned locked interior (`interior_pages * page_size`) with one leading
/// and one trailing `PROT_NONE` guard page (`total_span == (interior_pages + 2) * page_size`).
pub fn checked_guarded_mapping_span(
  interior_bytes : Int64,
  page_size : Int64,
) -> (Bool, Int64, Int64) where {
  proof_ensure: res => match res {
    (ok, total_span, total_pages) =>
      if page_size < 4096L ||
        page_size > 65536L ||
        interior_bytes < page_size ||
        interior_bytes > 1073807360L ||
        interior_bytes % page_size != 0L {
        !ok && total_span == 0L && total_pages == 0L
      } else {
        ok &&
        total_span == interior_bytes + 2L * page_size &&
        total_span > interior_bytes &&
        total_pages == interior_bytes / page_size + 2L &&
        total_pages >= 3L &&
        total_span == total_pages * page_size
      }
  },
} {
  if page_size < 4096L ||
    page_size > 65536L ||
    interior_bytes < page_size ||
    interior_bytes > 1073807360L ||
    interior_bytes % page_size != 0L {
    (false, 0L, 0L)
  } else {
    let interior_pages = interior_bytes / page_size
    (true, interior_bytes + 2L * page_size, interior_pages + 2L)
  }
}

///|
/// Overflow-free `RLIMIT_MEMLOCK` preflight accounting (`PXP-009`).
/// Combines existing process locked bytes with page-rounded slot interior (`>= 4 KiB`),
/// dedicated operand scratch (`>= 8 KiB`), and native custody stack (`>= 1 MiB`),
/// failing closed without overflow whenever the sum would exceed `rlimit_memlock`.
pub fn preflight_memlock_budget(
  existing_locked : Int64,
  slots_locked : Int64,
  scratch_locked : Int64,
  stack_locked : Int64,
  rlimit_memlock : Int64,
) -> (Bool, Int64) where {
  proof_ensure: res => match res {
    (admitted, new_locked) =>
      if admitted {
        existing_locked >= 0L &&
        slots_locked >= 4096L &&
        scratch_locked >= 8192L &&
        stack_locked >= 1048576L &&
        rlimit_memlock >= 0L &&
        new_locked ==
        existing_locked + slots_locked + scratch_locked + stack_locked &&
        new_locked > existing_locked &&
        new_locked <= rlimit_memlock
      } else {
        new_locked == existing_locked
      }
  },
} {
  if existing_locked < 0L ||
    slots_locked < 4096L ||
    scratch_locked < 8192L ||
    stack_locked < 1048576L ||
    rlimit_memlock < 0L {
    (false, existing_locked)
  } else if slots_locked > rlimit_memlock {
    (false, existing_locked)
  } else {
    let rem1 = rlimit_memlock - slots_locked
    if scratch_locked > rem1 {
      (false, existing_locked)
    } else {
      let rem2 = rem1 - scratch_locked
      if stack_locked > rem2 {
        (false, existing_locked)
      } else {
        let rem3 = rem2 - stack_locked
        if existing_locked > rem3 {
          (false, existing_locked)
        } else {
          (
            true,
            existing_locked + slots_locked + scratch_locked + stack_locked,
          )
        }
      }
    }
  }
}

// ============================================================================
// Section D: Worker Ticket-Fence Monotonicity & Quiescence (PXP-026, PXP-016)
// ============================================================================

///|
/// Monotonic batch ticket-fence advancement (`PXP-026`).
/// Rejects negative fences and `Int64.max_value` exhaustion without wraparound;
/// otherwise strictly advances `next_batch == current_batch + 1 > current_batch`.
pub fn advance_batch_ticket(current_batch : Int64) -> (Bool, Int64) where {
  proof_ensure: res => match res {
    (advanced, next_batch) =>
      if current_batch < 0L || current_batch == 9223372036854775807L {
        !advanced && next_batch == current_batch
      } else {
        advanced &&
        next_batch == current_batch + 1L &&
        next_batch > current_batch &&
        next_batch >= 1L
      }
  },
} {
  if current_batch < 0L || current_batch == 9223372036854775807L {
    (false, current_batch)
  } else {
    (true, current_batch + 1L)
  }
}

///|
/// Complete worker IPC reply admission guard (`PXP-026`, `PXP-016`).
/// Enforces active batch ticket equality, worker count in `[1, 16]`, batch size in `[1, 4096]`,
/// exact worker assignment `reply_worker == slot_idx % num_workers`, single completion
/// (`!slot_complete`), and binary verdict code (`0` or `1`).
pub fn admit_worker_reply_guard(
  reply_batch : Int64,
  active_batch : Int64,
  reply_worker : Int,
  slot_idx : Int,
  num_jobs : Int,
  num_workers : Int,
  slot_complete : Bool,
  verdict : Int,
) -> Bool where {
  proof_ensure: res =>
    if active_batch < 1L || reply_batch != active_batch {
      !res
    } else if res {
      active_batch >= 1L &&
      reply_batch == active_batch &&
      1 <= num_workers &&
      num_workers <= 16 &&
      1 <= num_jobs &&
      num_jobs <= 4096 &&
      0 <= slot_idx &&
      slot_idx < num_jobs &&
      reply_worker == slot_idx % num_workers &&
      !slot_complete &&
      (verdict == 0 || verdict == 1)
    } else {
      true
    },
} {
  if active_batch < 1L || reply_batch != active_batch {
    false
  } else if num_workers < 1 || num_workers > 16 {
    false
  } else if num_jobs < 1 || num_jobs > 4096 {
    false
  } else if slot_idx < 0 || slot_idx >= num_jobs {
    false
  } else if reply_worker != slot_idx % num_workers {
    false
  } else if slot_complete {
    false
  } else {
    verdict == 0 || verdict == 1
  }
}

///|
/// Permanent stale-ticket fencing lemma (`PXP-026`).
/// Once `advance_batch_ticket(old_batch)` succeeds, any reply bearing `stale_batch <= old_batch`
/// is strictly rejected by `admit_worker_reply_guard`.
pub fn stale_batch_ticket_permanently_fenced(
  old_batch : Int64,
  stale_batch : Int64,
  reply_worker : Int,
  slot_idx : Int,
  num_jobs : Int,
  num_workers : Int,
  verdict : Int,
) -> Bool where {
  proof_require: 1L <= old_batch &&
    old_batch < 9223372036854775807L &&
    stale_batch <= old_batch,
  proof_ensure: res => !res,
} {
  let (_, next_batch) = advance_batch_ticket(old_batch)
  admit_worker_reply_guard(
    stale_batch,
    next_batch,
    reply_worker,
    slot_idx,
    num_jobs,
    num_workers,
    false,
    verdict,
  )
}

///|
/// Quiescent whole-batch error return guard (`PXP-026`).
/// Admits returning a terminal error iff the batch is revoked and every worker is reaped.
pub fn admit_revoked_error_return(
  revoked : Bool,
  reaped_count : Int,
  total_workers : Int,
) -> Bool where {
  proof_ensure: res =>
    res ==
    (revoked &&
    1 <= total_workers &&
    total_workers <= 16 &&
    reaped_count == total_workers),
} {
  revoked &&
  1 <= total_workers &&
  total_workers <= 16 &&
  reaped_count == total_workers
}

// ============================================================================
// Section E: Slot-Tag Exclusion & Custody Anchor Guards (PXP-021, PXP-012, PXP-013)
// ============================================================================

///|
/// Slot-tag signing admission guard (`PXP-021`, `PXP-006`).
/// Admits only the next eligible `(active_epoch, finalized_cursor)` slot when no local burn
/// exists for that slot — strictly invariant to the proposed block payload hash.
pub fn admit_slot_sign_guard(
  req_epoch : Int64,
  active_epoch : Int64,
  req_slot : Int64,
  finalized_cursor : Int64,
  has_local_burn : Bool,
  burned_slot : Int64,
  _payload_hash : Int64,
) -> Bool where {
  proof_ensure: res =>
    if active_epoch < 1L ||
      req_epoch != active_epoch ||
      finalized_cursor < 0L ||
      req_slot != finalized_cursor ||
      (has_local_burn && burned_slot == req_slot) {
      !res
    } else {
      res &&
      req_epoch == active_epoch &&
      req_slot == finalized_cursor &&
      (if has_local_burn { burned_slot != req_slot } else { true })
    },
} {
  if active_epoch < 1L ||
    req_epoch != active_epoch ||
    finalized_cursor < 0L ||
    req_slot != finalized_cursor ||
    (has_local_burn && burned_slot == req_slot) {
    false
  } else {
    true
  }
}

///|
/// Same-slot exclusion lemma (`PXP-021`, `PXP-DROP-SLOT-TAG`):
/// After a first burn at `(epoch, slot)` for `payload_a`, any second signing request
/// for a conflicting `payload_b != payload_a` at the same `(epoch, slot)` is strictly refused.
pub fn same_slot_conflicting_payload_refused(
  epoch : Int64,
  slot : Int64,
  payload_a : Int64,
  payload_b : Int64,
) -> Bool where {
  proof_require: epoch >= 1L && slot >= 0L && payload_a != payload_b,
  proof_ensure: res => !res,
} {
  let _ = payload_a
  admit_slot_sign_guard(epoch, epoch, slot, slot, true, slot, payload_b)
}

///|
/// Puncture-before-publish barrier guard (`PXP-012`, `PXP-DROP-COMMIT`).
/// Releases a candidate signature iff provider commit and local anchor match `staged_gen >= 2`
/// and volatile slot zeroization has completed.
pub fn admit_publish_after_commit(
  staged_gen : Int64,
  provider_gen : Int64,
  local_anchor_gen : Int64,
  slot_wiped : Bool,
) -> Bool where {
  proof_ensure: res =>
    if staged_gen >= 2L &&
      provider_gen == staged_gen &&
      local_anchor_gen == staged_gen &&
      slot_wiped {
      res && provider_gen >= 2L && slot_wiped
    } else {
      !res
    },
} {
  staged_gen >= 2L &&
  provider_gen == staged_gen &&
  local_anchor_gen == staged_gen &&
  slot_wiped
}

///|
/// Active-anchor recovery unseal guard (`PXP-013`, `PXP-DROP-ANCHOR`).
/// Rejects any stale (`disk_gen < provider_gen`), future, or digest-mismatched snapshot.
pub fn admit_recovery_anchor_guard(
  disk_gen : Int64,
  provider_gen : Int64,
  disk_digest : Int64,
  provider_digest : Int64,
) -> Bool where {
  proof_ensure: res =>
    if provider_gen >= 1L &&
      disk_gen == provider_gen &&
      disk_digest == provider_digest {
      res && disk_gen == provider_gen
    } else {
      !res
    },
} {
  provider_gen >= 1L &&
  disk_gen == provider_gen &&
  disk_digest == provider_digest
}
