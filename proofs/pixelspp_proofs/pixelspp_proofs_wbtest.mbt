///|
/// Boundary and negative-control tests exercising the proved Repaired Pixels++ kernels.

test "PXP-003 selector range and PXP-DROP-SELECTOR boundary" {
  assert_true(admit_selector_in_range(1, 0))
  assert_true(admit_selector_in_range(16, 15))
  assert_false(admit_selector_in_range(1, 1))
  assert_false(admit_selector_in_range(16, 16))
  assert_false(selector_boundary_k_rejected(8))
  assert_false(admit_selector_in_range(0, 0))
  assert_false(admit_selector_in_range(17, 0))
  assert_true(admit_bloom_tier_position(480, 479))
  assert_false(admit_bloom_tier_position(480, 480))
  assert_true(admit_bloom_tier_position(14380, 14379))
  assert_true(admit_bloom_tier_position(76704, 76703))
  assert_false(admit_bloom_tier_position(1024, 0))
}

test "PXP-002 minimum live selector tie-break and PXP-006 capacity" {
  let (f1, p1, w1) = select_min_live_step(false, 0, 0, true, 12, 3, 480, 8)
  assert_true(f1 && p1 == 12 && w1 == 3)
  let (f2, p2, w2) = select_min_live_step(f1, p1, w1, true, 12, 1, 480, 8)
  assert_true(f2 && p2 == 12 && w2 == 1)
  let (f3, p3, w3) = select_min_live_step(f2, p2, w2, true, 5, 7, 480, 8)
  assert_true(f3 && p3 == 5 && w3 == 7)
  assert_true(admit_bloom_capacity(480, 8, 30, 240))
  assert_false(admit_bloom_capacity(480, 8, 31, 0))
  assert_false(admit_bloom_capacity(480, 8, 30, 241))
}

test "PXP-005 canonical distinct KeyAgg roster selection and PXP-DROP-DISTINCT" {
  let (ok1, c1, i1) = admit_canonical_roster_step(5, 0, false, 0, 1)
  assert_true(ok1 && c1 == 1 && i1 == 1)
  let (ok2, c2, i2) = admit_canonical_roster_step(5, c1, true, i1, 1)
  assert_false(ok2)
  assert_true(c2 == 1 && i2 == 1)
  assert_false(duplicate_roster_key_rejected(5, 1, 1))
  let (ok3, c3, i3) = admit_canonical_roster_step(5, c1, true, i1, 4)
  assert_true(ok3 && c3 == 2 && i3 == 4)
  assert_true(admit_nonempty_distinct_roster(c3, 5))
  assert_false(admit_nonempty_distinct_roster(0, 5))
}

test "PXP-009 arena stride, tier bytes, page round-up, guard span, and RLIMIT_MEMLOCK" {
  let (lok, o1, o2, stride) = checked_slot_stride_layout(288L, 144L, 96L)
  assert_true(lok && o1 == 288L && o2 == 432L && stride == 576L)
  let (s_ok, s_b) = checked_tier_slot_bytes(480L)
  let (m_ok, m_b) = checked_tier_slot_bytes(14380L)
  let (l_ok, l_b) = checked_tier_slot_bytes(76704L)
  assert_true(s_ok && s_b == 276480L)
  assert_true(m_ok && m_b == 8282880L)
  assert_true(l_ok && l_b == 44181504L)
  let (r_ok, r_b) = checked_page_round_up(276480L, 4096L)
  assert_true(r_ok && r_b == 278528L)
  let (g_ok, g_b, g_p) = checked_guarded_mapping_span(r_b, 4096L)
  assert_true(g_ok && g_b == 286720L && g_p == 70L)
  let (ml_ok, ml_tot) = preflight_memlock_budget(
    0L,
    278528L,
    8192L,
    1048576L,
    2097152L,
  )
  assert_true(ml_ok && ml_tot == 1335296L)
  let (ml_fail, ml_keep) = preflight_memlock_budget(
    1000000L,
    278528L,
    8192L,
    1048576L,
    2097152L,
  )
  assert_false(ml_fail)
  assert_true(ml_keep == 1000000L)
}

test "PXP-026 worker ticket fence and PXP-021/012/013 custody guards" {
  let (adv, next_b) = advance_batch_ticket(1L)
  assert_true(adv && next_b == 2L)
  assert_false(
    stale_batch_ticket_permanently_fenced(1L, 1L, 0, 0, 3, 2, 0),
  )
  assert_true(admit_worker_reply_guard(2L, 2L, 1, 1, 3, 2, false, 0))
  assert_false(admit_worker_reply_guard(2L, 2L, 0, 1, 3, 2, false, 0))
  assert_true(admit_revoked_error_return(true, 2, 2))
  assert_false(admit_revoked_error_return(true, 1, 2))
  assert_false(same_slot_conflicting_payload_refused(1L, 0L, 10L, 20L))
  assert_true(admit_publish_after_commit(2L, 2L, 2L, true))
  assert_false(admit_publish_after_commit(2L, 1L, 1L, false))
  assert_true(admit_recovery_anchor_guard(2L, 2L, 999L, 999L))
  assert_false(admit_recovery_anchor_guard(1L, 2L, 999L, 999L))
}
