///|
/// Native-Only Production Code-to-Diagram Parity Whitebox Suite (`#cfg(target="native")`):
/// Directly reads the real shipped production source files:
/// - `libs/pixelspp_custody/custody_engine.mbt`
/// - `libs/pixelspp_custody/pxp_custody_posix.c`
/// - `libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c`
/// - `libs/pixelspp_ffi/csrc/pixelspp_pub.c`
/// strips all comments, extracts real function bodies, and verifies:
/// 1. Exact ordered effect rail in `custody_engine.mbt`:
///    `Reserve -> Sign -> SelfVerifyQ4 -> WalCommit -> AnchorCommit -> WipeSlot -> Release`.
/// 2. Exact ordered signing/self-verify/puncture-before-return pipeline in
///    `pixelspp_custody_ffi.c` (`pxp_sign_on_stack` + `custody_sign_locked`).
/// 3. Mandatory `blst_p1_in_g1` & `blst_p2_in_g2` prime-order subgroup equalizer
///    checks across both `pixelspp_custody_ffi.c` and `pixelspp_pub.c`.
/// 4. Mandatory `explicit_bzero` + volatile readback wipe in both
///    `pixelspp_custody_ffi.c` and `pxp_custody_posix.c`.
/// 5. Real-source negative mutation controls proving reordered/deleted/commented-out
///    gates immediately fail parity!

///|
fn read_repo_lib_file(rel_from_libs : String) -> String {
  let p1 = "../" + rel_from_libs
  try {
    @fs.read_file_to_string(p1)
  } catch {
    _ => {
      let p2 = "libs/" + rel_from_libs
      try {
        @fs.read_file_to_string(p2)
      } catch {
        _ => abort("parity test failed to read " + p1 + " or " + p2)
      }
    }
  }
}

///|
fn replace_first(haystack : String, needle : String, replacement : String) -> String {
  match parity_find_sub(haystack, needle, 0) {
    None => haystack
    Some(idx) => {
      let before = parity_slice(haystack, 0, idx)
      let after = parity_slice(haystack, idx + needle.length(), haystack.length())
      before + replacement + after
    }
  }
}

///|
test "Native code-parity: pixelspp_custody/custody_engine.mbt enforces exact 7-stage SMC custody effect rail" {
  // Verify the SMC diagram first so both sides of parity are checked together
  let smc = validate_smc_diagram(pixelspp_smc_custody()).unwrap()
  assert_eq(smc.rail_stages(), [
    Reserve,
    Sign,
    SelfVerifyQ4,
    WalCommit,
    AnchorCommit,
    WipeSlot,
    Release,
  ])

  let raw_src = read_repo_lib_file("pixelspp_custody/custody_engine.mbt")
  let stripped = strip_mbt_line_comments(raw_src)

  // 1. Check sign_locked outer pipeline:
  //    Reserve (verify_lock, provider.read, select_min_live_position)
  //    -> Sign (sign_candidate)
  //    -> SelfVerifyQ4 (self_verify_candidate)
  //    -> CommitTransition (commit_state_transition)
  //    -> Release (published_share + wipe_fixed_bytes_verified(volatile_cand) + Ok(published_share))
  let sign_body = extract_brace_body(stripped, "CustodyController::sign_locked(").unwrap()
  let sign_anchors : Array[(String, String)] = [
    ("Reserve:verify_lock", "self.store.verify_lock()"),
    ("Reserve:provider_read", "self.provider.read(self.lease)"),
    ("Reserve:select_min_pos", "select_min_live_position(self.bitmap, positions)"),
    ("Sign:sign_candidate", "self.crypto.sign_candidate("),
    ("SelfVerifyQ4:self_verify", "self.crypto.self_verify_candidate("),
    ("CommitTransition", "self.commit_state_transition("),
    ("Release:copy_out", "let published_share = Bytes::from_array(volatile_cand)"),
    ("Release:wipe_candidate", "wipe_fixed_bytes_verified(volatile_cand)"),
    ("Release:return_ok", "Ok(published_share)"),
  ]
  match check_strict_monotonic_anchors(sign_body, sign_anchors) {
    Ok(pos_list) => assert_eq(pos_list.length(), 9)
    Err(msg) => fail("sign_locked code-parity failed: " + msg)
  }

  // 2. Check commit_state_transition inner durable puncture pipeline:
  //    Stage -> Snapshot -> WalCommit -> AnchorCommit (provider CAS + .anchor) -> WipeSlot
  let commit_body = extract_brace_body(
    stripped,
    "CustodyController::commit_state_transition(",
  ).unwrap()
  let commit_anchors : Array[(String, String)] = [
    ("WalCommit:stage", "self.provider.stage("),
    ("WalCommit:snapshot", "self.store.write_immutable_snapshot("),
    ("WalCommit:wal_intent", "self.store.append_wal_intent("),
    ("AnchorCommit:provider_cas", "commit_or_resolve("),
    ("AnchorCommit:write_anchor", "self.store.write_anchor(anchor_bytes)"),
    ("WipeSlot:wipe_verified", "wipe_fixed_bytes_verified(buf)"),
  ]
  match check_strict_monotonic_anchors(commit_body, commit_anchors) {
    Ok(pos_list) => assert_eq(pos_list.length(), 6)
    Err(msg) => fail("commit_state_transition code-parity failed: " + msg)
  }

  // 3. Negative mutation controls directly against real custody_engine.mbt bodies:
  // Mutant A: comment out self_verify_candidate -> MUST FAIL parity!
  let mut_no_q4 = strip_mbt_line_comments(
    replace_first(
      raw_src,
      "self.crypto.self_verify_candidate(",
      "// MUTANT_REMOVED self.crypto.self_verify_candidate(",
    ),
  )
  let mut_no_q4_body = extract_brace_body(
    mut_no_q4,
    "CustodyController::sign_locked(",
  ).unwrap()
  assert_true(check_strict_monotonic_anchors(mut_no_q4_body, sign_anchors) is Err(_))

  // Mutant B: delete wipe_fixed_bytes_verified(buf) inside commit_state_transition -> MUST FAIL!
  let mut_no_wipe = replace_first(
    commit_body,
    "wipe_fixed_bytes_verified(buf)",
    "true /* wiped_omitted */",
  )
  assert_true(
    check_strict_monotonic_anchors(mut_no_wipe, commit_anchors) is Err(_),
  )

  // Mutant C: swap append_wal_intent and write_anchor inside commit_state_transition -> MUST FAIL!
  let mut_swap_wal_anchor = replace_first(
    replace_first(
      commit_body,
      "self.store.append_wal_intent(",
      "__SWAP_MARKER__(",
    ),
    "self.store.write_anchor(anchor_bytes)",
    "self.store.append_wal_intent(",
  )
  let mut_swap_final = replace_first(
    mut_swap_wal_anchor,
    "__SWAP_MARKER__(",
    "self.store.write_anchor(anchor_bytes)",
  )
  assert_true(
    check_strict_monotonic_anchors(mut_swap_final, commit_anchors) is Err(_),
  )
}

///|
test "Native code-parity: pixelspp_custody_ffi.c, pixelspp_pub.c, and pxp_custody_posix.c enforce subgroup equalizers, Q4 self-verify, puncture-before-return, and explicit_bzero" {
  let ffi_raw = read_repo_lib_file("pixelspp_ffi/csrc/pixelspp_custody_ffi.c")
  let ffi_clean = strip_c_comments(ffi_raw)

  // 1. pxp_sign_on_stack: CSPRNG eta -> wipe eta -> blst_p1_in_g1 & blst_p2_in_g2 -> Q4 verify -> copy candidate
  let on_stack_body = extract_brace_body(ffi_clean, "static void pxp_sign_on_stack(").unwrap()
  let on_stack_anchors : Array[(String, String)] = [
    ("Sign:csprng_eta", "pxp_csprng_scalar_nonzero(&sc->eta)"),
    ("Sign:erase_eta", "pxp_secure_zero(&sc->eta"),
    ("Equalizer:g1", "blst_p1_in_g1(&sc->s1_proj)"),
    ("Equalizer:g2", "blst_p2_in_g2(&sc->s2_proj)"),
    ("SelfVerifyQ4:pairing", "pxp_pub_verify_pairing("),
    ("Format:share_out", "memcpy(sa->share_out, sc->share_buf"),
  ]
  match check_strict_monotonic_anchors(on_stack_body, on_stack_anchors) {
    Ok(pos_list) => assert_eq(pos_list.length(), 6)
    Err(msg) => fail("pxp_sign_on_stack parity failed: " + msg)
  }

  // 2. custody_sign_locked: validate frame -> bloom eval -> guarded stack sign+Q4 -> puncture slots -> release share
  let c_sign_body = extract_brace_body(ffi_clean, "static pxp_status custody_sign_locked(").unwrap()
  let c_sign_anchors : Array[(String, String)] = [
    ("Reserve:validate_frame", "pxp_pub_validate_message_and_tag("),
    ("Reserve:bloom_eval", "pxp_pub_bloom_eval_all("),
    ("Sign+SelfVerifyQ4:guarded_stack", "pxp_run_on_guarded_stack(ctx->arena, pxp_sign_on_stack"),
    ("WipeSlot:puncture_before_return", "punc_positions_locked(ctx, positions)"),
    ("Release:publish_share", "memcpy(share, sa.share_out, PXP_SHARE_LEN)"),
    ("Release:zeroize_candidate", "pxp_secure_zero(sa.share_out"),
  ]
  match check_strict_monotonic_anchors(c_sign_body, c_sign_anchors) {
    Ok(pos_list) => assert_eq(pos_list.length(), 6)
    Err(msg) => fail("custody_sign_locked parity failed: " + msg)
  }

  // 3. pxp_secure_zero invokes explicit_bzero + volatile barrier
  let zero_body = extract_brace_body(ffi_clean, "void pxp_secure_zero(").unwrap()
  assert_true(parity_find_sub(zero_body, "explicit_bzero(ptr, len)", 0) is Some(_))
  assert_true(parity_find_sub(zero_body, "volatile unsigned char", 0) is Some(_))

  // 4. pixelspp_pub.c invokes both blst_p1_in_g1 and blst_p2_in_g2 prime-order subgroup equalizers
  let pub_clean = strip_c_comments(
    read_repo_lib_file("pixelspp_ffi/csrc/pixelspp_pub.c"),
  )
  assert_true(parity_find_sub(pub_clean, "blst_p1_in_g1(", 0) is Some(_))
  assert_true(parity_find_sub(pub_clean, "blst_p2_in_g2(", 0) is Some(_))

  // 5. pxp_custody_posix.c invokes explicit_bzero
  let posix_clean = strip_c_comments(
    read_repo_lib_file("pixelspp_custody/pxp_custody_posix.c"),
  )
  assert_true(parity_find_sub(posix_clean, "explicit_bzero(", 0) is Some(_))

  // 6. Negative mutation controls on C sources:
  // Mutant D: swap punc_positions_locked after memcpy(share, sa.share_out) -> MUST FAIL!
  let mut_release_before_punc = replace_first(
    replace_first(
      c_sign_body,
      "punc_positions_locked(ctx, positions)",
      "__PUNC_SWAP__",
    ),
    "memcpy(share, sa.share_out, PXP_SHARE_LEN)",
    "punc_positions_locked(ctx, positions)",
  )
  let mut_release_final = replace_first(
    mut_release_before_punc,
    "__PUNC_SWAP__",
    "memcpy(share, sa.share_out, PXP_SHARE_LEN)",
  )
  assert_true(
    check_strict_monotonic_anchors(mut_release_final, c_sign_anchors) is Err(_),
  )

  // Mutant E: omit blst_p2_in_g2 in pxp_sign_on_stack -> MUST FAIL!
  let mut_no_g2 = replace_first(on_stack_body, "blst_p2_in_g2(&sc->s2_proj)", "1")
  assert_true(
    check_strict_monotonic_anchors(mut_no_g2, on_stack_anchors) is Err(_),
  )
}

///|
test "Native code-parity: pixelspp_core and pixelspp_pub.c enforce Bone 2 distinct keys, identity rejection, and Bone 4 min-position selector section" {
  // 1. pixelspp_core/types.mbt rejects IdentityPoint on compressed G1/G2 carriers
  let types_clean = strip_mbt_line_comments(
    read_repo_lib_file("pixelspp_core/types.mbt"),
  )
  assert_true(parity_find_sub(types_clean, "Err(IdentityPoint)", 0) is Some(_))

  // 2. pixelspp_core/roster.mbt enforces pairwise distinct public keys and member IDs
  let roster_clean = strip_mbt_line_comments(
    read_repo_lib_file("pixelspp_core/roster.mbt"),
  )
  assert_true(
    parity_find_sub(roster_clean, "Err(DuplicatePublicKey)", 0) is Some(_),
  )
  assert_true(
    parity_find_sub(roster_clean, "Err(DuplicateMemberId)", 0) is Some(_),
  )

  // 3. pixelspp_pub.c rejects duplicate signers during share aggregation
  let pub_clean = strip_c_comments(
    read_repo_lib_file("pixelspp_ffi/csrc/pixelspp_pub.c"),
  )
  assert_true(parity_find_sub(pub_clean, "seen[member_idx] != 0U", 0) is Some(_))

  // 4. pixelspp_core/bloom.mbt implements canonical minimum-position selector section
  let bloom_clean = strip_mbt_line_comments(
    read_repo_lib_file("pixelspp_core/bloom.mbt"),
  )
  assert_true(parity_find_sub(bloom_clean, "SelectedPosition", 0) is Some(_))
}
