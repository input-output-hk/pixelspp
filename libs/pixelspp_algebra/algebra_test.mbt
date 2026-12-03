///|
/// Comprehensive blackbox algebraic-law & diagram-validator test suite for
/// `hoskinson/pixelspp_algebra` (runs identically on `native`, `wasm`, `wasm-gc`, `js`).

///|
test "Bone 1: distinct Fq/Fr/NonZeroFr carriers, range bounds, and field laws" {
  let q = @pixelspp_algebra.bls12_381_q()
  let r = @pixelspp_algebra.bls12_381_r()
  assert_true(q > r)

  // Boundary acceptance & rejection on F_q
  assert_true(@pixelspp_algebra.FqBaseElem::from_int(-1) is Err(OutOfFieldRange))
  assert_true(@pixelspp_algebra.FqBaseElem::from_bigint(q) is Err(OutOfFieldRange))
  let q_m1 = @pixelspp_algebra.FqBaseElem::from_bigint(
    q - @bigint.BigInt::from_int(1),
  ).unwrap()
  assert_eq(
    q_m1.add(@pixelspp_algebra.FqBaseElem::one()),
    @pixelspp_algebra.FqBaseElem::zero(),
  )
  assert_eq(
    q_m1.add(q_m1.neg()),
    @pixelspp_algebra.FqBaseElem::zero(),
  )

  // Boundary acceptance & rejection on F_r and NonZeroFrScalar
  assert_true(@pixelspp_algebra.FrScalarElem::from_int(-1) is Err(OutOfFieldRange))
  assert_true(@pixelspp_algebra.FrScalarElem::from_bigint(r) is Err(OutOfFieldRange))
  assert_true(
    @pixelspp_algebra.NonZeroFrScalar::from_int(0) is Err(ZeroScalarRejected),
  )
  assert_true(
    @pixelspp_algebra.NonZeroFrScalar::from_fr(
      @pixelspp_algebra.FrScalarElem::zero(),
    )
    is Err(ZeroScalarRejected),
  )
  let s1 = @pixelspp_algebra.NonZeroFrScalar::from_int(7).unwrap()
  let s2 = @pixelspp_algebra.NonZeroFrScalar::from_int(13).unwrap()
  let prod = s1.mul(s2)
  assert_eq(prod.to_bigint(), @bigint.BigInt::from_int(91))
  let r_m1 = @pixelspp_algebra.FrScalarElem::from_bigint(
    r - @bigint.BigInt::from_int(1),
  ).unwrap()
  assert_eq(
    r_m1.add(@pixelspp_algebra.FrScalarElem::one()),
    @pixelspp_algebra.FrScalarElem::zero(),
  )
}

///|
test "Bone 1: redacted Show and Debug on SecretScalarHandle and scalar types (zero secret leakage)" {
  let secret_val = @pixelspp_algebra.NonZeroFrScalar::from_bigint(
    98765432109876543210123456789N,
  ).unwrap()
  let fr_val = secret_val.to_fr()
  let handle = @pixelspp_algebra.SecretScalarHandle::seal(
    secret_val,
    "validator-slot-key-7",
  )

  // Show and Debug MUST print redacted placeholders and NEVER contain secret digits
  let show_h = Show::to_string(handle)
  let dbg_h = @debug.to_string(handle)
  let show_nz = Show::to_string(secret_val)
  let dbg_nz = @debug.to_string(secret_val)
  let show_fr = Show::to_string(fr_val)
  let dbg_fr = @debug.to_string(fr_val)

  assert_true(show_h.contains("<redacted>"))
  assert_true(dbg_h.contains("<redacted>"))
  assert_true(!show_h.contains("987654321"))
  assert_true(!dbg_h.contains("987654321"))
  assert_true(show_nz.contains("<redacted>"))
  assert_true(dbg_nz.contains("<redacted>"))
  assert_true(!dbg_nz.contains("987654321"))
  assert_true(show_fr.contains("<redacted>"))
  assert_true(dbg_fr.contains("<redacted>"))
  assert_true(!dbg_fr.contains("987654321"))
  assert_eq(handle.key_tag(), "validator-slot-key-7")

  // Public key derivation works without exposing scalar
  let pk = handle.derive_public_key_toy().unwrap()
  assert_true(!pk.as_g2().is_identity())
}

///|
test "Bone 1: Set-map crossings, PoS slot_projection_pi factorization, and non-homomorphism witnesses" {
  // Toy F_79 -> F_67 witness: (78 + 1) mod 79 = 0 -> 0 mod 67, vs 11 + 1 = 12 mod 67
  let w_toy = @pixelspp_algebra.witness_can_mod_non_hom_toy()
  assert_true(w_toy.non_homomorphism_holds)
  assert_eq(w_toy.map_of_sum, "0")
  assert_eq(w_toy.sum_of_maps, "12")

  // Real BLS12-381 F_q -> F_r witness: (q - 1) + 1 = 0 -> 0 mod r, vs q mod r != 0
  let w_bls = @pixelspp_algebra.witness_can_q_mod_r_non_hom_bls12_381()
  assert_true(w_bls.non_homomorphism_holds)
  assert_eq(w_bls.map_of_sum, "0")
  assert_true(w_bls.sum_of_maps != "0")
  let expected_q_mod_r = @pixelspp_algebra.bls12_381_q() %
    @pixelspp_algebra.bls12_381_r()
  assert_eq(w_bls.sum_of_maps, expected_q_mod_r.to_string())

  // BloomPos Set-map non-homomorphism witness & exact pixelspp_core preimage parity (B1):
  // salt = SHA256("pixels-pp-salt-v1"), ell = 480, j = 0, tag = "slot-a" => index 303!
  let salt = @pixelspp_algebra.sha256_digest(@utf8.encode("pixels-pp-salt-v1"))
  let core_parity_pos = @pixelspp_algebra.bloom_pos_setmap(
    salt,
    @pixelspp_algebra.PIXELSPP_ELL_SMALL,
    0,
    @utf8.encode("slot-a"),
  ).unwrap()
  assert_eq(core_parity_pos.index(), 303U)
  assert_eq(core_parity_pos.ell(), 480U)

  let w_bf = @pixelspp_algebra.witness_bloom_pos_non_hom(
    salt,
    @pixelspp_algebra.PIXELSPP_ELL_SMALL,
  ).unwrap()
  assert_true(w_bf.non_homomorphism_holds)
  assert_true(w_bf.map_of_sum != w_bf.sum_of_maps)

  // RFC 9380 expand_message_xmd(SHA-256, 48) + BLS12-381 r reduction parity (B1):
  // H_1(0^32 || u32(303)) matches independent RFC 9380 reference vector!
  let h1_input_303 = Bytes::from_array(
    FixedArray::makei(36, fn(i) {
      if i == 34 {
        b'\x01'
      } else if i == 35 {
        b'\x2f'
      } else {
        b'\x00'
      }
    }),
  )
  let h1_303 = @pixelspp_algebra.hash_to_fr_setmap(
    @pixelspp_algebra.DST_H1,
    h1_input_303,
  )
  assert_eq(
    h1_303.to_bigint(),
    37158399670057191946313935905232898561557442247556559111135878372939623723509N,
  )
  let h3_303 = @pixelspp_algebra.hash_to_fr_setmap(
    @pixelspp_algebra.DST_H3,
    h1_input_303,
  )
  assert_true(h1_303 != h3_303)

  // PoS slot-tag factorization: beta_omega o pi_slot is invariant across distinct BlockPayloads!
  let tag = @pixelspp_algebra.SlotTag::new(42UL, 1337UL)
  let body_a = @pixelspp_algebra.BlockPayload::new(@utf8.encode("block-hash-A"))
  let body_b = @pixelspp_algebra.BlockPayload::new(@utf8.encode("equivocated-block-B"))
  assert_eq(
    @pixelspp_algebra.slot_projection_pi((tag, body_a)),
    @pixelspp_algebra.slot_projection_pi((tag, body_b)),
  )
  for j = 0; j < 8; j = j + 1 {
    let p_a = @pixelspp_algebra.pos_bloom_via_slot_projection(
      salt,
      @pixelspp_algebra.PIXELSPP_ELL_SMALL,
      j,
      (tag, body_a),
    ).unwrap()
    let p_b = @pixelspp_algebra.pos_bloom_via_slot_projection(
      salt,
      @pixelspp_algebra.PIXELSPP_ELL_SMALL,
      j,
      (tag, body_b),
    ).unwrap()
    assert_eq(p_a, p_b)
    assert_true(p_a.index() < @pixelspp_algebra.PIXELSPP_ELL_SMALL)
  }
}

///|
test "Bone 2: G1/G2 prime-order subgroup equalizers reject cofactor torsion and off-curve points" {
  // G1 on E(F_67): y^2 = x^3 + 4, #E = 57 = 3 * 19
  let g1_raw = @pixelspp_algebra.raw_g1_generator()
  let t1_raw = @pixelspp_algebra.raw_g1_cofactor_torsion()
  assert_true(@pixelspp_algebra.raw_g1_on_curve(g1_raw))
  assert_true(@pixelspp_algebra.raw_g1_on_curve(t1_raw))
  // Verify T_1 has order 3 and [19]T_1 != Infinity
  assert_eq(
    @pixelspp_algebra.raw_g1_scalar_mul(3, t1_raw),
    @pixelspp_algebra.RawG1Point::Infinity,
  )
  assert_true(
    @pixelspp_algebra.raw_g1_scalar_mul(19, t1_raw) !=
    @pixelspp_algebra.RawG1Point::Infinity,
  )

  // Equalizer accepts prime-order g1 & Infinity, rejects off-curve, pure torsion, and mixed torsion!
  let g1 = @pixelspp_algebra.G1PrimeEqualizer::from_raw(g1_raw).unwrap()
  assert_true(g1.scalar_mul(19).is_identity())
  assert_true(
    @pixelspp_algebra.G1PrimeEqualizer::from_raw(
      @pixelspp_algebra.RawG1Point::Infinity,
    )
    is Ok(_),
  )
  assert_true(
    @pixelspp_algebra.G1PrimeEqualizer::from_raw(
      @pixelspp_algebra.RawG1Point::Affine(1, 1),
    )
    is Err(OffCurvePoint),
  )
  assert_true(
    @pixelspp_algebra.G1PrimeEqualizer::from_raw(t1_raw)
    is Err(NonSubgroupTorsion),
  )
  let mixed_g1 = @pixelspp_algebra.raw_g1_add(g1_raw, t1_raw)
  assert_true(@pixelspp_algebra.raw_g1_on_curve(mixed_g1))
  assert_true(
    @pixelspp_algebra.G1PrimeEqualizer::from_raw(mixed_g1)
    is Err(NonSubgroupTorsion),
  )

  // G2 on E'(F_{67^2}): y^2 = x^3 + (4 + u), #E' = 4503 = 237 * 19
  let g2_raw = @pixelspp_algebra.raw_g2_generator()
  let t2_raw = @pixelspp_algebra.raw_g2_cofactor_torsion()
  assert_true(@pixelspp_algebra.raw_g2_on_curve(g2_raw))
  assert_true(@pixelspp_algebra.raw_g2_on_curve(t2_raw))
  assert_eq(
    @pixelspp_algebra.raw_g2_scalar_mul(237, t2_raw),
    @pixelspp_algebra.RawG2Point::Infinity,
  )
  assert_true(
    @pixelspp_algebra.raw_g2_scalar_mul(19, t2_raw) !=
    @pixelspp_algebra.RawG2Point::Infinity,
  )

  let g2 = @pixelspp_algebra.G2PrimeEqualizer::from_raw(g2_raw).unwrap()
  assert_true(g2.scalar_mul(19).is_identity())
  assert_true(
    @pixelspp_algebra.G2PrimeEqualizer::from_raw(
      @pixelspp_algebra.RawG2Point::Affine({ c0: 1, c1: 0 }, { c0: 1, c1: 0 }),
    )
    is Err(OffCurvePoint),
  )
  assert_true(
    @pixelspp_algebra.G2PrimeEqualizer::from_raw(t2_raw)
    is Err(NonSubgroupTorsion),
  )
  let mixed_g2 = @pixelspp_algebra.raw_g2_add(g2_raw, t2_raw)
  assert_true(@pixelspp_algebra.raw_g2_on_curve(mixed_g2))
  assert_true(
    @pixelspp_algebra.G2PrimeEqualizer::from_raw(mixed_g2)
    is Err(NonSubgroupTorsion),
  )
}

///|
test "Bone 2: IndividualPubKey rejects 1_G2 while AggregatedPubKey allows 1_G2; DistinctKeySet rejects duplicates" {
  let id_g2 = @pixelspp_algebra.G2PrimeEqualizer::identity()
  assert_true(
    @pixelspp_algebra.IndividualPubKey::from_g2(id_g2)
    is Err(IdentityIndividualKey),
  )
  assert_true(
    @pixelspp_algebra.IndividualPubKey::from_raw(
      @pixelspp_algebra.raw_g2_cofactor_torsion(),
    )
    is Err(NonSubgroupTorsion),
  )

  // AggregatedPubKey MAY legitimately be 1_G2 (subgroup closure!)
  let apk_id = @pixelspp_algebra.AggregatedPubKey::from_g2(id_g2)
  assert_true(apk_id.is_identity())

  let g2 = @pixelspp_algebra.G2PrimeEqualizer::generator()
  let pk1 = @pixelspp_algebra.IndividualPubKey::from_g2(g2.scalar_mul(2)).unwrap()
  let pk2 = @pixelspp_algebra.IndividualPubKey::from_g2(g2.scalar_mul(5)).unwrap()
  let pk3 = @pixelspp_algebra.IndividualPubKey::from_g2(g2.scalar_mul(11)).unwrap()
  let pk1_neg = @pixelspp_algebra.IndividualPubKey::from_g2(
    g2.scalar_mul(2).neg(),
  ).unwrap()

  // Cancelling distinct individual keys {pk1, -pk1} validly sum to 1_G2 in AggregatedPubKey!
  let cancel_set = @pixelspp_algebra.DistinctKeySet::from_list([pk1, pk1_neg]).unwrap()
  assert_true(cancel_set.aggregate_key_agg().is_identity())
  assert_true(cancel_set.aggregate_plain_sum().is_identity())

  // B3 / A06: primary KeyAgg uses unweighted plain group product/sum (paper L520 & pixelspp_pub.c:1358-1362):
  // singleton KeyAgg({pk1}) == pk1 ([2]g2), pair KeyAgg({pk1, pk2}) == pk1 + pk2 ([7]g2)!
  let single_pk1 = @pixelspp_algebra.DistinctKeySet::from_list([pk1]).unwrap()
  assert_eq(
    single_pk1.aggregate_key_agg(),
    @pixelspp_algebra.AggregatedPubKey::from_g2(pk1.as_g2()),
  )
  assert_eq(single_pk1.aggregate_key_agg(), single_pk1.aggregate_plain_sum())
  let pair_12 = @pixelspp_algebra.DistinctKeySet::from_list([pk1, pk2]).unwrap()
  assert_eq(
    pair_12.aggregate_key_agg(),
    @pixelspp_algebra.AggregatedPubKey::from_g2(pk1.as_g2().add(pk2.as_g2())),
  )

  // DistinctKeySet rejects empty set and rejects duplicated (pk*, pk*)!
  assert_true(
    @pixelspp_algebra.DistinctKeySet::from_list([]) is Err(EmptyKeySet),
  )
  assert_true(
    @pixelspp_algebra.DistinctKeySet::from_list([pk1, pk1]) is Err(DuplicateKey),
  )
  assert_true(
    @pixelspp_algebra.DistinctKeySet::from_list([pk1, pk2, pk1])
    is Err(DuplicateKey),
  )

  // Free-subset permutation invariance: {pk1, pk2, pk3} == {pk3, pk1, pk2}
  let s_abc = @pixelspp_algebra.DistinctKeySet::from_list([pk1, pk2, pk3]).unwrap()
  let s_cab = @pixelspp_algebra.DistinctKeySet::from_list([pk3, pk1, pk2]).unwrap()
  assert_eq(s_abc, s_cab)
  assert_eq(s_abc.aggregate_key_agg(), s_cab.aggregate_key_agg())
  assert_eq(s_abc.aggregate_weighted_aux(), s_cab.aggregate_weighted_aux())
  assert_eq(s_abc.len(), 3)
  assert_true(s_abc.contains(pk2))

  // Multiset (pk*, pk*) multiplicity counterexample: [2] pk* != pk*!
  let (distinct_apk, duplicated_apk) = @pixelspp_algebra.multiset_keyagg_counterexample(
    pk1,
  )
  assert_eq(distinct_apk, @pixelspp_algebra.AggregatedPubKey::from_g2(pk1.as_g2()))
  assert_true(distinct_apk != duplicated_apk)
  assert_eq(duplicated_apk, distinct_apk.combine(distinct_apk))
}

///|
test "Bone 3: typed SignatureShareProduct universal laws and exhaustive VerifyOutcome / SignOutcome coproducts" {
  let g1 = @pixelspp_algebra.G1PrimeEqualizer::generator().scalar_mul(3)
  let g2 = @pixelspp_algebra.G2PrimeEqualizer::generator().scalar_mul(4)
  let pos = @pixelspp_algebra.BloomPos::new(17U, @pixelspp_algebra.PIXELSPP_ELL_SMALL).unwrap()

  // Product rejects identity components
  assert_true(
    @pixelspp_algebra.SignatureShareProduct::new(
      @pixelspp_algebra.G1PrimeEqualizer::identity(),
      g2,
      1,
      pos,
      0,
    )
    is Err(MalformedInput),
  )
  assert_true(
    @pixelspp_algebra.SignatureShareProduct::new(
      g1,
      @pixelspp_algebra.G2PrimeEqualizer::identity(),
      1,
      pos,
      0,
    )
    is Err(MalformedInput),
  )

  // Product beta laws: pi_i o <f1..f5> = f_i
  let share = @pixelspp_algebra.SignatureShareProduct::mediate(
    (),
    fn(_) { g1 },
    fn(_) { g2 },
    fn(_) { 2 },
    fn(_) { pos },
    fn(_) { 9 },
  ).unwrap()
  assert_eq(share.s1(), g1)
  assert_eq(share.s2(), g2)
  assert_eq(share.selector(), 2)
  assert_eq(share.position(), pos)
  assert_eq(share.member_index(), 9)

  // Product eta law: <pi_1, ..., pi_5>(share) == share
  let reconstructed = @pixelspp_algebra.SignatureShareProduct::new(
    share.s1(),
    share.s2(),
    share.selector(),
    share.position(),
    share.member_index(),
  ).unwrap()
  assert_eq(reconstructed, share)

  // Exhaustive VerifyOutcome coproduct (all 9 variants, zero bare-boolean collapse)
  let outcomes : Array[@pixelspp_algebra.VerifyOutcome] = [
    Verified,
    MalformedWire,
    NonSubgroupTorsion,
    IdentityIndividualKey,
    DuplicateKey,
    InvalidPoP,
    InvalidSelector,
    Punctured,
    PairingMismatch,
  ]
  for i = 0; i < outcomes.length(); i = i + 1 {
    let o = outcomes[i]
    assert_eq(o.is_verified(), i == 0)
    let code = o.elim(
      fn() { 0 },
      fn() { 1 },
      fn() { 2 },
      fn() { 3 },
      fn() { 4 },
      fn() { 5 },
      fn() { 6 },
      fn() { 7 },
      fn() { 8 },
    )
    assert_eq(code, i)
  }

  // Exhaustive SignOutcome coproduct (all 5 variants)
  let sign_outcomes : Array[@pixelspp_algebra.SignOutcome] = [
    Signed(share),
    RefusedPunctured,
    RefusedFenced,
    RefusedSelfVerifyFailed,
    RefusedAnchorError,
  ]
  for i = 0; i < sign_outcomes.length(); i = i + 1 {
    let code = sign_outcomes[i].elim(
      fn(s) { if s == share { 0 } else { -1 } },
      fn() { 1 },
      fn() { 2 },
      fn() { 3 },
      fn() { 4 },
    )
    assert_eq(code, i)
  }
}

///|
test "Bone 4: canonical selector quotient section laws q(j(cls)) == cls and j(q(x)) == normalize(x)" {
  let ell = 16U
  // Bitmap with positions 1 and 5 already punctured; others live
  let bitmap : Array[Bool] = []
  for i = 0; i < 16; i = i + 1 {
    bitmap.push(i == 1 || i == 5)
  }
  // Positions with deliberate collision at index 3 (selectors 2 and 4 both hit pos 3!)
  let positions : Array[@pixelspp_algebra.BloomPos] = [
    @pixelspp_algebra.BloomPos::new(5U, ell).unwrap(), // j=0: punctured
    @pixelspp_algebra.BloomPos::new(9U, ell).unwrap(), // j=1: live (pos 9)
    @pixelspp_algebra.BloomPos::new(3U, ell).unwrap(), // j=2: live (pos 3) -> min pos & smaller j!
    @pixelspp_algebra.BloomPos::new(1U, ell).unwrap(), // j=3: punctured
    @pixelspp_algebra.BloomPos::new(3U, ell).unwrap(), // j=4: live (pos 3, tied pos, larger j)
  ]
  let valid_set = @pixelspp_algebra.ValidSelectorSet::from_bitmap_and_positions(
    bitmap, positions,
  ).unwrap()
  assert_eq(valid_set.len(), 3)
  assert_true(!valid_set.contains_index(0))
  assert_true(valid_set.contains_index(1))
  assert_true(valid_set.contains_index(2))
  assert_true(!valid_set.contains_index(3))
  assert_true(valid_set.contains_index(4))

  // All-punctured bitmap rejected with EmptySelectorSet
  let full_bitmap : Array[Bool] = []
  for _i = 0; _i < 16; _i = _i + 1 {
    full_bitmap.push(true)
  }
  assert_true(
    @pixelspp_algebra.ValidSelectorSet::from_bitmap_and_positions(
      full_bitmap, positions,
    )
    is Err(EmptySelectorSet),
  )

  // Punctured selector index cannot form a LiveSelectorChoice
  assert_true(
    @pixelspp_algebra.LiveSelectorChoice::make(valid_set, 0)
    is Err(InvalidSelectorIndex),
  )

  let cls = @pixelspp_algebra.SelectorQuotient::from_valid_set(valid_set)
  // Law 1 (Section): q(j(cls)) == cls for BOTH select_min_position and select_first_index
  let s_min_pos = @pixelspp_algebra.select_min_position(cls)
  let s_first_idx = @pixelspp_algebra.select_first_index(cls)
  assert_eq(@pixelspp_algebra.quotient_proj_q(s_min_pos), cls)
  assert_eq(@pixelspp_algebra.quotient_proj_q(s_first_idx), cls)
  assert_eq(s_min_pos.chosen().position.index(), 3U)
  assert_eq(s_min_pos.chosen().selector_index, 2) // deterministic tie-break on pos 3!
  assert_eq(s_first_idx.chosen().selector_index, 1) // smallest live j in [0..k)

  // Law 2 (Normalization & Idempotence): j(q(x)) == normalize(x) and normalize(normalize(x)) == normalize(x)
  let live_indices = [1, 2, 4]
  for j in live_indices {
    let x = @pixelspp_algebra.LiveSelectorChoice::make(valid_set, j).unwrap()
    let norm_pos = @pixelspp_algebra.normalize_min_position(x)
    assert_eq(
      @pixelspp_algebra.select_min_position(@pixelspp_algebra.quotient_proj_q(x)),
      norm_pos,
    )
    assert_eq(@pixelspp_algebra.normalize_min_position(norm_pos), norm_pos)
    assert_eq(norm_pos, s_min_pos)

    let norm_idx = @pixelspp_algebra.normalize_first_index(x)
    assert_eq(
      @pixelspp_algebra.select_first_index(@pixelspp_algebra.quotient_proj_q(x)),
      norm_idx,
    )
    assert_eq(@pixelspp_algebra.normalize_first_index(norm_idx), norm_idx)
    assert_eq(norm_idx, s_first_idx)
  }
}

///|
test "Bone 5: LinearPositionToken single-use, no-copy, no-resurrection, and CustodyRailMachine order" {
  let pos = @pixelspp_algebra.BloomPos::new(42U, @pixelspp_algebra.PIXELSPP_ELL_SMALL).unwrap()
  let tok = @pixelspp_algebra.LinearPositionToken::mint(pos, 7UL)
  assert_eq(tok.state(), Live)
  assert_eq(tok.use_count(), 0)
  // Redacted Show/Debug on LinearPositionToken
  assert_true(Show::to_string(tok).contains("<redacted>"))
  assert_true(@debug.to_string(tok).contains("<redacted>"))

  // Copy forbidden even while Live
  assert_true(tok.try_copy() is Err(IllegalLinearCopy))

  // First consume succeeds: Live -> Consumed
  let receipt = tok.consume_for_sign().unwrap()
  assert_eq(receipt.position(), pos)
  assert_eq(receipt.generation(), 7UL)
  assert_eq(tok.state(), Consumed)
  assert_eq(tok.use_count(), 1)

  // Second consume & copy forbidden while Consumed
  assert_true(tok.consume_for_sign() is Err(IllegalLinearReuse))
  assert_true(tok.try_copy() is Err(IllegalLinearCopy))
  assert_true(tok.attempt_resurrect() is Err(IllegalResurrection))

  // Irreversible erasure morphism Punc_l : 1_l -> bot (Consumed -> Erased)
  let pw = tok.puncture_erase()
  assert_eq(pw.from_state(), Consumed)
  assert_eq(tok.state(), Erased)

  // Post-erasure: reuse, copy, and resurrection all fail closed; erase is idempotent
  assert_true(tok.consume_for_sign() is Err(IllegalResurrection))
  assert_true(tok.try_copy() is Err(IllegalLinearCopy))
  assert_true(tok.attempt_resurrect() is Err(IllegalResurrection))
  let pw2 = tok.puncture_erase()
  assert_eq(pw2.from_state(), Erased)
  assert_eq(tok.state(), Erased)

  // Runtime CustodyRailMachine: exact 7-stage sequence accepted
  let rail = @pixelspp_algebra.CustodyRailMachine::new()
  let expected_stages : Array[@pixelspp_algebra.CustodyRailStage] = [
    Reserve,
    Sign,
    SelfVerifyQ4,
    WalCommit,
    AnchorCommit,
    WipeSlot,
    Release,
  ]
  for st in expected_stages {
    assert_true(rail.advance(st) is Ok(_))
  }
  assert_true(rail.is_released())
  assert_eq(rail.trace(), expected_stages)

  // Out-of-order / skipped stages fail closed with RailOrderViolation
  let bad_rail = @pixelspp_algebra.CustodyRailMachine::new()
  assert_true(bad_rail.advance(Reserve) is Ok(_))
  assert_true(bad_rail.advance(Sign) is Ok(_))
  assert_true(bad_rail.advance(Release) is Err(RailOrderViolation))
  assert_true(bad_rail.advance(WalCommit) is Err(RailOrderViolation))
  assert_true(!bad_rail.is_released())
}

///|
test "Diagrams 1, 2, 3: all three positive Pixels++ diagrams validate cleanly" {
  let d1 = @pixelspp_algebra.validate_comm_diagram(
    @pixelspp_algebra.pixelspp_carriers_and_equalizers(),
  ).unwrap()
  assert_eq(d1.id(), "pixelspp_carriers_and_equalizers")
  assert_eq(d1.category(), Set)
  assert_eq(d1.universal_count(), 2)
  assert_eq(d1.semantic_digest().length(), 64)

  let d2 = @pixelspp_algebra.validate_comm_diagram(
    @pixelspp_algebra.pixelspp_keyagg_and_selector_section(),
  ).unwrap()
  assert_eq(d2.id(), "pixelspp_keyagg_and_selector_section")
  assert_eq(d2.category(), Set)
  assert_eq(d2.universal_count(), 2)
  assert_eq(d2.semantic_digest().length(), 64)

  let d3 = @pixelspp_algebra.validate_smc_diagram(
    @pixelspp_algebra.pixelspp_smc_custody(),
  ).unwrap()
  assert_eq(d3.id(), "pixelspp_smc_custody")
  assert_eq(d3.rail_stages(), [
    Reserve,
    Sign,
    SelfVerifyQ4,
    WalCommit,
    AnchorCommit,
    WipeSlot,
    Release,
  ])
  assert_eq(d3.semantic_digest().length(), 64)

  // Cross-target parity digest is deterministic 64-hex SHA-256
  let parity = @pixelspp_algebra.algebra_cross_target_parity_digest()
  assert_eq(parity.length(), 64)
  assert_eq(parity, @pixelspp_algebra.algebra_cross_target_parity_digest())
}

///|
test "Bone 2 exhaustive group closure: all 19 elements of G1 and G2 satisfy [19]P = O and inverse closure" {
  let g1 = @pixelspp_algebra.G1PrimeEqualizer::generator()
  let g2 = @pixelspp_algebra.G2PrimeEqualizer::generator()
  for k = 0; k < @pixelspp_algebra.TOY_BLS_R; k = k + 1 {
    let p1 = g1.scalar_mul(k)
    let q1 = g1.scalar_mul(@pixelspp_algebra.TOY_BLS_R - k)
    assert_true(p1.add(q1).is_identity())
    assert_true(
      @pixelspp_algebra.G1PrimeEqualizer::from_raw(p1.to_raw()) is Ok(_),
    )

    let p2 = g2.scalar_mul(k)
    let q2 = g2.scalar_mul(@pixelspp_algebra.TOY_BLS_R - k)
    assert_true(p2.add(q2).is_identity())
    assert_true(
      @pixelspp_algebra.G2PrimeEqualizer::from_raw(p2.to_raw()) is Ok(_),
    )
    if k == 0 {
      assert_true(
        @pixelspp_algebra.IndividualPubKey::from_g2(p2)
        is Err(IdentityIndividualKey),
      )
    } else {
      assert_true(@pixelspp_algebra.IndividualPubKey::from_g2(p2) is Ok(_))
    }
  }
}

///|
test "Bone 1 BloomPos validation across all three Pixels++ tiers (480, 14380, 76704)" {
  let salt = @utf8.encode("tier-parity-salt")
  let tag = @pixelspp_algebra.SlotTag::new(1UL, 99UL).to_bytes()
  let tiers : Array[UInt] = [
    @pixelspp_algebra.PIXELSPP_ELL_SMALL,
    @pixelspp_algebra.PIXELSPP_ELL_MEDIUM,
    @pixelspp_algebra.PIXELSPP_ELL_LARGE,
  ]
  for ell in tiers {
    let p0 = @pixelspp_algebra.bloom_pos_setmap(salt, ell, 0, tag).unwrap()
    let p1 = @pixelspp_algebra.bloom_pos_setmap(salt, ell, 1, tag).unwrap()
    assert_true(p0.index() < ell)
    assert_true(p1.index() < ell)
    assert_eq(p0.ell(), ell)
  }
  assert_true(
    @pixelspp_algebra.bloom_pos_setmap(salt, 0U, 0, tag)
    is Err(InvalidBloomSize),
  )
  assert_true(
    @pixelspp_algebra.bloom_pos_setmap(salt, 480U, -1, tag)
    is Err(InvalidSelectorIndex),
  )
  assert_true(
    @pixelspp_algebra.BloomPos::new(480U, 480U)
    is Err(BloomPositionOutOfRange),
  )
}

///|
test "Counterfactuals 1-5: validator rejects every broken algebraic and custody diagram" {
  // CF 1: Illegal CopySpider Delta on Linear Secret SlotArena wire
  match
    @pixelspp_algebra.validate_smc_diagram(
      @pixelspp_algebra.counterfactual_illegal_linear_copy(),
    ) {
    Err(IllegalLinearCopy("bad_delta_slot", Linear)) => ()
    other => fail("expected IllegalLinearCopy, got " + @debug.to_string(other))
  }

  // CF 2a/2b/2c: Release before SelfVerifyQ4, before AnchorCommit, before WipeSlot
  match
    @pixelspp_algebra.validate_smc_diagram(
      @pixelspp_algebra.counterfactual_release_before_self_verify(),
    ) {
    Err(EffectRailOrderViolation("custody_rail", _)) => ()
    other =>
      fail(
        "expected EffectRailOrderViolation (SelfVerifyQ4), got " +
        @debug.to_string(other),
      )
  }
  match
    @pixelspp_algebra.validate_smc_diagram(
      @pixelspp_algebra.counterfactual_release_before_anchor_commit(),
    ) {
    Err(EffectRailOrderViolation("custody_rail", _)) => ()
    other =>
      fail(
        "expected EffectRailOrderViolation (AnchorCommit), got " +
        @debug.to_string(other),
      )
  }
  match
    @pixelspp_algebra.validate_smc_diagram(
      @pixelspp_algebra.counterfactual_release_before_wipe_slot(),
    ) {
    Err(EffectRailOrderViolation("custody_rail", _)) => ()
    other =>
      fail(
        "expected EffectRailOrderViolation (WipeSlot), got " +
        @debug.to_string(other),
      )
  }

  // CF 3a/3b: Raw curve points entering pairing without subgroup equalizer
  match
    @pixelspp_algebra.validate_comm_diagram(
      @pixelspp_algebra.counterfactual_missing_subgroup_equalizer(),
    ) {
    Err(MissingSubgroupEqualizer("unsafe_pairing", _)) => ()
    other =>
      fail(
        "expected MissingSubgroupEqualizer (comm), got " +
        @debug.to_string(other),
      )
  }
  match
    @pixelspp_algebra.validate_smc_diagram(
      @pixelspp_algebra.counterfactual_missing_subgroup_equalizer_smc(),
    ) {
    Err(MissingSubgroupEqualizer("unsafe_pair_box", _)) => ()
    other =>
      fail(
        "expected MissingSubgroupEqualizer (smc), got " +
        @debug.to_string(other),
      )
  }

  // CF 4a/4b: Multiset duplicate keys (pk*, pk*) entering KeyAgg
  match
    @pixelspp_algebra.validate_comm_diagram(
      @pixelspp_algebra.counterfactual_duplicate_key_multiset(),
    ) {
    Err(DuplicateKeyMultiplicityViolation("bad_key_agg", _)) => ()
    other =>
      fail(
        "expected DuplicateKeyMultiplicityViolation (comm), got " +
        @debug.to_string(other),
      )
  }
  match
    @pixelspp_algebra.validate_smc_diagram(
      @pixelspp_algebra.counterfactual_duplicate_key_multiset_smc(),
    ) {
    Err(DuplicateKeyMultiplicityViolation("unsafe_keyagg", _)) => ()
    other =>
      fail(
        "expected DuplicateKeyMultiplicityViolation (smc), got " +
        @debug.to_string(other),
      )
  }

  // CF 5a/5b: Promoting can_q mod r or H_BF to a Ring/Grp homomorphism
  match
    @pixelspp_algebra.validate_comm_diagram(
      @pixelspp_algebra.counterfactual_illegal_category_promotion_can_mod(),
    ) {
    Err(IllegalCategoryPromotion("bad_can_hom", Ring, _)) => ()
    other =>
      fail(
        "expected IllegalCategoryPromotion (can_q mod r), got " +
        @debug.to_string(other),
      )
  }
  match
    @pixelspp_algebra.validate_comm_diagram(
      @pixelspp_algebra.counterfactual_illegal_category_promotion_h_bf(),
    ) {
    Err(IllegalCategoryPromotion("bad_hbf_hom", Grp, _)) => ()
    other =>
      fail(
        "expected IllegalCategoryPromotion (H_BF), got " +
        @debug.to_string(other),
      )
  }

  // CF 6 (B7): QuotientSection face equating q o j to a non-identity endomorphism MUST fail!
  match
    @pixelspp_algebra.validate_comm_diagram(
      @pixelspp_algebra.counterfactual_non_identity_section_face(),
    ) {
    Err(UniversalPropertyViolation("sel_quotient", _)) => ()
    other =>
      fail(
        "expected UniversalPropertyViolation (non-identity section face), got " +
        @debug.to_string(other),
      )
  }
}

///|
test "Extra structural controls: direct Linear fan-out > 1, Secret->Public leak, and Grp Product bilinear rejection" {
  // Direct fan-out > 1 on a Linear Secret wire WITHOUT CopySpider must ALSO fail!
  let slot_port : @pixelspp_algebra.Port = {
    name: "Slot",
    ty: Atom("LinearSlotTriple"),
    discipline: Linear,
    visibility: Secret,
  }
  let bad_fanout : @pixelspp_algebra.StringDiagram = {
    id: "bad_linear_fanout",
    title: "Implicit fan-out on Linear wire",
    inputs: [slot_port],
    outputs: [slot_port, slot_port],
    cells: [],
    wires: [
      {
        id: "w1",
        source: BoundaryIn(0),
        sink: BoundaryOut(0),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "f1",
      },
      {
        id: "w2",
        source: BoundaryIn(0),
        sink: BoundaryOut(1),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "f2",
      },
    ],
  }
  assert_true(
    @pixelspp_algebra.validate_smc_diagram(bad_fanout)
    is Err(IllegalLinearCopy(_, Linear)),
  )

  // Secret -> Public wire connection must fail with SecretLeakToPublic
  let pub_slot_port : @pixelspp_algebra.Port = {
    name: "LeakedSlot",
    ty: Atom("LinearSlotTriple"),
    discipline: Linear,
    visibility: Public,
  }
  let bad_leak : @pixelspp_algebra.StringDiagram = {
    id: "bad_secret_leak",
    title: "Secret wired directly to Public output",
    inputs: [slot_port],
    outputs: [pub_slot_port],
    cells: [],
    wires: [
      {
        id: "w_leak",
        source: BoundaryIn(0),
        sink: BoundaryOut(0),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "leak",
      },
    ],
  }
  assert_true(
    @pixelspp_algebra.validate_smc_diagram(bad_leak) is Err(SecretLeakToPublic(_)),
  )

  // BilinearMap out of Cartesian Product in Grp must fail with InvalidBilinearDomain
  let bad_grp_bilin : @pixelspp_algebra.CommDiagram = {
    id: "bad_grp_bilin",
    title: "Bilinear map typed on Grp Product",
    category: Grp,
    objects: [
      {
        id: "prod",
        label: "G_1 x G_2",
        ty: Product([
          SubgroupEqualizer("G_1", "r"),
          SubgroupEqualizer("G_2", "r"),
        ]),
      },
      { id: "gt", label: "G_T", ty: Atom("G_T") },
    ],
    arrows: [
      {
        id: "e_bad",
        source_id: "prod",
        target_id: "gt",
        label: "e",
        kind: BilinearMap,
      },
    ],
    faces: [],
    universals: [],
  }
  assert_true(
    @pixelspp_algebra.validate_comm_diagram(bad_grp_bilin)
    is Err(InvalidBilinearDomain("e_bad", _)),
  )

  // Silent DiscardSpider on a Linear Secret wire must fail with IllegalLinearDiscard
  let bad_discard : @pixelspp_algebra.StringDiagram = {
    id: "bad_linear_discard",
    title: "Silent DiscardSpider on Linear secret slot wire",
    inputs: [slot_port],
    outputs: [],
    cells: [
      {
        id: "silent_drop",
        label: "ILLEGAL Discard(SlotArena[l])",
        kind: DiscardSpider,
        inputs: [slot_port],
        outputs: [],
      },
    ],
    wires: [
      {
        id: "w_drop",
        source: BoundaryIn(0),
        sink: CellIn("silent_drop", 0),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "dropped_slot",
      },
    ],
  }
  assert_true(
    @pixelspp_algebra.validate_smc_diagram(bad_discard)
    is Err(IllegalLinearDiscard("silent_drop", Linear)),
  )

  // Non-endomorphism ArrowKind::Identity (source != target) must fail with UniversalPropertyViolation
  let bad_id_arrow : @pixelspp_algebra.CommDiagram = {
    id: "bad_non_endo_identity",
    title: "Identity arrow between distinct objects",
    category: Set,
    objects: [
      { id: "a", label: "A", ty: Atom("A") },
      { id: "b", label: "B", ty: Atom("B") },
    ],
    arrows: [
      { id: "fake_id", source_id: "a", target_id: "b", label: "id_AB", kind: Identity },
    ],
    faces: [],
    universals: [],
  }
  assert_true(
    @pixelspp_algebra.validate_comm_diagram(bad_id_arrow)
    is Err(UniversalPropertyViolation("fake_id", _)),
  )
}

///|
test "B1/B3/B7 alignment: Bloom 303 core parity, unweighted plain-product KeyAgg, and strict section id_Q check" {
  // B1: Exact bloom_pos_setmap parity with pixelspp_core (index 303 on "slot-a", ell=480, j=0)
  let salt = @pixelspp_algebra.sha256_digest(@utf8.encode("pixels-pp-salt-v1"))
  let pos = @pixelspp_algebra.bloom_pos_setmap(
    salt,
    480U,
    0,
    @utf8.encode("slot-a"),
  ).unwrap()
  assert_eq(pos.index(), 303U)

  // B3 / A06: Unweighted plain-product KeyAgg on singleton [2]g_2 yields [2]g_2 (not weighted [15]g_2)
  let g2 = @pixelspp_algebra.G2PrimeEqualizer::generator()
  let pk = @pixelspp_algebra.IndividualPubKey::from_g2(g2.scalar_mul(2)).unwrap()
  let ks = @pixelspp_algebra.DistinctKeySet::from_list([pk]).unwrap()
  assert_eq(ks.aggregate_key_agg(), @pixelspp_algebra.AggregatedPubKey::from_g2(g2.scalar_mul(2)))
  assert_eq(ks.aggregate_key_agg(), ks.aggregate_plain_sum())

  // B7: Section validator rejects non-identity Morphism AND WitnessedNonCommuting section faces!
  let bad_morph_sec : @pixelspp_algebra.CommDiagram = {
    id: "cf_non_identity_morphism_section",
    title: "Section equating q o j to arbitrary Morphism endomorphism",
    category: Set,
    objects: [
      { id: "x", label: "X", ty: Atom("LiveSelectorChoice") },
      { id: "q", label: "Q", ty: Quotient(Atom("LiveSelectorChoice"), "equiv") },
    ],
    arrows: [
      { id: "proj", source_id: "x", target_id: "q", label: "q", kind: QuotientProjection },
      { id: "sec", source_id: "q", target_id: "x", label: "j", kind: Section },
      { id: "endo", source_id: "q", target_id: "q", label: "f_non_id", kind: Morphism },
    ],
    faces: [
      {
        id: "f_bad",
        label: "q o j = f_non_id",
        left_path: ["sec", "proj"],
        right_path: ["endo"],
        status: Commutes("Non-identity morphism must be rejected"),
      },
    ],
    universals: [QuotientSection("x", "q", "proj", "sec")],
  }
  assert_true(
    @pixelspp_algebra.validate_comm_diagram(bad_morph_sec)
    is Err(UniversalPropertyViolation("q", _)),
  )

  let bad_noncomm_sec : @pixelspp_algebra.CommDiagram = {
    id: "cf_noncommuting_section",
    title: "WitnessedNonCommuting section face must not satisfy QuotientSection",
    category: Set,
    objects: [
      { id: "x", label: "X", ty: Atom("LiveSelectorChoice") },
      { id: "q", label: "Q", ty: Quotient(Atom("LiveSelectorChoice"), "equiv") },
    ],
    arrows: [
      { id: "proj", source_id: "x", target_id: "q", label: "q", kind: QuotientProjection },
      { id: "sec", source_id: "q", target_id: "x", label: "j", kind: Section },
      { id: "id_q", source_id: "q", target_id: "q", label: "id_Q", kind: Identity },
    ],
    faces: [
      {
        id: "f_noncomm",
        label: "q o j != id_Q",
        left_path: ["sec", "proj"],
        right_path: ["id_q"],
        status: WitnessedNonCommuting("Broken section"),
      },
    ],
    universals: [QuotientSection("x", "q", "proj", "sec")],
  }
  assert_true(
    @pixelspp_algebra.validate_comm_diagram(bad_noncomm_sec)
    is Err(UniversalPropertyViolation("q", _)),
  )
}

///|
test "Cross-target parity digest is bit-identical across native, wasm, wasm-gc, and js" {
  inspect(
    @pixelspp_algebra.algebra_cross_target_parity_digest(),
    content="b0065c722c63f563e199fa10ebf41d1e4451ca2deba68da56b39902fa977f318",
  )
}
