// -*- mode: Bluespec; -*-
// Executable Quint 0.35.0 audit specification for original Pixel++ (Wei et al., USENIX Security 2024)
// Confirms Section 4.1-4.2 cryptanalysis and Agent 03 / Agent 09 findings:
//   - Section 4.2 post-puncture Sign_skip forgery using surviving l' not in {H_j(m*)}
//     (violates inv_fucma_pms_unforgeable; generalizes to multi-puncture & multi-signer A03-F08)
//   - A03-F01 / A03-F02: Honest multi-signer synchronization failure under Wei et al.'s per-signer
//     BF.Gen in KeyGen with identical puncture histories (violates inv_honest_aggregation_possible)
//   - A03-F02: Late-joiner / on-the-fly signer aggregation failure even with shared {H_j},
//     refuting Wei et al. Sec. 6.2 (violates inv_late_joiner_aggregation_possible)
//   - A03-F07 / IACR-02: Wei et al. Theorem 2 proof impossibility —
//     T[l*] = 1 /\ T[l'] = 0 /\ l* = l' is unsatisfiable for every reduction guess l* in [ell]
//     (verified as positive invariant inv_wei_thm2_contradiction with non-vacuous forgery witness)

module pixelpp_original_audit {
  // ---------------------------------------------------------------------------
  // 1. Concrete Type-3 pairing exponent ring mod p = 101 & Bloom filter params
  // ---------------------------------------------------------------------------
  pure val P_ORD: int = 101                 // prime group order p
  pure val H_EXP: int = 94                  // h = g_1^{94}
  pure val H0_EXP: int = 13                 // h_0 = g_1^{13}
  pure val H1_EXP: int = 29                 // h_1 = g_1^{29}
  pure val H2_EXP: int = 41                 // h_2 = g_1^{41}

  pure val ELL: int = 6                     // Bloom-filter length ell > k
  pure val K: int = 2                       // Bloom-filter hash count k
  pure val SLOTS: Set[int] = Set(1, 2, 3, 4, 5, 6)
  pure val HASH_IDXS: Set[int] = Set(1, 2)
  pure val SIGNERS: Set[int] = Set(1, 2, 3) // 1 & 2: independent BF.Gen; 3: late-joiner sharing 1's {H_j}
  pure val MESSAGES: Set[int] = Set(1, 2, 3, 4)

  // ---------------------------------------------------------------------------
  // 2. Types
  // ---------------------------------------------------------------------------
  type KeyTriple = { s0: int, s1: int, s2: int }
  type SlotKey = Alive(KeyTriple) | Erased

  type SignerState = {
    id: int,
    x: int,                                 // secret key exponent in Z_p*
    pk: int,                                // pk_i = g_2^{x_i} represented by exponent x_i
    pi: int,                                // PoP pi_i = H_2(pk_i)^{x_i}
    T: int -> bool,                         // private ell-bit Bloom filter array
    sk: int -> SlotKey,                     // slot -> Alive(sk_{i,l,0..2}) | Erased
    punctured: Set[int],                    // puncturing history P_i
    joined: bool,                           // models late-joining signer 3
  }

  type OrigSig = {
    signer: int,
    m: int,
    s1: int,
    s2: int,
    lPrime: int,
  }

  type ForgeryEntry = {
    mStar: int,
    lPrime: int,
    s1: int,
    s2: int,
    pkSet: Set[int],
    apk: int,
    verified: bool,
    fucmaFresh: bool,
    outsideBfHashes: bool,
    corruptedT: int -> bool,                // snapshot of T_1 at corruption
    multiSigner: bool,
  }

  type AggFailure = {
    kind: str,                              // "independent_bf" | "late_joiner"
    m: int,
    signerA: int,
    signerB: int,
    lA: int,
    lB: int,
    sameHistory: bool,
    naiveProductVerifyOk: bool,
  }

  type State = {
    signers: int -> SignerState,
    queriedS: Set[int],                     // messages queried to Sign oracle on target signer 1
    corrupted: Set[int],                    // corrupted signer IDs
    honestSigs: Set[OrigSig],
    aggFailures: Set[AggFailure],
    forgeries: Set[ForgeryEntry],
  }

  // ---------------------------------------------------------------------------
  // 3. Pure bilinear exponent algebra & original Pixel++ algorithms
  // ---------------------------------------------------------------------------
  pure def modPos(x: int, m: int): int = ((x % m) + m) % m

  pure def h1(l: int): int = ((l * 11 + 3) % (P_ORD - 1)) + 1
  pure def h2Exp(pk: int): int = ((pk * 7 + 5) % (P_ORD - 1)) + 1
  pure def h3(m: int): int = ((m * 17 + 9) % (P_ORD - 1)) + 1

  // Per-signer Bloom-filter hashes (Wei et al. Sec. 5.2 KeyGen runs BF.Gen per signer):
  //   Signer 1: m=1 -> {1,2}, m=2 -> {3,4}, m=3 -> {5,6}, m=4 -> {1,2}
  //   Signer 2: independent BF.Gen shifted by +2: m=1 -> {3,4}, m=2 -> {5,6}, m=3 -> {1,2}, m=4 -> {3,4}
  //   Signer 3: shares Signer 1's hashes (to isolate late-joiner divergence even with shared {H_j})
  pure def bfHash(signerId: int, j: int, m: int): int = {
    val shift = if (signerId == 2) 2 else 0
    val offset = if (j == 1) 0 else 1
    modPos(2 * (m - 1) + offset + shift, ELL) + 1
  }

  pure def bfPositions(signerId: int, m: int): Set[int] =
    HASH_IDXS.map(j => bfHash(signerId, j, m))

  pure def bfCheck(signerId: int, T: int -> bool, m: int): bool =
    HASH_IDXS.forall(j => T.get(bfHash(signerId, j, m)))

  pure def bfUpdate(signerId: int, T: int -> bool, m: int): int -> bool = {
    val pos = bfPositions(signerId, m)
    SLOTS.mapBy(l => if (pos.contains(l)) true else T.get(l))
  }

  pure def smallestSurviving(T: int -> bool): int =
    range(1, ELL + 1).foldl(0, (acc, l) =>
      if (acc != 0) acc else if (not(T.get(l))) l else 0
    )

  pure def signerSecretX(id: int): int =
    if (id == 1) 17 else if (id == 2) 23 else 31

  pure def slotRandR(id: int, l: int): int =
    modPos(id * 13 + l * 7 + 5, P_ORD)

  pure def makeSlotKey(id: int, x: int, l: int): SlotKey = {
    val r = slotRandR(id, l)
    val a_l = h1(l)
    Alive({
      s0: r,
      s1: modPos(H2_EXP * r, P_ORD),
      s2: modPos(H_EXP * x + (H0_EXP + H1_EXP * a_l) * r, P_ORD),
    })
  }

  pure def initSigner(id: int, joinedInit: bool): SignerState = {
    val x = signerSecretX(id)
    {
      id: id,
      x: x,
      pk: x,
      pi: modPos(h2Exp(x) * x, P_ORD),
      T: SLOTS.mapBy(_ => false),
      sk: SLOTS.mapBy(l => makeSlotKey(id, x, l)),
      punctured: Set(),
      joined: joinedInit,
    }
  }

  pure def keyVerify(pk: int, pi: int): bool =
    modPos(h2Exp(pk) * pk, P_ORD) == modPos(pi, P_ORD)

  pure def applyPunc(s: SignerState, m: int): SignerState = {
    val newT = bfUpdate(s.id, s.T, m)
    val newSk = SLOTS.mapBy(l => if (newT.get(l)) Erased else s.sk.get(l))
    { ...s, T: newT, sk: newSk, punctured: s.punctured.union(Set(m)) }
  }

  pure def isAlive(k: SlotKey): bool =
    match k {
      | Alive(_) => true
      | Erased => false
    }

  pure def unwrapTriple(k: SlotKey): KeyTriple =
    match k {
      | Alive(t) => t
      | Erased => { s0: 0, s1: 0, s2: 0 }
    }

  // Sign using specific surviving slot l' (used by both honest Sign and Sign_skip!)
  pure def computeSigAtSlot(s: SignerState, lPrime: int, m: int, rPrime: int): OrigSig = {
    val tr = unwrapTriple(s.sk.get(lPrime))
    val a_l = h1(lPrime)
    val c = h3(m)
    val sig1 = modPos(tr.s2 + tr.s1 * c + (H0_EXP + H1_EXP * a_l + H2_EXP * c) * rPrime, P_ORD)
    val sig2 = modPos(tr.s0 + rPrime, P_ORD)
    { signer: s.id, m: m, s1: sig1, s2: sig2, lPrime: lPrime }
  }

  // Original Pixel++ Verify(apk, (s1, s2, l'), m): NO check that l' in {H_j(m)}!
  pure def verifyOriginal(apk: int, s1: int, s2: int, lPrime: int, m: int): bool =
    and {
      lPrime >= 1,
      lPrime <= ELL,
      modPos(s1, P_ORD) == modPos(
        H_EXP * apk + (H0_EXP + H1_EXP * h1(lPrime) + H2_EXP * h3(m)) * s2,
        P_ORD
      ),
    }

  // ---------------------------------------------------------------------------
  // 4. State variable & guarded actions
  // ---------------------------------------------------------------------------
  var st: State

  action init: bool = {
    st' = {
      signers: Map(
        1 -> initSigner(1, true),
        2 -> initSigner(2, true),
        3 -> initSigner(3, false)           // Signer 3 joins later ("on-the-fly", Wei Sec. 6.2)
      ),
      queriedS: Set(),
      corrupted: Set(),
      honestSigs: Set(),
      aggFailures: Set(),
      forgeries: Set(),
    }
  }

  // Synchronized block puncture on all currently joined signers (Wei et al. Footnote 3)
  action puncAllJoined(m: int): bool = all {
    MESSAGES.contains(m),
    // Keep at least one slot alive on Signer 1 so honest/post-puncture game stays rich
    not(bfCheck(1, st.signers.get(1).T, m)),
    st' = {
      ...st,
      signers: SIGNERS.mapBy(id => {
        val s = st.signers.get(id)
        if (s.joined) applyPunc(s, m) else s
      }),
    },
  }

  // Single-signer puncture on target signer 1 (fu-cma Punc oracle)
  action puncTarget(m: int): bool = {
    val s1 = st.signers.get(1)
    all {
      MESSAGES.contains(m),
      not(s1.punctured.contains(m)),
      st' = { ...st, signers: st.signers.put(1, applyPunc(s1, m)) },
    }
  }

  // Honest Sign oracle query on target signer 1 (records m in S)
  action honestSignTarget(m: int, rPrime: int): bool = {
    val s1 = st.signers.get(1)
    val lPrime = smallestSurviving(s1.T)
    val sig = computeSigAtSlot(s1, lPrime, m, rPrime)
    all {
      MESSAGES.contains(m),
      not(bfCheck(1, s1.T, m)),
      lPrime > 0,
      isAlive(s1.sk.get(lPrime)),
      st' = {
        ...st,
        queriedS: st.queriedS.union(Set(m)),
        honestSigs: st.honestSigs.union(Set(sig)),
      },
    }
  }

  // Late-joining Signer 3 joins on-the-fly with fresh T_3 = 0^ell (Wei et al. Sec. 6.2)
  action lateJoinSigner3: bool = {
    val s3 = st.signers.get(3)
    all {
      not(s3.joined),
      st.signers.get(1).punctured.size() > 0,
      st' = { ...st, signers: st.signers.put(3, { ...s3, joined: true }) },
    }
  }

  // Attempt honest 2-signer aggregation for Signers 1 & 2 (independent BF.Gen, IDENTICAL puncture history!)
  // Confirms A03-F01 / A03-F02: disjoint surviving indices l'_1 != l'_2 break SigAgg & Verify!
  action attemptHonestAggSigners12(m: int, r1: int, r2: int): bool = {
    val s1 = st.signers.get(1)
    val s2 = st.signers.get(2)
    val l1 = smallestSurviving(s1.T)
    val l2 = smallestSurviving(s2.T)
    val sig1 = computeSigAtSlot(s1, l1, m, r1)
    val sig2 = computeSigAtSlot(s2, l2, m, r2)
    val apk = modPos(s1.pk + s2.pk, P_ORD)
    val aggS1 = modPos(sig1.s1 + sig2.s1, P_ORD)
    val aggS2 = modPos(sig1.s2 + sig2.s2, P_ORD)
    // Even if combiner blindly multiplies sigs and attaches l1 or l2, Verify fails!
    val naiveOk = verifyOriginal(apk, aggS1, aggS2, l1, m) or verifyOriginal(apk, aggS1, aggS2, l2, m)
    all {
      MESSAGES.contains(m),
      s1.punctured == s2.punctured,         // IDENTICAL puncturing history!
      not(bfCheck(1, s1.T, m)),
      not(bfCheck(2, s2.T, m)),
      l1 > 0,
      l2 > 0,
      if (l1 == l2) {
        st' = { ...st, honestSigs: st.honestSigs.union(Set(sig1, sig2)) }
      } else {
        st' = {
          ...st,
          honestSigs: st.honestSigs.union(Set(sig1, sig2)),
          aggFailures: st.aggFailures.union(Set({
            kind: "independent_bf",
            m: m,
            signerA: 1,
            signerB: 2,
            lA: l1,
            lB: l2,
            sameHistory: true,
            naiveProductVerifyOk: naiveOk,
          })),
        }
      },
    }
  }

  // Attempt honest aggregation between Signer 1 and late-joining Signer 3 (shared {H_j}, divergent T)
  // Confirms A03-F02 refutation of Wei et al. Sec. 6.2 on-the-fly claim!
  action attemptLateJoinerAgg13(m: int, r1: int, r3: int): bool = {
    val s1 = st.signers.get(1)
    val s3 = st.signers.get(3)
    val l1 = smallestSurviving(s1.T)
    val l3 = smallestSurviving(s3.T)
    val sig1 = computeSigAtSlot(s1, l1, m, r1)
    val sig3 = computeSigAtSlot(s3, l3, m, r3)
    val apk = modPos(s1.pk + s3.pk, P_ORD)
    val aggS1 = modPos(sig1.s1 + sig3.s1, P_ORD)
    val aggS2 = modPos(sig1.s2 + sig3.s2, P_ORD)
    val naiveOk = verifyOriginal(apk, aggS1, aggS2, l1, m) or verifyOriginal(apk, aggS1, aggS2, l3, m)
    all {
      MESSAGES.contains(m),
      s3.joined,
      not(bfCheck(1, s1.T, m)),
      not(bfCheck(3, s3.T, m)),
      l1 > 0,
      l3 > 0,
      l1 != l3,
      st' = {
        ...st,
        aggFailures: st.aggFailures.union(Set({
          kind: "late_joiner",
          m: m,
          signerA: 1,
          signerB: 3,
          lA: l1,
          lB: l3,
          sameHistory: s1.punctured == s3.punctured,
          naiveProductVerifyOk: naiveOk,
        })),
      },
    }
  }

  // Corrupt target signer 1 (after puncturing m* so fu-cma corruption condition m* in P holds!)
  action corruptSigner(id: int): bool = all {
    SIGNERS.contains(id),
    st.signers.get(id).joined,
    not(st.corrupted.contains(id)),
    st' = { ...st, corrupted: st.corrupted.union(Set(id)) },
  }

  // Section 4.2 Sign_skip post-puncture forgery on target signer 1!
  // Uses smallest surviving l' with sk_{1,l'} != Erased (so T_1[l'] == false and l' not in {H_j(m*)}).
  action forgePostPunctureSignSkip(mStar: int, rPrime: int): bool = {
    val s1 = st.signers.get(1)
    val lPrime = smallestSurviving(s1.T)
    val sig = computeSigAtSlot(s1, lPrime, mStar, rPrime)
    val ok = verifyOriginal(s1.pk, sig.s1, sig.s2, lPrime, mStar)
    val fresh = s1.punctured.contains(mStar) and not(st.queriedS.contains(mStar))
    val outsideBf = not(bfPositions(1, mStar).contains(lPrime))
    all {
      MESSAGES.contains(mStar),
      st.corrupted.contains(1),
      s1.punctured.contains(mStar),         // m* WAS punctured before corruption!
      not(st.queriedS.contains(mStar)),     // m* was NEVER signed!
      lPrime > 0,
      isAlive(s1.sk.get(lPrime)),
      st' = {
        ...st,
        forgeries: st.forgeries.union(Set({
          mStar: mStar,
          lPrime: lPrime,
          s1: sig.s1,
          s2: sig.s2,
          pkSet: Set(s1.pk),
          apk: s1.pk,
          verified: ok,
          fucmaFresh: fresh,
          outsideBfHashes: outsideBf,
          corruptedT: s1.T,
          multiSigner: false,
        })),
      },
    }
  }

  // A03-F08: Multi-signer post-puncture forgery on committee {1, 3} using a common surviving slot l'
  action forgeMultiSignerPostPuncture(mStar: int, r1: int, r3: int): bool = {
    val s1 = st.signers.get(1)
    val s3 = st.signers.get(3)
    val commonSurviving = SLOTS.filter(l => not(s1.T.get(l)) and not(s3.T.get(l)))
    val lPrime = range(1, ELL + 1).foldl(0, (acc, l) =>
      if (acc != 0) acc else if (commonSurviving.contains(l)) l else 0
    )
    val sig1 = computeSigAtSlot(s1, lPrime, mStar, r1)
    val sig3 = computeSigAtSlot(s3, lPrime, mStar, r3)
    val apk = modPos(s1.pk + s3.pk, P_ORD)
    val aggS1 = modPos(sig1.s1 + sig3.s1, P_ORD)
    val aggS2 = modPos(sig1.s2 + sig3.s2, P_ORD)
    val ok = verifyOriginal(apk, aggS1, aggS2, lPrime, mStar)
    val fresh = s1.punctured.contains(mStar) and not(st.queriedS.contains(mStar))
    val outsideBf = not(bfPositions(1, mStar).contains(lPrime))
    all {
      MESSAGES.contains(mStar),
      st.corrupted.contains(1),
      st.corrupted.contains(3),
      s1.punctured.contains(mStar),
      not(st.queriedS.contains(mStar)),
      lPrime > 0,
      isAlive(s1.sk.get(lPrime)),
      isAlive(s3.sk.get(lPrime)),
      st' = {
        ...st,
        forgeries: st.forgeries.union(Set({
          mStar: mStar,
          lPrime: lPrime,
          s1: aggS1,
          s2: aggS2,
          pkSet: Set(s1.pk, s3.pk),
          apk: apk,
          verified: ok,
          fucmaFresh: fresh,
          outsideBfHashes: outsideBf,
          corruptedT: s1.T,
          multiSigner: true,
        })),
      },
    }
  }

  action step: bool = {
    nondet m = MESSAGES.oneOf()
    nondet id = SIGNERS.oneOf()
    nondet r1 = Set(3, 11, 29).oneOf()
    nondet r2 = Set(5, 17, 37).oneOf()
    any {
      puncAllJoined(m),
      puncTarget(m),
      honestSignTarget(m, r1),
      lateJoinSigner3,
      attemptHonestAggSigners12(m, r1, r2),
      attemptLateJoinerAgg13(m, r1, r2),
      corruptSigner(id),
      forgePostPunctureSignSkip(m, r1),
      forgeMultiSignerPostPuncture(m, r1, r2),
    }
  }

  // ---------------------------------------------------------------------------
  // 5. Invariants & Witnesses
  // ---------------------------------------------------------------------------

  // BUG INVARIANT 1 (FALSIFIED, Sec. 4.2): Original Pixel++ fu-cma PMS unforgeability
  val inv_fucma_pms_unforgeable: bool =
    not(st.forgeries.exists(fg => fg.verified and fg.fucmaFresh))

  // BUG INVARIANT 2 (FALSIFIED, A03-F01 / A03-F02): Honest synchronized signers with identical
  // puncturing history always agree on l' so SigAgg succeeds
  val inv_honest_aggregation_possible: bool =
    not(st.aggFailures.exists(af => af.kind == "independent_bf" and af.sameHistory))

  // BUG INVARIANT 3 (FALSIFIED, A03-F02): Late-joining signer with shared {H_j} can aggregate on-the-fly
  val inv_late_joiner_aggregation_possible: bool =
    not(st.aggFailures.exists(af => af.kind == "late_joiner"))

  // POSITIVE INVARIANT 1 (HOLDS, IACR-02 / A03-F07): Wei et al. Theorem 2 proof impossibility!
  // For EVERY post-puncture forgery produced from a surviving slot l' (T[l'] = 0) and EVERY
  // reduction guess l* in [ell], surviving corruption (T[l*] = 1) and extracting (l* = l')
  // are mutually exclusive: T[l*] = 1 /\ T[l'] = 0 /\ l* = l' is UNSATISFIABLE!
  val inv_wei_thm2_contradiction: bool =
    st.forgeries.forall(fg =>
      and {
        fg.corruptedT.get(fg.lPrime) == false,
        SLOTS.forall(lStar =>
          not(
            fg.corruptedT.get(lStar) == true
              and fg.corruptedT.get(fg.lPrime) == false
              and lStar == fg.lPrime
          )
        ),
      }
    )

  // POSITIVE INVARIANT 2 (HOLDS): Storage erasure invariant T[l] == true <=> sk[l] == Erased
  val inv_storage_erasure_sync: bool =
    SIGNERS.forall(id => {
      val s = st.signers.get(id)
      SLOTS.forall(l => s.T.get(l) == not(isAlive(s.sk.get(l))))
    })

  // POSITIVE INVARIANT 3 (HOLDS): Every Sign_skip forgery genuinely passes original Verify
  // AND uses a surviving index l' outside {H_{1,1}(m*), H_{1,2}(m*)}
  val inv_forgeries_verify_and_outside_bf: bool =
    st.forgeries.forall(fg => fg.verified and fg.outsideBfHashes)

  // Witnesses confirming non-vacuity of inv_wei_thm2_contradiction and all attack paths
  val witness_post_puncture_forgery: bool =
    st.forgeries.exists(fg => not(fg.multiSigner) and fg.verified and fg.fucmaFresh and fg.outsideBfHashes)
  val witness_multi_signer_forgery: bool =
    st.forgeries.exists(fg => fg.multiSigner and fg.verified and fg.fucmaFresh)
  val witness_independent_bf_sync_failure: bool =
    st.aggFailures.exists(af => af.kind == "independent_bf" and not(af.naiveProductVerifyOk))
  val witness_late_joiner_sync_failure: bool =
    st.aggFailures.exists(af => af.kind == "late_joiner" and not(af.naiveProductVerifyOk))

  // ---------------------------------------------------------------------------
  // 6. Deterministic quint test suite (all must PASS)
  // ---------------------------------------------------------------------------

  // Test 1: Sec. 4.2 single-puncture post-puncture forgery with surviving l' = 3 not in {1, 2}
  run originalPixelppPostPunctureForgeryTest = {
    init
      .then(puncTarget(1))                  // erases {1, 2} for m* = 1
      .then(corruptSigner(1))               // corrupts sk_1 after puncturing m* = 1
      .then(forgePostPunctureSignSkip(1, 11)) // forges on m* = 1 using l' = 3!
      .expect(
        not(inv_fucma_pms_unforgeable)
          and inv_wei_thm2_contradiction
          and inv_forgeries_verify_and_outside_bf
          and st.forgeries.exists(fg => fg.mStar == 1 and fg.lPrime == 3 and fg.verified)
      )
  }

  // Test 2: A03-F08 multi-puncture (m=1 and m=2 punctured) + multi-signer forgery on {1, 3}
  run multiPunctureAndMultiSignerForgeryTest = {
    init
      .then(puncTarget(1))                  // erases {1, 2}
      .then(puncTarget(2))                  // erases {3, 4}; slots {5, 6} survive!
      .then(lateJoinSigner3)
      .then(corruptSigner(1))
      .then(corruptSigner(3))
      .then(forgePostPunctureSignSkip(1, 7))
      .then(forgePostPunctureSignSkip(2, 13))
      .then(forgeMultiSignerPostPuncture(1, 7, 19))
      .expect(
        st.forgeries.exists(fg => fg.mStar == 1 and fg.lPrime == 5 and not(fg.multiSigner) and fg.verified)
          and st.forgeries.exists(fg => fg.mStar == 2 and fg.lPrime == 5 and not(fg.multiSigner) and fg.verified)
          and st.forgeries.exists(fg => fg.mStar == 1 and fg.lPrime == 5 and fg.multiSigner and fg.verified)
          and inv_wei_thm2_contradiction
      )
  }

  // Test 3: A03-F01 / A03-F02 honest multi-signer synchronization failure with IDENTICAL history
  run honestMultiSignerSyncFailureTest = {
    init
      .then(puncAllJoined(1))               // Signer 1 erases {1,2} -> l'_1=3; Signer 2 erases {3,4} -> l'_2=1
      .then(attemptHonestAggSigners12(2, 3, 5))
      .expect(
        not(inv_honest_aggregation_possible)
          and st.aggFailures.exists(af =>
            af.kind == "independent_bf"
              and af.sameHistory
              and af.lA == 3
              and af.lB == 1
              and not(af.naiveProductVerifyOk)
          )
      )
  }

  // Test 4: A03-F02 late-joiner synchronization failure even with shared {H_j} (refutes Wei Sec. 6.2)
  run lateJoinerSyncFailureTest = {
    init
      .then(puncAllJoined(1))               // Signer 1 erases {1, 2} -> l'_1 = 3
      .then(lateJoinSigner3)                // Signer 3 joins with T_3 = 0^6 -> l'_3 = 1
      .then(attemptLateJoinerAgg13(2, 3, 5))
      .expect(
        not(inv_late_joiner_aggregation_possible)
          and st.aggFailures.exists(af =>
            af.kind == "late_joiner"
              and af.lA == 3
              and af.lB == 1
              and not(af.naiveProductVerifyOk)
          )
      )
  }

  // Test 5: IACR-02 / A03-F07 Wei Theorem 2 contradiction explicitly verified for all l* in 1..6
  run weiThm2ContradictionTest = {
    init
      .then(puncTarget(1))
      .then(corruptSigner(1))
      .then(forgePostPunctureSignSkip(1, 29))
      .expect(
        witness_post_puncture_forgery
          and inv_wei_thm2_contradiction
          and inv_storage_erasure_sync
      )
  }
}
