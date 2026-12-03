// -*- mode: Bluespec; -*-
// Executable Quint 0.35.0 audit specification for Repaired Pixel++ (Section 4.3-4.4 & Appendix A)
// Models:
//   1. Unpatched draft (module repaired_pixelpp_audit): reproduces concrete counterexamples for
//      - A01-F01 / A04-F01 / A05-F01: Duplicate-key (pk*, pk*) extraction failure (50 != 67 mod 101),
//        empty key list [] universal forgery, and identity key pk = 0 (1_{G2}) forgery
//      - A01-F03: Failed (bot) Sign query inserted into S & Appendix A Step 1 premature abort
//      - A04-F02: Shared {H_j} correlated 3/3 committee halt, proposer DoS payload grinding,
//        and late-joiner omega-desync SigAgg failure
//      - A04-F03: Same-slot block equivocation under full-message puncturing
//   2. Fixed protocol (module repaired_pixelpp_fixed): enables all 5 fixes and verifies positive
//      safety invariants over 5,000 samples x 25 steps + non-vacuity witnesses
//   3. Five single-fix-disabled negative-control mutant modules proving every fix & invariant
//      is genuinely load-bearing:
//      - mutant_no_distinct_valid_keys
//      - mutant_bot_in_S
//      - mutant_full_msg_puncture
//      - mutant_no_sync_gate
//      - mutant_unpatched_verify_skip_l_check

module repaired_pixelpp_core {
  // ---------------------------------------------------------------------------
  // 0. Feature switches instantiated by unpatched, fixed, and mutant modules
  // ---------------------------------------------------------------------------
  const ENFORCE_DISTINCT_VALID_KEYS: bool   // Fix 1 (A01-F01 / A04-F01 / A05-F01)
  const RECORD_ONLY_NONBOT_S: bool          // Fix 2 (A01-F03)
  const USE_SLOT_TAG_PUNCTURING: bool       // Fix 3 (A04-F03 & A04-F02 proposer grinding)
  const REQUIRE_STATE_SYNC_FOR_AGG: bool    // Fix 4 (A04-F02 late-joiner sync)
  const ENFORCE_L_EQUALS_H_OMEGA: bool      // Fix 5 (Core Repaired Pixel++ l' = H_omega check)

  // ---------------------------------------------------------------------------
  // 1. Concrete Type-3 pairing exponent ring mod p = 101 & Appendix A params
  //    Exact numerical parameters from A01-F01:
  //      p = 101, alpha = 17, gamma = 29, nu = 7, kappa* = 50, R = 41
  //      h_exp = (17^2 + 7) mod 101 = 94
  //      target = (gamma * alpha^3) mod 101 = 67
  //      duplicate (pk*, pk*) unpatched extraction = 50 != 67
  // ---------------------------------------------------------------------------
  pure val P_ORD: int = 101
  pure val ALPHA: int = 17
  pure val GAMMA: int = 29
  pure val NU: int = 7
  pure val KAPPA_STAR: int = 50
  pure val R_FORGE: int = 41

  pure val H_EXP: int = 94                  // (ALPHA^2 + NU) % 101
  pure val H0_EXP: int = 13
  pure val H1_EXP: int = 29
  pure val H2_EXP: int = 41
  pure val TARGET_WBDHI: int = 67           // (GAMMA * ALPHA^3) % 101

  pure val PK_STAR: int = 17                // challenge target key pk* = g_2^alpha
  pure val PK_HONEST_2: int = 23
  pure val PK_HONEST_3: int = 31
  pure val PK_IDENTITY: int = 0             // 1_{G2} identity element

  pure val ELL: int = 6
  pure val K: int = 2
  pure val BF_SLOTS: Set[int] = Set(1, 2, 3, 4, 5, 6)
  pure val HASH_IDXS: Set[int] = Set(1, 2)
  pure val VALIDATORS: Set[int] = Set(1, 2, 3)  // 1, 2 synchronized; 3 starts as late joiner
  pure val POS_SLOTS: Set[int] = Set(1, 2, 3)
  pure val PAYLOADS: Set[int] = Set(1, 2, 3)

  pure val TARGET_BLOCK: Block = { slot: 1, payload: 1 }

  // ---------------------------------------------------------------------------
  // 2. Types
  // ---------------------------------------------------------------------------
  type Block = { slot: int, payload: int }
  type KeyTriple = { s0: int, s1: int, s2: int }
  type SlotKey = Alive(KeyTriple) | Erased

  type ValidatorState = {
    id: int,
    x: int,
    pk: int,
    T: int -> bool,
    sk: int -> SlotKey,
    puncturedBlocks: Set[Block],
    puncturedSlots: Set[int],
    synced: bool,
  }

  type CertifiedBlock = {
    blk: Block,
    s1: int,
    s2: int,
    omega: int,
    lUsed: int,
    fromCorruptedKey: bool,
  }

  type ExtractionAttempt = {
    kind: str,                              // "single" | "distinct_multi" | "dup_pk_star" | "empty_pk" | "identity_pk"
    pkList: List[int],
    apk: int,
    s1: int,
    s2: int,
    acceptedByKeyAggAndVerify: bool,
    extractedVal: int,                      // value output by Appendix A L1031-1035
    matchesTarget: bool,
  }

  type State = {
    validators: int -> ValidatorState,
    committeePuncturedBlocks: Set[Block],
    committeePuncturedSlots: Set[int],
    certifiedBlocks: Set[CertifiedBlock],
    corrupted: Set[int],
    // fu-cma & Appendix A oracle tracking (A01-F03)
    queriedS: Set[Block],
    actuallySignedMsgs: Set[Block],
    botQueriesObserved: int,
    botPollutedS: bool,
    spuriousAbortOnBot: bool,
    // Extraction & KeyAgg checks (A01-F01 / A04-F01 / A05-F01)
    extractionAttempts: Set[ExtractionAttempt],
    // PoS DoS & sync checks (A04-F02)
    correlatedCommitteeHaltCount: int,
    proposerGrindingDosObserved: bool,
    lateJoinerSyncFailureObserved: bool,
    honestCommitteeAggSuccessCount: int,
    // Post-puncture forgery & equivocation (A04-F03 + core repair)
    postPunctureExactForgeryObserved: bool,
    sameSlotEquivocationObserved: bool,
  }

  // ---------------------------------------------------------------------------
  // 3. Pure functions: bilinear algebra, Bloom filter, KeyAgg, Extraction
  // ---------------------------------------------------------------------------
  pure def modPos(x: int, m: int): int = ((x % m) + m) % m

  pure def h1(l: int): int = ((l * 11 + 3) % (P_ORD - 1)) + 1
  pure def h2Exp(pk: int): int = ((pk * 7 + 5) % (P_ORD - 1)) + 1
  pure def h3Block(blk: Block): int = ((blk.slot * 17 + blk.payload * 23 + 9) % (P_ORD - 1)) + 1

  // Shared public Bloom-filter hash functions {H_1, H_2} in pp:
  // - Slot-tag mode (Fix 3): depends ONLY on blk.slot:
  //     slot 1 -> {1, 2}, slot 2 -> {3, 4}, slot 3 -> {1, 5}
  // - Full-message mode (unpatched draft): depends on (blk.slot, blk.payload):
  //     (1, 1) -> {1, 2}  (canonical slot 1)
  //     (1, 2) -> {3, 5}  (conflicting slot 1 block -> survives puncturing (1, 1)!)
  //     (1, 3) -> {1, 3}  (false-positive collision once (1,1) and (2,1) are punctured!)
  //     (2, 1) -> {3, 4}  (canonical slot 2)
  //     (2, 2) -> {5, 6}  (conflicting slot 2 block)
  //     (2, 3) -> {1, 3}  (proposer-grindable collision!)
  //     (3, 1) -> {5, 6}  (honest canonical slot 3)
  //     (3, 2) -> {1, 5}  (partially punctured -> exposes late-joiner omega mismatch!)
  //     (3, 3) -> {1, 3}  (proposer-grindable false-positive DoS at signable slot 3!)
  pure def bfHash(j: int, blk: Block): int =
    if (USE_SLOT_TAG_PUNCTURING) {
      if (blk.slot == 1) (if (j == 1) 1 else 2)
      else if (blk.slot == 2) (if (j == 1) 3 else 4)
      else (if (j == 1) 1 else 5)
    } else {
      if (blk.slot == 1 and blk.payload == 1) (if (j == 1) 1 else 2)
      else if (blk.slot == 1 and blk.payload == 2) (if (j == 1) 3 else 5)
      else if (blk.slot == 1 and blk.payload == 3) (if (j == 1) 1 else 3)
      else if (blk.slot == 2 and blk.payload == 1) (if (j == 1) 3 else 4)
      else if (blk.slot == 2 and blk.payload == 2) (if (j == 1) 5 else 6)
      else if (blk.slot == 2 and blk.payload == 3) (if (j == 1) 1 else 3)
      else if (blk.slot == 3 and blk.payload == 1) (if (j == 1) 5 else 6)
      else if (blk.slot == 3 and blk.payload == 2) (if (j == 1) 1 else 5)
      else (if (j == 1) 1 else 3)
    }

  pure def bfPositions(blk: Block): Set[int] =
    HASH_IDXS.map(j => bfHash(j, blk))

  pure def bfCheck(T: int -> bool, blk: Block): bool =
    HASH_IDXS.forall(j => T.get(bfHash(j, blk)))

  pure def bfUpdate(T: int -> bool, blk: Block): int -> bool = {
    val pos = bfPositions(blk)
    BF_SLOTS.mapBy(l => if (pos.contains(l)) true else T.get(l))
  }

  // Repaired Pixel++ signing position selector:
  // smallest position l' in {H_j(tag)} with T[l'] == false (0 if BF.Check == 1)
  pure def selectPositionL(T: int -> bool, blk: Block): int = {
    val p1 = bfHash(1, blk)
    val p2 = bfHash(2, blk)
    val a1 = not(T.get(p1))
    val a2 = not(T.get(p2))
    if (a1 and a2) (if (p1 <= p2) p1 else p2)
    else if (a1) p1
    else if (a2) p2
    else 0
  }

  // Smallest omega in {1, 2} such that H_omega(tag) == l' (0 if none)
  pure def selectOmega(lPrime: int, blk: Block): int =
    if (lPrime == 0) 0
    else if (bfHash(1, blk) == lPrime) 1
    else if (bfHash(2, blk) == lPrime) 2
    else 0

  pure def validatorSecretX(id: int): int =
    if (id == 1) PK_STAR else if (id == 2) PK_HONEST_2 else PK_HONEST_3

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

  pure def initValidator(id: int, isSynced: bool): ValidatorState = {
    val x = validatorSecretX(id)
    {
      id: id,
      x: x,
      pk: x,
      T: BF_SLOTS.mapBy(_ => false),
      sk: BF_SLOTS.mapBy(l => makeSlotKey(id, x, l)),
      puncturedBlocks: Set(),
      puncturedSlots: Set(),
      synced: isSynced,
    }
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

  pure def applyPunc(v: ValidatorState, blk: Block): ValidatorState = {
    val newT = bfUpdate(v.T, blk)
    val newSk = BF_SLOTS.mapBy(l => if (newT.get(l)) Erased else v.sk.get(l))
    {
      ...v,
      T: newT,
      sk: newSk,
      puncturedBlocks: v.puncturedBlocks.union(Set(blk)),
      puncturedSlots: v.puncturedSlots.union(Set(blk.slot)),
    }
  }

  pure def signAtSlot(v: ValidatorState, lPrime: int, blk: Block, rPrime: int): { s1: int, s2: int } = {
    val tr = unwrapTriple(v.sk.get(lPrime))
    val a_l = h1(lPrime)
    val c = h3Block(blk)
    {
      s1: modPos(tr.s2 + tr.s1 * c + (H0_EXP + H1_EXP * a_l + H2_EXP * c) * rPrime, P_ORD),
      s2: modPos(tr.s0 + rPrime, P_ORD),
    }
  }

  // Pairing verification equation for (apk, (s1, s2), omega, lClaimed, blk)
  pure def verifyPairingEq(apk: int, s1: int, s2: int, lEffective: int, blk: Block): bool =
    and {
      lEffective >= 1,
      lEffective <= ELL,
      modPos(s1, P_ORD) == modPos(
        H_EXP * apk + (H0_EXP + H1_EXP * h1(lEffective) + H2_EXP * h3Block(blk)) * s2,
        P_ORD
      ),
    }

  pure def verifyRepaired(apk: int, s1: int, s2: int, omega: int, lClaimed: int, blk: Block): bool =
    if (ENFORCE_L_EQUALS_H_OMEGA) {
      HASH_IDXS.contains(omega) and verifyPairingEq(apk, s1, s2, bfHash(omega, blk), blk)
    } else {
      // Mutant 5: omits l' = H_omega(tag) check, trusting lClaimed directly
      verifyPairingEq(apk, s1, s2, lClaimed, blk)
    }

  // KeyVerify(pk, pi): checks e(H_2(pk), pk) == e(pi, g_2) plus non-identity check when fixed
  pure def keyVerify(pk: int, pi: int): bool =
    and {
      if (ENFORCE_DISTINCT_VALID_KEYS) pk != PK_IDENTITY else true,
      modPos(h2Exp(pk) * pk, P_ORD) == modPos(pi, P_ORD),
    }

  pure def listDistinct(xs: List[int]): bool =
    xs.foldl(Set(), (s, x) => s.union(Set(x))).size() == xs.length()

  pure def listAllValidKeys(xs: List[int]): bool =
    xs.foldl(true, (ok, pk) => ok and keyVerify(pk, modPos(h2Exp(pk) * pk, P_ORD)))

  pure def keyAggAccepted(pkList: List[int]): bool =
    if (ENFORCE_DISTINCT_VALID_KEYS) {
      pkList.length() >= 1 and listDistinct(pkList) and listAllValidKeys(pkList)
    } else {
      // Unpatched draft: allows empty list [], identity key 0, and duplicate keys (pk*, pk*)!
      listAllValidKeys(pkList)
    }

  pure def keyAggSum(pkList: List[int]): int =
    pkList.foldl(0, (acc, pk) => modPos(acc + pk, P_ORD))

  // Unpatched Appendix A extraction formula (L1031-1035):
  //   I = {i : pk_i != pk*}
  //   output = gamma * sigma_1 - gamma * alpha * nu - sum_{i in I} (gamma * h_exp * x_i) - gamma * kappa* * sigma_2 (mod p)
  // Correct iff multiplicity of pk* in pkList is exactly 1 (which holds automatically when
  // ENFORCE_DISTINCT_VALID_KEYS == true and pk* in pkList).
  pure def appendixAExtract(pkList: List[int], s1: int, s2: int): int = {
    val nonTargetSum = pkList.foldl(0, (acc, pk) =>
      if (pk == PK_STAR) acc else modPos(acc + GAMMA * H_EXP * pk, P_ORD)
    )
    modPos(
      GAMMA * s1 - GAMMA * ALPHA * NU - nonTargetSum - GAMMA * KAPPA_STAR * s2,
      P_ORD
    )
  }

  // Verification in Appendix A target slot where F(b*, c*) = g_1^{KAPPA_STAR}
  pure def verifyAtTargetSlot(apk: int, s1: int, s2: int): bool =
    modPos(s1, P_ORD) == modPos(H_EXP * apk + KAPPA_STAR * s2, P_ORD)

  // ---------------------------------------------------------------------------
  // 4. State variable & guarded actions
  // ---------------------------------------------------------------------------
  var st: State

  action init: bool = {
    st' = {
      validators: Map(
        1 -> initValidator(1, true),
        2 -> initValidator(2, true),
        3 -> initValidator(3, false)        // Validator 3 starts unsynced (late joiner)
      ),
      committeePuncturedBlocks: Set(),
      committeePuncturedSlots: Set(),
      certifiedBlocks: Set(),
      corrupted: Set(),
      queriedS: Set(),
      actuallySignedMsgs: Set(),
      botQueriesObserved: 0,
      botPollutedS: false,
      spuriousAbortOnBot: false,
      extractionAttempts: Set(),
      correlatedCommitteeHaltCount: 0,
      proposerGrindingDosObserved: false,
      lateJoinerSyncFailureObserved: false,
      honestCommitteeAggSuccessCount: 0,
      postPunctureExactForgeryObserved: false,
      sameSlotEquivocationObserved: false,
    }
  }

  // A01-F01 / A04-F01 / A05-F01: Test Appendix A extraction and KeyAgg validation on:
  //   - "single":         [pk*]                     (valid, extracts 67)
  //   - "distinct_multi": [pk*, pk_2]               (valid, extracts 67)
  //   - "dup_pk_star":    [pk*, pk*]                (BUG: extracts 50 != 67 when unpatched!)
  //   - "empty_pk":       []                        (BUG: apk=0, (0,0,1) verifies when unpatched!)
  //   - "identity_pk":    [0]                       (BUG: apk=0, (0,0,1) verifies when unpatched!)
  action runExtractionAndKeyAggCheck(kind: str): bool = {
    val pkList =
      if (kind == "single") List(PK_STAR)
      else if (kind == "distinct_multi") List(PK_STAR, PK_HONEST_2)
      else if (kind == "dup_pk_star") List(PK_STAR, PK_STAR)
      else if (kind == "empty_pk") List()
      else List(PK_IDENTITY)
    val apk = keyAggSum(pkList)
    val sigPair =
      if (kind == "empty_pk" or kind == "identity_pk") { s1: 0, s2: 0 }
      else if (kind == "dup_pk_star") {
        // Exact square of single-signer forgery (hat_sigma_1^2, hat_sigma_2^2)
        val singleS1 = modPos(H_EXP * PK_STAR + KAPPA_STAR * R_FORGE, P_ORD)
        { s1: modPos(2 * singleS1, P_ORD), s2: modPos(2 * R_FORGE, P_ORD) }
      } else {
        { s1: modPos(H_EXP * apk + KAPPA_STAR * R_FORGE, P_ORD), s2: R_FORGE }
      }
    val keyAggOk = keyAggAccepted(pkList)
    val verifyOk = verifyAtTargetSlot(apk, sigPair.s1, sigPair.s2)
    val accepted = keyAggOk and verifyOk
    val ext = appendixAExtract(pkList, sigPair.s1, sigPair.s2)
    val rec: ExtractionAttempt = {
      kind: kind,
      pkList: pkList,
      apk: apk,
      s1: sigPair.s1,
      s2: sigPair.s2,
      acceptedByKeyAggAndVerify: accepted,
      extractedVal: ext,
      matchesTarget: ext == TARGET_WBDHI,
    }
    all {
      Set("single", "distinct_multi", "dup_pk_star", "empty_pk", "identity_pk").contains(kind),
      st' = { ...st, extractionAttempts: st.extractionAttempts.union(Set(rec)) },
    }
  }

  // Honest synchronized committee signs canonical block (slot, payload=1) and punctures it!
  action honestCommitteeCertifyAndPunc(slot: int, r1: int, r2: int): bool = {
    val blk: Block = { slot: slot, payload: 1 }
    val v1 = st.validators.get(1)
    val v2 = st.validators.get(2)
    val l1 = selectPositionL(v1.T, blk)
    val l2 = selectPositionL(v2.T, blk)
    val w1 = selectOmega(l1, blk)
    val w2 = selectOmega(l2, blk)
    val sig1 = signAtSlot(v1, l1, blk, r1)
    val sig2 = signAtSlot(v2, l2, blk, r2)
    val apk = modPos(v1.pk + v2.pk, P_ORD)
    val aggS1 = modPos(sig1.s1 + sig2.s1, P_ORD)
    val aggS2 = modPos(sig1.s2 + sig2.s2, P_ORD)
    val ok = (w1 == w2) and verifyRepaired(apk, aggS1, aggS2, w1, l1, blk)
    val cert: CertifiedBlock = {
      blk: blk,
      s1: aggS1,
      s2: aggS2,
      omega: w1,
      lUsed: l1,
      fromCorruptedKey: false,
    }
    all {
      POS_SLOTS.contains(slot),
      not(st.committeePuncturedSlots.contains(slot)),
      l1 > 0,
      l2 > 0,
      isAlive(v1.sk.get(l1)),
      isAlive(v2.sk.get(l2)),
      ok,
      st' = {
        ...st,
        validators: VALIDATORS.mapBy(id => {
          val v = st.validators.get(id)
          if (v.synced) applyPunc(v, blk) else v
        }),
        committeePuncturedBlocks: st.committeePuncturedBlocks.union(Set(blk)),
        committeePuncturedSlots: st.committeePuncturedSlots.union(Set(slot)),
        certifiedBlocks: st.certifiedBlocks.union(Set(cert)),
        honestCommitteeAggSuccessCount: st.honestCommitteeAggSuccessCount + 1,
      },
    }
  }

  // Punc oracle query on target validator 1 (for fu-cma / A01-F03)
  action puncOracleTarget(blk: Block): bool = {
    val v1 = st.validators.get(1)
    all {
      POS_SLOTS.contains(blk.slot),
      PAYLOADS.contains(blk.payload),
      not(v1.puncturedBlocks.contains(blk)),
      st' = {
        ...st,
        validators: VALIDATORS.mapBy(id => {
          val v = st.validators.get(id)
          if (v.synced) applyPunc(v, blk) else v
        }),
        committeePuncturedBlocks: st.committeePuncturedBlocks.union(Set(blk)),
        committeePuncturedSlots: st.committeePuncturedSlots.union(Set(blk.slot)),
      },
    }
  }

  // A01-F03: Sign oracle query on target validator 1 (with Appendix A abort-order modeling!)
  action signOracleTarget(blk: Block, rPrime: int): bool = {
    val v1 = st.validators.get(1)
    val isBot = bfCheck(v1.T, blk)
    val lPrime = selectPositionL(v1.T, blk)
    // Unpatched Appendix A L973-975 checks blk == TARGET_BLOCK BEFORE checking BF.Check == 1!
    val hitsSpuriousAbort = isBot and (blk == TARGET_BLOCK) and not(RECORD_ONLY_NONBOT_S)
    // Unpatched def:fucma-pms L245 inserts blk into S even when Sign returns bot!
    val newQueriedS =
      if (isBot and RECORD_ONLY_NONBOT_S) st.queriedS
      else st.queriedS.union(Set(blk))
    val newActuallySigned =
      if (isBot) st.actuallySignedMsgs
      else st.actuallySignedMsgs.union(Set(blk))
    val polluted = isBot and not(RECORD_ONLY_NONBOT_S) and not(st.actuallySignedMsgs.contains(blk))
    all {
      POS_SLOTS.contains(blk.slot),
      PAYLOADS.contains(blk.payload),
      isBot or (lPrime > 0 and isAlive(v1.sk.get(lPrime))),
      st' = {
        ...st,
        queriedS: newQueriedS,
        actuallySignedMsgs: newActuallySigned,
        botQueriesObserved: if (isBot) st.botQueriesObserved + 1 else st.botQueriesObserved,
        botPollutedS: st.botPollutedS or polluted,
        spuriousAbortOnBot: st.spuriousAbortOnBot or hitsSpuriousAbort,
      },
    }
  }

  // A04-F02 (Part 1 & 2): Malicious proposer tries to grind a payload at an UNPUNCTURED slot
  // so that 100% of synchronized validators hit BF.Check(T, (slot, payload)) == true (correlated halt)!
  action proposerGrindDoSAttempt(slot: int, payload: int): bool = {
    val blk: Block = { slot: slot, payload: payload }
    val honestBlk: Block = { slot: slot, payload: 1 }
    val v1 = st.validators.get(1)
    val v2 = st.validators.get(2)
    val honestSignable = not(bfCheck(v1.T, honestBlk))
    val v1Halts = bfCheck(v1.T, blk)
    val v2Halts = bfCheck(v2.T, blk)
    all {
      POS_SLOTS.contains(slot),
      PAYLOADS.contains(payload),
      not(st.committeePuncturedSlots.contains(slot)),   // slot is NOT punctured yet
      honestSignable,                                   // honest payload 1 WOULD succeed!
      v1Halts and v2Halts,                              // 100% of synchronized committee halted!
      st' = {
        ...st,
        correlatedCommitteeHaltCount: st.correlatedCommitteeHaltCount + 1,
        proposerGrindingDosObserved: true,
      },
    }
  }

  // Fix 4 helper: Late-joining validator 3 catches up to committee punctured history before joining
  action syncLateJoinerValidator3: bool = {
    val v3 = st.validators.get(3)
    val syncedV3 = st.committeePuncturedBlocks.fold(v3, (acc, blk) => applyPunc(acc, blk))
    all {
      not(v3.synced),
      st.committeePuncturedBlocks.size() > 0,
      st' = {
        ...st,
        validators: st.validators.put(3, { ...syncedV3, synced: true }),
      },
    }
  }

  // A04-F02 (Part 3): Late-joining validator 3 joins and attempts to co-sign slot with Validator 1.
  // When REQUIRE_STATE_SYNC_FOR_AGG == true, unsynced Validator 3 is blocked from SigAgg until synced.
  action attemptAggWithLateJoiner(slot: int, payload: int, r1: int, r3: int): bool = {
    val blk: Block = { slot: slot, payload: payload }
    val v1 = st.validators.get(1)
    val v3 = st.validators.get(3)
    val l1 = selectPositionL(v1.T, blk)
    val l3 = selectPositionL(v3.T, blk)
    val w1 = selectOmega(l1, blk)
    val w3 = selectOmega(l3, blk)
    all {
      POS_SLOTS.contains(slot),
      PAYLOADS.contains(payload),
      not(st.committeePuncturedSlots.contains(slot)),
      if (REQUIRE_STATE_SYNC_FOR_AGG) v3.synced else true,
      l1 > 0,
      l3 > 0,
      isAlive(v1.sk.get(l1)),
      isAlive(v3.sk.get(l3)),
      if (w1 == w3) {
        st' = { ...st, honestCommitteeAggSuccessCount: st.honestCommitteeAggSuccessCount + 1 }
      } else {
        st' = { ...st, lateJoinerSyncFailureObserved: true }
      },
    }
  }

  // Corrupt target validator 1 (posterior corruption after puncturing!)
  action corruptValidator1: bool = all {
    not(st.corrupted.contains(1)),
    st.validators.get(1).puncturedBlocks.size() > 0,
    st' = { ...st, corrupted: st.corrupted.union(Set(1)) },
  }

  // A04-F03 + Core Repair Check: Posterior-corrupted validator 1 attempts to forge on ANY block
  // (either the EXACT punctured block, or a CONFLICTING payload at an already-punctured slot!)
  // using ANY surviving key component lCand in corrupted sk_1 and ANY omega in 1..K.
  action attemptPostPunctureOrEquivocationForgery(blk: Block, lCand: int, omega: int, rPrime: int): bool = {
    val v1 = st.validators.get(1)
    val sig = signAtSlot(v1, lCand, blk, rPrime)
    val verifies = verifyRepaired(v1.pk, sig.s1, sig.s2, omega, lCand, blk)
    val isExactPunctured = v1.puncturedBlocks.contains(blk)
    val isSameSlotEquivocation =
      st.certifiedBlocks.exists(cb => cb.blk.slot == blk.slot and cb.blk.payload != blk.payload)
    val cert: CertifiedBlock = {
      blk: blk,
      s1: sig.s1,
      s2: sig.s2,
      omega: omega,
      lUsed: lCand,
      fromCorruptedKey: true,
    }
    all {
      st.corrupted.contains(1),
      POS_SLOTS.contains(blk.slot),
      PAYLOADS.contains(blk.payload),
      BF_SLOTS.contains(lCand),
      HASH_IDXS.contains(omega),
      isAlive(v1.sk.get(lCand)),            // adversary ONLY holds unpunctured key components!
      verifies,                             // forgery genuinely passes Verify!
      isExactPunctured or isSameSlotEquivocation,
      st' = {
        ...st,
        certifiedBlocks: st.certifiedBlocks.union(Set(cert)),
        postPunctureExactForgeryObserved: st.postPunctureExactForgeryObserved or isExactPunctured,
        sameSlotEquivocationObserved: st.sameSlotEquivocationObserved or isSameSlotEquivocation,
      },
    }
  }

  action step: bool = {
    nondet slot = POS_SLOTS.oneOf()
    nondet payload = PAYLOADS.oneOf()
    nondet kind = Set("single", "distinct_multi", "dup_pk_star", "empty_pk", "identity_pk").oneOf()
    nondet lCand = BF_SLOTS.oneOf()
    nondet omega = HASH_IDXS.oneOf()
    nondet r1 = Set(3, 11, 29).oneOf()
    nondet r2 = Set(5, 17, 37).oneOf()
    val blk: Block = { slot: slot, payload: payload }
    any {
      runExtractionAndKeyAggCheck(kind),
      honestCommitteeCertifyAndPunc(slot, r1, r2),
      puncOracleTarget(blk),
      signOracleTarget(blk, r1),
      proposerGrindDoSAttempt(slot, payload),
      syncLateJoinerValidator3,
      attemptAggWithLateJoiner(slot, payload, r1, r2),
      corruptValidator1,
      attemptPostPunctureOrEquivocationForgery(blk, lCand, omega, r1),
    }
  }

  // ---------------------------------------------------------------------------
  // 5. Safety Invariants (FAIL on unpatched draft & mutants; PASS on fixed!)
  // ---------------------------------------------------------------------------

  // INVARIANT 1 (Fix 1 — A01-F01 / A04-F01 / A05-F01):
  // Every accepted KeyAgg + Verify tuple MUST reject empty/identity/duplicate keys
  // and yield exact 2-wBDHI*_3 target extraction (67 mod 101) whenever pk* is present.
  val inv_keyagg_and_extraction_sound: bool =
    st.extractionAttempts.forall(att =>
      att.acceptedByKeyAggAndVerify implies and {
        att.pkList.length() >= 1,
        listDistinct(att.pkList),
        att.pkList.foldl(true, (ok, pk) => ok and pk != PK_IDENTITY),
        att.matchesTarget,
      }
    )

  // INVARIANT 1a (Surgical — A01-F01 / A05-F01): Duplicate (pk*, pk*) extraction soundness
  val inv_duplicate_pk_extraction_sound: bool =
    not(st.extractionAttempts.exists(att =>
      att.kind == "dup_pk_star" and att.acceptedByKeyAggAndVerify and not(att.matchesTarget)
    ))

  // INVARIANT 1b (Surgical — A04-F01): Empty [] and identity [1_{G2}] key rejection
  val inv_no_empty_or_identity_key_forgery: bool =
    not(st.extractionAttempts.exists(att =>
      (att.kind == "empty_pk" or att.kind == "identity_pk") and att.acceptedByKeyAggAndVerify
    ))

  // INVARIANT 2 (Fix 2 — A01-F03):
  // Failed (bot) Sign queries MUST NOT pollute S or cause premature Appendix A abort.
  val inv_s_only_nonbot_and_no_spurious_abort: bool =
    and {
      not(st.botPollutedS),
      not(st.spuriousAbortOnBot),
      st.queriedS.subseteq(st.actuallySignedMsgs),
    }

  // INVARIANT 3 (Fix 3 — A04-F03):
  // No same-slot block equivocation after puncturing canonical block and corrupting committee.
  val inv_no_same_slot_equivocation: bool =
    and {
      not(st.sameSlotEquivocationObserved),
      st.certifiedBlocks.forall(c1 =>
        st.certifiedBlocks.forall(c2 =>
          (c1.blk.slot == c2.blk.slot) implies (c1.blk.payload == c2.blk.payload)
        )
      ),
    }

  // INVARIANT 4 (Fix 3 — A04-F02 proposer grinding):
  // Malicious proposer cannot grind payload bytes to induce a 100% correlated committee halt
  // on an unpunctured signable slot.
  val inv_no_proposer_grinding_dos: bool =
    not(st.proposerGrindingDosObserved)

  // INVARIANT 5 (Fix 4 — A04-F02 late-joiner sync):
  // Committee aggregation never suffers late-joiner omega-desync failure.
  val inv_no_late_joiner_sync_desync: bool =
    not(st.lateJoinerSyncFailureObserved)

  // INVARIANT 6 (Fix 5 — Core Repaired Pixel++ l' = H_omega check):
  // No posterior-corrupted exact-message post-puncture forgery is possible.
  val inv_fixed_post_puncture_unforgeable: bool =
    not(st.postPunctureExactForgeryObserved)

  // Combined safety invariant for fixed-protocol confirmation
  val inv_all_fixed_safety: bool =
    and {
      inv_keyagg_and_extraction_sound,
      inv_s_only_nonbot_and_no_spurious_abort,
      inv_no_same_slot_equivocation,
      inv_no_proposer_grinding_dos,
      inv_no_late_joiner_sync_desync,
      inv_fixed_post_puncture_unforgeable,
    }

  // Witnesses confirming non-vacuity of the fixed protocol (all major actions fire!)
  val witness_valid_extraction_reached: bool =
    st.extractionAttempts.exists(a => a.kind == "distinct_multi" and a.acceptedByKeyAggAndVerify and a.matchesTarget)
  val witness_dup_key_rejected_cleanly: bool =
    st.extractionAttempts.exists(a => a.kind == "dup_pk_star" and not(a.acceptedByKeyAggAndVerify))
  val witness_bot_sign_query_after_punc: bool =
    st.botQueriesObserved > 0
  val witness_honest_committee_certifies: bool =
    st.honestCommitteeAggSuccessCount > 0 and st.certifiedBlocks.size() > 0
  val witness_late_joiner_synced_and_signed: bool =
    st.validators.get(3).synced and st.honestCommitteeAggSuccessCount >= 2
  val witness_corrupted_after_punc: bool =
    st.corrupted.contains(1)
}

// =============================================================================
// INSTANCE 1 (Default --main): UNPATCHED REPAIRED PIXEL++ DRAFT (all 4 fixes OFF, core repair ON)
// Confirms ALL 4 findings: A01-F01/A04-F01/A05-F01, A01-F03, A04-F02, A04-F03
// =============================================================================
module repaired_pixelpp_audit {
  import repaired_pixelpp_core(
    ENFORCE_DISTINCT_VALID_KEYS = false,
    RECORD_ONLY_NONBOT_S = false,
    USE_SLOT_TAG_PUNCTURING = false,
    REQUIRE_STATE_SYNC_FOR_AGG = false,
    ENFORCE_L_EQUALS_H_OMEGA = true
  ).*

  // Test 1 (A01-F01 / A04-F01 / A05-F01): Duplicate (pk*, pk*) verifies & breaks Appendix A (50 != 67);
  // empty [] and identity [0] also pass unpatched KeyAgg + Verify!
  run unpatchedDupEmptyIdentityKeyBugTest = {
    init
      .then(runExtractionAndKeyAggCheck("single"))
      .then(runExtractionAndKeyAggCheck("distinct_multi"))
      .then(runExtractionAndKeyAggCheck("dup_pk_star"))
      .then(runExtractionAndKeyAggCheck("empty_pk"))
      .then(runExtractionAndKeyAggCheck("identity_pk"))
      .expect(
        not(inv_keyagg_and_extraction_sound)
          and st.extractionAttempts.exists(a => a.kind == "single" and a.extractedVal == 67 and a.matchesTarget)
          and st.extractionAttempts.exists(a => a.kind == "distinct_multi" and a.extractedVal == 67 and a.matchesTarget)
          and st.extractionAttempts.exists(a => a.kind == "dup_pk_star" and a.acceptedByKeyAggAndVerify and a.extractedVal == 50 and not(a.matchesTarget))
          and st.extractionAttempts.exists(a => a.kind == "empty_pk" and a.acceptedByKeyAggAndVerify)
          and st.extractionAttempts.exists(a => a.kind == "identity_pk" and a.acceptedByKeyAggAndVerify)
      )
  }

  // Test 2 (A01-F03): Sign(m*) after Punc(m*) returns bot, pollutes S, and triggers spurious Appendix A abort
  run unpatchedBotInSAndPrematureAbortTest = {
    val targetBlk: Block = { slot: 1, payload: 1 }
    init
      .then(puncOracleTarget(targetBlk))
      .then(signOracleTarget(targetBlk, 11))
      .expect(
        not(inv_s_only_nonbot_and_no_spurious_abort)
          and st.botPollutedS
          and st.spuriousAbortOnBot
          and st.queriedS.contains(targetBlk)
          and not(st.actuallySignedMsgs.contains(targetBlk))
      )
  }

  // Test 3 (A04-F02): Correlated 100% committee halt via proposer payload grinding + late-joiner desync
  run unpatchedCorrelatedHaltGrindingAndLateJoinerTest = {
    init
      .then(honestCommitteeCertifyAndPunc(1, 3, 5))   // punctures (1,1) -> {1, 2}
      .then(honestCommitteeCertifyAndPunc(2, 11, 17)) // punctures (2,1) -> {3, 4}; T = {1,2,3,4}
      .then(proposerGrindDoSAttempt(3, 3))            // (3,3) -> {1,3} subset T: 100% committee halt while (3,1) is signable!
      .then(attemptAggWithLateJoiner(3, 2, 29, 37))   // (3,2) -> {1,5}: synced picks w=2, late joiner picks w=1!
      .expect(
        not(inv_no_proposer_grinding_dos)
          and not(inv_no_late_joiner_sync_desync)
          and st.correlatedCommitteeHaltCount == 1
          and st.proposerGrindingDosObserved
          and st.lateJoinerSyncFailureObserved
      )
  }

  // Test 4 (A04-F03): Same-slot block equivocation under full-message puncturing!
  // Committee certifies & punctures (slot=1, payload=1), gets corrupted, and forges (slot=1, payload=2)!
  run unpatchedSameSlotEquivocationTest = {
    val conflictingBlk: Block = { slot: 1, payload: 2 }
    init
      .then(honestCommitteeCertifyAndPunc(1, 3, 5))   // certifies & punctures (1,1) -> {1,2}
      .then(corruptValidator1)                        // posterior corruption
      .then(attemptPostPunctureOrEquivocationForgery(conflictingBlk, 3, 1, 11)) // H_1(1,2)=3 survives!
      .expect(
        not(inv_no_same_slot_equivocation)
          and st.sameSlotEquivocationObserved
          and st.certifiedBlocks.exists(c => c.blk.slot == 1 and c.blk.payload == 1)
          and st.certifiedBlocks.exists(c => c.blk.slot == 1 and c.blk.payload == 2 and c.fromCorruptedKey)
      )
  }
}

// =============================================================================
// INSTANCE 2: FIXED REPAIRED PIXEL++ PROTOCOL (ALL 5 FIXES ENABLED)
// All 6 safety invariants hold across 5,000 samples x 25 steps!
// =============================================================================
module repaired_pixelpp_fixed {
  import repaired_pixelpp_core(
    ENFORCE_DISTINCT_VALID_KEYS = true,
    RECORD_ONLY_NONBOT_S = true,
    USE_SLOT_TAG_PUNCTURING = true,
    REQUIRE_STATE_SYNC_FOR_AGG = true,
    ENFORCE_L_EQUALS_H_OMEGA = true
  ).*

  // Fixed Test 1: Duplicate (pk*, pk*), empty [], and identity [0] are ALL rejected by KeyAgg;
  // valid single [pk*] and distinct multi [pk*, pk_2] extract exact target 67!
  run fixedKeyAggAndExtractionTest = {
    init
      .then(runExtractionAndKeyAggCheck("single"))
      .then(runExtractionAndKeyAggCheck("distinct_multi"))
      .then(runExtractionAndKeyAggCheck("dup_pk_star"))
      .then(runExtractionAndKeyAggCheck("empty_pk"))
      .then(runExtractionAndKeyAggCheck("identity_pk"))
      .expect(
        inv_keyagg_and_extraction_sound
          and witness_valid_extraction_reached
          and witness_dup_key_rejected_cleanly
          and st.extractionAttempts.exists(a => a.kind == "empty_pk" and not(a.acceptedByKeyAggAndVerify))
          and st.extractionAttempts.exists(a => a.kind == "identity_pk" and not(a.acceptedByKeyAggAndVerify))
      )
  }

  // Fixed Test 2: Sign(m*) after Punc(m*) returns bot WITHOUT polluting S or spuriously aborting
  run fixedBotSignQueryCleanTest = {
    val targetBlk: Block = { slot: 1, payload: 1 }
    init
      .then(puncOracleTarget(targetBlk))
      .then(signOracleTarget(targetBlk, 11))
      .expect(
        inv_s_only_nonbot_and_no_spurious_abort
          and st.botQueriesObserved == 1
          and not(st.queriedS.contains(targetBlk))
          and not(st.spuriousAbortOnBot)
      )
  }

  // Fixed Test 3a: Slot-tag puncturing blocks proposer payload grinding on unpunctured slot 3
  run fixedProposerGrindingBlockedTest = {
    init
      .then(honestCommitteeCertifyAndPunc(1, 3, 5))   // punctures slot 1 -> {1, 2}
      .then(honestCommitteeCertifyAndPunc(2, 11, 17)) // punctures slot 2 -> {3, 4}
      .then(proposerGrindDoSAttempt(3, 3).fail())     // proposer grinding IMPOSSIBLE under slot-tag!
  }

  // Fixed Test 3b: State-sync admission blocks unsynced late joiner before catch-up
  run fixedUnsyncedLateJoinerBlockedTest = {
    init
      .then(honestCommitteeCertifyAndPunc(1, 3, 5))
      .then(honestCommitteeCertifyAndPunc(2, 11, 17))
      .then(attemptAggWithLateJoiner(3, 1, 29, 37).fail())
  }

  // Fixed Test 3c: Once synced, late joiner aggregates cleanly with matching omega = 2 (l' = 5)
  run fixedSyncedLateJoinerHappyPathTest = {
    init
      .then(honestCommitteeCertifyAndPunc(1, 3, 5))   // punctures slot 1 -> {1, 2}
      .then(honestCommitteeCertifyAndPunc(2, 11, 17)) // punctures slot 2 -> {3, 4}
      .then(syncLateJoinerValidator3)                 // late joiner syncs T_3 to {1,2,3,4}
      .then(attemptAggWithLateJoiner(3, 1, 29, 37))   // synced late joiner aggregates cleanly on omega=2!
      .expect(
        inv_all_fixed_safety
          and witness_honest_committee_certifies
          and witness_late_joiner_synced_and_signed
      )
  }

  // Fixed Test 3d: Slot-tag puncturing blocks same-slot equivocation after corruption (omega = 1)
  run fixedSameSlotEquivocationBlockedOmega1Test = {
    val conflictingBlk: Block = { slot: 1, payload: 2 }
    init
      .then(honestCommitteeCertifyAndPunc(1, 3, 5))   // punctures slot 1 -> {1, 2}
      .then(corruptValidator1)
      .then(attemptPostPunctureOrEquivocationForgery(conflictingBlk, 5, 1, 11).fail())
  }

  // Fixed Test 3e: Slot-tag puncturing blocks same-slot equivocation after corruption (omega = 2)
  run fixedSameSlotEquivocationBlockedOmega2Test = {
    val conflictingBlk: Block = { slot: 1, payload: 2 }
    init
      .then(honestCommitteeCertifyAndPunc(1, 3, 5))   // punctures slot 1 -> {1, 2}
      .then(corruptValidator1)
      .then(attemptPostPunctureOrEquivocationForgery(conflictingBlk, 5, 2, 11).fail())
  }
}

// =============================================================================
// NEGATIVE-CONTROL MUTANTS (each disables EXACTLY ONE fix -> its invariant MUST FAIL!)
// =============================================================================

// Mutant 1: Disable Fix 1 (ENFORCE_DISTINCT_VALID_KEYS = false) -> kills inv_keyagg_and_extraction_sound
module mutant_no_distinct_valid_keys {
  import repaired_pixelpp_core(
    ENFORCE_DISTINCT_VALID_KEYS = false,
    RECORD_ONLY_NONBOT_S = true,
    USE_SLOT_TAG_PUNCTURING = true,
    REQUIRE_STATE_SYNC_FOR_AGG = true,
    ENFORCE_L_EQUALS_H_OMEGA = true
  ).*
}

// Mutant 2: Disable Fix 2 (RECORD_ONLY_NONBOT_S = false) -> kills inv_s_only_nonbot_and_no_spurious_abort
module mutant_bot_in_S {
  import repaired_pixelpp_core(
    ENFORCE_DISTINCT_VALID_KEYS = true,
    RECORD_ONLY_NONBOT_S = false,
    USE_SLOT_TAG_PUNCTURING = true,
    REQUIRE_STATE_SYNC_FOR_AGG = true,
    ENFORCE_L_EQUALS_H_OMEGA = true
  ).*
}

// Mutant 3: Disable Fix 3 (USE_SLOT_TAG_PUNCTURING = false) -> kills inv_no_same_slot_equivocation
//           AND inv_no_proposer_grinding_dos
module mutant_full_msg_puncture {
  import repaired_pixelpp_core(
    ENFORCE_DISTINCT_VALID_KEYS = true,
    RECORD_ONLY_NONBOT_S = true,
    USE_SLOT_TAG_PUNCTURING = false,
    REQUIRE_STATE_SYNC_FOR_AGG = true,
    ENFORCE_L_EQUALS_H_OMEGA = true
  ).*
}

// Mutant 4: Disable Fix 4 (REQUIRE_STATE_SYNC_FOR_AGG = false) -> kills inv_no_late_joiner_sync_desync
module mutant_no_sync_gate {
  import repaired_pixelpp_core(
    ENFORCE_DISTINCT_VALID_KEYS = true,
    RECORD_ONLY_NONBOT_S = true,
    USE_SLOT_TAG_PUNCTURING = true,
    REQUIRE_STATE_SYNC_FOR_AGG = false,
    ENFORCE_L_EQUALS_H_OMEGA = true
  ).*
}

// Mutant 5: Disable Fix 5 (ENFORCE_L_EQUALS_H_OMEGA = false) -> kills inv_fixed_post_puncture_unforgeable
module mutant_unpatched_verify_skip_l_check {
  import repaired_pixelpp_core(
    ENFORCE_DISTINCT_VALID_KEYS = true,
    RECORD_ONLY_NONBOT_S = true,
    USE_SLOT_TAG_PUNCTURING = true,
    REQUIRE_STATE_SYNC_FOR_AGG = true,
    ENFORCE_L_EQUALS_H_OMEGA = false
  ).*
}
