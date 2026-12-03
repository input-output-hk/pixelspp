// -*- mode: Bluespec; -*-
// Executable Quint 0.35.0 audit specification for Pixel+ (Wei et al., USENIX Security 2024)
// Confirms Section 3 cryptanalysis and Agent 02 / Agent 09 findings:
//   - Fig. 1 active 1-query single-signer Shamir-trick forgery
//   - Sec. 3.2.3 passive multi-signer Shamir-trick forgery
//   - A02-F01: Wei et al.'s one-time-per-period & ephemeral-vk defense broken on 1 query
//   - A02-F02: Non-invertible rogue key pk_2 in {0, p} breaks negative-exponent Shamir formula
//              (while pk_2 = 0 admits 0-query forgery, pk_2 = p factors N for CRT root,
//               and non-QR unit pk_2 = N-1 remains invertible)
//   - A02-F05 / A02-F06: Zero-query forgery when e_t | r (including r = 0, deterministic prob 1)
//   - A02-F07: Exact period secret key u_{i,t} recovery from 1 individual signature enabling
//              cross-committee forgery under arbitrary PK' containing pk_i
//   - A02-F03 / IACR-01: Wei et al. Theorem 1 (R = 1) signing-simulation contradiction

module pixelplus_audit {
  // ---------------------------------------------------------------------------
  // 1. Concrete safe-prime RSA & Pixel+ parameters (zero uninitialized consts)
  // ---------------------------------------------------------------------------
  pure val P_SAFE: int = 47                 // p = 2*p' + 1, p' = 23
  pure val Q_SAFE: int = 59                 // q = 2*q' + 1, q' = 29
  pure val N_MOD: int = 2773                // N = 47 * 59
  pure val P_PRIME: int = 23
  pure val Q_PRIME: int = 29
  pure val PHI_N: int = 2668                // (p-1)*(q-1) = 46 * 58
  pure val ORDER_QR: int = 667              // p' * q' = 23 * 29
  pure val G_QR: int = 4                    // generator of QR_N (ord = 23*29 = 667)
  pure val LAMBDA_BOUND: int = 32           // 2^lambda for toy lambda = 5
  pure val T_MAX: int = 4                   // time periods 1..4

  // Honest signers 1, 2, 3 with secret exponents s_i in [N]
  pure val HONEST_SIGNERS: Set[int] = Set(1, 2, 3)
  pure val PERIODS: Set[int] = Set(1, 2, 3, 4)
  // Messages: 0 triggers r = 0 (A02-F06); 1 = ephemeral vk_honest; 2 = attacker vk_evil; 3..5 normal blocks
  pure val MESSAGES: Set[int] = Set(0, 1, 2, 3, 4, 5)

  // Rogue public keys for A02-F02: 0 (zero), 47 (factor p), 2772 (N-1, non-QR unit)
  pure val PK_ROGUE_ZERO: int = 0
  pure val PK_ROGUE_FACTOR: int = 47
  pure val PK_ROGUE_NONQR: int = 2772

  // ---------------------------------------------------------------------------
  // 2. Types
  // ---------------------------------------------------------------------------
  type OptInt = SomeInt(int) | NoInt

  type EgcdRes = { g: int, x: int, y: int }
  type EgcdState = { r0: int, r1: int, s0: int, s1: int, t0: int, t1: int }

  type AttackMode =
    | SingleSignerShamir
    | MultiSignerPassiveShamir
    | OneTimeEphemeralVk
    | CrossCommitteeKeyRecovery
    | ZeroQueryDivisible
    | RogueKeyZeroTrivial
    | RogueKeyFactorCRT
    | RogueKeyNonQrUnit

  type QueryTag = { t: int, m: int }

  type IndivSig = {
    signer: int,
    t: int,
    m: int,
    pkList: List[int],
    sig: int,
  }

  type AggSig = {
    t: int,
    m: int,
    pkList: List[int],
    apk: int,
    sig: int,
  }

  type RecoveredKey = {
    signer: int,
    t: int,
    u: int,
  }

  type ForgeryRecord = {
    mode: AttackMode,
    t: int,
    m: int,
    pkList: List[int],
    apk: int,
    sig: int,
    verified: bool,
    fucmaFresh: bool,
    oneTimeRespecting: bool,
  }

  type WeiThm1Check = {
    checked: bool,
    targetPeriod: int,
    challengeY: int,
    trueRoot: int,
    extractedRoot: OptInt,
    rUsed: int,
    eStar: int,
  }

  type AuditState = {
    currentPeriod: int,
    corruptedAt: int,                       // 0 = uncorrupted, else period t_hat
    signedCountInPeriod: int -> int,
    queriedMsgs: Set[QueryTag],
    observedIndivSigs: Set[IndivSig],
    observedAggSigs: Set[AggSig],
    recoveredPeriodKeys: Set[RecoveredKey],
    forgeries: Set[ForgeryRecord],
    rogueNonInvertibleObserved: bool,
    rogueZeroUndefinedShamir: bool,
    rogueFactorUndefinedShamir: bool,
    rogueFactorCrtRecovered: bool,
    weiThm1: WeiThm1Check,
  }

  // ---------------------------------------------------------------------------
  // 3. Exact modular arithmetic & Pixel+ pure definitions
  // ---------------------------------------------------------------------------
  pure def modPos(x: int, m: int): int = ((x % m) + m) % m

  pure def powMod(base: int, exp: int, m: int): int = {
    val initSt = { acc: 1 % m, b: modPos(base, m), e: exp }
    val fin = range(0, 24).foldl(initSt, (st, _) =>
      if (st.e <= 0) st
      else {
        acc: if (st.e % 2 == 1) (st.acc * st.b) % m else st.acc,
        b: (st.b * st.b) % m,
        e: st.e / 2,
      }
    )
    fin.acc
  }

  pure def egcd(a: int, b: int): EgcdRes = {
    val initSt = { r0: a, r1: b, s0: 1, s1: 0, t0: 0, t1: 1 }
    val fin = range(0, 28).foldl(initSt, (st, _) =>
      if (st.r1 == 0) st
      else {
        val q = st.r0 / st.r1
        {
          r0: st.r1,
          r1: st.r0 - q * st.r1,
          s0: st.s1,
          s1: st.s0 - q * st.s1,
          t0: st.t1,
          t1: st.t0 - q * st.t1,
        }
      }
    )
    { g: fin.r0, x: fin.s0, y: fin.t0 }
  }

  pure def isSomeInt(o: OptInt): bool =
    match o {
      | SomeInt(_) => true
      | NoInt => false
    }

  pure def unwrapIntOr(o: OptInt, dflt: int): int =
    match o {
      | SomeInt(v) => v
      | NoInt => dflt
    }

  pure def modInvOpt(a: int, m: int): OptInt = {
    val res = egcd(modPos(a, m), m)
    if (res.g == 1) SomeInt(modPos(res.x, m)) else NoInt
  }

  pure def signedPowModOpt(base: int, exp: int, m: int): OptInt = {
    if (exp >= 0) SomeInt(powMod(base, exp, m))
    else match modInvOpt(base, m) {
      | SomeInt(inv) => SomeInt(powMod(inv, -exp, m))
      | NoInt => NoInt
    }
  }

  // Shamir's trick: given sig^{e_t} == base^r mod m with gcd(r, e_t) == 1,
  // computes w = sig^gamma * base^beta mod m where gamma*r + beta*e_t = 1.
  // Returns NoInt if gcd(r, e_t) != 1 OR if negative exponent hits non-invertible base/sig (A02-F02).
  pure def shamirExtractOpt(sig: int, base: int, r: int, e_t: int, m: int): OptInt = {
    val bez = egcd(r, e_t)
    if (bez.g != 1) NoInt
    else match signedPowModOpt(sig, bez.x, m) {
      | NoInt => NoInt
      | SomeInt(term1) =>
          match signedPowModOpt(base, bez.y, m) {
            | NoInt => NoInt
            | SomeInt(term2) => SomeInt((term1 * term2) % m)
          }
    }
  }

  // CRT helper for mod N = p * q when gcd(apk, N) = p (A02-F02)
  pure def crtCombine(remP: int, remQ: int): int = {
    val invPModQ = match modInvOpt(P_SAFE, Q_SAFE) {
      | SomeInt(v) => v
      | NoInt => 0
    }
    val k = modPos((remQ - remP) * invPModQ, Q_SAFE)
    modPos(remP + P_SAFE * k, N_MOD)
  }

  // H_Primes(t) in Primes(lambda) = [32, 64), all prime and coprime to phi(N) = 2668
  pure def hPrimes(t: int): int =
    if (t == 1) 37
    else if (t == 2) 41
    else if (t == 3) 43
    else 53

  // H_lambda(m, t) in [0, 31]; m == 0 produces r = 0 (A02-F06), m >= 1 produces r in 2..31
  pure def hLambdaMsg(m: int, t: int): int =
    if (m == 0) 0
    else ((m * 7 + t * 5) % 30) + 2

  // Aggregation hash H_lambda(pk_i, pk_1, ..., pk_n) in 2..31 (nonzero < e_t)
  pure def listDigest(pkList: List[int]): int =
    pkList.foldl(7, (acc, pk) => (acc * 13 + pk + 1) % 997)

  pure def hAggCoeff(pk_i: int, pkList: List[int]): int =
    ((pk_i * 3 + listDigest(pkList) * 5) % 30) + 2

  // Secret exponent s_i for honest signer i in {1, 2, 3}
  pure def signerSecret(i: int): int =
    if (i == 1) 5
    else if (i == 2) 11
    else 17

  // Product of all period primes mod ORDER_QR
  pure val ALL_PRIMES_PROD_MOD_QR: int =
    ((((hPrimes(1) * hPrimes(2)) % ORDER_QR) * hPrimes(3)) % ORDER_QR * hPrimes(4)) % ORDER_QR

  pure val U_PP: int = powMod(G_QR, ALL_PRIMES_PROD_MOD_QR, N_MOD)

  pure def honestPk(i: int): int = powMod(U_PP, signerSecret(i), N_MOD)

  // RSASeq.Current(state_{i, t}) = g^{s_i * prod_{j != t} e_j} mod N
  pure def prodOtherPrimesModQR(t: int): int =
    PERIODS.exclude(Set(t)).fold(1, (acc, j) => (acc * hPrimes(j)) % ORDER_QR)

  pure def periodSecretKey(i: int, t: int): int =
    powMod(G_QR, (signerSecret(i) * prodOtherPrimesModQR(t)) % ORDER_QR, N_MOD)

  // Pixel+ KeyAgg(pp, pkList) = prod_i pk_i^{H_lambda(pk_i, pkList)} mod N
  pure def keyAgg(pkList: List[int]): int =
    pkList.foldl(1, (acc, pk_i) =>
      (acc * powMod(pk_i, hAggCoeff(pk_i, pkList), N_MOD)) % N_MOD
    )

  // Pixel+ individual Sign for honest signer i
  pure def honestIndivSign(i: int, t: int, pkList: List[int], m: int): int = {
    val u_it = periodSecretKey(i, t)
    val a_it = hAggCoeff(honestPk(i), pkList)
    val r = hLambdaMsg(m, t)
    powMod(u_it, r * a_it, N_MOD)
  }

  // Pixel+ SigAgg mod N
  pure def sigAgg(sigs: List[int]): int =
    sigs.foldl(1, (acc, s) => (acc * modPos(s, N_MOD)) % N_MOD)

  // Pixel+ Verify(pp, apk, sigma_t, m, t): sigma_t^{e_t} == apk^r mod N
  pure def verifyPixelPlus(apk: int, sig: int, m: int, t: int): bool = {
    val e_t = hPrimes(t)
    val r = hLambdaMsg(m, t)
    powMod(sig, e_t, N_MOD) == powMod(apk, r, N_MOD)
  }

  // Valid aggregate signature for committee [pk_1, PK_ROGUE_FACTOR] where pk_2 = p = 47:
  // Mod p = 47: pk_2 = 0 so apk = 0 and sigma_2 = 0.
  // Mod q = 59: e_t^{-1} mod 58 exists, so rogue signer takes exact e_t-th root of pk_2^{r*a_2} mod 59.
  pure def rogueFactorIndivSign(t: int, pkList: List[int], m: int): int = {
    val e_t = hPrimes(t)
    val r = hLambdaMsg(m, t)
    val a_2 = hAggCoeff(PK_ROGUE_FACTOR, pkList)
    val d_q = match modInvOpt(e_t, Q_SAFE - 1) {
      | SomeInt(v) => v
      | NoInt => 0
    }
    val remQ = powMod(PK_ROGUE_FACTOR, (r * a_2 * d_q) % (Q_SAFE - 1), Q_SAFE)
    crtCombine(0, remQ)
  }

  // Valid individual signature for non-QR unit pk_2 = N - 1 = -1 mod N:
  // Since e_t is odd, (-1)^{e_t} = -1 mod N, so u_{rogue,t} = N - 1 is an exact e_t-th root of N - 1!
  pure def rogueNonQrIndivSign(t: int, pkList: List[int], m: int): int = {
    val r = hLambdaMsg(m, t)
    val a_2 = hAggCoeff(PK_ROGUE_NONQR, pkList)
    powMod(PK_ROGUE_NONQR, r * a_2, N_MOD)
  }

  // ---------------------------------------------------------------------------
  // 4. State variable & guarded actions
  // ---------------------------------------------------------------------------
  var st: AuditState

  action init: bool = {
    st' = {
      currentPeriod: 1,
      corruptedAt: 0,
      signedCountInPeriod: PERIODS.mapBy(_ => 0),
      queriedMsgs: Set(),
      observedIndivSigs: Set(),
      observedAggSigs: Set(),
      recoveredPeriodKeys: Set(),
      forgeries: Set(),
      rogueNonInvertibleObserved: false,
      rogueZeroUndefinedShamir: false,
      rogueFactorUndefinedShamir: false,
      rogueFactorCrtRecovered: false,
      weiThm1: {
        checked: false,
        targetPeriod: 1,
        challengeY: 0,
        trueRoot: 0,
        extractedRoot: NoInt,
        rUsed: 0,
        eStar: hPrimes(1),
      },
    }
  }

  // Honest Update(pp, sk_{i,t}, t+1): advances period and erases old period keys
  action updatePeriod: bool = all {
    st.currentPeriod < T_MAX,
    st' = { ...st, currentPeriod: st.currentPeriod + 1 },
  }

  // Corrupt target signer 1 at currentPeriod (models forward-security game)
  action corruptTarget: bool = all {
    st.corruptedAt == 0,
    st' = { ...st, corruptedAt: st.currentPeriod },
  }

  // Honest single-signer query on target signer 1 (respects 1-time-per-period if count == 0)
  action querySingleSigner(m: int): bool = {
    val t = st.currentPeriod
    val pkList = List(honestPk(1))
    val apk = keyAgg(pkList)
    val sig = honestIndivSign(1, t, pkList, m)
    all {
      MESSAGES.contains(m),
      m != 0,
      st.signedCountInPeriod.get(t) == 0,   // strictly respects Wei et al.'s one-time-per-period!
      st' = {
        ...st,
        signedCountInPeriod: st.signedCountInPeriod.put(t, st.signedCountInPeriod.get(t) + 1),
        queriedMsgs: st.queriedMsgs.union(Set({ t: t, m: m })),
        observedIndivSigs: st.observedIndivSigs.union(Set({ signer: 1, t: t, m: m, pkList: pkList, sig: sig })),
        observedAggSigs: st.observedAggSigs.union(Set({ t: t, m: m, pkList: pkList, apk: apk, sig: sig })),
      },
    }
  }

  // Passive observation of an honest multi-signer committee [1, 2] signing message m in currentPeriod
  action observeMultiSignerBlock(m: int): bool = {
    val t = st.currentPeriod
    val pkList = List(honestPk(1), honestPk(2))
    val apk = keyAgg(pkList)
    val s1 = honestIndivSign(1, t, pkList, m)
    val s2 = honestIndivSign(2, t, pkList, m)
    val agg = sigAgg(List(s1, s2))
    all {
      MESSAGES.contains(m),
      m != 0,
      st.signedCountInPeriod.get(t) == 0,
      st' = {
        ...st,
        signedCountInPeriod: st.signedCountInPeriod.put(t, st.signedCountInPeriod.get(t) + 1),
        queriedMsgs: st.queriedMsgs.union(Set({ t: t, m: m })),
        observedIndivSigs: st.observedIndivSigs.union(Set({ signer: 1, t: t, m: m, pkList: pkList, sig: s1 })),
        observedAggSigs: st.observedAggSigs.union(Set({ t: t, m: m, pkList: pkList, apk: apk, sig: agg })),
      },
    }
  }

  // Fig. 1 / Sec. 3.2.3 / A02-F01 Shamir-trick forgery from ANY observed aggregate signature
  action forgeViaShamir(obs: AggSig, mPrime: int): bool = {
    val r = hLambdaMsg(obs.m, obs.t)
    val e_t = hPrimes(obs.t)
    val rPrime = hLambdaMsg(mPrime, obs.t)
    val wOpt = shamirExtractOpt(obs.sig, obs.apk, r, e_t, N_MOD)
    val isSingle = obs.pkList.length() == 1
    val mode =
      if (isSingle and obs.m == 1 and mPrime == 2) OneTimeEphemeralVk
      else if (isSingle) SingleSignerShamir
      else MultiSignerPassiveShamir
    val w = unwrapIntOr(wOpt, 0)
    val sigPrime = powMod(w, rPrime, N_MOD)
    val ok = verifyPixelPlus(obs.apk, sigPrime, mPrime, obs.t)
    val fresh = (st.corruptedAt == 0 or st.corruptedAt > obs.t)
    val rec: ForgeryRecord = {
      mode: mode,
      t: obs.t,
      m: mPrime,
      pkList: obs.pkList,
      apk: obs.apk,
      sig: sigPrime,
      verified: ok,
      fucmaFresh: fresh,
      oneTimeRespecting: st.signedCountInPeriod.get(obs.t) <= 1,
    }
    all {
      st.observedAggSigs.contains(obs),
      MESSAGES.contains(mPrime),
      mPrime != obs.m,
      not(st.queriedMsgs.contains({ t: obs.t, m: mPrime })),
      isSomeInt(wOpt),
      st' = { ...st, forgeries: st.forgeries.union(Set(rec)) },
    }
  }

  // A02-F07: Extract exact period secret key u_{1,t} from 1 individual signature sigma_{1,t},
  // then forge on mPrime under a FRESH committee PK' = [pk_1, pk_3] containing pk_1!
  action recoverPeriodKeyAndForgeCrossCommittee(obs: IndivSig, mPrime: int): bool = {
    val r = hLambdaMsg(obs.m, obs.t)
    val a_1 = hAggCoeff(honestPk(1), obs.pkList)
    val e_t = hPrimes(obs.t)
    val uOpt = shamirExtractOpt(obs.sig, honestPk(1), r * a_1, e_t, N_MOD)
    val uRec = unwrapIntOr(uOpt, 0)
    // Fresh cross-committee PK' = [pk_1, pk_3] (never queried!)
    val pkPrime = List(honestPk(1), honestPk(3))
    val apkPrime = keyAgg(pkPrime)
    val rPrime = hLambdaMsg(mPrime, obs.t)
    val a1Prime = hAggCoeff(honestPk(1), pkPrime)
    val a3Prime = hAggCoeff(honestPk(3), pkPrime)
    val s1Forged = powMod(uRec, rPrime * a1Prime, N_MOD)
    val s3Co = powMod(periodSecretKey(3, obs.t), rPrime * a3Prime, N_MOD)
    val aggForged = sigAgg(List(s1Forged, s3Co))
    val ok = verifyPixelPlus(apkPrime, aggForged, mPrime, obs.t)
    val fresh = (st.corruptedAt == 0 or st.corruptedAt > obs.t)
    val rec: ForgeryRecord = {
      mode: CrossCommitteeKeyRecovery,
      t: obs.t,
      m: mPrime,
      pkList: pkPrime,
      apk: apkPrime,
      sig: aggForged,
      verified: ok,
      fucmaFresh: fresh,
      oneTimeRespecting: st.signedCountInPeriod.get(obs.t) <= 1,
    }
    all {
      st.observedIndivSigs.contains(obs),
      obs.signer == 1,
      MESSAGES.contains(mPrime),
      mPrime != obs.m,
      not(st.queriedMsgs.contains({ t: obs.t, m: mPrime })),
      isSomeInt(uOpt),
      st' = {
        ...st,
        recoveredPeriodKeys: st.recoveredPeriodKeys.union(Set({ signer: 1, t: obs.t, u: uRec })),
        forgeries: st.forgeries.union(Set(rec)),
      },
    }
  }

  // A02-F06 / A02-F05: Zero-query deterministic forgery whenever e_t | r (here m = 0 => r = 0 => sigma* = 1)
  action zeroQueryDivisibleForgery: bool = {
    val t = st.currentPeriod
    val m = 0
    val r = hLambdaMsg(m, t)
    val e_t = hPrimes(t)
    val pkList = List(honestPk(1))
    val apk = keyAgg(pkList)
    val sig = powMod(apk, r / e_t, N_MOD)
    val ok = verifyPixelPlus(apk, sig, m, t)
    val fresh = not(st.queriedMsgs.contains({ t: t, m: m })) and (st.corruptedAt == 0 or st.corruptedAt > t)
    all {
      r % e_t == 0,
      not(st.queriedMsgs.contains({ t: t, m: m })),
      st' = {
        ...st,
        forgeries: st.forgeries.union(Set({
          mode: ZeroQueryDivisible,
          t: t,
          m: m,
          pkList: pkList,
          apk: apk,
          sig: sig,
          verified: ok,
          fucmaFresh: fresh,
          oneTimeRespecting: st.signedCountInPeriod.get(t) <= 1,
        })),
      },
    }
  }

  // A02-F02 (Case 1): Rogue key pk_2 = 0 => apk = 0, sigma_t = 0 passes Verify with r != 0,
  // yet naive Shamir negative-exponent formula is UNDEFINED (NoInt), while sigma'_t = 0 is a 0-query forgery!
  action attackRogueKeyZero: bool = {
    val t = st.currentPeriod
    val m = 3
    val mPrime = 4
    val pkList = List(honestPk(1), PK_ROGUE_ZERO)
    val apk = keyAgg(pkList)                // 0
    val obsSig = 0                          // valid since 0^{e_t} == 0^r == 0 mod N
    val r = hLambdaMsg(m, t)
    val e_t = hPrimes(t)
    val shamirRes = shamirExtractOpt(obsSig, apk, r, e_t, N_MOD)
    val trivialSigPrime = 0
    val okObs = verifyPixelPlus(apk, obsSig, m, t)
    val okForge = verifyPixelPlus(apk, trivialSigPrime, mPrime, t)
    all {
      okObs,
      r != 0,
      shamirRes == NoInt,                   // proves naive Shamir is undefined on pk_2 = 0!
      st' = {
        ...st,
        rogueNonInvertibleObserved: true,
        rogueZeroUndefinedShamir: true,
        forgeries: st.forgeries.union(Set({
          mode: RogueKeyZeroTrivial,
          t: t,
          m: mPrime,
          pkList: pkList,
          apk: apk,
          sig: trivialSigPrime,
          verified: okForge,
          fucmaFresh: not(st.queriedMsgs.contains({ t: t, m: mPrime })),
          oneTimeRespecting: true,
        })),
      },
    }
  }

  // A02-F02 (Case 2): Rogue key pk_2 = p = 47 => gcd(apk, N) = 47, valid aggregate signature exists,
  // naive Shamir mod N fails (NoInt), yet gcd(apk, N) factors N and CRT extracts exact root w!
  action attackRogueKeyFactorP: bool = {
    val t = st.currentPeriod
    val m = 3
    val mPrime = 4
    val pkList = List(honestPk(1), PK_ROGUE_FACTOR)
    val apk = keyAgg(pkList)
    val s1 = honestIndivSign(1, t, pkList, m)
    val s2 = rogueFactorIndivSign(t, pkList, m)
    val obsSig = sigAgg(List(s1, s2))
    val r = hLambdaMsg(m, t)
    val e_t = hPrimes(t)
    val okObs = verifyPixelPlus(apk, obsSig, m, t)
    val shamirNaive = shamirExtractOpt(obsSig, apk, r, e_t, N_MOD)
    // Factoring N via gcd(apk, N) = P_SAFE and lifting e_t-th root via CRT
    val gFactor = egcd(apk, N_MOD).g
    val wModQ = match shamirExtractOpt(obsSig % Q_SAFE, apk % Q_SAFE, r, e_t, Q_SAFE) {
      | SomeInt(v) => v
      | NoInt => 0
    }
    val wCrt = crtCombine(0, wModQ)
    val rPrime = hLambdaMsg(mPrime, t)
    val sigPrime = powMod(wCrt, rPrime, N_MOD)
    val okForge = verifyPixelPlus(apk, sigPrime, mPrime, t)
    all {
      okObs,
      r != 0,
      gFactor == P_SAFE,
      shamirNaive == NoInt,                 // proves naive Shamir mod N is undefined on pk_2 = p!
      powMod(wCrt, e_t, N_MOD) == apk,      // CRT root recovery succeeds!
      st' = {
        ...st,
        rogueNonInvertibleObserved: true,
        rogueFactorUndefinedShamir: true,
        rogueFactorCrtRecovered: true,
        forgeries: st.forgeries.union(Set({
          mode: RogueKeyFactorCRT,
          t: t,
          m: mPrime,
          pkList: pkList,
          apk: apk,
          sig: sigPrime,
          verified: okForge,
          fucmaFresh: not(st.queriedMsgs.contains({ t: t, m: mPrime })),
          oneTimeRespecting: true,
        })),
      },
    }
  }

  // A02-F02 (Case 3): Non-QR unit pk_2 = N - 1 in Z_N^* \ QR_N — apk not in QR_N, yet Shamir succeeds!
  action attackRogueKeyNonQrUnit: bool = {
    val t = st.currentPeriod
    val m = 3
    val mPrime = 5
    val pkList = List(honestPk(1), PK_ROGUE_NONQR)
    val apk = keyAgg(pkList)
    val s1 = honestIndivSign(1, t, pkList, m)
    val s2 = rogueNonQrIndivSign(t, pkList, m)
    val obsSig = sigAgg(List(s1, s2))
    val r = hLambdaMsg(m, t)
    val e_t = hPrimes(t)
    val okObs = verifyPixelPlus(apk, obsSig, m, t)
    val wOpt = shamirExtractOpt(obsSig, apk, r, e_t, N_MOD)
    val w = unwrapIntOr(wOpt, 0)
    val sigPrime = powMod(w, hLambdaMsg(mPrime, t), N_MOD)
    val okForge = verifyPixelPlus(apk, sigPrime, mPrime, t)
    all {
      okObs,
      r != 0,
      isSomeInt(wOpt),
      st' = {
        ...st,
        forgeries: st.forgeries.union(Set({
          mode: RogueKeyNonQrUnit,
          t: t,
          m: mPrime,
          pkList: pkList,
          apk: apk,
          sig: sigPrime,
          verified: okForge,
          fucmaFresh: not(st.queriedMsgs.contains({ t: t, m: mPrime })),
          oneTimeRespecting: true,
        })),
      },
    }
  }

  // A02-F03 / IACR-01: Wei et al. Theorem 1 (R = 1) signing-simulation contradiction.
  // Embed RSA challenge Y = x^{e_{t*}} mod N into target period t*. Because R = 1,
  // answering EVEN ONE signing query in period t* with r = H_lambda(m, t*) != 0 gives
  // sigma^{e_{t*}} = Y^r mod N with 0 < r < 2^lambda <= e_{t*} prime => gcd(r, e_{t*}) = 1,
  // which immediately solves the RSA challenge x = Y^{1/e_{t*}} mod N via Shamir's trick!
  action checkWeiThm1R1Contradiction(tStar: int, m: int): bool = {
    val eStar = hPrimes(tStar)
    val r = hLambdaMsg(m, tStar)
    val trueRoot = powMod(G_QR, 19, N_MOD)                  // hidden RSA root x in QR_N
    val challengeY = powMod(trueRoot, eStar, N_MOD)         // RSA challenge Y = x^{e*} mod N
    val simSig = powMod(trueRoot, r, N_MOD)                 // ANY valid signature on m in period t*
    val extracted = shamirExtractOpt(simSig, challengeY, r, eStar, N_MOD)
    all {
      PERIODS.contains(tStar),
      MESSAGES.contains(m),
      m != 0,
      verifyPixelPlus(challengeY, simSig, m, tStar),
      st' = {
        ...st,
        weiThm1: {
          checked: true,
          targetPeriod: tStar,
          challengeY: challengeY,
          trueRoot: trueRoot,
          extractedRoot: extracted,
          rUsed: r,
          eStar: eStar,
        },
      },
    }
  }

  action step: bool = {
    nondet m = MESSAGES.oneOf()
    nondet mPrime = MESSAGES.oneOf()
    nondet tStar = PERIODS.oneOf()
    any {
      updatePeriod,
      corruptTarget,
      querySingleSigner(m),
      observeMultiSignerBlock(m),
      all {
        st.observedAggSigs.size() > 0,
        nondet obs = st.observedAggSigs.oneOf()
        forgeViaShamir(obs, mPrime),
      },
      all {
        st.observedIndivSigs.size() > 0,
        nondet obs = st.observedIndivSigs.oneOf()
        recoverPeriodKeyAndForgeCrossCommittee(obs, mPrime),
      },
      zeroQueryDivisibleForgery,
      attackRogueKeyZero,
      attackRogueKeyFactorP,
      attackRogueKeyNonQrUnit,
      checkWeiThm1R1Contradiction(tStar, m),
    }
  }

  // ---------------------------------------------------------------------------
  // 5. Invariants (falsified bug invariants + positive sanity invariants)
  // ---------------------------------------------------------------------------

  // BUG INVARIANT 1 (FALSIFIED): Pixel+ fu-cma unforgeability
  val inv_fucma_unforgeable: bool =
    not(st.forgeries.exists(f => f.verified and f.fucmaFresh))

  // BUG INVARIANT 2 (FALSIFIED, A02-F01): Wei et al.'s one-time-per-period / ephemeral-vk defense
  val inv_onetime_ephemeral_vk_unforgeable: bool =
    not(st.forgeries.exists(f =>
      f.mode == OneTimeEphemeralVk and f.verified and f.fucmaFresh and f.oneTimeRespecting
    ))

  // BUG INVARIANT 3 (FALSIFIED, A02-F02): Unpatched L501 claim that Shamir formula is always
  // well-defined for any signer list with a valid aggregate signature and r != 0
  val inv_shamir_always_defined_for_valid_sig: bool =
    not(st.rogueNonInvertibleObserved)

  // BUG INVARIANT 4 (FALSIFIED, A02-F07): Individual signature does not leak u_{i,t} for cross-committee forgery
  val inv_no_cross_committee_key_recovery: bool =
    not(st.forgeries.exists(f =>
      f.mode == CrossCommitteeKeyRecovery and f.verified and f.fucmaFresh
    ))

  // BUG INVARIANT 5 (FALSIFIED, A02-F03 / IACR-01): Wei Thm 1 R=1 simulator answers 1 query
  // in target period t* without being equivalent to solving the RSA challenge Y^{1/e_{t*}}
  val inv_wei_thm1_r1_simulation_possible: bool =
    not(st.weiThm1.checked and st.weiThm1.extractedRoot == SomeInt(st.weiThm1.trueRoot))

  // BUG INVARIANT 6 (FALSIFIED, Sec. 3.2.3): Multi-signer passive Shamir-trick unforgeability
  val inv_multisigner_passive_unforgeable: bool =
    not(st.forgeries.exists(f =>
      f.mode == MultiSignerPassiveShamir and f.verified and f.fucmaFresh
    ))

  // BUG INVARIANT 7 (FALSIFIED, A02-F06 / A02-F05): Zero-query forgery when e_t | r (r = 0)
  val inv_no_zero_query_forgery: bool =
    not(st.forgeries.exists(f =>
      f.mode == ZeroQueryDivisible and f.verified and f.fucmaFresh
    ))

  // POSITIVE INVARIANT A (HOLDS): Every honest RSASeq period key u_{i,t} satisfies u_{i,t}^{e_t} == pk_i mod N
  val inv_honest_rsaseq_root_consistency: bool =
    HONEST_SIGNERS.forall(i =>
      PERIODS.forall(t =>
        powMod(periodSecretKey(i, t), hPrimes(t), N_MOD) == honestPk(i)
      )
    )

  // POSITIVE INVARIANT B (HOLDS): Every recorded forgery genuinely verifies mod N
  val inv_forgeries_actually_verify: bool =
    st.forgeries.forall(f => f.verified and verifyPixelPlus(f.apk, f.sig, f.m, f.t))

  // POSITIVE INVARIANT C (HOLDS, IACR-01): No nonzero multiple of e_t exists in [0, 2^lambda - 1],
  // proving ROM programmability of H_lambda cannot rescue Wei Thm 1 when R = 1
  val inv_wei_thm1_no_nonzero_multiple_in_range: bool =
    PERIODS.forall(t =>
      1.to(LAMBDA_BOUND - 1).forall(r => r % hPrimes(t) != 0)
    )

  // POSITIVE INVARIANT D (HOLDS, A02-F07): Every recovered period key matches exact u_{i,t}
  val inv_recovered_keys_exact: bool =
    st.recoveredPeriodKeys.forall(rk => rk.u == periodSecretKey(rk.signer, rk.t))

  // Witnesses confirming all attack branches are reachable
  val witness_single_signer_forgery: bool =
    st.forgeries.exists(f => f.mode == SingleSignerShamir and f.verified)
  val witness_multi_signer_forgery: bool =
    st.forgeries.exists(f => f.mode == MultiSignerPassiveShamir and f.verified)
  val witness_onetime_ephemeral_vk: bool =
    st.forgeries.exists(f => f.mode == OneTimeEphemeralVk and f.verified)
  val witness_cross_committee_recovery: bool =
    st.forgeries.exists(f => f.mode == CrossCommitteeKeyRecovery and f.verified)
  val witness_rogue_non_invertible: bool =
    st.rogueZeroUndefinedShamir and st.rogueFactorUndefinedShamir and st.rogueFactorCrtRecovered
  val witness_wei_thm1_contradiction: bool =
    st.weiThm1.checked and st.weiThm1.extractedRoot == SomeInt(st.weiThm1.trueRoot)

  // ---------------------------------------------------------------------------
  // 6. Deterministic quint test suite (all must PASS)
  // ---------------------------------------------------------------------------

  // Test 1: Fig. 1 active 1-query single-signer Shamir forgery
  run singleSignerShamirForgeryTest = {
    val pkList = List(honestPk(1))
    val apk = keyAgg(pkList)
    val sig = honestIndivSign(1, 1, pkList, 3)
    val obs: AggSig = { t: 1, m: 3, pkList: pkList, apk: apk, sig: sig }
    init
      .then(querySingleSigner(3))
      .then(forgeViaShamir(obs, 4))
      .expect(not(inv_fucma_unforgeable) and inv_forgeries_actually_verify)
  }

  // Test 2: Sec. 3.2.3 passive multi-signer Shamir forgery
  run multiSignerPassiveShamirForgeryTest = {
    val pkList = List(honestPk(1), honestPk(2))
    val apk = keyAgg(pkList)
    val agg = sigAgg(List(honestIndivSign(1, 1, pkList, 3), honestIndivSign(2, 1, pkList, 3)))
    val obs: AggSig = { t: 1, m: 3, pkList: pkList, apk: apk, sig: agg }
    init
      .then(observeMultiSignerBlock(3))
      .then(forgeViaShamir(obs, 5))
      .expect(
        st.forgeries.exists(f => f.mode == MultiSignerPassiveShamir and f.verified and f.fucmaFresh)
      )
  }

  // Test 3: A02-F01 — Wei et al.'s one-time-per-period & ephemeral-vk defense broken on 1 query,
  // even after immediate key erasure via Update to period 2 and corruption at period 2
  run oneTimeEphemeralVkBrokenTest = {
    val pkList = List(honestPk(1))
    val apk = keyAgg(pkList)
    val sig = honestIndivSign(1, 1, pkList, 1)
    val obs: AggSig = { t: 1, m: 1, pkList: pkList, apk: apk, sig: sig }
    init
      .then(querySingleSigner(1))           // single query on vk_honest (m = 1) in period 1
      .then(updatePeriod)                   // immediately erases sk_{1,1}
      .then(corruptTarget)                  // corrupts at t_hat = 2 > t* = 1
      .then(forgeViaShamir(obs, 2))         // forges Pixel+ sig on attacker vk_evil (m = 2) for t* = 1!
      .expect(
        not(inv_onetime_ephemeral_vk_unforgeable)
          and st.signedCountInPeriod.get(1) == 1
          and st.corruptedAt == 2
          and inv_forgeries_actually_verify
      )
  }

  // Test 4: A02-F02 — Non-invertible rogue keys pk_2 = 0 and pk_2 = p break naive Shamir mod N,
  // while pk_2 = 0 admits 0-query forgery, pk_2 = p factors N via CRT, and pk_2 = N-1 works
  run rogueKeyNonInvertibleCounterexampleTest = {
    init
      .then(attackRogueKeyZero)
      .then(attackRogueKeyFactorP)
      .then(attackRogueKeyNonQrUnit)
      .expect(
        not(inv_shamir_always_defined_for_valid_sig)
          and st.rogueZeroUndefinedShamir
          and st.rogueFactorUndefinedShamir
          and st.rogueFactorCrtRecovered
          and st.forgeries.exists(f => f.mode == RogueKeyZeroTrivial and f.verified)
          and st.forgeries.exists(f => f.mode == RogueKeyFactorCRT and f.verified)
          and st.forgeries.exists(f => f.mode == RogueKeyNonQrUnit and f.verified)
      )
  }

  // Test 5: A02-F07 — Exact period key u_{1,1} recovery from 1 individual signature under [1, 2]
  // enabling forgery under fresh cross-committee [1, 3]
  run individualSigPeriodKeyRecoveryCrossCommitteeTest = {
    val pkList = List(honestPk(1), honestPk(2))
    val s1 = honestIndivSign(1, 1, pkList, 3)
    val obs: IndivSig = { signer: 1, t: 1, m: 3, pkList: pkList, sig: s1 }
    init
      .then(observeMultiSignerBlock(3))
      .then(recoverPeriodKeyAndForgeCrossCommittee(obs, 4))
      .expect(
        not(inv_no_cross_committee_key_recovery)
          and st.recoveredPeriodKeys.contains({ signer: 1, t: 1, u: periodSecretKey(1, 1) })
          and inv_recovered_keys_exact
          and inv_forgeries_actually_verify
      )
  }

  // Test 6: A02-F06 / A02-F05 — Deterministic 0-query forgery when e_t | r (r = 0 => sigma* = 1)
  run zeroQueryDivisibleForgeryTest = {
    init
      .then(zeroQueryDivisibleForgery)
      .expect(
        st.queriedMsgs.size() == 0
          and st.forgeries.exists(f => f.mode == ZeroQueryDivisible and f.sig == 1 and f.verified and f.fucmaFresh)
      )
  }

  // Test 7: A02-F03 / IACR-01 — Wei Thm 1 (R = 1) simulation contradiction
  run weiThm1R1SimulationContradictionTest = {
    init
      .then(checkWeiThm1R1Contradiction(1, 3))
      .expect(
        not(inv_wei_thm1_r1_simulation_possible)
          and inv_wei_thm1_no_nonzero_multiple_in_range
          and inv_honest_rsaseq_root_consistency
      )
  }
}
