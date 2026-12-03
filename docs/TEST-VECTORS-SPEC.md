# Pixels++ known-answer and negative conformance vectors

Use this corpus to compare independent implementations of Repaired Pixel++ over BLS12-381. It covers the public protocol, native custody and the verify-only worker pool. The release backend pin is blst v0.3.17. The corpus compares bytes against an independent reference and compares state transitions against the custody contract. [Protocol design](../openspec/changes/selune-pixelspp/design.md)

Each catalog row defines one vector category. The count includes explicit variants in the row. A worker-count vector can execute multiple batches. Assign IDs as `10000*tier + 100*category + variant`. Number variants from 1 in the listed order. Never recycle an ID.

## 1. Deterministic seed and derivation rules

Use the following public seed only in the fixture generator and test adapters. Interpret every integer as unsigned big-endian of the stated width. Concatenate raw bytes. Encode literal labels as ASCII without terminators. Use zero-based member, position, message and draw ordinals.

```text
seed = 000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f
IKM(f) = SHA256("PXP-KAT-IKM-v1" || seed || u32(f))
D(label,i,l,a) = SHA256("PXP-KAT-DRAW-v1" || IKM(f) ||
                        u8(len(label)) || label || u32(i) || u32(l) || u32(a))
```

Set `f` to the fixed `fixtureId` in the vector. Reuse it for a baseline and its mutations. Default unused indices to zero. Give each member the ID `D("MEMBER",i,0,0)` and weight `i+1`. Sort complete entries by unsigned ID bytes. Use the resulting roster index for key derivation and selection. Use `D("NETWORK",0,0,0)` as network ID and `D("BEACON",0,0,0)` as beacon bytes. Reuse the old network ID in successor epoch vectors. Allocate the next fixture ID for successor epoch keys.

Use the first case's `tcId` as `fixtureId` when a row shares one baseline. Use mode 0, epoch 1, `ell=480`, `k=4`, capacity 4, first slot 0 and two members by default. For mode 1, default to first slot 7. Use slot 7 for its initial sign request. Set each row's explicit overrides before deriving parameters. Use fixture-only authenticated events with fixed inputs and no wall clock.

Use the design's exact parameter, membership, roster and message encodings. Compute the membership digest from IDs and weights before KeyGen. Compute the roster digest from sorted IDs, weights, compressed keys and proofs after KeyGen. Derive all four bases from `ppid` with the profile's `BASE-0` through `BASE-3` domains. Pack the message after the roster digest is available.

Use `D("PAYLOAD",messageOrdinal,0,0)` as the default 32-byte payload. For other lengths, concatenate draws in increasing order and truncate to the required length. Mode 0 uses slot zero and the framed message as the tag. Mode 1 uses `u64(epoch) || u64(slot)` as the tag. Pass the full framed message to `H_3` in both modes. Provide any consensus envelope as a frozen public input to the adapter.

For each scalar stream, accept the first draw in `[1,r-1]` from at most 128 draws. Never reduce a random draw modulo `r`. Define the streams as follows.

| Scalar | Draw |
|---|---|
| Key exponent `x_i` | `D("X",i,0,a)` |
| Position randomizer `rho_i,l` | `D("RHO",i,l,a)` |
| Signature randomizer `eta_i,t` | `D("ETA",i,t,a)`, with `t` set to the signing attempt ordinal |

Derive `pk=[x]g2` and `PoP=[x]H_2(ppid || pk)`. Derive logical `sk_0` as the first member's ordered position triples. At position `l`, emit `[rho]g2`, `[rho]h2`, and `[x]h+[rho](h0+[H_1(l)]h1)`. Use compressed G2, G1 and G1 bytes in that order. Compare a 192-byte triple at positions 0 and `ell-1`. Compare the SHA-256 of all triples in position order. A test adapter can compute that digest within custody. Keep slot export and deterministic randomness outside the production link closure.

Generate positive answers using an independent implementation of field arithmetic, curve operations and the pairing. Generate XMD, transcript framing and SHA-256 with a separate encoder. Cross-check the baseline answers with the production backend before freezing the corpus. Require named independent oracles and exact source and corpus hashes in the receipt. Keep candidate generation and oracle label assignment separate from subject execution.

Where a vector needs a particular hash or bitmap relation, enumerate the message ordinal in ascending order from zero. For fixed slot schedules, enumerate the draw argument of the beacon stream. Freeze the first candidate that meets the row's stated predicate. Record the chosen ordinal and full input bytes. For an injected draw or bitmap, record exact bytes in order. If generation cannot find a required case or produces an exceptional positive input, report a generation error. Preserve the case in the catalog.

### Bootstrap known answers

The bootstrap uses fixture 10101 with one member, mode 0, epoch 1, `ell=480`, `k=4`, capacity 4 and first slot 0. The primitive-only message uses `D("ROSTER-KAT",0,0,0)` in its roster-digest field. Do not use that synthetic message for roster admission.

| Byte string | Lowercase hex |
|---|---|
| IKM | `96fa6454ffd29db230b6a2d3ab0cbe210f4d5e45aa0b8019c32630b4330b23b7` |
| Membership digest | `ce6224e3dc76a210301219b82f2d787ef47c88fa51bc252bcea9bdcd50163ba0` |
| `ppid` | `1f1645cc22eada0092db7758850299c5386d8b2989801341e267459ab96b2871` |
| Bloom salt | `4de0210332ade23e62b86e10cb87559795fcfc3339379e763dc345390c3c3bdb` |
| First member's first X draw | `1090e7f3f6cc75e0b4f64b90cd359299e8a1ab89d210ef338860ecc02296b9f4` |
| `H_1` XMD bytes, position 0 | `4c42839a5051a3ce95d4585af8c5bf1d4087a6c96792823b0a0deecf12420c977e9d2d9e720ab05303a0230c793db3ad` |
| `H_1` scalar, position 0 | `5e172d2db22160ae97de4067bada5247ff6c394f0190c9419d9042d9a8e3bec0` |
| `H_3` XMD bytes, primitive-only message | `135b68b03dbfdfeca33631079c5327cb6ab1e825c12b04f7bf4de8a4ccb72a988ac686b2fd681657756cb0060ae75545` |
| `H_3` scalar, primitive-only message | `1469f45a36b1ef3fa4aa7ca642530960827cefe4407822e00f22e7ee6cc8275e` |
| Bloom draw, selector 0 and attempt 0 | `98a9882f52deef36ef4913b5d60c9b61c416b6b19fd355aa0a3ca2377dbce044` |
| Bloom draw, selector 3 and attempt 0 | `9788ac875f845f4739c73097cf569d922a34107e39db7f0324a5a9437e9582f5` |
| Bloom draw, selector 3 and attempt 1 | `9b128664c53baaf16a36a8da50b730037ed23aa8fcb99fec02e037ee762afd02` |

The three draw residues modulo 480 are 420, 437 and 2. Attempt 1 tests draw framing in isolation. Selector 3 normally accepts its first draw in this fixture.

## 2. Tier 1 — Cryptographic primitives and encoding

Use scalar order `r=0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`. For 48-byte reduction, interpret the input as an integer and return the canonical 32-byte residue. The all-ones input reduces to `2dbeaf1fd4843acb7abbe5687369510a9277efb8ac0a600dcf2ab21bf81f712c`.

Use field modulus `p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab`. Put compressed point flags in bits `0x80`, `0x40` and `0x20` for compression, infinity and sign. G2 encodes the imaginary coefficient before the real coefficient. Conformance requires exact decoding, curve membership, subgroup membership and canonical re-encoding. A public key, proof or signature component also requires a nonidentity point.

For canonical infinity, use byte `0xc0` followed by zeroes to the required point width. The raw curve decoder may return infinity. A Pixels++ admission boundary rejects that point. For the non-subgroup controls, use the sign-zero point at `x=0` in G1 and at `x=2+0u` in G2, where `u²=-1`. The G1 encoding is byte `80` followed by 47 zero bytes. The G2 encoding is byte `80`, 94 zero bytes and byte `02`. Require raw curve membership and `[r]Q != O` in the independent oracle. Freeze these fixtures without cofactor clearing. For the off-curve cases, choose the first unsigned `x < p` with no square root on the corresponding curve. Scan G2 with imaginary coefficient zero.

For XMD, use the exact RFC 9380 construction and domains below. For `H_1` and `H_3`, compare the full 48-byte expansion and scalar residue. For `H_2`, compare the 128-byte expansion and final compressed point. Use empty augmentation. Compare the empty input and oversize DST rules at the standalone primitive boundary.

| Hash | Input | Domain or draw prefix |
|---|---|---|
| `H_1` | `ppid || u32(position)` | `PXP-V1-H1-BLS12381FR-XMD:SHA-256` |
| `H_2` | `ppid || compressed_pk` | `PXP-V1-H2-BLS12381G1_XMD:SHA-256_SSWU_RO_` |
| `H_3` | framed message | `PXP-V1-H3-BLS12381FR-XMD:SHA-256` |
| `H_BF_j` | `salt || u8(j) || u32(attempt) || u32(len(tag)) || tag` | `PXP-V1-H_BF` |

The Bloom draw uses direct SHA-256. Let `C=2^256-(2^256 mod ell)`. Accept a draw `v` exactly when `v<C`. Position `v mod ell` is zero based. At `ell=480,14380,76704`, reject the final 256, 13496 and 1888 integers, respectively. Use a 32-byte injected draw for threshold cases. The 128th attempt has index 127.

| ID | Cases | Fixtures and expected results |
|---|---:|---|
| T1.01 | 5 | `H_1`, `H_3`, `H_2`, empty XMD input, and a 256-byte DST. Use the first two bootstrap expansions. Use the bootstrap public key for `H_2`. For the empty input retain the H1 DST. For the long DST use 256 bytes of `41` and the bootstrap H1 input. Pin the expansion and applicable scalar or point. |
| T1.02 | 6 | Reduce 48-byte values 0, 1, `r-1`, `r`, `r+1` and `2^384-1`. Expect 0, 1, `r-1`, 0, 1 and the fixed all-ones residue. |
| T1.03 | 4 | G1 generator, its negative, G2 generator and its negative. Require exact compression round-trip. Negation changes the sign bit only. |
| T1.04 | 16 | For G1 and G2 separately, clear the compression flag, supply full uncompressed form, set the sign on infinity, set nonzero infinity payload, use `x=p`, use `x=p+1`, use an off-curve x, or append one byte. Reject each at compressed protocol admission. |
| T1.05 | 4 | Canonical G1 infinity, canonical G2 infinity, non-subgroup G1 and non-subgroup G2. Confirm raw classification and reject all four at protocol admission. |
| T1.06 | 5 | Compare the three bootstrap draw preimages and hashes. In the fourth case use selector 0 and attempt 0 with tag `u64(1) || u64(7)` and the same salt. In the fifth use k=16 and the first message with repeated positions. Pin all 16 hashes and positions. Require separate selector domains and preserve repeated positions. |
| T1.07 | 6 | Inject `[0]`, `[C-1]`, `[C,0]`, `[2^256-1,C-1]`, 127 rejects then 0, or 128 rejects. Use `C` for repeated rejects. Expect 0, `ell-1`, 0, `ell-1`, 0 or `PXP_HASH_FAILURE`, respectively. Require no 129th draw. |
| T1.08 | 6 | At `ell=14380`, set positions 0, 7 and 8 in one case. Expect prefix `8101`. Set position 14379 in one case. Expect final byte `08`. In four cases set one of `10`, `20`, `40`, `80` in the final byte of an otherwise valid bitmap. Reject each nonzero padding bit. Bitmap length is 1798 bytes. |
| T1.09 | 7 | Compare the four setup bases and one `H_2` compressed result against the independent RFC 9380 curve oracle. Use the RFC suite vectors to check the oracle first. Inject an identity base and a repeated base in separate setup cases. Reject both. |
| T1.10 | 11 | Reject mode 2, k=0, k=17, capacity 0, capacity above its ceiling, nonzero mode 0 first slot, overflowing mode 1 schedule, zero-length payload, oversized payload, zero member weight and overflowing total weight. Construct each case with all other fields valid. |

## 3. Tier 2 — KeyGen, KeyVerify and KeyAgg

Compare hashed or encoded outputs from the entire pipeline. Require an admitted G1 proof and G2 public key in every valid registration. Treat a G1 point in the public-key field or a G2 point in the proof field as a group or length error. Exercise both canonical decode and pairing validity.

| ID | Cases | Fixtures and expected results |
|---|---:|---|
| T2.01 | 4 | Committees of 1, 2, 3 and 100 distinct keys. Compare membership digest, `params`, `ppid`, roster bytes, roster digest, every public key and proof, `sk_0` checks and the compressed aggregate key. All registrants pass KeyVerify. |
| T2.02 | 6 | Inject zero then 1, `r` then `r-1`, short reads plus `EINTR` before completion, a partial read followed by a terminal error, separately labeled successive position and signing draws, or 128 rejected draws. Pin accepted scalars and draw counts or `PXP_ENTROPY`. Verify no public registration or signature on entropy failure. |
| T2.03 | 4 | Substitute G2 identity key, G1 identity proof, non-subgroup G2 key or non-subgroup G1 proof. Reuse T1.05 point bytes and valid companion fields. KeyVerify rejects each registration. |
| T2.04 | 3 | Use a validly encoded PoP under the H2 domain with its final byte replaced by ASCII `X), swap two registrants' proofs, or replay a proof under a changed `ppid`. Expect `PXP_INVALID` after syntactic point admission. |
| T2.05 | 5 | Empty selection, adjacent duplicate key, non-adjacent `(pk_1,pk_2,pk_1)`, distinct member IDs sharing one canonical key, or an unregistered member. Reject at the relevant roster or selection boundary. Use different member IDs for the duplicate-key checks that must reach key uniqueness. |
| T2.06 | 3 | Reorder complete valid registrations before canonical construction and compare the original bytes. Reorder roster records on the wire and reject. Present valid member indices out of order in a wire selection and reject. Preserve the original member/key/proof association. |
| T2.07 | 1 | Use exponents `x` and `r-x` in a two-member control. Each key and its own proof passes admission. KeyAgg rejects the identity sum. No identity aggregate encoding leaves KeyAgg. |

## 4. Tier 3 — Signing, puncturing and wire encoding

For a live tag, choose the minimum pair `(position,selector)` among live positions. Compare positions before selectors. Equal positions use the lower selector. Use the selected position and the full message in the signing equation. Record the chosen pair, `F`, the compressed signature components and the resulting bitmap. For an admitted successful signing request, compare one exact share from the seeded signer and one accepted certificate from the independent aggregation.

```text
PXS1 = "PXS1" || ppid[32] || u16(member) || S1[48] || S2[96] || u8(omega)
PXC1 = "PXC1" || ppid[32] || u16(n) || u16(member)[n] || S1[48] || S2[96] || u8(omega)
```

A share is 183 bytes. A certificate is `183+2n` bytes for `1<=n<=1024`. The share's point offsets are 38 and 86. In a certificate add `2n` to each offset. The selector is the final byte and must be less than `k`. The magic includes the version. Mode and epoch are bound through `ppid` and the externally supplied context. There is no separate mode or epoch field in these records.

| ID | Cases | Fixtures and expected results |
|---|---:|---|
| T3.01 | 4 | Sign and burn a message-mode tag. Independently sign each of two different payloads at the same mode 1 slot from separate fresh copies of the same test state. The two copies use the same Bloom positions and different H3 outputs. Finally sign a distinct live message-mode tag after a successful burn. Pin shares and state changes. |
| T3.02 | 5 | Inject `[0]` at k=1, `[31,30,...,16]` at k=16, `[9,3,3,20]`, the same four positions with bit 3 set, and `[3,9,10,11]`. Expect `(0,0)`, `(16,15)`, `(3,1)`, `(9,0)` and `(3,0)`. Compare pair order as `(position,selector)`. |
| T3.03 | 6 | Retry a punctured tag. Try a new fully covered tag at a reachable state below capacity. Exercise Check with an all-ones test bitmap. Try an unmarked tag at the burn cap. Retry another payload after a same-slot burn. Submit an over-ceiling bitmap at state admission. Require refusal without signature. Expect `PXP_PUNCTURED` for covered live-context requests, `PXP_LIMIT` for the live tag at the cap, and state-admission rejection for the impossible bitmap. |
| T3.04 | 4 | Verify under a different network, mode or epoch, then replay with only the payload changed. Use admitted contexts for the first three cases and correct framing for the fourth. Expect invalid. |
| T3.05 | 14 | Apply seven mutations to each record kind. Change its first magic byte to `00`, change its version digit to 2, append `00`, truncate to 35 bytes, remove the last byte, set the selector to `k`, or set it to 255. Expect `PXP_INVALID`. |
| T3.06 | 5 | Use certificate count 0, count 1025, count inconsistent with length, out-of-roster index, or a non-increasing index list. Expect `PXP_INVALID` before a pairing verdict. |
| T3.07 | 6 | Submit distinct individually valid shares with different selectors for different positions. Repeat with different selectors for the same position. Then submit a share from another mode, a share from another epoch, a duplicate member index and a share with a false pairing equation. SigAgg rejects all six. |
| T3.08 | 3 | Compare certificate identity for two valid signature encodings of the same statement and selection. Check a different roster cannot contribute weight to the old statement. Check a different valid subset has its own canonical selection and weight. |

For the below-capacity false positive, use `k=1` and burn message ordinal 0. Use the first unseen message that maps to the same position. Keep the all-ones bitmap at the primitive boundary. It exceeds the production occupancy ceiling.

Also find real hash transcripts that select `omega=0` and `omega=k-1` with `k=16`. Use the lowest message ordinal for each outcome. Replay those transcripts through Sign in the endpoint cases for T3.02. Compare the share's own selector byte.

For PoS, pin both the sign outcome and readiness. When the local burn remains open, the phase can reject a conflicting request as `PXP_NOT_READY`. At the tag check, the outcome is `PXP_PUNCTURED`. In either phase, the second payload cannot produce a signature or change the anchored generation. Record the actual boundary under test.

## 5. Tier 4 — Pairing verification and worker parity

For every admitted equation, the reference computes the three pairing terms and applies final exponentiation independently. Compare point admission separately from equation evaluation. A bit flip can fail either stage. Use an independently checked fixture for each expectation. Require actual group admission before labeling an input as a false pairing equation.

Use the complementary cancellation negative control at the test-only equation boundary. The two synthetic equations `bad_A` and `bad_B` have residuals `R` and `R^-1` in GT for a fixed `R != 1`. Derive `R` from a standard-generator pairing in the reference. Validate both residues independently. The product-only test mutant observes identity across both equations. The authoritative verifier returns `[1,1]`. Keep the control in the isolated equation harness.

The optional randomized routine accepts caller-supplied nonzero 128-bit weights. Encode each corpus weight as 16 big-endian bytes. Convert those bytes to the routine's ABI representation at the adapter boundary. In the synthetic cancellation control, numeric weights 1 and 2 make the weighted equation fail. The fallback must return both invalid verdicts. Equal weights are a test-only control for the screen. A passing screen is statistical evidence. Exact verdicts and policy decisions use independent equations. [Batch API contract](../libs/pixelspp_ffi/csrc/pixelspp_pub.h)

Use verdict byte `00` for valid and `01` for invalid. Keep ordinary certificate invalidity separate from a terminal pool error. A successful batch returns the first invalid index or `0xffffffff` and the digest below. A terminal error returns no committed verdicts, index or digest. Require all affected PIDs reaped before observing a terminal completion.

```text
batchDigest = SHA256("PXP-BATCH-v1" || u32(n) ||
                     verdictBytes || u32(firstInvalid))
```

| Batch verdict bytes | First invalid | Known digest |
|---|---:|---|
| `00` | `0xffffffff` | `d064d791d062c42e7f9b3369d8c8bfefe4c3beff7ae9ff5165c90c6c155821db` |
| `00010100` | 1 | `270b10cd65f2ea51640fa4097e070feb4efa83ebc7006df253fe857048e7dbdb` |
| `01` | 0 | `9bd4c18a85d4c6ad004a9e74935ac61223a7dd480666f484fc5bd2739015bb6c` |
| 4096 bytes, `01` exactly when `i mod 257 = 3` | 3 | `152e4e6120fe53a789e3bd64c6efa2cc115289d4d7a2410906174c11722b2bfe` |

For the 4096-job input, repeat one frozen valid job and one frozen invalid job according to the verdict pattern. Use a socket-pressure setting that forces short reads and writes. Record the setting. Drive pressure by bounded buffers and controlled progress. Leave verdict ordering independent of scheduling. Run a second batch on the same pool to check epoch isolation.

| ID | Cases | Fixtures and expected results |
|---|---:|---|
| T4.01 | 4 | One accepted certificate, then independent single-bit flips in S1, S2 and the selector. Freeze bit offsets with a reference rejection. Record the rejecting validation phase. |
| T4.02 | 4 | Replace S1 with a distinct canonical subgroup point. Replace S2 with a distinct canonical subgroup point. Use an in-range selector naming a different position. Use an in-range alias selector naming the same position. Freeze the first three with false equations and the last with a true equation. |
| T4.03 | 3 | Run the two complementary equations through the product-only mutant and the exact verifier. Insert an independent valid equation between them. Then run the equal-weight screen control followed by exact adjudication. Both invalid positions remain invalid in all exact outputs. |
| T4.04 | 4 | Check the auxiliary randomized path with all valid equations, distinct test weights on the complementary controls, an input that fails point admission, and a zero-weight boundary at the weight validator. Check independent fallback for a failed weighted equation or a failed precheck. Reject zero weights at input admission. |
| T4.05 | 4 | Replay the four verdict transcripts in the preceding table. Compare verdict bytes, first invalid index and exact digest. |
| T4.06 | 16 | Run one vector for each W from 1 through 16. For each W run the mixed and 4096-job batches. Force out-of-order replies and socket backpressure. Compare the complete output against serial execution. |
| T4.07 | 13 | Inject a complete stale reply, future reply, duplicate completion, wrong worker, out-of-range slot, invalid verdict byte, wrong magic, truncated reply, oversized request frame, deadline, cancellation, worker death, and a component-length mismatch. Ignore the stale reply. Reject every remaining failing batch as a whole and confirm quiescence. |
| T4.08 | 6 | Test N=0, N=4097, W=0, W=17, wrong executable hash, and a test worker linked to a forbidden signing symbol. Require admission or binary audit failure before job dispatch. |

For IPC fixtures, use `PXMR || u32(bodyLen) || u64(batchId) || u32(slotIndex) || body`. Write parameter, roster, message and certificate fields as `u32(len) || bytes`. Use `PXMS || u64(batchId) || u32(slotIndex) || u8(verdict)` for replies. Preserve the 2 MiB request body cap. Make each mutation independent so it exercises one rejection path.

Pin API-specific outcomes for cancellation, deadline, process loss and malformed protocol. The C coordinator reports `PXMT_ERR_CANCELLED`, `PXMT_ERR_TIMEOUT`, `PXMT_ERR_WORKER_DEAD` and `PXMT_ERR_PROTOCOL` for those respective conditions. Classify an incomplete reply followed by EOF as worker loss unless a malformed frame was already decoded. Test worker-protocol parsing separately from an invalid job submitted through the caller API.

## 6. Tier 5 — Custody, recovery and cross-cell integration

Cell 3 names crash barriers from snapshot write through publication. Its tests name retained snapshots, unavailable providers, failed self-verification, exclusive writers, retirement and history reconciliation. Its receipt records a test-only erasure provider. Injected provider outcomes exercise the host protocol. Provider persistence, session-loss fencing and irreversible key destruction require separate qualification. [Custody tests](../libs/pixelspp_custody/custody_crash_wbtest.mbt) [Cell 3 receipt](../receipts/cell3-custody-receipt.json)

The full integration fixture uses Core admission and framing, real curve operations through the native signing ABI, actual `wal.v3` and `.anchor` files, and the real worker executable. Pass the share through public aggregation and verification. Restart the custody process with the same authenticated history and provider namespace. Keep the test-only provider and the qualified provider as separate executions with distinct evidence.

### Known answers and the logical transcript

For deterministic storage KATs, bind an isolated fixture provider to the seed. Derive a stage key as `SHA256("PXP-KAT-SEAL-v1" || IKM(f) || u64(generation) || u32(stageAttempt))`. Start each stage-attempt counter at zero and increment it on restaging the same generation. Use the design's AES-256-GCM-SIV, nonce, associated data and canonical plaintext triple. Generate the expected sealed record with an independent RFC 8452 implementation.

Use frozen attestation bytes from the test provider or a deterministic fixture attestation signature. If signing fixture attestations, use Ed25519 with seed `D("ATTEST",0,0,0)` and sign the canonical anchor prefix. Configure the corresponding fixture verification key. For live provider qualification, verify its native attestations and observe logical transitions. Compare exact snapshot and anchor byte digests only when the entire representation is deterministic. Never export live generation keys or plaintext.

At each trace step, record the provider generation, anchor digest, bitmap bytes, finalized cursor, local-burn flag, signature publication flag and unseal result. Use a stable error class. Exclude temporary filenames, PIDs, clocks, raw pointers and unseeded ciphertext from cross-runtime digests. Link the actual on-disk evidence separately. Assert `SHA256(snapshot_bytes)` matches its authenticated digest even when ciphertext is random.

The generation transition depends on provider commit. A cut before commit retains the previous generation if it can be authenticated. No interrupted candidate is returned. A cut after commit retains the new generation and burned positions. Recovery completes missing local bookkeeping from the exact anchored snapshot. A restored older disk image with no current snapshot stays fenced.

| ID | Cases | Fixtures and expected results |
|---|---:|---|
| T5.01 | 8 | Check one published AES-256-GCM-SIV primitive vector, one seeded sealed slot, a changed AAD, a changed ciphertext, a changed tag, a wrong provider generation, canonical snapshot/WAL/anchor records, and invalid live-record order or count. Expect exact bytes for deterministic positives and rejection of every mutation. |
| T5.02 | 12 | Cut or inject failure before snapshot write, during snapshot write, at snapshot fsync, at snapshot rename, at snapshot directory fsync, after snapshot completion before WAL, at WAL creation directory fsync, at WAL write, at a WAL short write, at WAL fsync, during ambiguous WAL cleanup, and after durable WAL intent before provider commit. Expect the old generation, stale staging denial and no publication. |
| T5.03 | 8 | Cut before anchor write, at anchor write, at anchor fsync, at anchor rename, at anchor directory fsync, before erasure or on wipe failure, after wipe before return, and after return. Start these cases after confirmed provider commit. Expect the new generation and no recovered signature. Only the after-return trace has a prior observed publication. |
| T5.04 | 5 | Drop the provider reply after commit and confirm the new anchor. Drop the reply with no commit and confirm the old anchor. Make the first read unavailable and later resolve each of those outcomes. Return a divergent anchor on read. An unresolved or divergent outcome fences. No candidate escapes before a confirmed commit and local wipe. |
| T5.05 | 6 | Restore an older volume without the current snapshot. Replace only the local anchor while retaining the current snapshot. Replay an old WAL beside current state. Request unseal of a retained old record. Corrupt the current snapshot. Present a provider generation below the local anchor. Recover exact current state or fence. Old records never recover erased components. |
| T5.06 | 5 | Restart after a successful mode 1 signature and retry another payload in the open slot. Restart after a committed burn with a lost result and repeat the conflict. Restart a non-signer after applying finalized closure. Replay the same authenticated closure. Present a conflicting closure or a missing prefix. Refuse the conflicting payload, treat exact replay as a no-op and fence conflicting or incomplete history. |
| T5.07 | 5 | Retire an active epoch, restart across retirement commit, activate a successor with a higher generation and fresh roster keys, request signing through the retired epoch, and verify its historic certificate under the old authenticated context. Require irreversible old-key denial, disjoint schedules and historical verification. |
| T5.08 | 5 | Run one `ell` case for each row in the memlock table. Apply its production or layout-only status and its budget boundary checks. |
| T5.09 | 8 | Inject mapping or protection failure, partial lock failure, DONTFORK advice failure, DONTDUMP advice failure, a lower guard read, an upper guard read, a live-child read and a punctured-stride readback. Require fail-closed cleanup, guard and canary `SIGSEGV`, a live parent sentinel and zeroized slots and scratch. |
| T5.10 | 4 | Run the complete native chain in message mode and slot-tag mode. Publish a mode 1 certificate, crash after committing a later burn and restart. Verify the earlier certificate and assert that the interrupted candidate left no output. Run authenticated reset and retained-volume restore against a qualified provider. Require independent serial and worker verdicts and the specified custody fences. |
| T5.11 | 5 | Corrupt a volatile signing candidate before stored-key self-verification. Race two writers for the same tag. Lose the lease before commit. Inspect persistent writes for raw slot or unpublished candidate bytes. Use a duplicate stage slot index. Require a fence or rejection at each failing boundary and at most one publication. |

### Memlock limits

Compute `B = round_up(576*ell,P) + round_up(scratch,P) + round_up(stack,P) + V`. Here `P` is host page size and `V` is existing process lock usage in bytes. Use checked multiplication, addition and rounding. Guard pages consume address space. Count only locked interior pages in `B`.

The table uses `P=4096`, 8192 bytes of scratch, a 1 MiB stack and `V=0`. Recompute for the actual host or a larger admitted scratch region. Test the layout arithmetic with a synthetic prior lock charge. Use production allocation only for admitted profile sizes.

| `ell` | Bytes before rounding | Rounded slot bytes | Baseline `B` | Profile status |
|---:|---:|---:|---:|---|
| 480 | 276480 | 278528 | 1335296 | Admitted |
| 4096 | 2359296 | 2359296 | 3416064 | Layout-only vector |
| 11982 | 6901632 | 6901760 | 7958528 | Layout-only vector |
| 14380 | 8282880 | 8286208 | 9342976 | Admitted |
| 76704 | 44181504 | 44183552 | 45240320 | Admitted |

For each admitted size, set the soft limit in an isolated unprivileged harness to `B-1`, `B` and `B+P`. Require preflight refusal at `B-1`. Check successful lock admission at or above `B` when the real environment grants the budget. Independently inject `mlock` failure above the threshold. Require `PXP_RESOURCE`, no usable handle, no secret load and no retained partial mapping or lock. Test hard-limit and privilege constraints as host capabilities.

For 4096 and 11982, check the arithmetic through the geometry reference and require rejection by public parameter admission. Do not activate custody with these values. Record an unavailable kernel or provider capability as `unsupported` in the execution receipt.

## 7. JSON vector schema and CI

Use one manifest per corpus version. Store bytes in lowercase hex. Preserve leading zeroes. Use JSON numbers for IDs and bounded counts. Encode wire-width integers in hex inside inputs, including U64 values. Treat generated fixture parameters, mutations and injection scripts as explicit inputs. A referenced fixture ID must resolve to frozen inputs by content hash.

Each operation declares the order and meaning of its output fields. Store the ordered outputs in `expectedOutputs`. Leave the array empty when no output is allowed. If a negative has an unchanged-state assertion, include the expected post-state observation. Recompute the digest from the observed status and outputs. A successful digest comparison also requires every declared side-effect assertion to pass.

```text
expectedDigest = hex(SHA256(
    "PXP-KAT-OUT-v1" || u32(tcId) ||
    u16(len(status)) || status || u16(output_count) ||
    concat(u16(len(name)) || name || u32(len(bytes)) || bytes)))
```

Use `PXP_*` and `PXMT_*` for exact ABI outcomes. Use `KAT_OK` or `KAT_REJECT` for a primitive or harness with no public status enum. Map language wrappers to that operation's defined status before hashing. Use the wire verdict bytes for successful batch outputs, including rejected certificates. Keep receipt outcomes independent of vector expectations.

```json
{
  "type": "object",
  "required": ["schema", "fixtureSeed", "tests"],
  "additionalProperties": false,
  "properties": {
    "schema": { "const": "pixelspp-kat-v1" },
    "fixtureSeed": { "type": "string", "pattern": "^[0-9a-f]{64}$" },
    "tests": {
      "type": "array",
      "minItems": 1,
      "items": {
        "type": "object",
        "additionalProperties": false,
        "required": [
          "tcId", "fixtureId", "operation", "comment", "flags", "inputs",
          "expectedStatus", "expectedOutputs", "expectedDigest"
        ],
        "properties": {
          "tcId": { "type": "integer", "minimum": 1, "maximum": 4294967295 },
          "fixtureId": { "type": "integer", "minimum": 1, "maximum": 4294967295 },
          "operation": { "type": "string", "pattern": "^[a-z][a-z0-9-]*$" },
          "comment": { "type": "string", "minLength": 1 },
          "flags": {
            "type": "array",
            "uniqueItems": true,
            "items": { "type": "string", "pattern": "^[a-z][a-z0-9-]*$" }
          },
          "inputs": { "type": "object" },
          "expectedStatus": {
            "enum": [
              "KAT_OK", "KAT_REJECT", "PXP_OK", "PXP_INVALID", "PXP_PUNCTURED",
              "PXP_LIMIT", "PXP_NOT_READY", "PXP_POLICY", "PXP_RESOURCE",
              "PXP_ENTROPY", "PXP_STORAGE", "PXP_FENCED", "PXP_CRYPTO_FAULT",
              "PXP_HASH_FAILURE", "PXMT_OK", "PXMT_ERR_INVALID_ARG",
              "PXMT_ERR_BAD_BIN_PATH", "PXMT_ERR_BAD_BIN_HASH", "PXMT_ERR_SIGCHLD_POLICY",
              "PXMT_ERR_SPAWN", "PXMT_ERR_POOL_CLOSED", "PXMT_ERR_BAD_BATCH_SIZE",
              "PXMT_ERR_BATCH_ID_EXHAUSTED", "PXMT_ERR_BAD_JOB_LEN", "PXMT_ERR_TIMEOUT",
              "PXMT_ERR_CANCELLED", "PXMT_ERR_WORKER_DEAD", "PXMT_ERR_PROTOCOL",
              "PXMT_ERR_IO", "PXMT_ERR_OOM"
            ]
          },
          "expectedOutputs": {
            "type": "array",
            "maxItems": 65535,
            "items": {
              "type": "object",
              "required": ["name", "hex"],
              "additionalProperties": false,
              "properties": {
                "name": { "type": "string", "pattern": "^[a-z][a-z0-9-]*$" },
                "hex": { "type": "string", "pattern": "^(?:[0-9a-f]{2})*$" }
              }
            }
          },
          "expectedDigest": { "type": "string", "pattern": "^[0-9a-f]{64}$" }
        }
      }
    }
  }
}
```

Reject duplicate `tcId` values, duplicate output names, unknown operation names and unknown flags. Define input types for each operation in its fixture manifest. Enforce output field lengths before hashing. Sort the manifest by increasing `tcId`. Freeze the emitted UTF-8 bytes and their SHA-256. Pin generator and oracle identifiers, corpus hash and adapter revision in the execution receipt.

Example Tier 1 vector using the fixed H1 bootstrap answer.

```json
{
  "tcId": 10101,
  "fixtureId": 10101,
  "operation": "h1-xmd",
  "comment": "Position zero in the bootstrap fixture.",
  "flags": ["known-answer", "domain-separation"],
  "inputs": {
    "inputHex": "1f1645cc22eada0092db7758850299c5386d8b2989801341e267459ab96b287100000000",
    "dstAscii": "PXP-V1-H1-BLS12381FR-XMD:SHA-256",
    "outLen": 48
  },
  "expectedStatus": "KAT_OK",
  "expectedOutputs": [
    { "name": "expanded", "hex": "4c42839a5051a3ce95d4585af8c5bf1d4087a6c96792823b0a0deecf12420c977e9d2d9e720ab05303a0230c793db3ad" },
    { "name": "scalar", "hex": "5e172d2db22160ae97de4067bada5247ff6c394f0190c9419d9042d9a8e3bec0" }
  ],
  "expectedDigest": "139d340525e0a2b320ce3a4268e62872d3daf427f2353c0bc9cb8766b93eb961"
}
```

### Existing suite coverage

| Suite | Coverage visible in test names and labels | Corpus addition |
|---|---|---|
| Core | Parameter bounds, independent Bloom hashes, slot tags, strict codecs, history admission and public codec parity. | Frozen intermediate bytes, threshold draws, selector tie cases and a shared corpus across implementations. [Core tests](../libs/pixelspp_core/pixelspp_core_test.mbt) |
| Native C11 | Scalar reduction, Setup, multisignatures, batch verification, group admission, fault fencing and guarded arenas. | Reference-derived key and proof answers, per-field malformed fixtures, exact signature and certificate bytes and normalized state evidence. [Native C11 tests](../libs/pixelspp_ffi/csrc/test_pixelspp.c) |
| Worker pool | Independent pairing, cancellation control, W=1–16 parity, failure handling and maximum-batch pressure at W=1 and W=12. | Frozen mixed batch digests and a 4096-job pressure case at every W. [Worker tests](../libs/pixelspp_mt/csrc/test_pxmt_suite.c) |

### Recommended CI matrix

| Priority | Target | Gate |
|---|---|---|
| 1 | MoonBit native, wasm-gc, wasm and JS, plus C11 and Rust reference adapters | Replay pure hash, field, Bloom, bitmap and wire vectors. Require byte-for-byte parity and exact rejection classes. |
| 2 | Native Linux x86_64 and aarch64 | Run all public curve, signing, aggregation and independent pairing KATs. Cross-verify one implementation's frozen shares and certificates with each independent verifier. |
| 3 | Native process pool on both architectures | Run every worker count, failure injection and the 4096-job pressure batch. Require exact serial digest, no partial result and confirmed process reaping. |
| 4 | Native POSIX custody with fixture provider | Run the full crash matrix and process restarts with real curve and worker paths. Run isolated memlock and fork canaries. |
| 5 | Qualified provider and release configuration | Repeat the end-to-end traces with real provider resets, lost replies and old-key denial. Bind results to exact provider and host configuration. |

Start with Tiers 1 and 2. Freeze their outputs before generating dependent shares and certificates. Add Tier 3 before freezing Tier 4 batch inputs. Use those same public certificates in Tier 5. Independent test-only implementations may run public curve arithmetic in non-native runtimes. Production managed-runtime signing and native process controls have execution status `unsupported` there.

Add applicable standard RFC vectors and single-fault mutants. Include negative controls for removed subgroup checks, skipped commit, skipped rollback comparison, aggregate-only pairing, stale replies and missing wipe. Record the observed receipt status with the Selûne Section 8 vocabulary. Passing vectors are L0 empirical evidence. They supply inputs to the separate model, proof and provider-qualification gates. [Assurance contract](../openspec/changes/selune-pixelspp/specs/assurance/spec.md)

| Tier | Categories | Recommended vectors |
|---|---:|---:|
| 1. Primitives and encodings | 10 | 70 |
| 2. Keys and registration | 7 | 26 |
| 3. Signing, puncture and wire | 8 | 47 |
| 4. Pairing and worker parity | 8 | 54 |
| 5. Custody and integration | 11 | 71 |
| Total | 44 | 268 |
