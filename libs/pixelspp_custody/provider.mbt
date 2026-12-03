// External irreversible-erasure ProviderAdapter trait, caller-pinned provider
// qualification & verification-key configuration (`M-06`), opaque lease/staging
// handles, and zero-Bytes-residue SlotArenaHandle / SlotCryptoExecutor contract
// (`C-01`, `F-01`, `F-02`, PXP-012..014, PXP-030, PXP-031, PXP-033).

///|
/// Explicit production qualification record required before native signing may
/// be enabled on a production erasure provider (tasks.md Sec 3, PXP-031).
/// Every required safety property must be explicitly qualified and bound to a
/// non-zero pinned verification key and qualification receipt digest.
#derive(Debug, Eq)
pub(all) struct ProductionQualification {
  provider_id : String
  pinned_vk : Bytes32
  attests_persistent_key_destruction : Bool
  attests_reset_safety : Bool
  attests_session_loss_fencing : Bool
  attests_exclusive_ownership : Bool
  qualification_receipt_digest : Bytes32
}

///|
pub fn ProductionQualification::is_qualified(
  self : ProductionQualification,
) -> Bool {
  self.provider_id.length() > 0 &&
  !self.pinned_vk.is_zero() &&
  !self.qualification_receipt_digest.is_zero() &&
  self.attests_persistent_key_destruction &&
  self.attests_reset_safety &&
  self.attests_session_loss_fencing &&
  self.attests_exclusive_ownership
}

///|
/// Explicit separation between production-qualified erasure providers and
/// test-only simulated providers. Production admission APIs refuse `TestOnly`
/// and any unqualified `Production` provider fail-closed.
#derive(Debug, Eq)
pub(all) enum ProviderTier {
  Production(ProductionQualification)
  TestOnly(String)
}

///|
/// Validates whether `tier` satisfies the production qualification gate.
pub fn ProviderTier::check_production_gate(
  self : ProviderTier,
) -> Result[ProductionQualification, CustodyStatus] {
  match self {
    Production(q) => if q.is_qualified() { Ok(q) } else { Err(Policy) }
    TestOnly(_) => Err(Policy)
  }
}

///|
/// Caller-pinned provider trust configuration supplied OUTSIDE the provider
/// adapter object (`M-06`, PXP-031).
///
/// The controller refuses any provider whose self-reported tier or pinned
/// verification key disagrees with this caller-supplied configuration, and
/// optionally invokes an independent external attestation verifier callback
/// bound to `pinned_vk` outside the provider object.
pub struct ProviderPinConfig {
  priv tier : ProviderTier
  priv pinned_vk : Bytes32
  priv external_verifier : ((Bytes32, Bytes, Bytes) -> Bool)?
}

///|
/// Constructs a caller-pinned provider configuration with tier and pinned VK.
pub fn ProviderPinConfig::new(
  tier : ProviderTier,
  pinned_vk : Bytes32,
) -> ProviderPinConfig {
  { tier, pinned_vk, external_verifier: None }
}

///|
/// Constructs a caller-pinned provider configuration with an independent
/// external attestation verifier `(pinned_vk, anchor_prefix_120, attestation) -> Bool`
/// executed outside the provider object.
pub fn ProviderPinConfig::with_verifier(
  tier : ProviderTier,
  pinned_vk : Bytes32,
  verifier : (Bytes32, Bytes, Bytes) -> Bool,
) -> ProviderPinConfig {
  { tier, pinned_vk, external_verifier: Some(verifier) }
}

///|
/// Validates that this caller-pinned configuration satisfies the production
/// qualification gate and binds consistently to `pinned_vk`.
pub fn ProviderPinConfig::check_production_gate(
  self : ProviderPinConfig,
) -> Result[ProductionQualification, CustodyStatus] {
  match self.tier.check_production_gate() {
    Err(e) => Err(e)
    Ok(q) =>
      if self.pinned_vk.is_zero() || !q.pinned_vk.ct_eq(self.pinned_vk) {
        Err(Policy)
      } else {
        Ok(q)
      }
  }
}

///|
pub fn ProviderPinConfig::tier(self : ProviderPinConfig) -> ProviderTier {
  self.tier
}

///|
pub fn ProviderPinConfig::pinned_vk(self : ProviderPinConfig) -> Bytes32 {
  self.pinned_vk
}

///|
fn ProviderPinConfig::verify_external(
  self : ProviderPinConfig,
  anchor_prefix : Bytes,
  attestation : Bytes,
) -> Bool {
  match self.external_verifier {
    None => true
    Some(v) => v(self.pinned_vk, anchor_prefix, attestation)
  }
}

///|
/// Opaque exclusive provider lease handle. Fields are private; callers cannot
/// forge, mutate, or extract secret keys across trust boundaries.
pub struct ProviderLease {
  priv lease_id : UInt64
  priv identity : Bytes32
  priv session_epoch : UInt64
}

///|
/// Constructor for ProviderAdapter implementations to issue a lease bound to `identity`.
pub fn ProviderLease::issue(
  lease_id : UInt64,
  identity : Bytes32,
  session_epoch : UInt64,
) -> ProviderLease {
  { lease_id, identity, session_epoch }
}

///|
pub fn ProviderLease::lease_id(self : ProviderLease) -> UInt64 {
  self.lease_id
}

///|
pub fn ProviderLease::identity(self : ProviderLease) -> Bytes32 {
  self.identity
}

///|
pub fn ProviderLease::session_epoch(self : ProviderLease) -> UInt64 {
  self.session_epoch
}

///|
/// Opaque single-transaction staging handle holding a fresh uncommitted
/// generation key inside the provider. Staging handles NEVER allow unseal.
pub struct ProviderStagingHandle {
  priv staging_id : UInt64
  priv lease_id : UInt64
  priv identity : Bytes32
  priv generation : UInt64
  priv epoch : UInt64
}

///|
pub fn ProviderStagingHandle::issue(
  staging_id : UInt64,
  lease_id : UInt64,
  identity : Bytes32,
  generation : UInt64,
  epoch : UInt64,
) -> ProviderStagingHandle {
  { staging_id, lease_id, identity, generation, epoch }
}

///|
pub fn ProviderStagingHandle::staging_id(self : ProviderStagingHandle) -> UInt64 {
  self.staging_id
}

///|
pub fn ProviderStagingHandle::lease_id(self : ProviderStagingHandle) -> UInt64 {
  self.lease_id
}

///|
pub fn ProviderStagingHandle::identity(self : ProviderStagingHandle) -> Bytes32 {
  self.identity
}

///|
pub fn ProviderStagingHandle::generation(self : ProviderStagingHandle) -> UInt64 {
  self.generation
}

///|
pub fn ProviderStagingHandle::epoch(self : ProviderStagingHandle) -> UInt64 {
  self.epoch
}

///|
/// Opaque handle to an executor-managed guarded slot arena (`C-01`, `F-01`).
///
/// In production, this handle binds directly to the native C11 `mlock` /
/// `PROT_NONE` / `MADV_DONTFORK` guarded arena inside `libpixelspp_custody.a`;
/// live 192-byte secret slot triples never reside on the managed MoonBit heap
/// and are never converted to immutable `Bytes`.
#derive(Debug, Eq)
pub struct SlotArenaHandle {
  priv arena_id : UInt64
  priv ppid : Bytes32
  priv ell : UInt32
}

///|
pub fn SlotArenaHandle::new(
  arena_id : UInt64,
  ppid : Bytes32,
  ell : UInt32,
) -> SlotArenaHandle {
  { arena_id, ppid, ell }
}

///|
pub fn SlotArenaHandle::arena_id(self : SlotArenaHandle) -> UInt64 {
  self.arena_id
}

///|
pub fn SlotArenaHandle::ppid(self : SlotArenaHandle) -> Bytes32 {
  self.ppid
}

///|
pub fn SlotArenaHandle::ell(self : SlotArenaHandle) -> UInt32 {
  self.ell
}

///|
/// Opaque 192-byte transient slot transfer buffer used strictly across the
/// `SlotCryptoExecutor` <-> `ProviderAdapter` seal/unseal boundary (`C-01`).
///
/// Backed by a private mutable buffer wiped with `explicit_bzero` + volatile
/// readback (`pxp_posix_wipe_bytes`); never exposes `FixedArray[Byte]` in
/// `pkg.generated.mbti` and never creates immutable `Bytes` secret copies.
pub struct VolatileSlotBuf {
  priv buf : FixedArray[Byte]
}

///|
pub fn VolatileSlotBuf::alloc() -> VolatileSlotBuf {
  { buf: FixedArray::make(pxp_slot_plaintext_len, b'\x00') }
}

///|
pub fn VolatileSlotBuf::length(self : VolatileSlotBuf) -> Int {
  self.buf.length()
}

///|
pub fn VolatileSlotBuf::byte_at(self : VolatileSlotBuf, idx : Int) -> Byte {
  self.buf[idx]
}

///|
pub fn VolatileSlotBuf::set_byte(
  self : VolatileSlotBuf,
  idx : Int,
  value : Byte,
) -> Unit {
  self.buf[idx] = value
}

///|
pub fn VolatileSlotBuf::wipe_verified(self : VolatileSlotBuf) -> Bool {
  wipe_fixed_bytes_verified(self.buf)
}

///|
/// Opaque 183-byte transient volatile candidate share buffer (`C-01`, PXP-014).
///
/// Candidate shares stay inside this private mutable buffer during signing and
/// PXP-030 self-verification; an immutable `Bytes` share is constructed ONLY at
/// Step 5 after durable puncture and slot zeroization succeed.
pub struct VolatileShareBuf {
  priv buf : FixedArray[Byte]
}

///|
pub fn VolatileShareBuf::alloc() -> VolatileShareBuf {
  { buf: FixedArray::make(pxp_share_wire_len, b'\x00') }
}

///|
pub fn VolatileShareBuf::length(self : VolatileShareBuf) -> Int {
  self.buf.length()
}

///|
pub fn VolatileShareBuf::byte_at(self : VolatileShareBuf, idx : Int) -> Byte {
  self.buf[idx]
}

///|
pub fn VolatileShareBuf::set_byte(
  self : VolatileShareBuf,
  idx : Int,
  value : Byte,
) -> Unit {
  self.buf[idx] = value
}

///|
pub fn VolatileShareBuf::wipe_verified(self : VolatileShareBuf) -> Bool {
  wipe_fixed_bytes_verified(self.buf)
}

///|
/// Typed error surface returned by an external irreversible-erasure provider.
#derive(Debug, Eq)
pub(all) enum ProviderError {
  Unavailable
  LeaseConflict
  LeaseLost
  AmbiguousReply
  CasMismatch
  OldKeyDestroyed
  DuplicateSealIndex
  GenerationOverflow
  AuthFailed
  InvalidRequest
  RetiredIdentity
}

///|
/// Native external irreversible-erasure provider contract (design.md lines 185-196).
///
/// Trust boundary (PXP-031):
/// - Exclusive single writer lease per `identity`
/// - Fresh non-exportable 256-bit generation key per `stage`
/// - Staging endpoint refuses unseal and accepts each live index at most once
/// - `seal` / `unseal` exchange slot plaintext strictly through opaque wiped
///   `VolatileSlotBuf` (zero immutable `Bytes` secret allocations)
/// - Atomic monotonic CAS `commit` / `retire` revoking all recovery paths to
///   the previous generation key in the same durable operation
/// - Replay-resistant authenticated `read` resolving ambiguous replies
/// - Verifiable durable commit attestation over the exact 120-byte PXPA prefix
///   bound to the caller-pinned verification key
pub trait ProviderAdapter {
  tier(Self) -> ProviderTier
  pinned_verification_key(Self) -> Bytes32
  verify_attestation(Self, Bytes32, Bytes, Bytes) -> Bool
  acquire(Self, Bytes32) -> Result[(ProviderLease, AnchorRecord?), ProviderError]
  release(Self, ProviderLease) -> Unit
  stage(Self, ProviderLease, UInt64, UInt64) -> Result[
    ProviderStagingHandle,
    ProviderError,
  ]
  abort_stage(Self, ProviderLease, ProviderStagingHandle) -> Unit
  seal(Self, ProviderStagingHandle, UInt32, Bytes, VolatileSlotBuf) -> Result[
    (Bytes, Bytes),
    ProviderError,
  ]
  unseal(
    Self,
    ProviderLease,
    AnchorRecord,
    UInt32,
    Bytes,
    Bytes,
    Bytes,
    VolatileSlotBuf,
  ) -> Result[Unit, ProviderError]
  commit(Self, ProviderLease, ProviderStagingHandle, Bytes32, Bytes) -> Result[
    AnchorRecord,
    ProviderError,
  ]
  read(Self, ProviderLease) -> Result[AnchorRecord?, ProviderError]
  retire(Self, ProviderLease, ProviderStagingHandle, Bytes32, Bytes) -> Result[
    AnchorRecord,
    ProviderError,
  ]
}

///|
/// Opaque slot-index boundary to the native BLS12-381 guarded-arena executor
/// (`libpixelspp_custody.a`, `C-01`, `F-01`, `F-02`).
///
/// Live 192-byte slot triples stay exclusively inside the executor's guarded
/// arena identified by `SlotArenaHandle` and are referenced strictly by slot
/// index during signing, registration checks, and puncture zeroization.
pub trait SlotCryptoExecutor {
  generate_epoch_arena(Self, EpochParams) -> Result[
    (RegistrationRecord, SlotArenaHandle),
    CustodyStatus,
  ]
  create_recovery_arena(Self, EpochParams) -> Result[
    SlotArenaHandle,
    CustodyStatus,
  ]
  load_slot_verified(
    Self,
    SlotArenaHandle,
    EpochParams,
    UInt32,
    VolatileSlotBuf,
  ) -> Result[Unit, CustodyStatus]
  export_slot_for_seal(
    Self,
    SlotArenaHandle,
    UInt32,
    VolatileSlotBuf,
  ) -> Result[Unit, CustodyStatus]
  registration_matches_arena(
    Self,
    SlotArenaHandle,
    EpochParams,
    RegistrationRecord,
    Array[UInt32],
  ) -> Bool
  sign_candidate(
    Self,
    SlotArenaHandle,
    EpochParams,
    Bytes32,
    UInt16,
    RegistrationRecord,
    UInt32,
    Byte,
    Bytes,
    VolatileShareBuf,
  ) -> Result[Unit, CustodyStatus]
  self_verify_candidate(
    Self,
    EpochParams,
    Bytes32,
    UInt16,
    RegistrationRecord,
    Bytes,
    VolatileShareBuf,
  ) -> Bool
  wipe_slot(Self, SlotArenaHandle, UInt32) -> Bool
  wipe_arena(Self, SlotArenaHandle) -> Bool
}
