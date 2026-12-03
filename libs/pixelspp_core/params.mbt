///|
/// Opaque validated Pixels++ v0.1 parameter profiles, Bloom/arena tiers,
/// checked arena geometry, and schedule overlap checks (`PXP-001`, `PXP-006`, `PXP-028`).

///|
pub const PARAMS_WIRE_LEN : Int = 126

///|
pub const ELL_SMALL : UInt = 480U

///|
pub const ELL_MEDIUM : UInt = 14380U

///|
pub const ELL_LARGE : UInt = 76704U

///|
pub const MIN_BLOOM_K : Int = 1

///|
pub const MAX_BLOOM_K : Int = 16

///|
pub const ARENA_SLOT_STRIDE : UInt64 = 576UL

///|
pub const ARENA_BLST_P2_SIZE : UInt64 = 288UL

///|
pub const ARENA_BLST_P1_SIZE : UInt64 = 144UL

///|
pub const ARENA_BLST_P1_AFFINE_SIZE : UInt64 = 96UL

///|
pub const ARENA_OFFSET_D0 : UInt64 = 0UL

///|
pub const ARENA_OFFSET_D1 : UInt64 = 288UL

///|
pub const ARENA_OFFSET_D2 : UInt64 = 432UL

///|
pub const ARENA_MIN_SCRATCH_BYTES : UInt64 = 8192UL

///|
pub const ARENA_CUSTODY_STACK_BYTES : UInt64 = 1048576UL

///|
/// Puncturing mode: `0` for message mode, `1` for PoS slot-tag mode.
#derive(Debug, Eq)
pub(all) enum Mode {
  Message
  SlotTag
}

///|
pub fn Mode::wire_byte(self : Mode) -> Int {
  match self {
    Message => 0
    SlotTag => 1
  }
}

///|
pub fn Mode::from_wire_byte(b : Int) -> Result[Mode, CoreError] {
  match b {
    0 => Ok(Message)
    1 => Ok(SlotTag)
    _ => Err(UnsupportedMode)
  }
}

///|
/// Supported Bloom filter sizes and guarded native arena tiers (`ell in {480, 14380, 76704}`).
#derive(Debug, Eq)
pub(all) enum ArenaTier {
  Small
  Medium
  Large
}

///|
pub fn ArenaTier::from_ell(ell : UInt) -> Result[ArenaTier, CoreError] {
  match ell {
    480U => Ok(Small)
    14380U => Ok(Medium)
    76704U => Ok(Large)
    _ => Err(UnsupportedEll)
  }
}

///|
pub fn ArenaTier::ell(self : ArenaTier) -> UInt {
  match self {
    Small => ELL_SMALL
    Medium => ELL_MEDIUM
    Large => ELL_LARGE
  }
}

///|
/// Exact bitmap byte length `ceil(ell / 8)`.
pub fn ArenaTier::bitmap_bytes(self : ArenaTier) -> Int {
  ((self.ell() + 7U) / 8U).reinterpret_as_int()
}

///|
/// Exact slot-triple byte count before page rounding (`ell * 576`).
pub fn ArenaTier::triple_bytes(self : ArenaTier) -> UInt64 {
  self.ell().to_uint64() * ARENA_SLOT_STRIDE
}

///|
/// Reference 96-byte-per-position G1 affine footprint (`ell * 96`).
pub fn ArenaTier::g1_affine_ref_bytes(self : ArenaTier) -> UInt64 {
  self.ell().to_uint64() * ARENA_BLST_P1_AFFINE_SIZE
}

///|
/// Checked guarded native arena memory geometry for a tier and host page size.
#derive(Debug, Eq)
pub struct ArenaGeometry {
  priv tier : ArenaTier
  priv page_size : UInt64
  priv slot_triple_bytes : UInt64
  priv slot_interior_bytes : UInt64
  priv scratch_interior_bytes : UInt64
  priv stack_interior_bytes : UInt64
  priv total_mlock_bytes : UInt64
  priv total_mmap_bytes : UInt64
}

///|
/// Compute checked page-rounded interior and guarded `mmap` budgets for `tier`.
/// Enforces `scratch_bytes >= 8192` and power-of-two `page_size >= 4096`.
pub fn ArenaGeometry::compute(
  tier : ArenaTier,
  page_size : UInt64,
  scratch_bytes : UInt64,
) -> Result[ArenaGeometry, CoreError] {
  if page_size < 4096UL || (page_size & (page_size - 1UL)) != 0UL {
    return Err(InvalidPageSize)
  }
  let eff_scratch = if scratch_bytes < ARENA_MIN_SCRATCH_BYTES {
    ARENA_MIN_SCRATCH_BYTES
  } else {
    scratch_bytes
  }
  let slot_triple_bytes = match
    checked_mul_u64(tier.ell().to_uint64(), ARENA_SLOT_STRIDE) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let slot_interior_bytes = match
    checked_round_up_page(slot_triple_bytes, page_size) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let scratch_interior_bytes = match
    checked_round_up_page(eff_scratch, page_size) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let stack_interior_bytes = match
    checked_round_up_page(ARENA_CUSTODY_STACK_BYTES, page_size) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let mlock_1 = match
    checked_add_u64(slot_interior_bytes, scratch_interior_bytes) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let total_mlock_bytes = match checked_add_u64(mlock_1, stack_interior_bytes) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  // Each of the 3 secret regions (slots, scratch, custody stack) has 2 PROT_NONE guard pages.
  let guard_bytes = match checked_mul_u64(page_size, 6UL) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let total_mmap_bytes = match checked_add_u64(total_mlock_bytes, guard_bytes) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  Ok({
    tier,
    page_size,
    slot_triple_bytes,
    slot_interior_bytes,
    scratch_interior_bytes,
    stack_interior_bytes,
    total_mlock_bytes,
    total_mmap_bytes,
  })
}

///|
pub fn ArenaGeometry::tier(self : ArenaGeometry) -> ArenaTier {
  self.tier
}

///|
pub fn ArenaGeometry::page_size(self : ArenaGeometry) -> UInt64 {
  self.page_size
}

///|
pub fn ArenaGeometry::slot_triple_bytes(self : ArenaGeometry) -> UInt64 {
  self.slot_triple_bytes
}

///|
pub fn ArenaGeometry::slot_interior_bytes(self : ArenaGeometry) -> UInt64 {
  self.slot_interior_bytes
}

///|
pub fn ArenaGeometry::scratch_interior_bytes(self : ArenaGeometry) -> UInt64 {
  self.scratch_interior_bytes
}

///|
pub fn ArenaGeometry::stack_interior_bytes(self : ArenaGeometry) -> UInt64 {
  self.stack_interior_bytes
}

///|
pub fn ArenaGeometry::total_mlock_bytes(self : ArenaGeometry) -> UInt64 {
  self.total_mlock_bytes
}

///|
pub fn ArenaGeometry::total_mmap_bytes(self : ArenaGeometry) -> UInt64 {
  self.total_mmap_bytes
}

///|
/// Opaque validated Pixels++ v0.1 parameter profile (`"PXP1"`, 126 bytes canonical).
#derive(Debug, Eq)
pub struct Params {
  priv mode : Mode
  priv network_id : Bytes32
  priv epoch : UInt64
  priv tier : ArenaTier
  priv ell : UInt
  priv k : Int
  priv capacity : UInt
  priv first_slot : UInt64
  priv last_slot : UInt64
  priv membership_digest : Bytes32
  priv beacon : Bytes32
  priv max_occupied_positions : UInt
  priv encoded : Bytes
  priv ppid : Bytes32
  priv salt : Bytes32
}

///|
/// Construct and validate an opaque `Params` profile using checked arithmetic.
pub fn Params::new(
  mode : Mode,
  network_id : Bytes32,
  epoch : UInt64,
  ell : UInt,
  k : Int,
  capacity : UInt,
  first_slot : UInt64,
  membership_digest : Bytes32,
  beacon : Bytes32,
) -> Result[Params, CoreError] {
  let tier = match ArenaTier::from_ell(ell) {
    Err(e) => return Err(e)
    Ok(t) => t
  }
  if k < MIN_BLOOM_K || k > MAX_BLOOM_K {
    return Err(InvalidK)
  }
  let k_u = k.reinterpret_as_uint()
  let two_k = match checked_mul_uint(2U, k_u) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let max_capacity = ell / two_k
  if capacity == 0U || capacity > max_capacity {
    return Err(InvalidCapacity)
  }
  let max_occupied_positions = match checked_mul_uint(k_u, capacity) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let last_slot = match mode {
    Message => {
      if first_slot != 0UL {
        return Err(InvalidFirstSlot)
      }
      0UL
    }
    SlotTag => {
      let span = (capacity - 1U).to_uint64()
      match checked_add_u64(first_slot, span) {
        Err(_) => return Err(ScheduleOverflow)
        Ok(end_slot) => end_slot
      }
    }
  }
  let w = ByteWriter::new(PARAMS_WIRE_LEN)
  w.write_ascii("PXP1")
  w.write_u8(mode.wire_byte())
  w.write_bytes(network_id.as_bytes())
  w.write_u64_be(epoch)
  w.write_u32_be(ell)
  w.write_u8(k)
  w.write_u32_be(capacity)
  w.write_u64_be(first_slot)
  w.write_bytes(membership_digest.as_bytes())
  w.write_bytes(beacon.as_bytes())
  let encoded = w.to_bytes()
  let ppid = sha256_domain("PXP-PP-v1", encoded)
  let salt = sha256_domain("PXP-BLOOM-SALT-v1", ppid.as_bytes())
  Ok({
    mode,
    network_id,
    epoch,
    tier,
    ell,
    k,
    capacity,
    first_slot,
    last_slot,
    membership_digest,
    beacon,
    max_occupied_positions,
    encoded,
    ppid,
    salt,
  })
}

///|
/// Decode and validate canonical `"PXP1"` parameter bytes (exact 126 bytes).
pub fn Params::decode(raw : Bytes) -> Result[Params, CoreError] {
  if raw.length() < PARAMS_WIRE_LEN {
    return Err(InvalidLength)
  }
  if raw.length() > PARAMS_WIRE_LEN {
    return Err(TrailingBytes)
  }
  let r = ByteReader::new(raw)
  match r.expect_magic("PXP1") {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let mode_byte = match r.read_u8() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let mode = match Mode::from_wire_byte(mode_byte) {
    Err(e) => return Err(e)
    Ok(m) => m
  }
  let net_raw = match r.read_exact(BYTES32_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let network_id = match Bytes32::from_bytes(net_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let epoch = match r.read_u64_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let ell = match r.read_u32_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let k = match r.read_u8() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let capacity = match r.read_u32_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let first_slot = match r.read_u64_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let mem_raw = match r.read_exact(BYTES32_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let membership_digest = match Bytes32::from_bytes(mem_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let beacon_raw = match r.read_exact(BYTES32_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let beacon = match Bytes32::from_bytes(beacon_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  Params::new(
    mode, network_id, epoch, ell, k, capacity, first_slot, membership_digest,
    beacon,
  )
}

///|
pub fn Params::encode(self : Params) -> Bytes {
  self.encoded
}

///|
pub fn Params::mode(self : Params) -> Mode {
  self.mode
}

///|
pub fn Params::network_id(self : Params) -> Bytes32 {
  self.network_id
}

///|
pub fn Params::epoch(self : Params) -> UInt64 {
  self.epoch
}

///|
pub fn Params::tier(self : Params) -> ArenaTier {
  self.tier
}

///|
pub fn Params::ell(self : Params) -> UInt {
  self.ell
}

///|
pub fn Params::k(self : Params) -> Int {
  self.k
}

///|
pub fn Params::capacity(self : Params) -> UInt {
  self.capacity
}

///|
pub fn Params::first_slot(self : Params) -> UInt64 {
  self.first_slot
}

///|
/// Inclusive upper slot bound for `Mode::SlotTag` (`first_slot + capacity - 1`); `0` for `Mode::Message`.
pub fn Params::last_slot(self : Params) -> UInt64 {
  self.last_slot
}

///|
pub fn Params::membership_digest(self : Params) -> Bytes32 {
  self.membership_digest
}

///|
pub fn Params::beacon(self : Params) -> Bytes32 {
  self.beacon
}

///|
/// Maximum occupied Bloom positions (`k * capacity <= floor(ell / 2)`).
pub fn Params::max_occupied_positions(self : Params) -> UInt {
  self.max_occupied_positions
}

///|
/// `ppid = SHA256("PXP-PP-v1" || params)`.
pub fn Params::ppid(self : Params) -> Bytes32 {
  self.ppid
}

///|
/// `salt = SHA256("PXP-BLOOM-SALT-v1" || ppid)`.
pub fn Params::salt(self : Params) -> Bytes32 {
  self.salt
}

///|
/// Check whether `slot` is valid for this parameter block's mode and schedule.
pub fn Params::is_valid_slot(self : Params, slot : UInt64) -> Bool {
  match self.mode {
    Message => slot == 0UL
    SlotTag => slot >= self.first_slot && slot <= self.last_slot
  }
}

///|
/// Return `true` iff two `SlotTag` schedules on the same network overlap on at least one slot.
pub fn Params::schedules_overlap(self : Params, other : Params) -> Bool {
  if self.network_id != other.network_id {
    return false
  }
  match (self.mode, other.mode) {
    (SlotTag, SlotTag) =>
      self.first_slot <= other.last_slot && other.first_slot <= self.last_slot
    _ => false
  }
}

///|
/// Derive durable custody identity: `SHA256("PXP-CUSTODY-ID-v1" || network_id || member_id)`.
pub fn custody_identity(network_id : Bytes32, member_id : Bytes32) -> Bytes32 {
  let w = ByteWriter::new(17 + 64)
  w.write_ascii("PXP-CUSTODY-ID-v1")
  w.write_bytes(network_id.as_bytes())
  w.write_bytes(member_id.as_bytes())
  sha256(w.to_bytes())
}
