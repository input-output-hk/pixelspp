///|
/// Independent domain-separated Bloom index derivation (`H_BF_j`),
/// opaque 0-based selector (`omega in 0..k-1`), Bloom bitset (LSB-first),
/// minimum live position selection with deterministic tie-breaking,
/// and PoS epoch schedule preflight (`PXP-002`, `PXP-003`, `PXP-004`, `PXP-006`, `PXP-021`).

///|
pub const BLOOM_MAX_DRAWS : Int = 128

///|
/// Opaque validated 0-based Bloom selector (`0 <= omega < params.k`, wire-encoded as `u8`).
#derive(Debug, Eq)
pub struct Selector {
  priv omega : Int
}

///|
/// Validate `omega` against `params.k` (`0 <= omega < k`).
pub fn Selector::new(params : Params, omega : Int) -> Result[Selector, CoreError] {
  if omega < 0 || omega >= params.k() {
    return Err(SelectorOutOfRange)
  }
  Ok({ omega, })
}

///|
pub fn Selector::value(self : Selector) -> Int {
  self.omega
}

///|
pub fn Selector::wire_byte(self : Selector) -> Byte {
  (self.omega & 0xFF).to_byte()
}

///|
/// Opaque validated Bloom filter slot position (`0 <= pos < params.ell`).
#derive(Debug, Eq)
pub struct BloomPosition {
  priv pos : UInt
}

///|
pub fn BloomPosition::new(
  params : Params,
  pos : UInt,
) -> Result[BloomPosition, CoreError] {
  if pos >= params.ell() {
    return Err(PositionOutOfRange)
  }
  Ok({ pos, })
}

///|
pub fn BloomPosition::value(self : BloomPosition) -> UInt {
  self.pos
}

///|
/// Result of selecting the lexicographically least live `(position, selector)`.
#derive(Debug, Eq)
pub struct SelectedPosition {
  priv position : BloomPosition
  priv selector : Selector
}

///|
pub fn SelectedPosition::position(self : SelectedPosition) -> BloomPosition {
  self.position
}

///|
pub fn SelectedPosition::selector(self : SelectedPosition) -> Selector {
  self.selector
}

///|
/// Compute `2^256 mod ell` exactly using `UInt64` (safe since `ell <= 76704 < 2^17`).
fn two_pow_256_mod_ell(ell : UInt) -> UInt64 {
  let m = ell.to_uint64()
  let mut rem = 1UL % m
  for i = 0; i < 32; i = i + 1 {
    rem = (rem << 8) % m
  }
  rem
}

///|
/// Unbiased rejection sampler for a 32-byte big-endian SHA-256 digest `v` against
/// `ceiling = 2^256 - (2^256 mod ell)`. Returns `Some(v mod ell)` iff `v < ceiling`.
fn bloom_sample_from_digest(digest : Bytes, ell : UInt) -> UInt? {
  let rem256 = two_pow_256_mod_ell(ell)
  if rem256 > 0UL {
    let max64 = 0xFFFF_FFFF_FFFF_FFFFUL
    let r = ByteReader::new(digest)
    let w0 = match r.read_u64_be() {
      Ok(v) => v
      Err(_) => return None
    }
    let w1 = match r.read_u64_be() {
      Ok(v) => v
      Err(_) => return None
    }
    let w2 = match r.read_u64_be() {
      Ok(v) => v
      Err(_) => return None
    }
    let w3 = match r.read_u64_be() {
      Ok(v) => v
      Err(_) => return None
    }
    // ceiling = (max64, max64, max64, max64 - (rem256 - 1))
    let low_ceiling = max64 - (rem256 - 1UL)
    if w0 == max64 && w1 == max64 && w2 == max64 && w3 >= low_ceiling {
      return None
    }
  }
  let ell_u64 = ell.to_uint64()
  let mut rem = 0UL
  for i = 0; i < 32; i = i + 1 {
    rem = ((rem << 8) | (digest[i].to_int() & 0xFF).to_uint64()) % ell_u64
  }
  Some(rem.to_uint())
}

///|
/// Internal helper taking a draw-to-digest oracle so rejection sampling and 128-draw
/// `HashFailure` exhaustion can be verified directly in whitebox tests.
fn derive_position_with_oracle(
  ell : UInt,
  draw_digest : (Int) -> Bytes,
) -> Result[UInt, CoreError] {
  for attempt = 0; attempt < BLOOM_MAX_DRAWS; attempt = attempt + 1 {
    let digest = draw_digest(attempt)
    match bloom_sample_from_digest(digest, ell) {
      Some(pos) => return Ok(pos)
      None => continue
    }
  }
  Err(HashFailure)
}

///|
/// Evaluate independent Bloom hash `H_BF_j(tag)` for selector `j = selector.value()`.
/// Preimage: `"PXP-V1-H_BF" || salt[32] || u8(j) || u32(a) || u32(len(tag)) || tag`.
/// Uses independent domain-separated SHA-256 per selector — NEVER Kirsch-Mitzenmacher double hashing.
pub fn bloom_position_for_selector(
  params : Params,
  selector : Selector,
  tag : PunctureTag,
) -> Result[BloomPosition, CoreError] {
  if tag.mode() != params.mode() {
    return Err(UnsupportedMode)
  }
  if selector.value() < 0 || selector.value() >= params.k() {
    return Err(SelectorOutOfRange)
  }
  let tag_bytes = tag.as_bytes()
  let tag_len = tag_bytes.length()
  let tag_len_u32 = tag_len.reinterpret_as_uint()
  let salt_bytes = params.salt().as_bytes()
  let j = selector.value()
  let ell = params.ell()
  // Build preimage buffer once and update only the 4-byte attempt counter `a` per draw.
  // Layout: "PXP-V1-H_BF"(11) || salt(32) || u8(j)(1) || u32(a)(4) || u32(len)(4) || tag
  let total = 11 + 32 + 1 + 4 + 4 + tag_len
  let pre = FixedArray::make(total, b'\x00')
  let dom = ascii_to_bytes(DOMAIN_H_BF)
  for i = 0; i < 11; i = i + 1 {
    pre[i] = dom[i]
  }
  for i = 0; i < 32; i = i + 1 {
    pre[11 + i] = salt_bytes[i]
  }
  pre[43] = (j & 0xFF).to_byte()
  pre[48] = ((tag_len_u32 >> 24) & 0xFFU).reinterpret_as_int().to_byte()
  pre[49] = ((tag_len_u32 >> 16) & 0xFFU).reinterpret_as_int().to_byte()
  pre[50] = ((tag_len_u32 >> 8) & 0xFFU).reinterpret_as_int().to_byte()
  pre[51] = (tag_len_u32 & 0xFFU).reinterpret_as_int().to_byte()
  for i = 0; i < tag_len; i = i + 1 {
    pre[52 + i] = tag_bytes[i]
  }
  let res = derive_position_with_oracle(ell, fn(attempt) {
    let a = attempt.reinterpret_as_uint()
    pre[44] = ((a >> 24) & 0xFFU).reinterpret_as_int().to_byte()
    pre[45] = ((a >> 16) & 0xFFU).reinterpret_as_int().to_byte()
    pre[46] = ((a >> 8) & 0xFFU).reinterpret_as_int().to_byte()
    pre[47] = (a & 0xFFU).reinterpret_as_int().to_byte()
    sha256_bytes(Bytes::from_array(pre))
  })
  match res {
    Err(e) => Err(e)
    Ok(pos) => Ok({ pos, })
  }
}

///|
/// Evaluate all `k` independent Bloom positions `[H_BF_0(tag), ..., H_BF_{k-1}(tag)]`.
/// Repeated positions within one tag are preserved and legal.
pub fn bloom_positions(
  params : Params,
  tag : PunctureTag,
) -> Result[Array[BloomPosition], CoreError] {
  if tag.mode() != params.mode() {
    return Err(UnsupportedMode)
  }
  let k = params.k()
  let out : Array[BloomPosition] = Array(capacity=k)
  for j = 0; j < k; j = j + 1 {
    let sel : Selector = { omega: j }
    match bloom_position_for_selector(params, sel, tag) {
      Err(e) => return Err(e)
      Ok(pos) => out.push(pos)
    }
  }
  Ok(out)
}

///|
/// Opaque validated Bloom puncture bitset using LSB-first bit ordering per byte
/// (`design.md` snapshot format). Unused trailing bits in the last byte are always zero.
#derive(Debug)
pub struct BloomBitset {
  priv ell : UInt
  priv bytes : FixedArray[Byte]
  priv mut occupied_count : UInt
}

///|
/// Create an empty (all-live) `BloomBitset` for `params`.
pub fn BloomBitset::empty(params : Params) -> BloomBitset {
  let blen = params.tier().bitmap_bytes()
  { ell: params.ell(), bytes: FixedArray::make(blen, b'\x00'), occupied_count: 0U }
}

///|
/// Clone this bitset without aliasing its underlying storage.
pub fn BloomBitset::copy(self : BloomBitset) -> BloomBitset {
  let n = self.bytes.length()
  let cloned = FixedArray::make(n, b'\x00')
  for i = 0; i < n; i = i + 1 {
    cloned[i] = self.bytes[i]
  }
  { ell: self.ell, bytes: cloned, occupied_count: self.occupied_count }
}

///|
/// Decode and validate a canonical LSB-first bitset of exact length `ceil(ell / 8)`.
/// Rejects wrong length and any non-zero unused padding bits in the final byte (e.g. `ell = 14380`).
pub fn BloomBitset::decode(
  params : Params,
  raw : Bytes,
) -> Result[BloomBitset, CoreError] {
  let expected_len = params.tier().bitmap_bytes()
  if raw.length() < expected_len {
    return Err(InvalidLength)
  }
  if raw.length() > expected_len {
    return Err(TrailingBytes)
  }
  let ell = params.ell()
  let rem_bits = (ell % 8U).reinterpret_as_int()
  if rem_bits != 0 {
    let last_byte = raw[expected_len - 1].to_int() & 0xFF
    let unused_mask = (0xFF << rem_bits) & 0xFF
    if (last_byte & unused_mask) != 0 {
      return Err(NonZeroBitsetPadding)
    }
  }
  let copy = FixedArray::make(expected_len, b'\x00')
  let mut occupied = 0U
  for i = 0; i < expected_len; i = i + 1 {
    let b = raw[i]
    copy[i] = b
    let mut v = b.to_int() & 0xFF
    while v != 0 {
      if (v & 1) != 0 {
        occupied = occupied + 1U
      }
      v = v >> 1
    }
  }
  Ok({ ell, bytes: copy, occupied_count: occupied })
}

///|
pub fn BloomBitset::encode(self : BloomBitset) -> Bytes {
  Bytes::from_array(self.bytes)
}

///|
pub fn BloomBitset::ell(self : BloomBitset) -> UInt {
  self.ell
}

///|
pub fn BloomBitset::occupied_count(self : BloomBitset) -> UInt {
  self.occupied_count
}

///|
pub fn BloomBitset::live_count(self : BloomBitset) -> UInt {
  self.ell - self.occupied_count
}

///|
pub fn BloomBitset::is_marked(
  self : BloomBitset,
  pos : BloomPosition,
) -> Bool {
  let p = pos.value()
  if p >= self.ell {
    return true
  }
  let idx = (p / 8U).reinterpret_as_int()
  let bit = (p % 8U).reinterpret_as_int()
  ((self.bytes[idx].to_int() >> bit) & 1) != 0
}

///|
/// Set bit `pos`; returns `true` iff the bit transitioned from live (`0`) to marked (`1`).
fn BloomBitset::set_bit(self : BloomBitset, pos : BloomPosition) -> Bool {
  let p = pos.value()
  if p >= self.ell {
    return false
  }
  let idx = (p / 8U).reinterpret_as_int()
  let bit = (p % 8U).reinterpret_as_int()
  let cur = self.bytes[idx].to_int() & 0xFF
  let mask = 1 << bit
  if (cur & mask) != 0 {
    false
  } else {
    self.bytes[idx] = ((cur | mask) & 0xFF).to_byte()
    self.occupied_count = self.occupied_count + 1U
    true
  }
}

///|
/// Mark all bits in `positions` idempotently; returns count of newly marked bits.
pub fn BloomBitset::mark_positions(
  self : BloomBitset,
  positions : Array[BloomPosition],
) -> UInt {
  let mut added = 0U
  for i = 0; i < positions.length(); i = i + 1 {
    if self.set_bit(positions[i]) {
      added = added + 1U
    }
  }
  added
}

///|
/// Count how many distinct currently-live positions appear in `positions` without mutating.
pub fn BloomBitset::count_new_bits(
  self : BloomBitset,
  positions : Array[BloomPosition],
) -> UInt {
  let mut added = 0U
  let n = positions.length()
  for i = 0; i < n; i = i + 1 {
    let p = positions[i]
    if self.is_marked(p) {
      continue
    }
    let mut seen_earlier = false
    for j = 0; j < i; j = j + 1 {
      if positions[j] == p {
        seen_earlier = true
        break
      }
    }
    if !seen_earlier {
      added = added + 1U
    }
  }
  added
}

///|
/// Select the lexicographically least live `(position, selector)` across `positions`
/// (`PXP-002`: lowest live position, breaking ties by lowest 0-based selector).
/// Returns `Err(Punctured)` iff all positions are already marked.
pub fn BloomBitset::select_min_live_from_positions(
  self : BloomBitset,
  params : Params,
  positions : Array[BloomPosition],
) -> Result[SelectedPosition, CoreError] {
  if self.ell != params.ell() {
    return Err(ContextMismatch)
  }
  if positions.length() != params.k() {
    return Err(InvalidLength)
  }
  let mut found = false
  let mut best_pos = 0U
  let mut best_sel = 0
  for j = 0; j < positions.length(); j = j + 1 {
    let p = positions[j]
    if p.value() >= self.ell {
      return Err(PositionOutOfRange)
    }
    if !self.is_marked(p) {
      let pv = p.value()
      if !found || pv < best_pos || (pv == best_pos && j < best_sel) {
        found = true
        best_pos = pv
        best_sel = j
      }
    }
  }
  if !found {
    return Err(Punctured)
  }
  Ok({ position: { pos: best_pos }, selector: { omega: best_sel } })
}

///|
/// Compute all `k` Bloom positions for `tag` and select the lexicographically least
/// live `(position, selector)`. Returns `Err(Punctured)` if all indexed positions are marked.
pub fn BloomBitset::select_min_live(
  self : BloomBitset,
  params : Params,
  tag : PunctureTag,
) -> Result[SelectedPosition, CoreError] {
  if self.ell != params.ell() {
    return Err(ContextMismatch)
  }
  let positions = match bloom_positions(params, tag) {
    Err(e) => return Err(e)
    Ok(ps) => ps
  }
  self.select_min_live_from_positions(params, positions)
}

///|
/// Return `Ok(true)` iff all `k` indexed positions for `tag` are already marked (`Check(tag)`).
pub fn BloomBitset::check_tag(
  self : BloomBitset,
  params : Params,
  tag : PunctureTag,
) -> Result[Bool, CoreError] {
  if self.ell != params.ell() {
    return Err(ContextMismatch)
  }
  let positions = match bloom_positions(params, tag) {
    Err(e) => return Err(e)
    Ok(ps) => ps
  }
  for i = 0; i < positions.length(); i = i + 1 {
    if !self.is_marked(positions[i]) {
      return Ok(false)
    }
  }
  Ok(true)
}

///|
/// Check occupancy bound (`occupied + new_bits <= k * capacity`) and mark all `k`
/// positions for `tag`. Returns `(newly_marked_bits, was_already_fully_marked)`.
pub fn BloomBitset::burn_tag_checked(
  self : BloomBitset,
  params : Params,
  tag : PunctureTag,
) -> Result[(UInt, Bool), CoreError] {
  if self.ell != params.ell() {
    return Err(ContextMismatch)
  }
  let positions = match bloom_positions(params, tag) {
    Err(e) => return Err(e)
    Ok(ps) => ps
  }
  let new_bits = self.count_new_bits(positions)
  if new_bits == 0U {
    return Ok((0U, true))
  }
  let next_occupied = match checked_add_uint(self.occupied_count, new_bits) {
    Err(_) => return Err(LimitExceeded)
    Ok(v) => v
  }
  if next_occupied > params.max_occupied_positions() {
    return Err(LimitExceeded)
  }
  let marked = self.mark_positions(positions)
  Ok((marked, false))
}

///|
/// Summary of an exact PoS epoch schedule preflight (`design.md` Epoch liveness).
#derive(Debug, Eq)
pub struct PreflightReport {
  priv slots_checked : UInt
  priv final_occupied_positions : UInt
  priv max_occupied_positions : UInt
}

///|
pub fn PreflightReport::slots_checked(self : PreflightReport) -> UInt {
  self.slots_checked
}

///|
pub fn PreflightReport::final_occupied_positions(
  self : PreflightReport,
) -> UInt {
  self.final_occupied_positions
}

///|
pub fn PreflightReport::max_occupied_positions(self : PreflightReport) -> UInt {
  self.max_occupied_positions
}

///|
/// Simulate burns for the full fixed PoS slot schedule (`first_slot .. first_slot + capacity - 1`)
/// from an empty bitmap. Rejects the epoch with `SchedulePreflightFailed` if any candidate slot
/// is already fully covered by prior slots, `HashFailure` on Bloom hash exhaustion, or
/// `LimitExceeded` if the occupancy ceiling is exceeded (`PXP-006`).
pub fn preflight_pos_schedule(
  params : Params,
) -> Result[PreflightReport, CoreError] {
  match params.mode() {
    Message => return Err(UnsupportedMode)
    SlotTag => ()
  }
  let bitset = BloomBitset::empty(params)
  let cap = params.capacity()
  let first = params.first_slot()
  let max_occ = params.max_occupied_positions()
  let mut idx = 0U
  while idx < cap {
    let slot = first + idx.to_uint64()
    let tag = match PunctureTag::for_pos_slot(params, slot) {
      Err(e) => return Err(e)
      Ok(t) => t
    }
    let positions = match bloom_positions(params, tag) {
      Err(e) => return Err(e)
      Ok(ps) => ps
    }
    let new_bits = bitset.count_new_bits(positions)
    if new_bits == 0U {
      return Err(SchedulePreflightFailed)
    }
    let next_occ = match checked_add_uint(bitset.occupied_count(), new_bits) {
      Err(_) => return Err(LimitExceeded)
      Ok(v) => v
    }
    if next_occ > max_occ {
      return Err(LimitExceeded)
    }
    ignore(bitset.mark_positions(positions))
    idx = idx + 1U
  }
  Ok({
    slots_checked: cap,
    final_occupied_positions: bitset.occupied_count(),
    max_occupied_positions: max_occ,
  })
}
