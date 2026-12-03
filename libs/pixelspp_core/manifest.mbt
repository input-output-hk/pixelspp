///|
/// Authenticated epoch manifest, epoch rotation registry (overlapping schedules & fresh keys),
/// ordered finalized history log (`"PXPF"`), and signer synchronization state machine
/// (late join, stale view, empty closure, local-burn idempotency, conflict/gap fencing,
/// cap exhaustion, and epoch rotation) (`PXP-006`, `PXP-007`, `PXP-021`, `PXP-029`).

///|
pub const MANIFEST_VERSION : UInt = 1U

///|
pub const FINALIZED_LOG_VERSION : UInt = 1U

///|
/// Opaque validated epoch manifest combining `Params`, `Roster`,
/// and (in PoS slot-tag mode) a passing `PreflightReport`.
/// Wire format: `"PXPM" || u32(1) || params[126] || u32(roster_len) || roster_bytes`.
/// Note: pure-MoonBit construction performs structural wire, digest, and schedule
/// checks only; cryptographic BLS12-381 prime-order subgroup (`blst_p1_in_g1` /
/// `blst_p2_in_g2`), Proof-of-Possession, and pairing verification occur at the
/// native `blst` boundary (`pixelspp_ffi` / `pixelspp_mt`).
#derive(Debug, Eq)
pub struct Manifest {
  priv params : Params
  priv roster : Roster
  priv preflight : PreflightReport?
  priv manifest_digest : Bytes32
  priv encoded : Bytes
}

///|
/// Validate and assemble an authenticated epoch `Manifest`.
/// For `Mode::SlotTag`, simulates the entire fixed slot schedule from an empty bitmap
/// and rejects the epoch if preflight detects a pre-covered slot (`SchedulePreflightFailed`).
pub fn Manifest::new(
  params : Params,
  roster : Roster,
) -> Result[Manifest, CoreError] {
  if roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if roster.membership_digest() != params.membership_digest() {
    return Err(MembershipDigestMismatch)
  }
  let preflight = match params.mode() {
    Message => None
    SlotTag =>
      match preflight_pos_schedule(params) {
        Err(e) => return Err(e)
        Ok(rep) => Some(rep)
      }
  }
  let p_bytes = params.encode()
  let r_bytes = roster.encode()
  let w = ByteWriter::new(4 + 4 + p_bytes.length() + 4 + r_bytes.length())
  w.write_ascii("PXPM")
  w.write_u32_be(MANIFEST_VERSION)
  w.write_bytes(p_bytes)
  w.write_u32_be(r_bytes.length().reinterpret_as_uint())
  w.write_bytes(r_bytes)
  let encoded = w.to_bytes()
  let dw = ByteWriter::new(15 + 32 + 32)
  dw.write_ascii("PXP-MANIFEST-v1")
  dw.write_bytes(params.ppid().as_bytes())
  dw.write_bytes(roster.roster_digest().as_bytes())
  let manifest_digest = sha256(dw.to_bytes())
  Ok({ params, roster, preflight, manifest_digest, encoded })
}

///|
/// Decode and validate canonical `"PXPM"` manifest bytes (including PoS schedule preflight).
pub fn Manifest::decode(raw : Bytes) -> Result[Manifest, CoreError] {
  if raw.length() < 4 + 4 + PARAMS_WIRE_LEN + 4 {
    return Err(InvalidLength)
  }
  let r = ByteReader::new(raw)
  match r.expect_magic("PXPM") {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let ver = match r.read_u32_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if ver != MANIFEST_VERSION {
    return Err(BadVersion)
  }
  let p_raw = match r.read_exact(PARAMS_WIRE_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let params = match Params::decode(p_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let r_len_u32 = match r.read_u32_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  // Max roster bytes: 2 + 1024 * 184 = 188,418 bytes.
  let max_roster_bytes = (2 + MAX_ROSTER_LEN * ROSTER_ENTRY_LEN).reinterpret_as_uint()
  if r_len_u32 < 2U || r_len_u32 > max_roster_bytes {
    return Err(InvalidLength)
  }
  let r_raw = match r.read_exact(r_len_u32.reinterpret_as_int()) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let roster = match Roster::decode(params, r_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  Manifest::new(params, roster)
}

///|
pub fn Manifest::params(self : Manifest) -> Params {
  self.params
}

///|
pub fn Manifest::roster(self : Manifest) -> Roster {
  self.roster
}

///|
pub fn Manifest::preflight(self : Manifest) -> PreflightReport? {
  self.preflight
}

///|
pub fn Manifest::manifest_digest(self : Manifest) -> Bytes32 {
  self.manifest_digest
}

///|
pub fn Manifest::encode(self : Manifest) -> Bytes {
  self.encoded
}

///|
/// Retained epoch manifest registry enforcing:
/// - matching `network_id`
/// - strictly increasing epoch numbers on rotation
/// - non-overlapping PoS slot schedules across all retained epochs (`PXP-006`)
/// - fresh distinct public keys across all retained epochs (`PXP-029`)
/// - retention of historical manifests for historical signature verification.
#derive(Debug)
pub struct EpochRegistry {
  priv network_id : Bytes32
  priv epochs : Array[Manifest]
}

///|
pub fn EpochRegistry::new(network_id : Bytes32) -> EpochRegistry {
  { network_id, epochs: [] }
}

///|
/// Admit a new epoch manifest into the registry (initial activation or epoch rotation).
pub fn EpochRegistry::admit_epoch(
  self : EpochRegistry,
  manifest : Manifest,
) -> Result[Unit, CoreError] {
  let params = manifest.params()
  if params.network_id() != self.network_id {
    return Err(NetworkMismatch)
  }
  let count = self.epochs.length()
  if count > 0 {
    let latest = self.epochs[count - 1]
    if params.epoch() <= latest.params().epoch() {
      return Err(NonMonotonicEpoch)
    }
    for i = 0; i < count; i = i + 1 {
      let prior = self.epochs[i]
      if params.schedules_overlap(prior.params()) {
        return Err(OverlappingSchedule)
      }
      match manifest.roster().check_disjoint_keys(prior.roster()) {
        Err(e) => return Err(e)
        Ok(_) => ()
      }
    }
  }
  self.epochs.push(manifest)
  Ok(())
}

///|
pub fn EpochRegistry::epoch_count(self : EpochRegistry) -> Int {
  self.epochs.length()
}

///|
pub fn EpochRegistry::active_manifest(self : EpochRegistry) -> Manifest? {
  let n = self.epochs.length()
  if n == 0 {
    None
  } else {
    Some(self.epochs[n - 1])
  }
}

///|
/// Look up any retained epoch manifest (active or historical) by epoch number.
pub fn EpochRegistry::manifest_for_epoch(
  self : EpochRegistry,
  epoch : UInt64,
) -> Manifest? {
  for i = 0; i < self.epochs.length(); i = i + 1 {
    if self.epochs[i].params().epoch() == epoch {
      return Some(self.epochs[i])
    }
  }
  None
}

///|
/// Look up any retained epoch manifest (active or historical) by `ppid`.
pub fn EpochRegistry::manifest_for_ppid(
  self : EpochRegistry,
  ppid : Bytes32,
) -> Manifest? {
  for i = 0; i < self.epochs.length(); i = i + 1 {
    if self.epochs[i].params().ppid() == ppid {
      return Some(self.epochs[i])
    }
  }
  None
}

///|
/// Initial finalized history head for an epoch: `SHA256("PXP-HISTORY-v1" || ppid)`.
pub fn initial_history_head(ppid : Bytes32) -> Bytes32 {
  sha256_domain(DOMAIN_HISTORY, ppid.as_bytes())
}

///|
/// Chain a canonical event digest into the finalized history head:
/// `SHA256("PXP-HISTORY-STEP-v1" || prev_head[32] || event_digest[32])`.
pub fn chain_history_head(
  prev_head : Bytes32,
  event_digest : Bytes32,
) -> Bytes32 {
  let w = ByteWriter::new(19 + 32 + 32)
  w.write_ascii("PXP-HISTORY-STEP-v1")
  w.write_bytes(prev_head.as_bytes())
  w.write_bytes(event_digest.as_bytes())
  sha256(w.to_bytes())
}

///|
/// Authenticated finalized history event (`PXP-007`).
/// - `SlotClosure`: PoS slot closure (including empty closure with `has_block = false` and zero digest).
/// - `MessagePuncture`: authenticated ordered puncture stream event for message mode.
#derive(Debug, Eq)
pub(all) enum FinalizedEvent {
  SlotClosure(UInt64, UInt64, Bool, Bytes32)
  MessagePuncture(UInt64, FramedMessage)
}

///|
/// Return the 0-based monotonic sequence number of a `FinalizedEvent`.
pub fn FinalizedEvent::seq(self : FinalizedEvent) -> UInt64 {
  match self {
    SlotClosure(seq, _, _, _) => seq
    MessagePuncture(seq, _) => seq
  }
}

///|
/// Validate `event` against `manifest` (mode, slot range, empty-closure canonical zero digest,
/// message context) and return its canonical event digest.
pub fn FinalizedEvent::digest(
  self : FinalizedEvent,
  manifest : Manifest,
) -> Result[Bytes32, CoreError] {
  let params = manifest.params()
  let roster = manifest.roster()
  match self {
    SlotClosure(seq, slot, has_block, payload_digest) => {
      match params.mode() {
        Message => return Err(UnsupportedMode)
        SlotTag => ()
      }
      if !params.is_valid_slot(slot) {
        return Err(InvalidSlotForMode)
      }
      if !has_block && payload_digest != Bytes32::zero() {
        return Err(ContextMismatch)
      }
      let w = ByteWriter::new(17 + 32 + 8 + 8 + 1 + 32)
      w.write_ascii("PXP-EVENT-SLOT-v1")
      w.write_bytes(params.ppid().as_bytes())
      w.write_u64_be(seq)
      w.write_u64_be(slot)
      w.write_u8(if has_block { 1 } else { 0 })
      w.write_bytes(payload_digest.as_bytes())
      Ok(sha256(w.to_bytes()))
    }
    MessagePuncture(seq, msg) => {
      match params.mode() {
        SlotTag => return Err(UnsupportedMode)
        Message => ()
      }
      if msg.ppid() != params.ppid() {
        return Err(ContextMismatch)
      }
      if msg.roster_digest() != roster.roster_digest() {
        return Err(RosterDigestMismatch)
      }
      let m_bytes = msg.encode()
      let w = ByteWriter::new(16 + 32 + 8 + 4 + m_bytes.length())
      w.write_ascii("PXP-EVENT-MSG-v1")
      w.write_bytes(params.ppid().as_bytes())
      w.write_u64_be(seq)
      w.write_u32_be(m_bytes.length().reinterpret_as_uint())
      w.write_bytes(m_bytes)
      Ok(sha256(w.to_bytes()))
    }
  }
}

///|
fn write_finalized_event(w : ByteWriter, ev : FinalizedEvent) -> Unit {
  match ev {
    SlotClosure(seq, slot, has_block, payload_digest) => {
      w.write_u8(1)
      w.write_u64_be(seq)
      w.write_u64_be(slot)
      w.write_u8(if has_block { 1 } else { 0 })
      w.write_bytes(payload_digest.as_bytes())
    }
    MessagePuncture(seq, msg) => {
      let m_bytes = msg.encode()
      w.write_u8(0)
      w.write_u64_be(seq)
      w.write_u32_be(m_bytes.length().reinterpret_as_uint())
      w.write_bytes(m_bytes)
    }
  }
}

///|
/// Opaque validated ordered finalized history log (`"PXPF"`) bound to an epoch `Manifest`.
/// Enforces contiguous `seq = 0..len-1`, mode consistency, PoS slot alignment (`first_slot + seq`),
/// capacity ceiling, and computes the exact chained `history_head`.
#derive(Debug, Eq)
pub struct FinalizedLog {
  priv ppid : Bytes32
  priv events : Array[FinalizedEvent]
  priv event_digests : Array[Bytes32]
  priv history_head : Bytes32
  priv encoded : Bytes
}

///|
pub fn FinalizedLog::new(
  manifest : Manifest,
  events : Array[FinalizedEvent],
) -> Result[FinalizedLog, CoreError] {
  let params = manifest.params()
  let n = events.length()
  if n.reinterpret_as_uint() > params.capacity() {
    return Err(LimitExceeded)
  }
  let copied : Array[FinalizedEvent] = Array(capacity=n)
  let digests : Array[Bytes32] = Array(capacity=n)
  let mut head = initial_history_head(params.ppid())
  let w = ByteWriter::new(4 + 4 + 32 + 4 + n * 52)
  w.write_ascii("PXPF")
  w.write_u32_be(FINALIZED_LOG_VERSION)
  w.write_bytes(params.ppid().as_bytes())
  w.write_u32_be(n.reinterpret_as_uint())
  for i = 0; i < n; i = i + 1 {
    let ev = events[i]
    let expected_seq = i.to_uint64()
    if ev.seq() != expected_seq {
      return Err(FencedHistoryGap)
    }
    match ev {
      SlotClosure(_, slot, _, _) =>
        if slot != params.first_slot() + expected_seq {
          return Err(FencedHistoryConflict)
        }
      MessagePuncture(_, _) => ()
    }
    let dig = match ev.digest(manifest) {
      Err(e) => return Err(e)
      Ok(d) => d
    }
    head = chain_history_head(head, dig)
    copied.push(ev)
    digests.push(dig)
    write_finalized_event(w, ev)
  }
  Ok({
    ppid: params.ppid(),
    events: copied,
    event_digests: digests,
    history_head: head,
    encoded: w.to_bytes(),
  })
}

///|
/// Decode and validate a canonical `"PXPF"` finalized log against `manifest`.
pub fn FinalizedLog::decode(
  manifest : Manifest,
  raw : Bytes,
) -> Result[FinalizedLog, CoreError] {
  if raw.length() < 4 + 4 + BYTES32_LEN + 4 {
    return Err(InvalidLength)
  }
  let params = manifest.params()
  let roster = manifest.roster()
  let r = ByteReader::new(raw)
  match r.expect_magic("PXPF") {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let ver = match r.read_u32_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if ver != FINALIZED_LOG_VERSION {
    return Err(BadVersion)
  }
  let ppid_raw = match r.read_exact(BYTES32_LEN) {
    Err(e) => return Err(e)
    Ok(b) => b
  }
  let ppid = match Bytes32::from_bytes(ppid_raw) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if ppid != params.ppid() {
    return Err(ContextMismatch)
  }
  let count_u32 = match r.read_u32_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if count_u32 > params.capacity() {
    return Err(LimitExceeded)
  }
  let count = count_u32.reinterpret_as_int()
  let events : Array[FinalizedEvent] = Array(capacity=count)
  for i = 0; i < count; i = i + 1 {
    let kind = match r.read_u8() {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    let seq = match r.read_u64_be() {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    match kind {
      1 => {
        let slot = match r.read_u64_be() {
          Err(e) => return Err(e)
          Ok(v) => v
        }
        let hb_byte = match r.read_u8() {
          Err(e) => return Err(e)
          Ok(v) => v
        }
        let has_block = match hb_byte {
          0 => false
          1 => true
          _ => return Err(InvalidLength)
        }
        let dig_raw = match r.read_exact(BYTES32_LEN) {
          Err(e) => return Err(e)
          Ok(b) => b
        }
        let payload_digest = match Bytes32::from_bytes(dig_raw) {
          Err(e) => return Err(e)
          Ok(v) => v
        }
        events.push(SlotClosure(seq, slot, has_block, payload_digest))
      }
      0 => {
        let m_len_u32 = match r.read_u32_be() {
          Err(e) => return Err(e)
          Ok(v) => v
        }
        let max_m = (FRAMED_MESSAGE_HEADER_LEN + MAX_PAYLOAD_LEN).reinterpret_as_uint()
        if m_len_u32 < FRAMED_MESSAGE_HEADER_LEN.reinterpret_as_uint() ||
          m_len_u32 > max_m {
          return Err(InvalidLength)
        }
        let m_raw = match r.read_exact(m_len_u32.reinterpret_as_int()) {
          Err(e) => return Err(e)
          Ok(b) => b
        }
        let msg = match FramedMessage::decode(params, roster.roster_digest(), m_raw) {
          Err(e) => return Err(e)
          Ok(v) => v
        }
        events.push(MessagePuncture(seq, msg))
      }
      _ => return Err(UnsupportedMode)
    }
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  FinalizedLog::new(manifest, events)
}

///|
pub fn FinalizedLog::ppid(self : FinalizedLog) -> Bytes32 {
  self.ppid
}

///|
pub fn FinalizedLog::len(self : FinalizedLog) -> Int {
  self.events.length()
}

///|
pub fn FinalizedLog::event_at(self : FinalizedLog, idx : Int) -> FinalizedEvent? {
  if idx < 0 || idx >= self.events.length() {
    None
  } else {
    Some(self.events[idx])
  }
}

///|
pub fn FinalizedLog::history_head(self : FinalizedLog) -> Bytes32 {
  self.history_head
}

///|
pub fn FinalizedLog::encode(self : FinalizedLog) -> Bytes {
  self.encoded
}

///|
/// Synchronized public state machine for a registered signer within one epoch (`PXP-006`, `PXP-007`).
/// Tracks Bloom occupancy, finalized cursor, history chain head, local-burn lock,
/// readiness (`Ready` vs held outside `Ready`), and permanent fail-closed fencing.
#derive(Debug)
pub struct SignerSyncState {
  priv manifest : Manifest
  priv member_index : Int
  priv bitset : BloomBitset
  priv mut closed_slots : UInt
  priv mut burn_count : UInt
  priv mut local_burn : Bool
  priv mut history_head : Bytes32
  priv applied_digests : Array[Bytes32]
  priv mut reconciled : Bool
  priv mut ready : Bool
  priv mut fenced : Bool
}

///|
/// Join an authenticated epoch manifest for `local_member_id`.
/// Rejects unregistered members (`UnregisteredMember`): late joiners must already appear
/// in the finalized epoch roster. Starts outside `Ready` until reconciled with finalized history.
pub fn SignerSyncState::join(
  manifest : Manifest,
  local_member_id : Bytes32,
) -> Result[SignerSyncState, CoreError] {
  let member_index = match manifest.roster().index_of_member(local_member_id) {
    None => return Err(UnregisteredMember)
    Some(idx) => idx
  }
  let params = manifest.params()
  Ok({
    manifest,
    member_index,
    bitset: BloomBitset::empty(params),
    closed_slots: 0U,
    burn_count: 0U,
    local_burn: false,
    history_head: initial_history_head(params.ppid()),
    applied_digests: [],
    reconciled: false,
    ready: false,
    fenced: false,
  })
}

///|
pub fn SignerSyncState::member_index(self : SignerSyncState) -> Int {
  self.member_index
}

///|
pub fn SignerSyncState::is_ready(self : SignerSyncState) -> Bool {
  self.ready && !self.fenced
}

///|
pub fn SignerSyncState::is_fenced(self : SignerSyncState) -> Bool {
  self.fenced
}

///|
pub fn SignerSyncState::local_burn_pending(self : SignerSyncState) -> Bool {
  self.local_burn
}

///|
pub fn SignerSyncState::closed_slots(self : SignerSyncState) -> UInt {
  self.closed_slots
}

///|
pub fn SignerSyncState::burn_count(self : SignerSyncState) -> UInt {
  self.burn_count
}

///|
pub fn SignerSyncState::occupied_positions(self : SignerSyncState) -> UInt {
  self.bitset.occupied_count()
}

///|
pub fn SignerSyncState::history_head(self : SignerSyncState) -> Bytes32 {
  self.history_head
}

///|
/// Return the next eligible PoS slot (`first_slot + closed_slots`) if in `SlotTag` mode
/// and capacity is not yet exhausted.
pub fn SignerSyncState::next_eligible_slot(self : SignerSyncState) -> UInt64? {
  let params = self.manifest.params()
  match params.mode() {
    Message => None
    SlotTag =>
      if self.closed_slots >= params.capacity() {
        None
      } else {
        Some(params.first_slot() + self.closed_slots.to_uint64())
      }
  }
}

///|
/// Return `true` iff this epoch has exhausted its burn or slot capacity and requires rotation.
pub fn SignerSyncState::is_exhausted(self : SignerSyncState) -> Bool {
  let params = self.manifest.params()
  match params.mode() {
    SlotTag => self.closed_slots >= params.capacity()
    Message =>
      self.burn_count >= params.capacity() ||
      self.bitset.occupied_count() >= params.max_occupied_positions()
  }
}

///|
/// Return a snapshot copy of the current `BloomBitset`.
pub fn SignerSyncState::bitset_snapshot(self : SignerSyncState) -> BloomBitset {
  self.bitset.copy()
}

///|
/// Apply one authenticated `FinalizedEvent` in strict order:
/// - Replay of an identical event already on the anchored prefix (`seq < closed_slots`) is a no-op.
/// - Conflicting digest on prefix or misaligned PoS slot permanently fences (`FencedHistoryConflict`).
/// - Gap (`seq > closed_slots`) permanently fences (`FencedHistoryGap`).
/// - In PoS mode, a finalized closure matching a pending `local_burn` advances the cursor idempotently.
pub fn SignerSyncState::apply_finalized_event(
  self : SignerSyncState,
  event : FinalizedEvent,
) -> Result[Unit, CoreError] {
  if self.fenced {
    return Err(Fenced)
  }
  let params = self.manifest.params()
  let ev_digest = match event.digest(self.manifest) {
    Err(e) => return Err(e)
    Ok(d) => d
  }
  let seq = event.seq()
  let cur_u64 = self.closed_slots.to_uint64()
  // Replay on anchored prefix: exact digest match => idempotent no-op; conflict => fence.
  if seq < cur_u64 {
    let idx = seq.to_int()
    if self.applied_digests[idx] == ev_digest {
      return Ok(())
    } else {
      self.fenced = true
      self.ready = false
      return Err(FencedHistoryConflict)
    }
  }
  // Gap in finalized history => fence.
  if seq > cur_u64 {
    self.fenced = true
    self.ready = false
    return Err(FencedHistoryGap)
  }
  // Applying next sequential event (`seq == closed_slots`).
  if self.closed_slots >= params.capacity() {
    self.fenced = true
    self.ready = false
    return Err(LimitExceeded)
  }
  match event {
    SlotClosure(_, slot, _, _) => {
      let expected_slot = params.first_slot() + cur_u64
      if slot != expected_slot {
        self.fenced = true
        self.ready = false
        return Err(FencedHistoryConflict)
      }
      let tag = match PunctureTag::for_pos_slot(params, slot) {
        Err(e) => return Err(e)
        Ok(t) => t
      }
      if self.local_burn {
        // Local burn for this exact slot already burned the tag; closure is idempotent.
        match self.bitset.check_tag(params, tag) {
          Err(e) => {
            self.fenced = true
            self.ready = false
            return Err(e)
          }
          Ok(is_burned) =>
            if !is_burned {
              self.fenced = true
              self.ready = false
              return Err(FencedHistoryConflict)
            }
        }
        self.local_burn = false
      } else {
        match self.bitset.burn_tag_checked(params, tag) {
          Err(e) => {
            self.fenced = true
            self.ready = false
            return Err(e)
          }
          Ok((_, already_marked)) =>
            if !already_marked {
              if self.burn_count >= params.capacity() {
                self.fenced = true
                self.ready = false
                return Err(LimitExceeded)
              }
              self.burn_count = self.burn_count + 1U
            }
        }
      }
      self.closed_slots = self.closed_slots + 1U
      self.history_head = chain_history_head(self.history_head, ev_digest)
      self.applied_digests.push(ev_digest)
      if self.closed_slots >= params.capacity() {
        self.ready = false
      } else if self.reconciled && !self.local_burn {
        self.ready = true
      }
      Ok(())
    }
    MessagePuncture(_, msg) => {
      let tag = match PunctureTag::from_message(params, msg) {
        Err(e) => return Err(e)
        Ok(t) => t
      }
      match self.bitset.burn_tag_checked(params, tag) {
        Err(e) => {
          self.fenced = true
          self.ready = false
          return Err(e)
        }
        Ok((_, already_marked)) =>
          if !already_marked {
            if self.burn_count >= params.capacity() {
              self.fenced = true
              self.ready = false
              return Err(LimitExceeded)
            }
            self.burn_count = self.burn_count + 1U
          }
      }
      self.closed_slots = self.closed_slots + 1U
      self.history_head = chain_history_head(self.history_head, ev_digest)
      self.applied_digests.push(ev_digest)
      if self.is_exhausted() {
        self.ready = false
      }
      Ok(())
    }
  }
}

///|
/// Reconcile a joined or resumed signer against an authenticated `FinalizedLog` and the
/// consensus authority's current finalized `(expected_cursor, expected_head)`.
/// - Stale view (`log.len() < expected_cursor`): holds signer outside `Ready` (`FencedStaleView`).
/// - Divergent head (`log.history_head() != expected_head`): permanently fences (`FencedHistoryConflict`).
/// - Full replay with matching head enables `Ready` unless capacity is exhausted or local burn is pending.
pub fn SignerSyncState::reconcile_log(
  self : SignerSyncState,
  log : FinalizedLog,
  expected_cursor : UInt,
  expected_head : Bytes32,
) -> Result[Unit, CoreError] {
  if self.fenced {
    return Err(Fenced)
  }
  let params = self.manifest.params()
  if log.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  let log_len = log.len().reinterpret_as_uint()
  if log_len < expected_cursor {
    self.reconciled = false
    self.ready = false
    return Err(FencedStaleView)
  }
  if log_len > expected_cursor || log.history_head() != expected_head {
    self.fenced = true
    self.reconciled = false
    self.ready = false
    return Err(FencedHistoryConflict)
  }
  if expected_cursor < self.closed_slots {
    // Consensus view is strictly behind our already-anchored prefix => stale view.
    self.reconciled = false
    self.ready = false
    return Err(FencedStaleView)
  }
  for i = 0; i < log.len(); i = i + 1 {
    match log.event_at(i) {
      None => return Err(FencedHistoryGap)
      Some(ev) =>
        match self.apply_finalized_event(ev) {
          Err(e) => return Err(e)
          Ok(_) => ()
        }
    }
  }
  if self.history_head != expected_head {
    self.fenced = true
    self.ready = false
    return Err(FencedHistoryConflict)
  }
  self.reconciled = true
  if self.is_exhausted() || self.local_burn {
    self.ready = false
  } else {
    self.ready = true
  }
  Ok(())
}

///|
/// Apply an explicit message-mode puncture without issuing a signature (`design.md` Epoch liveness).
/// Returns `Punctured` if the tag is already fully marked without incrementing `burn_count`,
/// or `LimitExceeded` before crossing `capacity` or `k * capacity`.
pub fn SignerSyncState::apply_explicit_puncture(
  self : SignerSyncState,
  msg : FramedMessage,
) -> Result[UInt, CoreError] {
  if self.fenced {
    return Err(Fenced)
  }
  let params = self.manifest.params()
  let roster = self.manifest.roster()
  match params.mode() {
    SlotTag => return Err(UnsupportedMode)
    Message => ()
  }
  if !self.reconciled {
    return Err(NotReady)
  }
  if msg.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if msg.roster_digest() != roster.roster_digest() {
    return Err(RosterDigestMismatch)
  }
  let tag = match PunctureTag::from_message(params, msg) {
    Err(e) => return Err(e)
    Ok(t) => t
  }
  match self.bitset.check_tag(params, tag) {
    Err(e) => return Err(e)
    Ok(true) => return Err(Punctured)
    Ok(false) => ()
  }
  if self.burn_count >= params.capacity() {
    return Err(LimitExceeded)
  }
  let marked = match self.bitset.burn_tag_checked(params, tag) {
    Err(e) => return Err(e)
    Ok((m, _)) => m
  }
  self.burn_count = self.burn_count + 1U
  if self.is_exhausted() {
    self.ready = false
  }
  Ok(marked)
}

///|
/// Admit a signing request, select the canonical min-live `(position, selector)`,
/// and update the logical burn state (`PXP-002`, `PXP-006`, `PXP-007`, `PXP-021`).
/// - In PoS slot-tag mode: admits only `first_slot + closed_slots`, burns the slot tag once,
///   and holds (`ready = false`, `local_burn = true`) until the authenticated slot closure arrives.
/// - In message mode: returns `Punctured` on a fully marked tag without consuming a burn,
///   and returns `LimitExceeded` before crossing `capacity` or `k * capacity`.
pub fn SignerSyncState::admit_and_burn_sign(
  self : SignerSyncState,
  msg : FramedMessage,
) -> Result[SelectedPosition, CoreError] {
  if self.fenced {
    return Err(Fenced)
  }
  let params = self.manifest.params()
  let roster = self.manifest.roster()
  if msg.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if msg.roster_digest() != roster.roster_digest() {
    return Err(RosterDigestMismatch)
  }
  match params.mode() {
    SlotTag => {
      if self.closed_slots >= params.capacity() {
        self.ready = false
        return Err(LimitExceeded)
      }
      if self.local_burn {
        // Already burned the current eligible slot locally; refuse any second block on the same slot!
        let cur_slot = params.first_slot() + self.closed_slots.to_uint64()
        if msg.slot() == cur_slot {
          return Err(Punctured)
        }
        return Err(NotReady)
      }
      if !self.ready {
        return Err(NotReady)
      }
      let expected_slot = params.first_slot() + self.closed_slots.to_uint64()
      if msg.slot() != expected_slot {
        return Err(NotReady)
      }
      let tag = match PunctureTag::from_message(params, msg) {
        Err(e) => return Err(e)
        Ok(t) => t
      }
      let selected = match self.bitset.select_min_live(params, tag) {
        Err(e) => return Err(e)
        Ok(s) => s
      }
      if self.burn_count >= params.capacity() {
        return Err(LimitExceeded)
      }
      match self.bitset.burn_tag_checked(params, tag) {
        Err(e) => return Err(e)
        Ok(_) => ()
      }
      self.burn_count = self.burn_count + 1U
      self.local_burn = true
      self.ready = false
      Ok(selected)
    }
    Message => {
      if !self.is_ready() {
        if !self.reconciled || !self.is_exhausted() {
          return Err(NotReady)
        }
      }
      let tag = match PunctureTag::from_message(params, msg) {
        Err(e) => return Err(e)
        Ok(t) => t
      }
      // Fully marked tag returns Punctured WITHOUT adding another burn (`design.md` line 111).
      let selected = match self.bitset.select_min_live(params, tag) {
        Err(e) => return Err(e)
        Ok(s) => s
      }
      if self.burn_count >= params.capacity() {
        self.ready = false
        return Err(LimitExceeded)
      }
      match self.bitset.burn_tag_checked(params, tag) {
        Err(e) => return Err(e)
        Ok(_) => ()
      }
      self.burn_count = self.burn_count + 1U
      if self.is_exhausted() {
        self.ready = false
      }
      Ok(selected)
    }
  }
}
