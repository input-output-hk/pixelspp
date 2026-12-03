///|
/// Authenticated membership commitments, epoch rosters, canonical roster selections,
/// and signature-byte-independent vote/certificate identities
/// (`PXP-001`, `PXP-005`, `PXP-027`, `PXP-029`).

///|
pub const MAX_ROSTER_LEN : Int = 1024

///|
pub const MEMBERSHIP_ENTRY_LEN : Int = 40

///|
pub const ROSTER_ENTRY_LEN : Int = 184

///|
/// Single member entry in a pre-beacon membership commitment (`member_id[32] || u64(weight)`).
#derive(Debug, Eq)
pub struct MemberEntry {
  priv member_id : Bytes32
  priv weight : UInt64
}

///|
pub fn MemberEntry::new(
  member_id : Bytes32,
  weight : UInt64,
) -> Result[MemberEntry, CoreError] {
  if weight == 0UL {
    return Err(ZeroWeight)
  }
  Ok({ member_id, weight })
}

///|
pub fn MemberEntry::member_id(self : MemberEntry) -> Bytes32 {
  self.member_id
}

///|
pub fn MemberEntry::weight(self : MemberEntry) -> UInt64 {
  self.weight
}

///|
/// Opaque validated membership list (`1 <= n <= 1024`, sorted strictly ascending by `member_id`,
/// positive weights summing in `u64`).
/// Digest: `SHA256("PXP-MEMBERS-v1" || u16(n) || (member_id[32] || u64(weight))[n])`.
#derive(Debug, Eq)
pub struct Membership {
  priv entries : Array[MemberEntry]
  priv total_weight : UInt64
  priv encoded : Bytes
  priv digest : Bytes32
}

///|
pub fn Membership::new(
  entries : Array[MemberEntry],
) -> Result[Membership, CoreError] {
  let n = entries.length()
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > MAX_ROSTER_LEN {
    return Err(RosterTooLarge)
  }
  let mut total_weight = 0UL
  let copied : Array[MemberEntry] = Array(capacity=n)
  let w = ByteWriter::new(2 + n * MEMBERSHIP_ENTRY_LEN)
  w.write_u16_be(n)
  for i = 0; i < n; i = i + 1 {
    let e = entries[i]
    if e.weight == 0UL {
      return Err(ZeroWeight)
    }
    if i > 0 {
      let cmp = entries[i - 1].member_id.compare(e.member_id)
      if cmp == 0 {
        return Err(DuplicateMemberId)
      }
      if cmp > 0 {
        return Err(UnsortedMemberIds)
      }
    }
    total_weight = match checked_add_u64(total_weight, e.weight) {
      Err(_) => return Err(WeightOverflow)
      Ok(s) => s
    }
    copied.push(e)
    w.write_bytes(e.member_id.as_bytes())
    w.write_u64_be(e.weight)
  }
  let encoded = w.to_bytes()
  let digest = sha256_domain(DOMAIN_MEMBERS, encoded)
  Ok({ entries: copied, total_weight, encoded, digest })
}

///|
pub fn Membership::decode(raw : Bytes) -> Result[Membership, CoreError] {
  if raw.length() < 2 {
    return Err(InvalidLength)
  }
  let r = ByteReader::new(raw)
  let n = match r.read_u16_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > MAX_ROSTER_LEN {
    return Err(RosterTooLarge)
  }
  let expected_len = 2 + n * MEMBERSHIP_ENTRY_LEN
  if raw.length() < expected_len {
    return Err(InvalidLength)
  }
  if raw.length() > expected_len {
    return Err(TrailingBytes)
  }
  let entries : Array[MemberEntry] = Array(capacity=n)
  for i = 0; i < n; i = i + 1 {
    let id_raw = match r.read_exact(BYTES32_LEN) {
      Err(e) => return Err(e)
      Ok(b) => b
    }
    let member_id = match Bytes32::from_bytes(id_raw) {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    let weight = match r.read_u64_be() {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    let entry = match MemberEntry::new(member_id, weight) {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    entries.push(entry)
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  Membership::new(entries)
}

///|
pub fn Membership::len(self : Membership) -> Int {
  self.entries.length()
}

///|
pub fn Membership::total_weight(self : Membership) -> UInt64 {
  self.total_weight
}

///|
pub fn Membership::encode(self : Membership) -> Bytes {
  self.encoded
}

///|
pub fn Membership::digest(self : Membership) -> Bytes32 {
  self.digest
}

///|
pub fn Membership::entry(self : Membership, index : Int) -> MemberEntry? {
  if index < 0 || index >= self.entries.length() {
    None
  } else {
    Some(self.entries[index])
  }
}

///|
/// Single authenticated epoch roster entry: `member_id[32] || u64(weight) || pk[96] || pop[48]`.
#derive(Debug, Eq)
pub struct RosterEntry {
  priv member_id : Bytes32
  priv weight : UInt64
  priv pk : PubKey
  priv pop : PoP
}

///|
pub fn RosterEntry::new(
  member_id : Bytes32,
  weight : UInt64,
  pk : PubKey,
  pop : PoP,
) -> Result[RosterEntry, CoreError] {
  if weight == 0UL {
    return Err(ZeroWeight)
  }
  Ok({ member_id, weight, pk, pop })
}

///|
pub fn RosterEntry::member_id(self : RosterEntry) -> Bytes32 {
  self.member_id
}

///|
pub fn RosterEntry::weight(self : RosterEntry) -> UInt64 {
  self.weight
}

///|
pub fn RosterEntry::pk(self : RosterEntry) -> PubKey {
  self.pk
}

///|
pub fn RosterEntry::pop(self : RosterEntry) -> PoP {
  self.pop
}

///|
pub fn RosterEntry::registration(self : RosterEntry) -> KeyRegistration {
  KeyRegistration::new(self.pk, self.pop)
}

///|
/// Opaque structurally validated epoch roster (`1 <= n <= 1024`), enforcing:
/// - strictly ascending distinct `member_id[32]`
/// - positive weights with checked `total_weight : UInt64`
/// - pairwise distinct structurally canonical non-identity G2 public key encodings (`PXP-005`)
/// - exact `membership_digest` agreement with `params.membership_digest`
/// - canonical `roster_digest = SHA256("PXP-ROSTER-v1" || ppid || roster_bytes)`.
/// Note: pure-MoonBit checks are structural wire/digest checks; cryptographic
/// BLS12-381 prime-order subgroup membership (`blst_p2_in_g2`, `blst_p1_in_g1`) and
/// Proof-of-Possession pairing checks (`KeyVerify`) occur at the native `blst` boundary.
#derive(Debug, Eq)
pub struct Roster {
  priv ppid : Bytes32
  priv entries : Array[RosterEntry]
  priv total_weight : UInt64
  priv membership_digest : Bytes32
  priv encoded : Bytes
  priv roster_digest : Bytes32
}

///|
pub fn Roster::new(
  params : Params,
  entries : Array[RosterEntry],
) -> Result[Roster, CoreError] {
  let n = entries.length()
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > MAX_ROSTER_LEN {
    return Err(RosterTooLarge)
  }
  let mut total_weight = 0UL
  let copied : Array[RosterEntry] = Array(capacity=n)
  let mem_entries : Array[MemberEntry] = Array(capacity=n)
  let rw = ByteWriter::new(2 + n * ROSTER_ENTRY_LEN)
  rw.write_u16_be(n)
  for i = 0; i < n; i = i + 1 {
    let e = entries[i]
    if e.weight == 0UL {
      return Err(ZeroWeight)
    }
    if i > 0 {
      let cmp = entries[i - 1].member_id.compare(e.member_id)
      if cmp == 0 {
        return Err(DuplicateMemberId)
      }
      if cmp > 0 {
        return Err(UnsortedMemberIds)
      }
    }
    // Enforce pairwise distinct canonical public keys across the entire roster.
    for j = 0; j < i; j = j + 1 {
      if entries[j].pk == e.pk {
        return Err(DuplicatePublicKey)
      }
    }
    total_weight = match checked_add_u64(total_weight, e.weight) {
      Err(_) => return Err(WeightOverflow)
      Ok(s) => s
    }
    let me = match MemberEntry::new(e.member_id, e.weight) {
      Err(err) => return Err(err)
      Ok(v) => v
    }
    mem_entries.push(me)
    copied.push(e)
    rw.write_bytes(e.member_id.as_bytes())
    rw.write_u64_be(e.weight)
    rw.write_bytes(e.pk.as_bytes())
    rw.write_bytes(e.pop.as_bytes())
  }
  let membership = match Membership::new(mem_entries) {
    Err(err) => return Err(err)
    Ok(m) => m
  }
  if membership.digest() != params.membership_digest() {
    return Err(MembershipDigestMismatch)
  }
  let encoded = rw.to_bytes()
  let dw = ByteWriter::new(DOMAIN_ROSTER.length() + BYTES32_LEN + encoded.length())
  dw.write_ascii(DOMAIN_ROSTER)
  dw.write_bytes(params.ppid().as_bytes())
  dw.write_bytes(encoded)
  let roster_digest = sha256(dw.to_bytes())
  Ok({
    ppid: params.ppid(),
    entries: copied,
    total_weight,
    membership_digest: membership.digest(),
    encoded,
    roster_digest,
  })
}

///|
/// Decode and validate canonical epoch roster bytes bound to `params`.
pub fn Roster::decode(
  params : Params,
  raw : Bytes,
) -> Result[Roster, CoreError] {
  if raw.length() < 2 {
    return Err(InvalidLength)
  }
  let r = ByteReader::new(raw)
  let n = match r.read_u16_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > MAX_ROSTER_LEN {
    return Err(RosterTooLarge)
  }
  let expected_len = 2 + n * ROSTER_ENTRY_LEN
  if raw.length() < expected_len {
    return Err(InvalidLength)
  }
  if raw.length() > expected_len {
    return Err(TrailingBytes)
  }
  let entries : Array[RosterEntry] = Array(capacity=n)
  for i = 0; i < n; i = i + 1 {
    let id_raw = match r.read_exact(BYTES32_LEN) {
      Err(e) => return Err(e)
      Ok(b) => b
    }
    let member_id = match Bytes32::from_bytes(id_raw) {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    let weight = match r.read_u64_be() {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    let pk_raw = match r.read_exact(G2_COMPRESSED_LEN) {
      Err(e) => return Err(e)
      Ok(b) => b
    }
    let pk = match PubKey::from_bytes(pk_raw) {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    let pop_raw = match r.read_exact(G1_COMPRESSED_LEN) {
      Err(e) => return Err(e)
      Ok(b) => b
    }
    let pop = match PoP::from_bytes(pop_raw) {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    let entry = match RosterEntry::new(member_id, weight, pk, pop) {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    entries.push(entry)
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  Roster::new(params, entries)
}

///|
pub fn Roster::ppid(self : Roster) -> Bytes32 {
  self.ppid
}

///|
pub fn Roster::len(self : Roster) -> Int {
  self.entries.length()
}

///|
pub fn Roster::total_weight(self : Roster) -> UInt64 {
  self.total_weight
}

///|
pub fn Roster::membership_digest(self : Roster) -> Bytes32 {
  self.membership_digest
}

///|
pub fn Roster::roster_digest(self : Roster) -> Bytes32 {
  self.roster_digest
}

///|
pub fn Roster::encode(self : Roster) -> Bytes {
  self.encoded
}

///|
pub fn Roster::entry(self : Roster, index : Int) -> RosterEntry? {
  if index < 0 || index >= self.entries.length() {
    None
  } else {
    Some(self.entries[index])
  }
}

///|
/// Find a member's 0-based index by `member_id` (binary search over sorted roster).
pub fn Roster::index_of_member(self : Roster, member_id : Bytes32) -> Int? {
  let mut lo = 0
  let mut hi = self.entries.length() - 1
  while lo <= hi {
    let mid = lo + (hi - lo) / 2
    let cmp = self.entries[mid].member_id.compare(member_id)
    if cmp == 0 {
      return Some(mid)
    } else if cmp < 0 {
      lo = mid + 1
    } else {
      if mid == 0 {
        return None
      }
      hi = mid - 1
    }
  }
  None
}

///|
/// Verify that no public key in `self` appears in `other` (`PXP-029` fresh distinct keys across epochs).
pub fn Roster::check_disjoint_keys(
  self : Roster,
  other : Roster,
) -> Result[Unit, CoreError] {
  for i = 0; i < self.entries.length(); i = i + 1 {
    let pk = self.entries[i].pk
    for j = 0; j < other.entries.length(); j = j + 1 {
      if pk == other.entries[j].pk {
        return Err(ReusedKeyAcrossEpochs)
      }
    }
  }
  Ok(())
}

///|
/// Opaque validated canonical roster selection (`u16(n) || u16(member_index)[n]`):
/// non-empty, 0-based, `< roster.len()`, strictly increasing (`PXP-005`).
#derive(Debug, Eq)
pub struct RosterSelection {
  priv indices : Array[Int]
  priv encoded : Bytes
}

///|
pub fn RosterSelection::new(
  roster : Roster,
  indices : Array[Int],
) -> Result[RosterSelection, CoreError] {
  let n = indices.length()
  let rlen = roster.len()
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > rlen {
    return Err(InvalidMemberIndex)
  }
  let copied : Array[Int] = Array(capacity=n)
  let w = ByteWriter::new(2 + 2 * n)
  w.write_u16_be(n)
  for i = 0; i < n; i = i + 1 {
    let idx = indices[i]
    if idx < 0 || idx >= rlen {
      return Err(InvalidMemberIndex)
    }
    if i > 0 {
      let prev = indices[i - 1]
      if idx == prev {
        return Err(DuplicateMemberIndex)
      }
      if idx < prev {
        return Err(UnsortedMemberIndices)
      }
    }
    copied.push(idx)
    w.write_u16_be(idx)
  }
  Ok({ indices: copied, encoded: w.to_bytes() })
}

///|
pub fn RosterSelection::decode(
  roster : Roster,
  raw : Bytes,
) -> Result[RosterSelection, CoreError] {
  if raw.length() < 2 {
    return Err(InvalidLength)
  }
  let r = ByteReader::new(raw)
  let n = match r.read_u16_be() {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if n == 0 {
    return Err(EmptyRoster)
  }
  if n > roster.len() {
    return Err(InvalidMemberIndex)
  }
  let expected = 2 + 2 * n
  if raw.length() < expected {
    return Err(InvalidLength)
  }
  if raw.length() > expected {
    return Err(TrailingBytes)
  }
  let indices : Array[Int] = Array(capacity=n)
  for i = 0; i < n; i = i + 1 {
    let idx = match r.read_u16_be() {
      Err(e) => return Err(e)
      Ok(v) => v
    }
    indices.push(idx)
  }
  match r.expect_eof() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  RosterSelection::new(roster, indices)
}

///|
pub fn RosterSelection::len(self : RosterSelection) -> Int {
  self.indices.length()
}

///|
pub fn RosterSelection::index_at(self : RosterSelection, pos : Int) -> Int? {
  if pos < 0 || pos >= self.indices.length() {
    None
  } else {
    Some(self.indices[pos])
  }
}

///|
pub fn RosterSelection::encode(self : RosterSelection) -> Bytes {
  self.encoded
}

///|
/// Sum voting weight of all selected distinct roster members (each member counted exactly once).
pub fn RosterSelection::total_weight(
  self : RosterSelection,
  roster : Roster,
) -> Result[UInt64, CoreError] {
  let mut sum = 0UL
  for i = 0; i < self.indices.length(); i = i + 1 {
    let idx = self.indices[i]
    match roster.entry(idx) {
      None => return Err(InvalidMemberIndex)
      Some(e) =>
        sum = match checked_add_u64(sum, e.weight()) {
          Err(_) => return Err(WeightOverflow)
          Ok(s) => s
        }
    }
  }
  Ok(sum)
}

///|
/// Return the selected distinct `PubKey` list in canonical roster order for `KeyAgg`.
pub fn RosterSelection::selected_keys(
  self : RosterSelection,
  roster : Roster,
) -> Result[Array[PubKey], CoreError] {
  let out : Array[PubKey] = Array(capacity=self.indices.length())
  for i = 0; i < self.indices.length(); i = i + 1 {
    match roster.entry(self.indices[i]) {
      None => return Err(InvalidMemberIndex)
      Some(e) => out.push(e.pk())
    }
  }
  Ok(out)
}

///|
/// Signature-byte-independent vote deduplication key (`PXP-027`):
/// `SHA256("PXP-VOTE-ID-v1" || network_id[32] || u64(epoch) || u64(slot) || statement_digest[32] || member_id[32])`.
#derive(Debug, Eq)
pub struct VoteId {
  priv digest : Bytes32
}

///|
pub fn VoteId::compute(
  params : Params,
  roster : Roster,
  msg : FramedMessage,
  member_index : Int,
) -> Result[VoteId, CoreError] {
  if msg.ppid() != params.ppid() || roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if msg.roster_digest() != roster.roster_digest() {
    return Err(RosterDigestMismatch)
  }
  let entry = match roster.entry(member_index) {
    None => return Err(InvalidMemberIndex)
    Some(e) => e
  }
  let w = ByteWriter::new(14 + 32 + 8 + 8 + 32 + 32)
  w.write_ascii("PXP-VOTE-ID-v1")
  w.write_bytes(params.network_id().as_bytes())
  w.write_u64_be(params.epoch())
  w.write_u64_be(msg.slot())
  w.write_bytes(msg.statement_digest().as_bytes())
  w.write_bytes(entry.member_id().as_bytes())
  Ok({ digest: sha256(w.to_bytes()) })
}

///|
pub fn VoteId::digest(self : VoteId) -> Bytes32 {
  self.digest
}

///|
/// Signature-byte-independent certificate identity (`PXP-027`):
/// `SHA256("PXP-CERT-ID-v1" || ppid[32] || roster_digest[32] || statement_digest[32] || selection_bytes)`.
#derive(Debug, Eq)
pub struct CertificateId {
  priv digest : Bytes32
}

///|
pub fn CertificateId::compute(
  params : Params,
  roster : Roster,
  msg : FramedMessage,
  selection : RosterSelection,
) -> Result[CertificateId, CoreError] {
  if msg.ppid() != params.ppid() || roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if msg.roster_digest() != roster.roster_digest() {
    return Err(RosterDigestMismatch)
  }
  let sel_bytes = selection.encode()
  let w = ByteWriter::new(14 + 32 + 32 + 32 + sel_bytes.length())
  w.write_ascii("PXP-CERT-ID-v1")
  w.write_bytes(params.ppid().as_bytes())
  w.write_bytes(roster.roster_digest().as_bytes())
  w.write_bytes(msg.statement_digest().as_bytes())
  w.write_bytes(sel_bytes)
  Ok({ digest: sha256(w.to_bytes()) })
}

///|
pub fn CertificateId::digest(self : CertificateId) -> Bytes32 {
  self.digest
}

///|
/// Consensus vote tally adapter deduplicating members by `(network, epoch, slot, statement, member)`
/// regardless of signature bytes (`PXP-027`).
#derive(Debug)
pub struct VoteTally {
  priv params : Params
  priv roster : Roster
  priv msg : FramedMessage
  priv seen_members : FixedArray[Bool]
  priv mut counted_members : Int
  priv mut total_weight : UInt64
}

///|
pub fn VoteTally::new(
  params : Params,
  roster : Roster,
  msg : FramedMessage,
) -> Result[VoteTally, CoreError] {
  if msg.ppid() != params.ppid() || roster.ppid() != params.ppid() {
    return Err(ContextMismatch)
  }
  if msg.roster_digest() != roster.roster_digest() {
    return Err(RosterDigestMismatch)
  }
  Ok({
    params,
    roster,
    msg,
    seen_members: FixedArray::make(roster.len(), false),
    counted_members: 0,
    total_weight: 0UL,
  })
}

///|
/// Record a verified roster member vote; returns `(VoteId, is_new_vote)`.
/// Duplicate votes from the same member (even with different signature bytes or selector aliases)
/// return `is_new_vote = false` and never double-count weight.
pub fn VoteTally::record_member_vote(
  self : VoteTally,
  member_index : Int,
) -> Result[(VoteId, Bool), CoreError] {
  let vid = match VoteId::compute(self.params, self.roster, self.msg, member_index) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  if self.seen_members[member_index] {
    return Ok((vid, false))
  }
  let entry = match self.roster.entry(member_index) {
    None => return Err(InvalidMemberIndex)
    Some(e) => e
  }
  self.total_weight = match checked_add_u64(self.total_weight, entry.weight()) {
    Err(_) => return Err(WeightOverflow)
    Ok(s) => s
  }
  self.seen_members[member_index] = true
  self.counted_members = self.counted_members + 1
  Ok((vid, true))
}

///|
/// Record all members in a validated `RosterSelection`; returns `(CertificateId, newly_counted_members)`.
pub fn VoteTally::record_selection(
  self : VoteTally,
  selection : RosterSelection,
) -> Result[(CertificateId, Int), CoreError] {
  let cid = match
    CertificateId::compute(self.params, self.roster, self.msg, selection) {
    Err(e) => return Err(e)
    Ok(v) => v
  }
  let mut added = 0
  for i = 0; i < selection.len(); i = i + 1 {
    let idx = match selection.index_at(i) {
      None => return Err(InvalidMemberIndex)
      Some(v) => v
    }
    match self.record_member_vote(idx) {
      Err(e) => return Err(e)
      Ok((_, is_new)) => if is_new { added = added + 1 }
    }
  }
  Ok((cid, added))
}

///|
pub fn VoteTally::counted_members(self : VoteTally) -> Int {
  self.counted_members
}

///|
pub fn VoteTally::total_weight(self : VoteTally) -> UInt64 {
  self.total_weight
}
