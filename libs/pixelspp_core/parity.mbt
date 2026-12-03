///|
/// Deterministic cross-target public codec parity corpus (`PXP-032`).
/// Exercises every public wire encoder/decoder, Bloom profile (`k=1`, `k=16`),
/// arena tier (`Small`, `Medium`, `Large`), RFC 9380 scalar hash (`H_1`, `H_3`),
/// slot-tag vs message framing, roster/manifest/finalized-log encoding, and
/// certificate identity, hashing the entire canonical transcript into one pinned
/// `Bytes32` digest that must agree bit-for-bit across `native`, `wasm`, `wasm-gc`, and `js`.

///|
fn parity_bytes32(tag : Int) -> Bytes32 {
  let w = ByteWriter::new(16)
  w.write_ascii("PXP-PARITY-B32:")
  w.write_u8(tag)
  sha256(w.to_bytes())
}

///|
fn parity_g1(tag : Int) -> G1Point {
  // Structurally valid compressed non-identity G1 encoding: 0x80 || 0x00 || tag || 0x00..00 (< p).
  let arr = FixedArray::make(G1_COMPRESSED_LEN, b'\x00')
  arr[0] = b'\x80'
  arr[1] = b'\x01'
  arr[47] = (tag & 0xFF).to_byte()
  G1Point::from_bytes(Bytes::from_array(arr)).unwrap()
}

///|
fn parity_g2(tag : Int) -> G2Point {
  // Structurally valid compressed non-identity G2 encoding: c1 < p and c0 < p.
  let arr = FixedArray::make(G2_COMPRESSED_LEN, b'\x00')
  arr[0] = b'\x80'
  arr[1] = b'\x02'
  arr[47] = (tag & 0xFF).to_byte()
  arr[48] = b'\x01'
  arr[95] = ((tag ^ 0x5A) & 0xFF).to_byte()
  G2Point::from_bytes(Bytes::from_array(arr)).unwrap()
}

///|
/// Compute the deterministic cross-target public codec parity digest (`Bytes32`).
pub fn public_codec_parity_digest() -> Bytes32 {
  let w = ByteWriter::new(4096)
  w.write_ascii("PXP-CODEC-PARITY-v1")

  // 1. Arena tier geometry across all 3 supported tiers at 4 KiB and 64 KiB pages.
  let tiers : Array[ArenaTier] = [Small, Medium, Large]
  let page_sizes : Array[UInt64] = [4096UL, 65536UL]
  for ti = 0; ti < tiers.length(); ti = ti + 1 {
    let t = tiers[ti]
    w.write_u32_be(t.ell())
    w.write_u64_be(t.triple_bytes())
    w.write_u64_be(t.g1_affine_ref_bytes())
    for pi = 0; pi < page_sizes.length(); pi = pi + 1 {
      let geom = ArenaGeometry::compute(t, page_sizes[pi], 8192UL).unwrap()
      w.write_u64_be(geom.slot_interior_bytes())
      w.write_u64_be(geom.scratch_interior_bytes())
      w.write_u64_be(geom.stack_interior_bytes())
      w.write_u64_be(geom.total_mlock_bytes())
      w.write_u64_be(geom.total_mmap_bytes())
    }
  }

  // 2. Canonical Membership (sorted member IDs).
  let m0_id = Bytes32::from_hex(
    "0000000000000000000000000000000000000000000000000000000000000001",
  ).unwrap()
  let m1_id = Bytes32::from_hex(
    "0000000000000000000000000000000000000000000000000000000000000002",
  ).unwrap()
  let m2_id = Bytes32::from_hex(
    "0000000000000000000000000000000000000000000000000000000000000003",
  ).unwrap()
  let mem = Membership::new([
    MemberEntry::new(m0_id, 100UL).unwrap(),
    MemberEntry::new(m1_id, 250UL).unwrap(),
    MemberEntry::new(m2_id, 650UL).unwrap(),
  ]).unwrap()
  w.write_bytes(mem.encode())
  w.write_bytes(mem.digest().as_bytes())

  let net_id = parity_bytes32(1)
  let beacon = parity_bytes32(2)

  // 3. Message-mode Params (k=1, ell=480) & SlotTag-mode Params (k=16, ell=14380).
  let p_msg = Params::new(
    Message,
    net_id,
    1UL,
    ELL_SMALL,
    1,
    16U,
    0UL,
    mem.digest(),
    beacon,
  ).unwrap()
  let p_pos = Params::new(
    SlotTag,
    net_id,
    7UL,
    ELL_MEDIUM,
    16,
    12U,
    1000UL,
    mem.digest(),
    beacon,
  ).unwrap()
  let p_large = Params::new(
    SlotTag,
    net_id,
    8UL,
    ELL_LARGE,
    16,
    8U,
    2000UL,
    mem.digest(),
    parity_bytes32(3),
  ).unwrap()
  w.write_bytes(p_msg.encode())
  w.write_bytes(p_msg.ppid().as_bytes())
  w.write_bytes(p_msg.salt().as_bytes())
  w.write_bytes(p_pos.encode())
  w.write_bytes(p_pos.ppid().as_bytes())
  w.write_bytes(p_pos.salt().as_bytes())
  w.write_bytes(p_large.encode())
  w.write_bytes(p_large.ppid().as_bytes())

  // 4. Roster & Manifest (including PoS preflight).
  let pk0 = PubKey::from_bytes(parity_g2(10).as_bytes()).unwrap()
  let pk1 = PubKey::from_bytes(parity_g2(11).as_bytes()).unwrap()
  let pk2 = PubKey::from_bytes(parity_g2(12).as_bytes()).unwrap()
  let pop0 = PoP::from_bytes(parity_g1(20).as_bytes()).unwrap()
  let pop1 = PoP::from_bytes(parity_g1(21).as_bytes()).unwrap()
  let pop2 = PoP::from_bytes(parity_g1(22).as_bytes()).unwrap()
  let reg0 = KeyRegistration::new(pk0, pop0)
  w.write_bytes(reg0.encode())

  let roster_pos = Roster::new(p_pos, [
    RosterEntry::new(m0_id, 100UL, pk0, pop0).unwrap(),
    RosterEntry::new(m1_id, 250UL, pk1, pop1).unwrap(),
    RosterEntry::new(m2_id, 650UL, pk2, pop2).unwrap(),
  ]).unwrap()
  let manifest_pos = Manifest::new(p_pos, roster_pos).unwrap()
  w.write_bytes(roster_pos.encode())
  w.write_bytes(roster_pos.roster_digest().as_bytes())
  w.write_bytes(manifest_pos.encode())
  w.write_bytes(manifest_pos.manifest_digest().as_bytes())

  // 5. Framed messages (two distinct payloads under one PoS slot tag), Bloom positions, H_1, H_3.
  let msg_a = FramedMessage::new(
    p_pos,
    roster_pos.roster_digest(),
    1000UL,
    ascii_to_bytes("block-header-A"),
  ).unwrap()
  let msg_b = FramedMessage::new(
    p_pos,
    roster_pos.roster_digest(),
    1000UL,
    ascii_to_bytes("block-header-B"),
  ).unwrap()
  let tag_a = PunctureTag::from_message(p_pos, msg_a).unwrap()
  let tag_b = PunctureTag::from_message(p_pos, msg_b).unwrap()
  w.write_bytes(msg_a.encode())
  w.write_bytes(msg_b.encode())
  w.write_bytes(tag_a.as_bytes())
  w.write_bytes(tag_b.as_bytes())
  w.write_bytes(hash_h3_scalar(msg_a).unwrap().as_bytes())
  w.write_bytes(hash_h3_scalar(msg_b).unwrap().as_bytes())

  let pos_all = bloom_positions(p_pos, tag_a).unwrap()
  for i = 0; i < pos_all.length(); i = i + 1 {
    w.write_u32_be(pos_all[i].value())
  }
  let bitset = BloomBitset::empty(p_pos)
  let sel = bitset.select_min_live(p_pos, tag_a).unwrap()
  w.write_u32_be(sel.position().value())
  w.write_u8(sel.selector().value())
  w.write_bytes(hash_h1_scalar(p_pos.ppid(), sel.position()).unwrap().as_bytes())

  // 6. Signature shares, ShareBatch, AggregateSignature, VerifiedEnvelope, CertificateId.
  let sh0 = Signature::new(
    p_pos,
    roster_pos,
    0,
    parity_g1(30),
    parity_g2(40),
    sel.selector(),
  ).unwrap()
  let sh2 = Signature::new(
    p_pos,
    roster_pos,
    2,
    parity_g1(31),
    parity_g2(41),
    sel.selector(),
  ).unwrap()
  let batch = ShareBatch::new(p_pos, roster_pos, [sh2, sh0]).unwrap()
  w.write_bytes(sh0.encode())
  w.write_bytes(sh2.encode())
  w.write_bytes(batch.encode())

  let cert = AggregateSignature::new(
    p_pos,
    roster_pos,
    batch.selection(),
    parity_g1(50),
    parity_g2(60),
    sel.selector(),
  ).unwrap()
  w.write_bytes(cert.encode())
  let env = verify_certificate_envelope(p_pos, roster_pos, msg_a, cert).unwrap()
  w.write_u32_be(env.position().value())
  w.write_bytes(env.h1_scalar().as_bytes())
  w.write_bytes(env.h3_scalar().as_bytes())
  w.write_u64_be(env.total_weight())
  w.write_bytes(env.certificate_id().digest().as_bytes())

  // 7. FinalizedLog (non-empty + empty closure) & batch verdict digest.
  let log = FinalizedLog::new(manifest_pos, [
    SlotClosure(0UL, 1000UL, true, msg_a.statement_digest()),
    SlotClosure(1UL, 1001UL, false, Bytes32::zero()),
  ]).unwrap()
  w.write_bytes(log.encode())
  w.write_bytes(log.history_head().as_bytes())
  let verdicts = Bytes::from_array([b'\x00', b'\x01', b'\x00'])
  w.write_bytes(batch_verdict_digest(verdicts, 1U).as_bytes())

  // 8. Message-mode k=1 Bloom position and custody identity.
  let roster_msg = Roster::new(p_msg, [
    RosterEntry::new(m0_id, 100UL, pk0, pop0).unwrap(),
    RosterEntry::new(m1_id, 250UL, pk1, pop1).unwrap(),
    RosterEntry::new(m2_id, 650UL, pk2, pop2).unwrap(),
  ]).unwrap()
  let msg_m0 = FramedMessage::new(
    p_msg,
    roster_msg.roster_digest(),
    0UL,
    ascii_to_bytes("message-mode-payload"),
  ).unwrap()
  let tag_m0 = PunctureTag::from_message(p_msg, msg_m0).unwrap()
  let pos_m0 = bloom_positions(p_msg, tag_m0).unwrap()
  w.write_u32_be(pos_m0[0].value())
  w.write_bytes(custody_identity(net_id, m0_id).as_bytes())

  sha256(w.to_bytes())
}
