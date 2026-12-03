///|
/// Comprehensive blackbox protocol test suite for `libs/pixelspp_core`
/// (`PXP-001`..`PXP-007`, `PXP-021`, `PXP-027`..`PXP-029`, `PXP-032`).

///|
fn mk_bytes32(fill : Byte) -> @pixelspp_core.Bytes32 {
  @pixelspp_core.Bytes32::from_bytes(Bytes::from_array(FixedArray::make(32, fill))).unwrap()
}

///|
fn mk_member_id(tag : Int) -> @pixelspp_core.Bytes32 {
  let arr = FixedArray::make(32, b'\x00')
  arr[31] = (tag & 0xFF).to_byte()
  @pixelspp_core.Bytes32::from_bytes(Bytes::from_array(arr)).unwrap()
}

///|
fn mk_g1(tag : Int) -> @pixelspp_core.G1Point {
  let arr = FixedArray::make(48, b'\x00')
  arr[0] = b'\x80'
  arr[1] = b'\x01'
  arr[47] = (tag & 0xFF).to_byte()
  @pixelspp_core.G1Point::from_bytes(Bytes::from_array(arr)).unwrap()
}

///|
fn mk_g2(tag : Int) -> @pixelspp_core.G2Point {
  let arr = FixedArray::make(96, b'\x00')
  arr[0] = b'\x80'
  arr[1] = b'\x02'
  arr[47] = (tag & 0xFF).to_byte()
  arr[48] = b'\x01'
  arr[95] = ((tag ^ 0x33) & 0xFF).to_byte()
  @pixelspp_core.G2Point::from_bytes(Bytes::from_array(arr)).unwrap()
}

///|
fn mk_pk(tag : Int) -> @pixelspp_core.PubKey {
  @pixelspp_core.PubKey::from_bytes(mk_g2(tag).as_bytes()).unwrap()
}

///|
fn mk_pop(tag : Int) -> @pixelspp_core.PoP {
  @pixelspp_core.PoP::from_bytes(mk_g1(tag).as_bytes()).unwrap()
}

///|
fn mk_sample_membership() -> @pixelspp_core.Membership {
  @pixelspp_core.Membership::new([
    @pixelspp_core.MemberEntry::new(mk_member_id(1), 100UL).unwrap(),
    @pixelspp_core.MemberEntry::new(mk_member_id(2), 200UL).unwrap(),
    @pixelspp_core.MemberEntry::new(mk_member_id(3), 300UL).unwrap(),
  ]).unwrap()
}

///|
fn mk_sample_roster(
  params : @pixelspp_core.Params,
  key_base : Int,
) -> @pixelspp_core.Roster {
  @pixelspp_core.Roster::new(params, [
    @pixelspp_core.RosterEntry::new(
      mk_member_id(1),
      100UL,
      mk_pk(key_base + 1),
      mk_pop(key_base + 1),
    ).unwrap(),
    @pixelspp_core.RosterEntry::new(
      mk_member_id(2),
      200UL,
      mk_pk(key_base + 2),
      mk_pop(key_base + 2),
    ).unwrap(),
    @pixelspp_core.RosterEntry::new(
      mk_member_id(3),
      300UL,
      mk_pk(key_base + 3),
      mk_pop(key_base + 3),
    ).unwrap(),
  ]).unwrap()
}

///|
fn with_trailing_byte(src : Bytes) -> Bytes {
  let n = src.length()
  let out = FixedArray::make(n + 1, b'\x00')
  for i = 0; i < n; i = i + 1 {
    out[i] = src[i]
  }
  out[n] = b'\xAA'
  Bytes::from_array(out)
}

///|
fn truncate_one(src : Bytes) -> Bytes {
  let n = src.length() - 1
  let out = FixedArray::make(n, b'\x00')
  for i = 0; i < n; i = i + 1 {
    out[i] = src[i]
  }
  Bytes::from_array(out)
}

///|
test "PXP-001: validated parameter profiles, boundaries, and checked arithmetic" {
  let net = mk_bytes32(b'\x11')
  let mem = mk_bytes32(b'\x22')
  let bcn = mk_bytes32(b'\x33')

  // All three supported Bloom profiles & exact capacity upper bounds.
  let p_small_k1 = @pixelspp_core.Params::new(
    @pixelspp_core.Mode::Message,
    net,
    1UL,
    480U,
    1,
    240U,
    0UL,
    mem,
    bcn,
  ).unwrap()
  assert_eq(p_small_k1.encode().length(), 126)
  assert_eq(p_small_k1.max_occupied_positions(), 240U)
  assert_eq(
    @pixelspp_core.Params::decode(p_small_k1.encode()),
    Ok(p_small_k1),
  )

  let p_small_k16 = @pixelspp_core.Params::new(
    @pixelspp_core.Mode::SlotTag,
    net,
    2UL,
    480U,
    16,
    15U,
    100UL,
    mem,
    bcn,
  ).unwrap()
  assert_eq(p_small_k16.max_occupied_positions(), 240U)
  assert_eq(p_small_k16.last_slot(), 114UL)

  let p_med_k16 = @pixelspp_core.Params::new(
    @pixelspp_core.Mode::SlotTag,
    net,
    3UL,
    14380U,
    16,
    449U,
    1000UL,
    mem,
    bcn,
  ).unwrap()
  assert_eq(p_med_k16.max_occupied_positions(), 7184U)

  let p_large_k16 = @pixelspp_core.Params::new(
    @pixelspp_core.Mode::SlotTag,
    net,
    4UL,
    76704U,
    16,
    2397U,
    5000UL,
    mem,
    bcn,
  ).unwrap()
  assert_eq(p_large_k16.max_occupied_positions(), 38352U)

  // Reject unsupported ell, invalid k (0, 17), invalid capacity (0, > floor(ell/(2k))).
  assert_eq(
    @pixelspp_core.Params::new(Message, net, 1UL, 512U, 4, 10U, 0UL, mem, bcn),
    Err(@pixelspp_core.CoreError::UnsupportedEll),
  )
  assert_eq(
    @pixelspp_core.Params::new(Message, net, 1UL, 480U, 0, 10U, 0UL, mem, bcn),
    Err(@pixelspp_core.CoreError::InvalidK),
  )
  assert_eq(
    @pixelspp_core.Params::new(Message, net, 1UL, 480U, 17, 10U, 0UL, mem, bcn),
    Err(@pixelspp_core.CoreError::InvalidK),
  )
  assert_eq(
    @pixelspp_core.Params::new(Message, net, 1UL, 480U, 16, 0U, 0UL, mem, bcn),
    Err(@pixelspp_core.CoreError::InvalidCapacity),
  )
  assert_eq(
    @pixelspp_core.Params::new(Message, net, 1UL, 480U, 16, 16U, 0UL, mem, bcn),
    Err(@pixelspp_core.CoreError::InvalidCapacity),
  )
  assert_eq(
    @pixelspp_core.Params::new(Message, net, 1UL, 480U, 1, 241U, 0UL, mem, bcn),
    Err(@pixelspp_core.CoreError::InvalidCapacity),
  )
  // Message mode requires first_slot == 0.
  assert_eq(
    @pixelspp_core.Params::new(Message, net, 1UL, 480U, 4, 10U, 1UL, mem, bcn),
    Err(@pixelspp_core.CoreError::InvalidFirstSlot),
  )
  // SlotTag checked schedule overflow (`MAX + 1` rejected, `MAX + 0` accepted).
  let max_u64 = 0xFFFF_FFFF_FFFF_FFFFUL
  assert_true(
    @pixelspp_core.Params::new(
      SlotTag,
      net,
      1UL,
      480U,
      4,
      1U,
      max_u64,
      mem,
      bcn,
    ) is Ok(_),
  )
  assert_eq(
    @pixelspp_core.Params::new(
      SlotTag,
      net,
      1UL,
      480U,
      4,
      2U,
      max_u64,
      mem,
      bcn,
    ),
    Err(@pixelspp_core.CoreError::ScheduleOverflow),
  )
  // Wire codec rejects unsupported mode byte, bad magic, truncation, trailing bytes.
  assert_eq(
    @pixelspp_core.Params::decode(truncate_one(p_small_k1.encode())),
    Err(InvalidLength),
  )
  assert_eq(
    @pixelspp_core.Params::decode(with_trailing_byte(p_small_k1.encode())),
    Err(TrailingBytes),
  )
  let bad_mode_arr = FixedArray::make(126, b'\x00')
  let p_bytes = p_small_k1.encode()
  for i = 0; i < 126; i = i + 1 {
    bad_mode_arr[i] = p_bytes[i]
  }
  bad_mode_arr[4] = b'\x02'
  assert_eq(
    @pixelspp_core.Params::decode(Bytes::from_array(bad_mode_arr)),
    Err(UnsupportedMode),
  )
  bad_mode_arr[4] = b'\x00'
  bad_mode_arr[0] = b'X'
  assert_eq(
    @pixelspp_core.Params::decode(Bytes::from_array(bad_mode_arr)),
    Err(BadMagic),
  )
}

///|
test "PXP-008/009: all supported arena tiers and checked page-rounded geometry" {
  // Small: 480 * 576 = 276,480; G1 affine = 46,080 (45 KiB).
  let g_small = @pixelspp_core.ArenaGeometry::compute(Small, 4096UL, 8192UL).unwrap()
  assert_eq(g_small.slot_triple_bytes(), 276480UL)
  assert_eq(@pixelspp_core.ArenaTier::Small.g1_affine_ref_bytes(), 46080UL)
  assert_eq(g_small.slot_interior_bytes(), 278528UL) // ceil(276480/4096)*4096 = 68*4096
  assert_eq(g_small.scratch_interior_bytes(), 8192UL)
  assert_eq(g_small.stack_interior_bytes(), 1048576UL)
  assert_eq(g_small.total_mlock_bytes(), 278528UL + 8192UL + 1048576UL)
  assert_eq(g_small.total_mmap_bytes(), g_small.total_mlock_bytes() + 6UL * 4096UL)

  // Medium: 14,380 * 576 = 8,282,880; 64 KiB page rounding (aarch64).
  let g_med = @pixelspp_core.ArenaGeometry::compute(Medium, 65536UL, 8192UL).unwrap()
  assert_eq(g_med.slot_triple_bytes(), 8282880UL)
  assert_eq(g_med.slot_interior_bytes(), 8323072UL) // 127 * 65536
  assert_eq(g_med.scratch_interior_bytes(), 65536UL)
  assert_eq(g_med.stack_interior_bytes(), 1048576UL)

  // Large: 76,704 * 576 = 44,181,504; exact multiple of 4096 (10786.5 -> 10787 * 4096 = 44183552).
  let g_large = @pixelspp_core.ArenaGeometry::compute(Large, 4096UL, 4096UL).unwrap()
  assert_eq(g_large.slot_triple_bytes(), 44181504UL)
  assert_eq(@pixelspp_core.ArenaTier::Large.g1_affine_ref_bytes(), 7363584UL)
  assert_eq(g_large.slot_interior_bytes(), 44183552UL)
  // Scratch below minimum 8 KiB is floored up to 8192.
  assert_eq(g_large.scratch_interior_bytes(), 8192UL)

  // Reject invalid page sizes (0, 2048, non-power-of-two 6000) and overflow.
  assert_eq(
    @pixelspp_core.ArenaGeometry::compute(Small, 0UL, 8192UL),
    Err(InvalidPageSize),
  )
  assert_eq(
    @pixelspp_core.ArenaGeometry::compute(Small, 2048UL, 8192UL),
    Err(InvalidPageSize),
  )
  assert_eq(
    @pixelspp_core.ArenaGeometry::compute(Small, 6000UL, 8192UL),
    Err(InvalidPageSize),
  )
  assert_eq(
    @pixelspp_core.ArenaGeometry::compute(Small, 4096UL, 0xFFFF_FFFF_FFFF_FFFFUL),
    Err(ArithmeticOverflow),
  )
}

///|
test "PXP-002/003/004: independent Bloom hashing (no KM), k=1, k=16, repeated positions, invalid selectors" {
  let net = mk_bytes32(b'\x11')
  let mem = mk_bytes32(b'\x22')
  let bcn = mk_bytes32(b'\x33')
  let p16 = @pixelspp_core.Params::new(
    SlotTag,
    net,
    5UL,
    480U,
    16,
    10U,
    100UL,
    mem,
    bcn,
  ).unwrap()
  // Cross-check ppid & salt against independent oracle computation.
  assert_eq(
    p16.ppid().to_hex(),
    "697c94bb1dc2dd4631cbc394b95b581389362a3ec3da3e19c02517436895d366",
  )
  assert_eq(
    p16.salt().to_hex(),
    "d81753aa60345b792cef09ccb73dc5003571dc195c289cc6fdc20f9d63f2739b",
  )

  // Exact independent k=16 positions for (epoch=5, slot=100).
  let tag100 = @pixelspp_core.PunctureTag::for_pos_slot(p16, 100UL).unwrap()
  assert_eq(tag100.as_bytes().length(), 16)
  let pos100 = @pixelspp_core.bloom_positions(p16, tag100).unwrap()
  let expected100 : Array[UInt] = [
    428U, 88U, 130U, 397U, 69U, 389U, 128U, 29U, 406U, 26U, 372U, 355U, 157U, 49U,
    1U, 252U,
  ]
  assert_eq(pos100.length(), 16)
  for i = 0; i < 16; i = i + 1 {
    assert_eq(pos100[i].value(), expected100[i])
  }
  // Explicitly confirm independent domain-separated hashing is NOT Kirsch-Mitzenmacher.
  let km2 = (pos100[0].value() + 2U * pos100[1].value()) % 480U
  assert_eq(pos100[2].value() != km2, true)

  // Min-live selector chooses (position=1, selector=14), then after marking 1 picks (26, 9).
  let bs = @pixelspp_core.BloomBitset::empty(p16)
  let sel1 = bs.select_min_live(p16, tag100).unwrap()
  assert_eq(sel1.position().value(), 1U)
  assert_eq(sel1.selector().value(), 14)
  ignore(bs.mark_positions([sel1.position()]))
  let sel2 = bs.select_min_live(p16, tag100).unwrap()
  assert_eq(sel2.position().value(), 26U)
  assert_eq(sel2.selector().value(), 9)

  // Organic repeated Bloom position at slot 107: position 166 repeats at selectors 5 and 7!
  let tag107 = @pixelspp_core.PunctureTag::for_pos_slot(p16, 107UL).unwrap()
  let pos107 = @pixelspp_core.bloom_positions(p16, tag107).unwrap()
  assert_eq(pos107[5].value(), 166U)
  assert_eq(pos107[7].value(), 166U)
  let bs107 = @pixelspp_core.BloomBitset::empty(p16)
  // Count of distinct new bits is 15, NOT 16!
  assert_eq(bs107.count_new_bits(pos107), 15U)
  // Mark every position < 166 in pos107; tie-breaking MUST pick (166, 5) over (166, 7)!
  let lower : Array[@pixelspp_core.BloomPosition] = []
  for i = 0; i < pos107.length(); i = i + 1 {
    if pos107[i].value() < 166U {
      lower.push(pos107[i])
    }
  }
  ignore(bs107.mark_positions(lower))
  let tie = bs107.select_min_live(p16, tag107).unwrap()
  assert_eq(tie.position().value(), 166U)
  assert_eq(tie.selector().value(), 5)

  // Synthetic repeated-position tie-breaking and full-puncture check for k=4.
  let p4 = @pixelspp_core.Params::new(Message, net, 1UL, 480U, 4, 20U, 0UL, mem, bcn).unwrap()
  let bs4 = @pixelspp_core.BloomBitset::empty(p4)
  let q100 = @pixelspp_core.BloomPosition::new(p4, 100U).unwrap()
  let q42 = @pixelspp_core.BloomPosition::new(p4, 42U).unwrap()
  let q10 = @pixelspp_core.BloomPosition::new(p4, 10U).unwrap()
  // Positions: [100, 42, 42, 10]
  assert_eq(bs4.select_min_live_from_positions(p4, [q100, q42, q42, q10]).unwrap().selector().value(), 3)
  ignore(bs4.mark_positions([q10]))
  let tie4 = bs4.select_min_live_from_positions(p4, [q100, q42, q42, q10]).unwrap()
  assert_eq(tie4.position().value(), 42U)
  assert_eq(tie4.selector().value(), 1) // selector 1 beats selector 2 on tie!
  ignore(bs4.mark_positions([q42, q100]))
  assert_eq(
    bs4.select_min_live_from_positions(p4, [q100, q42, q42, q10]),
    Err(Punctured),
  )

  // k=1 single-selector behavior and invalid selector rejection (`-1`, `k`, `255`).
  let p1 = @pixelspp_core.Params::new(Message, net, 1UL, 480U, 1, 20U, 0UL, mem, bcn).unwrap()
  assert_true(@pixelspp_core.Selector::new(p1, 0) is Ok(_))
  assert_eq(@pixelspp_core.Selector::new(p1, -1), Err(SelectorOutOfRange))
  assert_eq(@pixelspp_core.Selector::new(p1, 1), Err(SelectorOutOfRange))
  assert_true(@pixelspp_core.Selector::new(p16, 15) is Ok(_))
  assert_eq(@pixelspp_core.Selector::new(p16, 16), Err(SelectorOutOfRange))
  assert_eq(@pixelspp_core.Selector::new(p16, 255), Err(SelectorOutOfRange))

  // Transparent base DSTs `0..3` valid and distinct; out-of-range rejected (`PXP-028`).
  let d0 = @pixelspp_core.base_dst(0).unwrap()
  let d1 = @pixelspp_core.base_dst(1).unwrap()
  let d2 = @pixelspp_core.base_dst(2).unwrap()
  let d3 = @pixelspp_core.base_dst(3).unwrap()
  assert_eq(d0 != d1 && d1 != d2 && d2 != d3 && d0 != d3, true)
  assert_eq(@pixelspp_core.base_dst(-1), Err(InvalidBaseIndex))
  assert_eq(@pixelspp_core.base_dst(4), Err(InvalidBaseIndex))
}

///|
test "PXP-021: distinct full messages under one PoS slot tag share Bloom tag but have distinct H3" {
  let mem = mk_sample_membership()
  let net = mk_bytes32(b'\x11')
  let bcn = mk_bytes32(b'\x44')
  let params = @pixelspp_core.Params::new(
    SlotTag,
    net,
    12UL,
    480U,
    8,
    10U,
    500UL,
    mem.digest(),
    bcn,
  ).unwrap()
  let roster = mk_sample_roster(params, 10)
  let block_a = @pixelspp_core.FramedMessage::new(
    params,
    roster.roster_digest(),
    500UL,
    b"equivocating-block-A",
  ).unwrap()
  let block_b = @pixelspp_core.FramedMessage::new(
    params,
    roster.roster_digest(),
    500UL,
    b"equivocating-block-B",
  ).unwrap()
  // Same canonical 16-byte PoS slot tag and identical Bloom positions.
  let tag_a = @pixelspp_core.PunctureTag::from_message(params, block_a).unwrap()
  let tag_b = @pixelspp_core.PunctureTag::from_message(params, block_b).unwrap()
  assert_eq(tag_a, tag_b)
  assert_eq(
    @pixelspp_core.bloom_positions(params, tag_a),
    @pixelspp_core.bloom_positions(params, tag_b),
  )
  // Full messages and H_3(m) hashes MUST differ!
  assert_eq(block_a != block_b, true)
  let h3_a = @pixelspp_core.hash_h3_scalar(block_a).unwrap()
  let h3_b = @pixelspp_core.hash_h3_scalar(block_b).unwrap()
  assert_eq(h3_a != h3_b, true)

  // Empty payload and out-of-schedule slot rejected.
  assert_eq(
    @pixelspp_core.FramedMessage::new(params, roster.roster_digest(), 500UL, b""),
    Err(EmptyPayload),
  )
  assert_eq(
    @pixelspp_core.FramedMessage::new(
      params,
      roster.roster_digest(),
      499UL,
      b"early",
    ),
    Err(InvalidSlotForMode),
  )
  assert_eq(
    @pixelspp_core.FramedMessage::new(
      params,
      roster.roster_digest(),
      510UL,
      b"late",
    ),
    Err(InvalidSlotForMode),
  )
  // Burning slot 500 for block_a MUST refuse block_b on the same slot (`Punctured`).
  let manifest = @pixelspp_core.Manifest::new(params, roster).unwrap()
  let signer = @pixelspp_core.SignerSyncState::join(manifest, mk_member_id(1)).unwrap()
  let empty_log = @pixelspp_core.FinalizedLog::new(manifest, []).unwrap()
  signer
  .reconcile_log(empty_log, 0U, @pixelspp_core.initial_history_head(params.ppid()))
  .unwrap()
  assert_true(signer.admit_and_burn_sign(block_a) is Ok(_))
  assert_eq(signer.admit_and_burn_sign(block_b), Err(Punctured))
}

///|
test "PXP-003/005/027: strict wire codecs, roster invariants, incompatible shares, certificate identity" {
  let mem = mk_sample_membership()
  let net = mk_bytes32(b'\xAA')
  let bcn = mk_bytes32(b'\xBB')
  let params = @pixelspp_core.Params::new(
    Message,
    net,
    1UL,
    480U,
    4,
    20U,
    0UL,
    mem.digest(),
    bcn,
  ).unwrap()
  let roster = mk_sample_roster(params, 20)
  assert_eq(@pixelspp_core.Roster::decode(params, roster.encode()), Ok(roster))

  // Empty roster, duplicate member ID, unsorted member IDs, duplicate public keys, zero weight, weight overflow rejected.
  assert_eq(@pixelspp_core.Membership::new([]), Err(EmptyRoster))
  assert_eq(
    @pixelspp_core.MemberEntry::new(mk_member_id(1), 0UL),
    Err(ZeroWeight),
  )
  assert_eq(
    @pixelspp_core.Membership::new([
      @pixelspp_core.MemberEntry::new(mk_member_id(2), 10UL).unwrap(),
      @pixelspp_core.MemberEntry::new(mk_member_id(1), 10UL).unwrap(),
    ]),
    Err(UnsortedMemberIds),
  )
  assert_eq(
    @pixelspp_core.Membership::new([
      @pixelspp_core.MemberEntry::new(mk_member_id(1), 10UL).unwrap(),
      @pixelspp_core.MemberEntry::new(mk_member_id(1), 20UL).unwrap(),
    ]),
    Err(DuplicateMemberId),
  )
  assert_eq(
    @pixelspp_core.Membership::new([
      @pixelspp_core.MemberEntry::new(
        mk_member_id(1),
        0xFFFF_FFFF_FFFF_FFFFUL,
      ).unwrap(),
      @pixelspp_core.MemberEntry::new(mk_member_id(2), 1UL).unwrap(),
    ]),
    Err(WeightOverflow),
  )
  assert_eq(
    @pixelspp_core.Roster::new(params, [
      @pixelspp_core.RosterEntry::new(mk_member_id(1), 100UL, mk_pk(1), mk_pop(1)).unwrap(),
      @pixelspp_core.RosterEntry::new(mk_member_id(2), 200UL, mk_pk(1), mk_pop(2)).unwrap(),
      @pixelspp_core.RosterEntry::new(mk_member_id(3), 300UL, mk_pk(3), mk_pop(3)).unwrap(),
    ]),
    Err(DuplicatePublicKey),
  )

  // Identity G1/G2 points and uncompressed points rejected.
  let inf_g1 = FixedArray::make(48, b'\x00')
  inf_g1[0] = b'\xc0'
  assert_eq(
    @pixelspp_core.PoP::from_bytes(Bytes::from_array(inf_g1)),
    Err(IdentityPoint),
  )
  let uncomp_g1 = FixedArray::make(48, b'\x00')
  uncomp_g1[0] = b'\x00'
  assert_eq(
    @pixelspp_core.PoP::from_bytes(Bytes::from_array(uncomp_g1)),
    Err(InvalidPointEncoding),
  )
  let inf_g2 = FixedArray::make(96, b'\x00')
  inf_g2[0] = b'\xc0'
  assert_eq(
    @pixelspp_core.PubKey::from_bytes(Bytes::from_array(inf_g2)),
    Err(IdentityPoint),
  )

  // KeyRegistration 144-byte exact codec.
  let reg = @pixelspp_core.KeyRegistration::new(mk_pk(9), mk_pop(9))
  assert_eq(reg.encode().length(), 144)
  assert_eq(@pixelspp_core.KeyRegistration::decode(reg.encode()), Ok(reg))
  assert_eq(
    @pixelspp_core.KeyRegistration::decode(truncate_one(reg.encode())),
    Err(InvalidLength),
  )
  assert_eq(
    @pixelspp_core.KeyRegistration::decode(with_trailing_byte(reg.encode())),
    Err(TrailingBytes),
  )

  // Shares, ShareBatch compatibility, and AggregateSignature canonical wire checks.
  let sel0 = @pixelspp_core.Selector::new(params, 0).unwrap()
  let sel1 = @pixelspp_core.Selector::new(params, 1).unwrap()
  let sh0 = @pixelspp_core.Signature::new(params, roster, 0, mk_g1(50), mk_g2(50), sel0).unwrap()
  let sh2 = @pixelspp_core.Signature::new(params, roster, 2, mk_g1(52), mk_g2(52), sel0).unwrap()
  let sh1_mismatch = @pixelspp_core.Signature::new(
    params,
    roster,
    1,
    mk_g1(51),
    mk_g2(51),
    sel1,
  ).unwrap()
  assert_eq(sh0.encode().length(), 183)
  assert_eq(@pixelspp_core.Signature::decode(params, roster, sh0.encode()), Ok(sh0))
  assert_eq(
    @pixelspp_core.Signature::decode(params, roster, with_trailing_byte(sh0.encode())),
    Err(TrailingBytes),
  )

  // ShareBatch rejects empty, duplicate member, and mismatched selector; accepts unsorted & canonicalizes!
  assert_eq(@pixelspp_core.ShareBatch::new(params, roster, []), Err(EmptyRoster))
  assert_eq(
    @pixelspp_core.ShareBatch::new(params, roster, [sh0, sh0]),
    Err(DuplicateMemberIndex),
  )
  assert_eq(
    @pixelspp_core.ShareBatch::new(params, roster, [sh0, sh1_mismatch]),
    Err(SelectorMismatch),
  )
  let batch = @pixelspp_core.ShareBatch::new(params, roster, [sh2, sh0]).unwrap()
  assert_eq(batch.selection().index_at(0), Some(0))
  assert_eq(batch.selection().index_at(1), Some(2))
  assert_eq(
    @pixelspp_core.ShareBatch::decode(params, roster, batch.encode()),
    Ok(batch),
  )

  // RosterSelection rejects empty, unsorted, duplicate, out-of-range.
  assert_eq(@pixelspp_core.RosterSelection::new(roster, []), Err(EmptyRoster))
  assert_eq(
    @pixelspp_core.RosterSelection::new(roster, [2, 0]),
    Err(UnsortedMemberIndices),
  )
  assert_eq(
    @pixelspp_core.RosterSelection::new(roster, [1, 1]),
    Err(DuplicateMemberIndex),
  )
  assert_eq(
    @pixelspp_core.RosterSelection::new(roster, [0, 3]),
    Err(InvalidMemberIndex),
  )

  // Certificate identity is independent of signature bytes (S1, S2, omega) (`PXP-027`).
  let msg = @pixelspp_core.FramedMessage::new(
    params,
    roster.roster_digest(),
    0UL,
    b"statement-payload",
  ).unwrap()
  let cert_a = @pixelspp_core.AggregateSignature::new(
    params,
    roster,
    batch.selection(),
    mk_g1(60),
    mk_g2(60),
    sel0,
  ).unwrap()
  let cert_b = @pixelspp_core.AggregateSignature::new(
    params,
    roster,
    batch.selection(),
    mk_g1(61),
    mk_g2(61),
    sel1,
  ).unwrap()
  assert_eq(cert_a.encode().length(), 183 + 4)
  assert_eq(cert_a.encode() != cert_b.encode(), true)
  assert_eq(
    @pixelspp_core.AggregateSignature::decode(params, roster, cert_a.encode()),
    Ok(cert_a),
  )
  assert_eq(
    @pixelspp_core.AggregateSignature::decode(
      params,
      roster,
      with_trailing_byte(cert_a.encode()),
    ),
    Err(TrailingBytes),
  )
  let env_a = @pixelspp_core.verify_certificate_envelope(
    params, roster, msg, cert_a,
  ).unwrap()
  let env_b = @pixelspp_core.verify_certificate_envelope(
    params, roster, msg, cert_b,
  ).unwrap()
  assert_eq(env_a.certificate_id(), env_b.certificate_id())
  assert_eq(env_a.total_weight(), 400UL) // member 0 (100) + member 2 (300)
  assert_eq(env_b.total_weight(), 400UL)

  // VoteTally deduplicates repeated member votes across distinct signature bytes.
  let tally = @pixelspp_core.VoteTally::new(params, roster, msg).unwrap()
  let (cid1, added1) = tally.record_selection(cert_a.selection()).unwrap()
  let (cid2, added2) = tally.record_selection(cert_b.selection()).unwrap()
  assert_eq(cid1, cid2)
  assert_eq(added1, 2)
  assert_eq(added2, 0)
  assert_eq(tally.counted_members(), 2)
  assert_eq(tally.total_weight(), 400UL)
}

///|
test "PXP-006/007/029: manifest preflight, late join, stale view, empty closure, fencing, cap exhaustion, rotation" {
  let mem = mk_sample_membership()
  let net = mk_bytes32(b'\x11')
  let bcn = mk_bytes32(b'\x33')

  // 1. PoS preflight passes clean schedule (k=1, capacity=5) and catches organic collision (k=1, capacity=80).
  let p_preflight_pass = @pixelspp_core.Params::new(
    SlotTag,
    net,
    9UL,
    480U,
    1,
    5U,
    0UL,
    mem.digest(),
    bcn,
  ).unwrap()
  let pf_ok = @pixelspp_core.preflight_pos_schedule(p_preflight_pass).unwrap()
  assert_eq(pf_ok.slots_checked(), 5U)
  assert_eq(pf_ok.final_occupied_positions(), 5U)
  let p_preflight_fail = @pixelspp_core.Params::new(
    SlotTag,
    net,
    9UL,
    480U,
    1,
    80U,
    0UL,
    mem.digest(),
    bcn,
  ).unwrap()
  assert_eq(
    @pixelspp_core.preflight_pos_schedule(p_preflight_fail),
    Err(SchedulePreflightFailed),
  )
  // Manifest::new also enforces PoS preflight and rejects colliding epochs before activation!
  let r_fail = mk_sample_roster(p_preflight_fail, 70)
  assert_eq(
    @pixelspp_core.Manifest::new(p_preflight_fail, r_fail),
    Err(SchedulePreflightFailed),
  )

  // 2. Active PoS epoch (capacity=3, slots 100..102) with manifest encode/decode round-trip.
  let p_ep1 = @pixelspp_core.Params::new(
    SlotTag,
    net,
    1UL,
    480U,
    4,
    3U,
    100UL,
    mem.digest(),
    bcn,
  ).unwrap()
  let r_ep1 = mk_sample_roster(p_ep1, 10)
  let m_ep1 = @pixelspp_core.Manifest::new(p_ep1, r_ep1).unwrap()
  assert_eq(@pixelspp_core.Manifest::decode(m_ep1.encode()), Ok(m_ep1))

  // Unregistered member cannot join mid-epoch!
  match @pixelspp_core.SignerSyncState::join(m_ep1, mk_member_id(99)) {
    Err(e) => assert_eq(e, UnregisteredMember)
    Ok(_) => fail("expected UnregisteredMember")
  }

  // Consensus has finalized slot 100 (non-empty) and slot 101 (empty closure!).
  let ev0 = @pixelspp_core.FinalizedEvent::SlotClosure(
    0UL,
    100UL,
    true,
    mk_bytes32(b'\x77'),
  )
  let ev1 = @pixelspp_core.FinalizedEvent::SlotClosure(
    1UL,
    101UL,
    false,
    @pixelspp_core.Bytes32::zero(),
  )
  let log_full = @pixelspp_core.FinalizedLog::new(m_ep1, [ev0, ev1]).unwrap()
  assert_eq(@pixelspp_core.FinalizedLog::decode(m_ep1, log_full.encode()), Ok(log_full))
  assert_eq(
    @pixelspp_core.FinalizedLog::decode(m_ep1, with_trailing_byte(log_full.encode())),
    Err(TrailingBytes),
  )

  // Late joiner starts NOT ready; stale view (only 1 of 2 events) holds signer outside Ready.
  let late = @pixelspp_core.SignerSyncState::join(m_ep1, mk_member_id(2)).unwrap()
  assert_eq(late.is_ready(), false)
  let log_stale = @pixelspp_core.FinalizedLog::new(m_ep1, [ev0]).unwrap()
  assert_eq(
    late.reconcile_log(log_stale, 2U, log_full.history_head()),
    Err(FencedStaleView),
  )
  assert_eq(late.is_ready(), false)

  // Reconciling full prefix catches up and enables next eligible slot (102).
  late.reconcile_log(log_full, 2U, log_full.history_head()).unwrap()
  assert_eq(late.is_ready(), true)
  assert_eq(late.closed_slots(), 2U)
  assert_eq(late.burn_count(), 2U)
  assert_eq(late.next_eligible_slot(), Some(102UL))

  // Replay of already-applied closure on anchored prefix is a clean no-op!
  late.apply_finalized_event(ev1).unwrap()
  assert_eq(late.closed_slots(), 2U)

  // Sign slot 102 locally -> local_burn pending -> holds outside Ready -> idempotent closure exhausts epoch!
  let msg102 = @pixelspp_core.FramedMessage::new(
    p_ep1,
    r_ep1.roster_digest(),
    102UL,
    b"final-slot-block",
  ).unwrap()
  assert_true(late.admit_and_burn_sign(msg102) is Ok(_))
  assert_eq(late.local_burn_pending(), true)
  assert_eq(late.is_ready(), false)
  assert_eq(late.burn_count(), 3U)
  // Second attempt on same slot 102 while local burn pending returns Punctured.
  assert_eq(late.admit_and_burn_sign(msg102), Err(Punctured))
  // Finalized closure for slot 102 advances cursor idempotently without double-counting burn_count.
  let ev2 = @pixelspp_core.FinalizedEvent::SlotClosure(
    2UL,
    102UL,
    true,
    msg102.statement_digest(),
  )
  late.apply_finalized_event(ev2).unwrap()
  assert_eq(late.local_burn_pending(), false)
  assert_eq(late.closed_slots(), 3U)
  assert_eq(late.burn_count(), 3U)
  assert_eq(late.is_exhausted(), true)
  assert_eq(late.next_eligible_slot(), None)
  assert_eq(late.admit_and_burn_sign(msg102), Err(LimitExceeded))

  // 3. Conflicting closure and history gap permanently fence signers.
  let s_conflict = @pixelspp_core.SignerSyncState::join(m_ep1, mk_member_id(1)).unwrap()
  s_conflict.reconcile_log(log_full, 2U, log_full.history_head()).unwrap()
  let bad_ev0 = @pixelspp_core.FinalizedEvent::SlotClosure(
    0UL,
    100UL,
    true,
    mk_bytes32(b'\x88'),
  )
  assert_eq(s_conflict.apply_finalized_event(bad_ev0), Err(FencedHistoryConflict))
  assert_eq(s_conflict.is_fenced(), true)
  assert_eq(s_conflict.is_ready(), false)
  assert_eq(s_conflict.admit_and_burn_sign(msg102), Err(Fenced))

  let s_gap = @pixelspp_core.SignerSyncState::join(m_ep1, mk_member_id(3)).unwrap()
  assert_eq(s_gap.apply_finalized_event(ev1), Err(FencedHistoryGap))
  assert_eq(s_gap.is_fenced(), true)

  // 4. Message-mode cap exhaustion (`Punctured` vs `LimitExceeded`) and explicit puncture.
  let p_msg = @pixelspp_core.Params::new(
    Message,
    net,
    10UL,
    480U,
    4,
    2U,
    0UL,
    mem.digest(),
    mk_bytes32(b'\x55'),
  ).unwrap()
  let r_msg = mk_sample_roster(p_msg, 30)
  let m_msg = @pixelspp_core.Manifest::new(p_msg, r_msg).unwrap()
  let sm = @pixelspp_core.SignerSyncState::join(m_msg, mk_member_id(1)).unwrap()
  let empty_msg_log = @pixelspp_core.FinalizedLog::new(m_msg, []).unwrap()
  sm
  .reconcile_log(empty_msg_log, 0U, @pixelspp_core.initial_history_head(p_msg.ppid()))
  .unwrap()
  let fm1 = @pixelspp_core.FramedMessage::new(p_msg, r_msg.roster_digest(), 0UL, b"m1").unwrap()
  let fm2 = @pixelspp_core.FramedMessage::new(p_msg, r_msg.roster_digest(), 0UL, b"m2").unwrap()
  let fm3 = @pixelspp_core.FramedMessage::new(p_msg, r_msg.roster_digest(), 0UL, b"m3").unwrap()
  assert_true(sm.admit_and_burn_sign(fm1) is Ok(_))
  // Re-signing fm1 returns Punctured without incrementing burn_count!
  assert_eq(sm.admit_and_burn_sign(fm1), Err(Punctured))
  assert_eq(sm.burn_count(), 1U)
  // Explicit puncture on fm2 consumes second (final) burn slot.
  assert_true(sm.apply_explicit_puncture(fm2) is Ok(_))
  assert_eq(sm.burn_count(), 2U)
  // fm2 again => Punctured; fresh fm3 => LimitExceeded!
  assert_eq(sm.admit_and_burn_sign(fm2), Err(Punctured))
  assert_eq(sm.admit_and_burn_sign(fm3), Err(LimitExceeded))

  // 5. EpochRegistry: overlapping schedules rejected, reused keys rejected, fresh rotation succeeds!
  let reg = @pixelspp_core.EpochRegistry::new(net)
  reg.admit_epoch(m_ep1).unwrap()

  // Overlapping schedule (slots 102..104 overlaps 100..102 at slot 102) rejected!
  let p_overlap = @pixelspp_core.Params::new(
    SlotTag,
    net,
    2UL,
    480U,
    4,
    3U,
    102UL,
    mem.digest(),
    mk_bytes32(b'\x66'),
  ).unwrap()
  let m_overlap = @pixelspp_core.Manifest::new(
    p_overlap,
    mk_sample_roster(p_overlap, 40),
  ).unwrap()
  assert_eq(reg.admit_epoch(m_overlap), Err(OverlappingSchedule))

  // Non-overlapping schedule (103..105) but REUSING a key from epoch 1 rejected (`PXP-029`)!
  let p_ep2 = @pixelspp_core.Params::new(
    SlotTag,
    net,
    2UL,
    480U,
    4,
    3U,
    103UL,
    mem.digest(),
    mk_bytes32(b'\x67'),
  ).unwrap()
  let r_reused = mk_sample_roster(p_ep2, 10) // same keys as epoch 1!
  let m_reused = @pixelspp_core.Manifest::new(p_ep2, r_reused).unwrap()
  assert_eq(reg.admit_epoch(m_reused), Err(ReusedKeyAcrossEpochs))

  // Fresh keys & non-overlapping schedule => rotation succeeds; old epoch retained for historical verify!
  let m_ep2_fresh = @pixelspp_core.Manifest::new(
    p_ep2,
    mk_sample_roster(p_ep2, 50),
  ).unwrap()
  reg.admit_epoch(m_ep2_fresh).unwrap()
  assert_eq(reg.epoch_count(), 2)
  assert_eq(reg.active_manifest(), Some(m_ep2_fresh))
  assert_eq(reg.manifest_for_epoch(1UL), Some(m_ep1))
  assert_eq(reg.manifest_for_ppid(p_ep1.ppid()), Some(m_ep1))
}

///|
test "PXP-007: active PoS signer local-burn -> closure -> Ready re-enablement & message-mode log replay" {
  let mem = mk_sample_membership()
  let net = mk_bytes32(b'\x21')
  let bcn = mk_bytes32(b'\x22')
  let p_pos = @pixelspp_core.Params::new(
    SlotTag,
    net,
    3UL,
    480U,
    8,
    4U,
    200UL,
    mem.digest(),
    bcn,
  ).unwrap()
  let r_pos = mk_sample_roster(p_pos, 80)
  let m_pos = @pixelspp_core.Manifest::new(p_pos, r_pos).unwrap()
  let signer = @pixelspp_core.SignerSyncState::join(m_pos, mk_member_id(1)).unwrap()
  let log0 = @pixelspp_core.FinalizedLog::new(m_pos, []).unwrap()
  signer
  .reconcile_log(log0, 0U, @pixelspp_core.initial_history_head(p_pos.ppid()))
  .unwrap()
  assert_eq(signer.is_ready(), true)
  assert_eq(signer.next_eligible_slot(), Some(200UL))

  // Local burn on slot 200 holds signer outside Ready; cannot skip ahead to slot 201!
  let b200 = @pixelspp_core.FramedMessage::new(
    p_pos,
    r_pos.roster_digest(),
    200UL,
    b"slot-200",
  ).unwrap()
  let b201 = @pixelspp_core.FramedMessage::new(
    p_pos,
    r_pos.roster_digest(),
    201UL,
    b"slot-201",
  ).unwrap()
  assert_true(signer.admit_and_burn_sign(b200) is Ok(_))
  assert_eq(signer.is_ready(), false)
  assert_eq(signer.admit_and_burn_sign(b201), Err(NotReady))

  // Authenticated closure of slot 200 clears local_burn and re-enables Ready for slot 201!
  signer
  .apply_finalized_event(
    @pixelspp_core.FinalizedEvent::SlotClosure(
      0UL,
      200UL,
      true,
      b200.statement_digest(),
    ),
  )
  .unwrap()
  assert_eq(signer.local_burn_pending(), false)
  assert_eq(signer.is_ready(), true)
  assert_eq(signer.next_eligible_slot(), Some(201UL))
  assert_true(signer.admit_and_burn_sign(b201) is Ok(_))

  // Empty closure with non-zero payload digest MUST be rejected!
  let bad_empty = @pixelspp_core.FinalizedEvent::SlotClosure(
    1UL,
    201UL,
    false,
    mk_bytes32(b'\x01'),
  )
  assert_eq(bad_empty.digest(m_pos), Err(ContextMismatch))

  // Message-mode ordered finalized log encode/decode & late-join replay.
  let p_msg = @pixelspp_core.Params::new(
    Message,
    net,
    4UL,
    480U,
    4,
    5U,
    0UL,
    mem.digest(),
    bcn,
  ).unwrap()
  let r_msg = mk_sample_roster(p_msg, 90)
  let m_msg = @pixelspp_core.Manifest::new(p_msg, r_msg).unwrap()
  let mm0 = @pixelspp_core.FramedMessage::new(
    p_msg,
    r_msg.roster_digest(),
    0UL,
    b"msg-puncture-0",
  ).unwrap()
  let mm1 = @pixelspp_core.FramedMessage::new(
    p_msg,
    r_msg.roster_digest(),
    0UL,
    b"msg-puncture-1",
  ).unwrap()
  let mlog = @pixelspp_core.FinalizedLog::new(m_msg, [
    @pixelspp_core.FinalizedEvent::MessagePuncture(0UL, mm0),
  ]).unwrap()
  assert_eq(@pixelspp_core.FinalizedLog::decode(m_msg, mlog.encode()), Ok(mlog))
  let ms = @pixelspp_core.SignerSyncState::join(m_msg, mk_member_id(2)).unwrap()
  ms.reconcile_log(mlog, 1U, mlog.history_head()).unwrap()
  assert_eq(ms.is_ready(), true)
  // mm0 was already punctured during log replay -> Punctured!
  assert_eq(ms.admit_and_burn_sign(mm0), Err(Punctured))
  // mm1 is fresh -> admitted!
  assert_true(ms.admit_and_burn_sign(mm1) is Ok(_))
}

///|
test "PXP-001/003: Status ABI codes and FramedMessage/Manifest negative wire checks" {
  // Exact C11 ABI status codes 0..11 round-trip.
  for code = 0; code <= 11; code = code + 1 {
    let st = @pixelspp_core.Status::from_code(code).unwrap()
    assert_eq(st.code(), code)
  }
  assert_eq(@pixelspp_core.Status::from_code(-1), None)
  assert_eq(@pixelspp_core.Status::from_code(12), None)

  // FramedMessage negative decoding: wrong ppid, wrong roster_digest, non-zero slot in message mode, trailing bytes.
  let mem = mk_sample_membership()
  let p1 = @pixelspp_core.Params::new(
    Message,
    mk_bytes32(b'\x01'),
    1UL,
    480U,
    4,
    10U,
    0UL,
    mem.digest(),
    mk_bytes32(b'\x02'),
  ).unwrap()
  let p2 = @pixelspp_core.Params::new(
    Message,
    mk_bytes32(b'\x01'),
    2UL,
    480U,
    4,
    10U,
    0UL,
    mem.digest(),
    mk_bytes32(b'\x03'),
  ).unwrap()
  let r1 = mk_sample_roster(p1, 100)
  let r2 = mk_sample_roster(p2, 110)
  let fm = @pixelspp_core.FramedMessage::new(p1, r1.roster_digest(), 0UL, b"hello").unwrap()
  assert_eq(@pixelspp_core.FramedMessage::decode(p1, r1.roster_digest(), fm.encode()), Ok(fm))
  assert_eq(
    @pixelspp_core.FramedMessage::decode(p2, r2.roster_digest(), fm.encode()),
    Err(ContextMismatch),
  )
  assert_eq(
    @pixelspp_core.FramedMessage::decode(p1, mk_bytes32(b'\xFF'), fm.encode()),
    Err(RosterDigestMismatch),
  )
  assert_eq(
    @pixelspp_core.FramedMessage::decode(
      p1,
      r1.roster_digest(),
      with_trailing_byte(fm.encode()),
    ),
    Err(TrailingBytes),
  )
  assert_eq(
    @pixelspp_core.FramedMessage::new(p1, r1.roster_digest(), 1UL, b"bad-slot"),
    Err(InvalidSlotForMode),
  )

  // Manifest negative wire checks: bad magic, bad version, trailing bytes.
  let man = @pixelspp_core.Manifest::new(p1, r1).unwrap()
  let m_bytes = man.encode()
  assert_eq(@pixelspp_core.Manifest::decode(with_trailing_byte(m_bytes)), Err(TrailingBytes))
  assert_eq(@pixelspp_core.Manifest::decode(truncate_one(m_bytes)), Err(InvalidLength))
  let bad_ver = FixedArray::make(m_bytes.length(), b'\x00')
  for i = 0; i < m_bytes.length(); i = i + 1 {
    bad_ver[i] = m_bytes[i]
  }
  bad_ver[7] = b'\x02'
  assert_eq(@pixelspp_core.Manifest::decode(Bytes::from_array(bad_ver)), Err(BadVersion))
  bad_ver[0] = b'Z'
  assert_eq(@pixelspp_core.Manifest::decode(Bytes::from_array(bad_ver)), Err(BadMagic))
}

///|
test "PXP-032: cross-target public codec parity digest" {
  let digest = @pixelspp_core.public_codec_parity_digest()
  assert_eq(digest.as_bytes().length(), 32)
  assert_eq(
    digest.to_hex(),
    "15d7d94a8e8eb5edb675d2a336a09d910e4733fcda6ff70aa23f588cdedae4a5",
  )
}

///|
test "M-10: message-mode signing is refused during stale-view hold" {
  let net = mk_bytes32(b'\x91')
  let mem = mk_sample_membership()
  let params = @pixelspp_core.Params::new(
    Message,
    net,
    42UL,
    480U,
    4,
    10U,
    0UL,
    mem.digest(),
    mk_bytes32(b'\x92'),
  ).unwrap()
  let roster = mk_sample_roster(params, 70)
  let manifest = @pixelspp_core.Manifest::new(params, roster).unwrap()
  let signer = @pixelspp_core.SignerSyncState::join(manifest, mk_member_id(1)).unwrap()

  // Initial empty reconciliation enables Ready.
  let log0 = @pixelspp_core.FinalizedLog::new(manifest, []).unwrap()
  signer
  .reconcile_log(log0, 0U, @pixelspp_core.initial_history_head(params.ppid()))
  .unwrap()
  assert_eq(signer.is_ready(), true)

  let m1 = @pixelspp_core.FramedMessage::new(params, roster.roster_digest(), 0UL, b"msg-before-hold").unwrap()
  let m2 = @pixelspp_core.FramedMessage::new(params, roster.roster_digest(), 0UL, b"msg-during-hold").unwrap()
  let m3 = @pixelspp_core.FramedMessage::new(params, roster.roster_digest(), 0UL, b"msg-after-recover").unwrap()

  assert_true(signer.admit_and_burn_sign(m1) is Ok(_))
  assert_eq(signer.burn_count(), 1U)

  // Stale-view reconciliation (`log.len() < expected_cursor`) holds signer outside Ready.
  let ev0 = @pixelspp_core.FinalizedEvent::MessagePuncture(0UL, m1)
  let log1 = @pixelspp_core.FinalizedLog::new(manifest, [ev0]).unwrap()
  assert_eq(
    signer.reconcile_log(log0, 1U, log1.history_head()),
    Err(FencedStaleView),
  )
  assert_eq(signer.is_ready(), false)

  // Signing MUST be refused while held outside Ready without burning capacity.
  assert_eq(signer.admit_and_burn_sign(m2), Err(NotReady))
  assert_eq(signer.burn_count(), 1U)

  // Reconciling the complete finalized log restores Ready and allows signing again.
  signer.reconcile_log(log1, 1U, log1.history_head()).unwrap()
  assert_eq(signer.is_ready(), true)
  assert_true(signer.admit_and_burn_sign(m3) is Ok(_))
  assert_eq(signer.burn_count(), 2U)
}
