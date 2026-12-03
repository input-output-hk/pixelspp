// Public-API blackbox conformance tests for hoskinson/pixelspp_custody.
// Verifies public codec contracts, private-field EpochParams constructor (`L-07`),
// PoS schedule preflight, caller-pinned ProviderPinConfig (`M-06`), and status ABI.

///|
fn mk_bytes32(fill : Byte) -> @pixelspp_custody.Bytes32 {
  match @pixelspp_custody.Bytes32::from_bytes(Bytes::make(32, fill)) {
    Some(v) => v
    None => abort("32-byte Bytes32 expected")
  }
}

///|
test "public_api_param_validation_and_preflight" {
  let net = mk_bytes32(b'\x11')
  let mem = mk_bytes32(b'\x22')
  let bcn = mk_bytes32(b'\x33')

  // Reject unsupported ell
  assert_eq(
    @pixelspp_custody.EpochParams::new(
      mode=@pixelspp_custody.SlotTagMode,
      network_id=net,
      epoch=1UL,
      ell=512U,
      k=b'\x04',
      capacity=10U,
      first_slot=0UL,
      membership_digest=mem,
      beacon=bcn,
    ),
    Err(@pixelspp_custody.Invalid),
  )

  // Reject k == 0 or k > 16
  assert_eq(
    @pixelspp_custody.EpochParams::new(
      mode=@pixelspp_custody.SlotTagMode,
      network_id=net,
      epoch=1UL,
      ell=480U,
      k=b'\x00',
      capacity=10U,
      first_slot=0UL,
      membership_digest=mem,
      beacon=bcn,
    ),
    Err(@pixelspp_custody.Invalid),
  )
  assert_eq(
    @pixelspp_custody.EpochParams::new(
      mode=@pixelspp_custody.SlotTagMode,
      network_id=net,
      epoch=1UL,
      ell=480U,
      k=b'\x11',
      capacity=10U,
      first_slot=0UL,
      membership_digest=mem,
      beacon=bcn,
    ),
    Err(@pixelspp_custody.Invalid),
  )

  // Reject capacity > floor(ell / (2*k)) (for ell=480, k=4 -> max capacity = 60)
  assert_eq(
    @pixelspp_custody.EpochParams::new(
      mode=@pixelspp_custody.SlotTagMode,
      network_id=net,
      epoch=1UL,
      ell=480U,
      k=b'\x04',
      capacity=61U,
      first_slot=0UL,
      membership_digest=mem,
      beacon=bcn,
    ),
    Err(@pixelspp_custody.Invalid),
  )

  // Reject mode 0 with non-zero first_slot
  assert_eq(
    @pixelspp_custody.EpochParams::new(
      mode=@pixelspp_custody.MessageMode,
      network_id=net,
      epoch=1UL,
      ell=480U,
      k=b'\x04',
      capacity=10U,
      first_slot=1UL,
      membership_digest=mem,
      beacon=bcn,
    ),
    Err(@pixelspp_custody.Invalid),
  )

  // Reject u64 slot overflow
  assert_eq(
    @pixelspp_custody.EpochParams::new(
      mode=@pixelspp_custody.SlotTagMode,
      network_id=net,
      epoch=1UL,
      ell=480U,
      k=b'\x04',
      capacity=10U,
      first_slot=0xffff_ffff_ffff_fffcUL,
      membership_digest=mem,
      beacon=bcn,
    ),
    Err(@pixelspp_custody.Invalid),
  )

  // Valid PoS params encode to exact 126 bytes, expose read-only getters (`L-07`), and pass preflight
  let valid = match
    @pixelspp_custody.EpochParams::new(
      mode=@pixelspp_custody.SlotTagMode,
      network_id=net,
      epoch=7UL,
      ell=480U,
      k=b'\x04',
      capacity=32U,
      first_slot=1000UL,
      membership_digest=mem,
      beacon=bcn,
    ) {
    Ok(p) => p
    Err(_) => abort("valid params failed")
  }
  assert_eq(valid.mode(), @pixelspp_custody.SlotTagMode)
  assert_eq(valid.epoch(), 7UL)
  assert_eq(valid.ell(), 480U)
  assert_eq(valid.k(), b'\x04')
  assert_eq(valid.capacity(), 32U)
  assert_eq(valid.first_slot(), 1000UL)
  assert_eq(valid.encode().length(), 126)
  match @pixelspp_custody.preflight_pos_schedule(valid) {
    Ok(occ) => assert_true(occ > 0U && occ <= valid.max_occupied())
    Err(e) => abort("preflight failed: code=\{e.to_code()}")
  }

  // Caller-pinned provider config validation (`M-06`)
  let vk = mk_bytes32(b'\xaa')
  let other_vk = mk_bytes32(b'\xbb')
  let qual : @pixelspp_custody.ProductionQualification = {
    provider_id: "hsm-prod",
    pinned_vk: vk,
    attests_persistent_key_destruction: true,
    attests_reset_safety: true,
    attests_session_loss_fencing: true,
    attests_exclusive_ownership: true,
    qualification_receipt_digest: mk_bytes32(b'\xcc'),
  }
  assert_eq(
    @pixelspp_custody.ProviderPinConfig::new(
      @pixelspp_custody.TestOnly("sim"),
      vk,
    ).check_production_gate(),
    Err(@pixelspp_custody.Policy),
  )
  assert_eq(
    @pixelspp_custody.ProviderPinConfig::new(
      @pixelspp_custody.Production(qual),
      other_vk,
    ).check_production_gate(),
    Err(@pixelspp_custody.Policy),
  )
  assert_eq(
    @pixelspp_custody.ProviderPinConfig::new(
      @pixelspp_custody.Production(qual),
      vk,
    ).check_production_gate(),
    Ok(qual),
  )
}

///|
test "public_api_wal_and_anchor_wire_roundtrip" {
  let id = mk_bytes32(b'\x44')
  let prev = mk_bytes32(b'\x55')
  let snap = mk_bytes32(b'\x66')

  let wal : @pixelspp_custody.WalIntentRecord = {
    identity: id,
    epoch: 3UL,
    generation: 9UL,
    previous_anchor_digest: prev,
    snapshot_digest: snap,
  }
  let wal_bytes = wal.encode()
  assert_eq(wal_bytes.length(), 120)
  assert_eq(@pixelspp_custody.WalIntentRecord::decode_at(wal_bytes, 0), Ok(wal))

  let att = mk_bytes32(b'\x77').to_bytes()
  let anc : @pixelspp_custody.AnchorRecord = {
    identity: id,
    epoch: 3UL,
    generation: 9UL,
    previous_anchor_digest: prev,
    snapshot_digest: snap,
    attestation: att,
  }
  let anc_bytes = match anc.encode() {
    Ok(b) => b
    Err(_) => abort("anchor encode failed")
  }
  assert_eq(anc_bytes.length(), 156)
  assert_eq(@pixelspp_custody.AnchorRecord::decode(anc_bytes), Ok(anc))
  assert_eq(anc.prefix_bytes().length(), 120)
}

///|
test "public_api_status_codes_match_design_c11_abi" {
  assert_eq(@pixelspp_custody.CustodyStatus::Ok.to_code(), 0)
  assert_eq(@pixelspp_custody.CustodyStatus::Invalid.to_code(), 1)
  assert_eq(@pixelspp_custody.CustodyStatus::Punctured.to_code(), 2)
  assert_eq(@pixelspp_custody.CustodyStatus::Limit.to_code(), 3)
  assert_eq(@pixelspp_custody.CustodyStatus::NotReady.to_code(), 4)
  assert_eq(@pixelspp_custody.CustodyStatus::Policy.to_code(), 5)
  assert_eq(@pixelspp_custody.CustodyStatus::Resource.to_code(), 6)
  assert_eq(@pixelspp_custody.CustodyStatus::Entropy.to_code(), 7)
  assert_eq(@pixelspp_custody.CustodyStatus::Storage.to_code(), 8)
  assert_eq(@pixelspp_custody.CustodyStatus::Fenced.to_code(), 9)
  assert_eq(@pixelspp_custody.CustodyStatus::CryptoFault.to_code(), 10)
  assert_eq(@pixelspp_custody.CustodyStatus::HashFailure.to_code(), 11)
}
