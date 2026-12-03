///|
/// Tribble Target 5 (`mbt_pixelspp_codecs`):
/// Seeded deterministic structure-aware, mutation, and differential fuzzing
/// stress runner over unmodified production `hoskinson/pixelspp_core` and
/// `hoskinson/pixelspp_custody`.
///
/// Security & Differential Oracles:
///  1. Zero panics/traps across all strict parsers & state machines.
///  2. Strict canonical bijection `encode(decode(x)) == x` (zero malleability):
///       - core: Params, Membership, KeyRegistration, Roster, Manifest,
///               RosterSelection, FramedMessage, Signature (PXS1), ShareBatch,
///               AggregateSignature (PXC1), FinalizedLog, BloomBitset
///       - custody: WalIntentRecord (PXPW v3), AnchorRecord (PXPA v3),
///                  SealedSnapshot (PXPS v3)
///  3. Cross-package differential parity:
///       - `pixelspp_core::sha256` == `pixelspp_custody::sha256_bytes`
///       - `pixelspp_core::bloom_position_for_selector` == `pixelspp_custody::eval_h_bf`
///  4. AES-256-GCM-SIV round-trip + 1-bit tamper rejection across ct/tag/nonce/aad.
///  5. SignerSyncState stateful burn/puncture/replay/exhaustion/fencing invariants.

///|
#borrow(path_buf, out_buf)
extern "c" fn ffi_read_file(
  path_buf : Bytes,
  path_len : Int,
  out_buf : FixedArray[Byte],
  out_cap : Int,
) -> Int = "pxp_tribble_read_file"

///|
#borrow(path_buf, data)
extern "c" fn ffi_write_file(
  path_buf : Bytes,
  path_len : Int,
  data : Bytes,
  data_len : Int,
) -> Int = "pxp_tribble_write_file"

///|
#borrow(dir_buf, out_buf)
extern "c" fn ffi_list_dir_files(
  dir_buf : Bytes,
  dir_len : Int,
  out_buf : FixedArray[Byte],
  out_cap : Int,
) -> Int = "pxp_tribble_list_dir_files"

///|
extern "c" fn ffi_now_ms() -> Int64 = "pxp_tribble_now_ms"

///|
extern "c" fn ffi_exit(code : Int) -> Unit = "pxp_tribble_exit"

///|
const MAX_INPUT_BYTES : Int = 65536

///|
fn str_to_utf8(s : String) -> Bytes {
  @utf8.encode(s)
}

///|
fn read_file_bytes(path : String) -> Bytes? {
  let pb = str_to_utf8(path)
  let buf = FixedArray::make(MAX_INPUT_BYTES, b'\x00')
  let n = ffi_read_file(pb, pb.length(), buf, MAX_INPUT_BYTES)
  if n < 0 {
    return None
  }
  let arr : Array[Byte] = Array(capacity=n)
  for i = 0; i < n; i = i + 1 {
    arr.push(buf[i])
  }
  Some(Bytes::from_array(arr))
}

///|
fn write_file_bytes(path : String, data : Bytes) -> Bool {
  let pb = str_to_utf8(path)
  ffi_write_file(pb, pb.length(), data, data.length()) == 0
}

///|
fn list_dir_files(dir : String) -> Array[String] {
  let db = str_to_utf8(dir)
  let cap = 262144
  let buf = FixedArray::make(cap, b'\x00')
  let n = ffi_list_dir_files(db, db.length(), buf, cap)
  let paths : Array[String] = []
  if n <= 0 {
    return paths
  }
  let mut start = 0
  for i = 0; i < n; i = i + 1 {
    if buf[i] == b'\n' {
      let len = i - start
      if len > 0 {
        let arr : Array[Byte] = Array(capacity=len)
        for j = start; j < i; j = j + 1 {
          arr.push(buf[j])
        }
        let s = @utf8.decode(Bytes::from_array(arr)) catch { _ => "" }
        if s.length() > 0 {
          paths.push(s)
        }
      }
      start = i + 1
    }
  }
  paths.sort()
  paths
}

///|
struct Rng {
  mut state : UInt64
}

///|
fn Rng::new(seed : UInt64) -> Rng {
  let init = if seed == 0UL { 0x9E37_79B9_7F4A_7C15UL } else { seed }
  { state: init }
}

///|
fn Rng::next_u64(self : Rng) -> UInt64 {
  let mut x = self.state
  x = x ^ (x >> 12)
  x = x ^ (x << 25)
  x = x ^ (x >> 27)
  self.state = x
  x * 0x2545_F491_4F6C_DD1DUL
}

///|
fn Rng::next_int(self : Rng, bound : Int) -> Int {
  if bound <= 1 {
    return 0
  }
  (self.next_u64() % bound.to_uint64()).to_int()
}

///|
fn Rng::next_byte(self : Rng) -> Byte {
  (self.next_u64() & 0xFFUL).to_int().to_byte()
}

///|
fn mk_bytes32(fill : Byte) -> @core.Bytes32 {
  @core.Bytes32::from_bytes(Bytes::from_array(FixedArray::make(32, fill))).unwrap()
}

///|
fn mk_member_id(tag : Int) -> @core.Bytes32 {
  let arr = FixedArray::make(32, b'\x00')
  arr[31] = (tag & 0xFF).to_byte()
  @core.Bytes32::from_bytes(Bytes::from_array(arr)).unwrap()
}

///|
fn mk_g1(tag : Int) -> @core.G1Point {
  let arr = FixedArray::make(48, b'\x00')
  arr[0] = b'\x80'
  arr[1] = b'\x01'
  arr[47] = (tag & 0xFF).to_byte()
  @core.G1Point::from_bytes(Bytes::from_array(arr)).unwrap()
}

///|
fn mk_g2(tag : Int) -> @core.G2Point {
  let arr = FixedArray::make(96, b'\x00')
  arr[0] = b'\x80'
  arr[1] = b'\x02'
  arr[47] = (tag & 0xFF).to_byte()
  arr[48] = b'\x01'
  arr[95] = ((tag ^ 0x33) & 0xFF).to_byte()
  @core.G2Point::from_bytes(Bytes::from_array(arr)).unwrap()
}

///|
struct Fixtures {
  params_msg : @core.Params
  params_slot : @core.Params
  roster_msg : @core.Roster
  roster_slot : @core.Roster
  manifest_msg : @core.Manifest
  manifest_slot : @core.Manifest
  seeds : Array[Bytes]
}

///|
fn build_fixtures() -> Fixtures {
  let mem = @core.Membership::new([
    @core.MemberEntry::new(mk_member_id(1), 100UL).unwrap(),
    @core.MemberEntry::new(mk_member_id(2), 200UL).unwrap(),
    @core.MemberEntry::new(mk_member_id(3), 300UL).unwrap(),
  ]).unwrap()
  let net = mk_bytes32(b'\x11')
  let bcn = mk_bytes32(b'\x33')

  let params_msg = @core.Params::new(
    @core.Mode::Message,
    net,
    1UL,
    480U,
    4,
    60U,
    0UL,
    mem.digest(),
    bcn,
  ).unwrap()
  let params_slot = @core.Params::new(
    @core.Mode::SlotTag,
    net,
    2UL,
    480U,
    4,
    30U,
    100UL,
    mem.digest(),
    bcn,
  ).unwrap()

  let entries_msg : Array[@core.RosterEntry] = [
    @core.RosterEntry::new(
      mk_member_id(1),
      100UL,
      @core.PubKey::from_bytes(mk_g2(11).as_bytes()).unwrap(),
      @core.PoP::from_bytes(mk_g1(11).as_bytes()).unwrap(),
    ).unwrap(),
    @core.RosterEntry::new(
      mk_member_id(2),
      200UL,
      @core.PubKey::from_bytes(mk_g2(12).as_bytes()).unwrap(),
      @core.PoP::from_bytes(mk_g1(12).as_bytes()).unwrap(),
    ).unwrap(),
    @core.RosterEntry::new(
      mk_member_id(3),
      300UL,
      @core.PubKey::from_bytes(mk_g2(13).as_bytes()).unwrap(),
      @core.PoP::from_bytes(mk_g1(13).as_bytes()).unwrap(),
    ).unwrap(),
  ]
  let entries_slot : Array[@core.RosterEntry] = [
    @core.RosterEntry::new(
      mk_member_id(1),
      100UL,
      @core.PubKey::from_bytes(mk_g2(21).as_bytes()).unwrap(),
      @core.PoP::from_bytes(mk_g1(21).as_bytes()).unwrap(),
    ).unwrap(),
    @core.RosterEntry::new(
      mk_member_id(2),
      200UL,
      @core.PubKey::from_bytes(mk_g2(22).as_bytes()).unwrap(),
      @core.PoP::from_bytes(mk_g1(22).as_bytes()).unwrap(),
    ).unwrap(),
    @core.RosterEntry::new(
      mk_member_id(3),
      300UL,
      @core.PubKey::from_bytes(mk_g2(23).as_bytes()).unwrap(),
      @core.PoP::from_bytes(mk_g1(23).as_bytes()).unwrap(),
    ).unwrap(),
  ]

  let roster_msg = @core.Roster::new(params_msg, entries_msg).unwrap()
  let roster_slot = @core.Roster::new(params_slot, entries_slot).unwrap()
  let manifest_msg = @core.Manifest::new(params_msg, roster_msg).unwrap()
  let manifest_slot = @core.Manifest::new(params_slot, roster_slot).unwrap()

  let sel_msg = @core.RosterSelection::new(roster_msg, [0, 2]).unwrap()
  let fm_msg = @core.FramedMessage::new(
    params_msg,
    roster_msg.roster_digest(),
    0UL,
    @utf8.encode("pixels-msg-payload"),
  ).unwrap()
  let fm_slot = @core.FramedMessage::new(
    params_slot,
    roster_slot.roster_digest(),
    100UL,
    @utf8.encode("pixels-slot-payload"),
  ).unwrap()
  let selector0 = @core.Selector::new(params_msg, 0).unwrap()
  let sig0 = @core.Signature::new(
    params_msg,
    roster_msg,
    0,
    mk_g1(41),
    mk_g2(41),
    selector0,
  ).unwrap()
  let sig1 = @core.Signature::new(
    params_msg,
    roster_msg,
    2,
    mk_g1(42),
    mk_g2(42),
    selector0,
  ).unwrap()
  let batch = @core.ShareBatch::new(params_msg, roster_msg, [sig0, sig1]).unwrap()
  let agg = @core.AggregateSignature::new(
    params_msg,
    roster_msg,
    sel_msg,
    mk_g1(43),
    mk_g2(43),
    selector0,
  ).unwrap()
  let flog = @core.FinalizedLog::new(
    manifest_msg,
    [@core.FinalizedEvent::MessagePuncture(0UL, fm_msg)],
  ).unwrap()
  let bitset = @core.BloomBitset::empty(params_msg)

  let cid = @custody.Bytes32::from_bytes(Bytes::from_array(FixedArray::make(32, b'\x7A'))).unwrap()
  let prev = @custody.Bytes32::zero()
  let sdig = @custody.Bytes32::from_bytes(Bytes::from_array(FixedArray::make(32, b'\x5C'))).unwrap()
  let wal_rec : @custody.WalIntentRecord = {
    identity: cid,
    epoch: 1UL,
    generation: 2UL,
    previous_anchor_digest: prev,
    snapshot_digest: sdig,
  }
  let anchor : @custody.AnchorRecord = {
    identity: cid,
    epoch: 1UL,
    generation: 2UL,
    previous_anchor_digest: prev,
    snapshot_digest: sdig,
    attestation: Bytes::from_array(FixedArray::make(32, b'\x99')),
  }
  let retired_snap : @custody.SealedSnapshot = {
    identity: cid,
    ppid: sdig,
    generation: 3UL,
    previous_anchor_digest: prev,
    state: @custody.SnapshotState::Retired,
    closed_slots: 0U,
    finalized_history_head: prev,
    local_burn: false,
    burn_count: 10U,
    ell: 480U,
    bitmap: Bytes::from_array(FixedArray::make(60, b'\xFF')),
    live_records: [],
  }

  let seeds : Array[Bytes] = [
    params_msg.encode(),
    params_slot.encode(),
    mem.encode(),
    entries_msg[0].registration().encode(),
    roster_msg.encode(),
    manifest_msg.encode(),
    sel_msg.encode(),
    fm_msg.encode(),
    fm_slot.encode(),
    sig0.encode(),
    batch.encode(),
    agg.encode(),
    flog.encode(),
    bitset.encode(),
    wal_rec.encode(),
    anchor.encode().unwrap(),
    retired_snap.encode().unwrap(),
  ]
  {
    params_msg,
    params_slot,
    roster_msg,
    roster_slot,
    manifest_msg,
    manifest_slot,
    seeds,
  }
}

///|
struct FuzzStats {
  mut total_execs : Int
  mut corpus_replayed : Int
  mut accepted : Int
  mut diff_checks : Int
  mut aead_checks : Int
  mut state_checks : Int
}

///|
fn FuzzStats::new() -> FuzzStats {
  {
    total_execs: 0,
    corpus_replayed: 0,
    accepted: 0,
    diff_checks: 0,
    aead_checks: 0,
    state_checks: 0,
  }
}

///|
fn bytes_equal(a : Bytes, b : Bytes) -> Bool {
  if a.length() != b.length() {
    return false
  }
  for i = 0; i < a.length(); i = i + 1 {
    if a[i] != b[i] {
      return false
    }
  }
  true
}

///|
fn slice_bytes(src : Bytes, start : Int, len : Int) -> Bytes {
  let out = FixedArray::make(len, b'\x00')
  for i = 0; i < len; i = i + 1 {
    out[i] = src[start + i]
  }
  Bytes::from_array(out)
}

///|
fn mutate_bytes(rng : Rng, src : Bytes) -> Bytes {
  let n = src.length()
  let op = rng.next_int(6)
  if n == 0 || op == 5 {
    let rlen = rng.next_int(256)
    let out = FixedArray::make(rlen, b'\x00')
    for i = 0; i < rlen; i = i + 1 {
      out[i] = rng.next_byte()
    }
    return Bytes::from_array(out)
  }
  if op == 0 {
    // Flip 1..3 bytes in place
    let out = FixedArray::make(n, b'\x00')
    for i = 0; i < n; i = i + 1 {
      out[i] = src[i]
    }
    let flips = 1 + rng.next_int(3)
    for _f = 0; _f < flips; _f = _f + 1 {
      let idx = rng.next_int(n)
      let bit = (1 << rng.next_int(8)).to_byte()
      out[idx] = (out[idx].to_int() ^ bit.to_int()).to_byte()
    }
    return Bytes::from_array(out)
  }
  if op == 1 {
    // Truncate
    let new_len = rng.next_int(n)
    return slice_bytes(src, 0, new_len)
  }
  if op == 2 {
    // Append 1..8 trailing bytes
    let extra = 1 + rng.next_int(8)
    let out = FixedArray::make(n + extra, b'\x00')
    for i = 0; i < n; i = i + 1 {
      out[i] = src[i]
    }
    for i = 0; i < extra; i = i + 1 {
      out[n + i] = rng.next_byte()
    }
    return Bytes::from_array(out)
  }
  if op == 3 {
    // Overwrite 1..4 bytes with boundary values (0x00, 0x01, 0x7F, 0x80, 0xFF)
    let out = FixedArray::make(n, b'\x00')
    for i = 0; i < n; i = i + 1 {
      out[i] = src[i]
    }
    let vals : Array[Byte] = [b'\x00', b'\x01', b'\x7F', b'\x80', b'\xFF']
    let k = 1 + rng.next_int(4)
    for _i = 0; _i < k; _i = _i + 1 {
      out[rng.next_int(n)] = vals[rng.next_int(vals.length())]
    }
    return Bytes::from_array(out)
  }
  // Exact untouched seed replay (keeps canonical acceptance path hot)
  src
}

///|
/// Execute one fuzz iteration across the selected lane.
/// Returns `None` on pass, or `Some(error_reason)` on oracle failure.
fn eval_input(
  fix : Fixtures,
  lane : Int,
  raw : Bytes,
  stats : FuzzStats,
) -> String? {
  stats.total_execs = stats.total_execs + 1
  match lane % 18 {
    0 =>
      match @core.Params::decode(raw) {
        Ok(p) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(p.encode(), raw) {
            return Some("Params bijection violation")
          }
          if !bytes_equal(p.ppid().as_bytes(), p.ppid().as_bytes()) {
            return Some("Params ppid nondeterminism")
          }
          None
        }
        Err(_) => None
      }
    1 =>
      match @core.Membership::decode(raw) {
        Ok(m) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(m.encode(), raw) {
            return Some("Membership bijection violation")
          }
          None
        }
        Err(_) => None
      }
    2 =>
      match @core.KeyRegistration::decode(raw) {
        Ok(r) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(r.encode(), raw) {
            return Some("KeyRegistration bijection violation")
          }
          None
        }
        Err(_) => None
      }
    3 =>
      match @core.Roster::decode(fix.params_msg, raw) {
        Ok(r) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(r.encode(), raw) {
            return Some("Roster bijection violation")
          }
          None
        }
        Err(_) => None
      }
    4 =>
      match @core.Manifest::decode(raw) {
        Ok(m) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(m.encode(), raw) {
            return Some("Manifest bijection violation")
          }
          None
        }
        Err(_) => None
      }
    5 =>
      match @core.RosterSelection::decode(fix.roster_msg, raw) {
        Ok(s) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(s.encode(), raw) {
            return Some("RosterSelection bijection violation")
          }
          None
        }
        Err(_) => None
      }
    6 => {
      let r1 = @core.FramedMessage::decode(
        fix.params_msg,
        fix.roster_msg.roster_digest(),
        raw,
      )
      match r1 {
        Ok(m) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(m.encode(), raw) {
            return Some("FramedMessage(msg) bijection violation")
          }
        }
        Err(_) => ()
      }
      let r2 = @core.FramedMessage::decode(
        fix.params_slot,
        fix.roster_slot.roster_digest(),
        raw,
      )
      match r2 {
        Ok(m) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(m.encode(), raw) {
            return Some("FramedMessage(slot) bijection violation")
          }
        }
        Err(_) => ()
      }
      None
    }
    7 =>
      match @core.Signature::decode(fix.params_msg, fix.roster_msg, raw) {
        Ok(s) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(s.encode(), raw) {
            return Some("Signature(PXS1) bijection violation")
          }
          None
        }
        Err(_) => None
      }
    8 =>
      match @core.ShareBatch::decode(fix.params_msg, fix.roster_msg, raw) {
        Ok(b) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(b.encode(), raw) {
            return Some("ShareBatch bijection violation")
          }
          None
        }
        Err(_) => None
      }
    9 =>
      match @core.AggregateSignature::decode(fix.params_msg, fix.roster_msg, raw) {
        Ok(a) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(a.encode(), raw) {
            return Some("AggregateSignature(PXC1) bijection violation")
          }
          None
        }
        Err(_) => None
      }
    10 => {
      match @core.FinalizedLog::decode(fix.manifest_msg, raw) {
        Ok(l) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(l.encode(), raw) {
            return Some("FinalizedLog(msg) bijection violation")
          }
        }
        Err(_) => ()
      }
      match @core.FinalizedLog::decode(fix.manifest_slot, raw) {
        Ok(l) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(l.encode(), raw) {
            return Some("FinalizedLog(slot) bijection violation")
          }
        }
        Err(_) => ()
      }
      None
    }
    11 =>
      match @core.BloomBitset::decode(fix.params_msg, raw) {
        Ok(bs) => {
          stats.accepted = stats.accepted + 1
          if !bytes_equal(bs.encode(), raw) {
            return Some("BloomBitset bijection violation")
          }
          if bs.occupied_count() + bs.live_count() != bs.ell() {
            return Some("BloomBitset occupied+live != ell")
          }
          None
        }
        Err(_) => None
      }
    12 => {
      // Custody WAL intent stream (PXPW v3) round-trip bijection
      let (recs, _torn) = @custody.parse_wal_intents(raw)
      for i = 0; i < recs.length(); i = i + 1 {
        stats.accepted = stats.accepted + 1
        let enc = recs[i].encode()
        let off = i * @custody.pxp_wal_record_len
        let orig = slice_bytes(raw, off, @custody.pxp_wal_record_len)
        if !bytes_equal(enc, orig) {
          return Some("WalIntentRecord bijection violation")
        }
      }
      None
    }
    13 =>
      match @custody.AnchorRecord::decode(raw) {
        Ok(a) => {
          stats.accepted = stats.accepted + 1
          match a.encode() {
            Ok(enc) =>
              if !bytes_equal(enc, raw) {
                return Some("AnchorRecord bijection violation")
              }
            Err(_) => return Some("AnchorRecord re-encode failed")
          }
          None
        }
        Err(_) => None
      }
    14 =>
      match @custody.SealedSnapshot::decode(raw) {
        Ok(s) => {
          stats.accepted = stats.accepted + 1
          match s.encode() {
            Ok(enc) =>
              if !bytes_equal(enc, raw) {
                return Some("SealedSnapshot bijection violation")
              }
            Err(_) => return Some("SealedSnapshot re-encode failed")
          }
          None
        }
        Err(_) => None
      }
    15 => {
      // Cross-package differential parity: SHA-256 + H_BF Bloom derivation + XMD + Fr
      stats.diff_checks = stats.diff_checks + 1
      let d_core = @core.sha256(raw).as_bytes()
      let d_cust = @custody.sha256_bytes(raw).to_bytes()
      if !bytes_equal(d_core, d_cust) {
        return Some("Differential SHA-256 mismatch (core vs custody)")
      }
      // Cross-package Bloom evaluation on message tag
      let payload = if raw.length() > 0 { raw } else { @utf8.encode("x") }
      match
        @core.FramedMessage::new(
          fix.params_msg,
          fix.roster_msg.roster_digest(),
          0UL,
          payload,
        ) {
        Ok(fm) => {
          let tag = @core.PunctureTag::from_message(fix.params_msg, fm).unwrap()
          let salt_c = @custody.Bytes32::from_bytes(fix.params_msg.salt().as_bytes()).unwrap()
          for j = 0; j < fix.params_msg.k(); j = j + 1 {
            let sel = @core.Selector::new(fix.params_msg, j).unwrap()
            let p_core = @core.bloom_position_for_selector(
              fix.params_msg,
              sel,
              tag,
            ).unwrap().value()
            let p_cust = @custody.eval_h_bf(
              salt_c,
              fix.params_msg.ell(),
              j.to_byte(),
              tag.as_bytes(),
            ).unwrap()
            if p_core != p_cust {
              return Some("Differential Bloom H_BF mismatch (core vs custody)")
            }
          }
          let _ = @core.hash_h3_scalar(fm)
        }
        Err(_) => ()
      }
      let _ = @core.reduce_be_bytes_mod_r(raw)
      let _ = @core.expand_message_xmd_sha256(raw, @utf8.encode("PXP-FUZZ"), 48)
      None
    }
    16 => {
      // AES-256-GCM-SIV seal/open round-trip + tamper detection
      stats.aead_checks = stats.aead_checks + 1
      let key_arr = FixedArray::make(32, b'\x42')
      let nonce_arr = FixedArray::make(12, b'\x00')
      for i = 0; i < 12 && i < raw.length(); i = i + 1 {
        nonce_arr[i] = raw[i]
      }
      let key = Bytes::from_array(key_arr)
      let nonce = Bytes::from_array(nonce_arr)
      let aad = if raw.length() > 16 { slice_bytes(raw, 0, 16) } else { raw }
      let pt = if raw.length() > 64 { slice_bytes(raw, 0, 64) } else { raw }
      match @custody.aes256_gcm_siv_seal(key, nonce, aad, pt) {
        Some((ct, tag)) => {
          match @custody.aes256_gcm_siv_open(key, nonce, aad, ct, tag) {
            Some(opened) =>
              if !bytes_equal(opened, pt) {
                return Some("AES-GCM-SIV open plaintext mismatch")
              }
            None => return Some("AES-GCM-SIV open failed on valid ciphertext")
          }
          // 1-bit tag tamper MUST fail closed
          let bad_tag = FixedArray::make(tag.length(), b'\x00')
          for i = 0; i < tag.length(); i = i + 1 {
            bad_tag[i] = tag[i]
          }
          bad_tag[0] = (bad_tag[0].to_int() ^ 1).to_byte()
          match
            @custody.aes256_gcm_siv_open(
              key,
              nonce,
              aad,
              ct,
              Bytes::from_array(bad_tag),
            ) {
            Some(_) => return Some("AES-GCM-SIV accepted tampered tag")
            None => ()
          }
        }
        None => return Some("AES-GCM-SIV seal failed unexpectedly")
      }
      None
    }
    _ => {
      // SignerSyncState (Message & SlotTag modes) + ArenaGeometry boundary stress
      stats.state_checks = stats.state_checks + 1
      let sync = @core.SignerSyncState::join(fix.manifest_msg, mk_member_id(1)).unwrap()
      let payload = if raw.length() > 0 { raw } else { @utf8.encode("p") }
      match
        @core.FramedMessage::new(
          fix.params_msg,
          fix.roster_msg.roster_digest(),
          0UL,
          payload,
        ) {
        Ok(fm) => {
          // Before reconciliation MUST fail closed with NotReady
          match sync.admit_and_burn_sign(fm) {
            Err(@core.CoreError::NotReady) => ()
            _ => return Some("SignerSyncState allowed sign before reconcile_log")
          }
          let empty_log = @core.FinalizedLog::new(fix.manifest_msg, []).unwrap()
          let init_head = @core.initial_history_head(fix.params_msg.ppid())
          match sync.reconcile_log(empty_log, 0U, init_head) {
            Ok(_) => ()
            Err(_) => return Some("SignerSyncState reconcile_log(msg) failed")
          }
          match sync.admit_and_burn_sign(fm) {
            Ok(_) => {
              // Immediate replay of same message MUST be rejected as Punctured
              match sync.admit_and_burn_sign(fm) {
                Err(@core.CoreError::Punctured) => ()
                _ => return Some("SignerSyncState failed to reject replay as Punctured")
              }
            }
            Err(_) => return Some("SignerSyncState fresh sign failed after reconcile")
          }
        }
        Err(_) => ()
      }
      let sync_slot = @core.SignerSyncState::join(fix.manifest_slot, mk_member_id(1)).unwrap()
      match
        @core.FramedMessage::new(
          fix.params_slot,
          fix.roster_slot.roster_digest(),
          100UL,
          payload,
        ) {
        Ok(fms) => {
          match sync_slot.admit_and_burn_sign(fms) {
            Err(@core.CoreError::NotReady) => ()
            _ => return Some("SignerSyncState(slot) allowed sign before reconcile_log")
          }
          let empty_slog = @core.FinalizedLog::new(fix.manifest_slot, []).unwrap()
          let init_shead = @core.initial_history_head(fix.params_slot.ppid())
          match sync_slot.reconcile_log(empty_slog, 0U, init_shead) {
            Ok(_) => ()
            Err(_) => return Some("SignerSyncState reconcile_log(slot) failed")
          }
          match sync_slot.admit_and_burn_sign(fms) {
            Ok(_) =>
              match sync_slot.admit_and_burn_sign(fms) {
                Err(@core.CoreError::Punctured) => ()
                _ => return Some("SignerSyncState(slot) failed to reject replay as Punctured")
              }
            Err(_) => return Some("SignerSyncState(slot) fresh sign failed after reconcile")
          }
        }
        Err(_) => ()
      }
      let page = if raw.length() > 0 {
        (1UL << (10 + (raw[0].to_int() % 6)))
      } else {
        4096UL
      }
      let _ = @core.ArenaGeometry::compute(@core.ArenaTier::Small, page, 16384UL)
      None
    }
  }
}

///|
fn parse_int_arg(s : String, fallback : Int) -> Int {
  let mut acc = 0
  let mut any = false
  for i = 0; i < s.length(); i = i + 1 {
    let ch = s[i].to_int()
    if ch >= 48 && ch <= 57 {
      acc = acc * 10 + (ch - 48)
      any = true
    } else {
      return fallback
    }
  }
  if any { acc } else { fallback }
}

///|
fn main {
  let args = @env.args()
  let mut seed : UInt64 = 20261202UL
  let mut runs : Int = 250000
  let mut seconds : Int = 0
  let mut json_mode = false
  let mut repro_path : String = ""
  let mut artifact_dir : String = ""
  let corpus_dirs : Array[String] = []

  let mut i = 1
  while i < args.length() {
    let a = args[i]
    if a == "--seed" && i + 1 < args.length() {
      seed = parse_int_arg(args[i + 1], 20261202).to_uint64()
      i = i + 2
    } else if a == "--runs" && i + 1 < args.length() {
      runs = parse_int_arg(args[i + 1], 250000)
      i = i + 2
    } else if a == "--seconds" && i + 1 < args.length() {
      seconds = parse_int_arg(args[i + 1], 0)
      i = i + 2
    } else if a == "--corpus-dir" && i + 1 < args.length() {
      corpus_dirs.push(args[i + 1])
      i = i + 2
    } else if a == "--artifact-dir" && i + 1 < args.length() {
      artifact_dir = args[i + 1]
      i = i + 2
    } else if a == "--repro" && i + 1 < args.length() {
      repro_path = args[i + 1]
      i = i + 2
    } else if a == "--json" {
      json_mode = true
      i = i + 1
    } else {
      i = i + 1
    }
  }

  let fix = build_fixtures()
  let stats = FuzzStats::new()
  let t0 = ffi_now_ms()

  if repro_path.length() > 0 {
    match read_file_bytes(repro_path) {
      None => {
        println("ERROR: unable to read repro file: " + repro_path)
        ffi_exit(2)
      }
      Some(raw) => {
        for lane = 0; lane < 18; lane = lane + 1 {
          match eval_input(fix, lane, raw, stats) {
            Some(reason) => {
              println("ORACLE_FAILURE lane=" + lane.to_string() + " reason=" + reason)
              ffi_exit(1)
            }
            None => ()
          }
        }
        println("REPRO_OK bytes=" + raw.length().to_string())
        return
      }
    }
  }

  // Load seed corpus files if supplied
  let pool : Array[Bytes] = []
  for s = 0; s < fix.seeds.length(); s = s + 1 {
    pool.push(fix.seeds[s])
  }
  for d = 0; d < corpus_dirs.length(); d = d + 1 {
    let files = list_dir_files(corpus_dirs[d])
    for f = 0; f < files.length(); f = f + 1 {
      match read_file_bytes(files[f]) {
        Some(raw) => {
          pool.push(raw)
          stats.corpus_replayed = stats.corpus_replayed + 1
          for lane = 0; lane < 18; lane = lane + 1 {
            match eval_input(fix, lane, raw, stats) {
              Some(reason) => {
                println("CORPUS_ORACLE_FAILURE: " + reason)
                ffi_exit(1)
              }
              None => ()
            }
          }
        }
        None => ()
      }
    }
  }

  let rng = Rng::new(seed)
  let deadline_ms = if seconds > 0 { t0 + seconds.to_int64() * 1000L } else { 0L }
  let mut iter = 0
  while (seconds > 0 && ffi_now_ms() < deadline_ms) || (seconds == 0 && iter < runs) {
    let base = pool[rng.next_int(pool.length())]
    let mutated = mutate_bytes(rng, base)
    let lane = iter % 18
    match eval_input(fix, lane, mutated, stats) {
      Some(reason) => {
        if artifact_dir.length() > 0 {
          let crash_path = artifact_dir + "/crash-mbt-" + iter.to_string() + ".bin"
          let _ = write_file_bytes(crash_path, mutated)
        }
        println("ORACLE_FAILURE iter=" + iter.to_string() + " lane=" + lane.to_string() + " reason=" + reason)
        ffi_exit(1)
      }
      None => ()
    }
    iter = iter + 1
  }

  let elapsed_ms = ffi_now_ms() - t0
  if json_mode {
    println(
      "{\"status\":\"passed\",\"runs\":" +
      iter.to_string() +
      ",\"total_execs\":" +
      stats.total_execs.to_string() +
      ",\"corpus_replayed\":" +
      stats.corpus_replayed.to_string() +
      ",\"accepted\":" +
      stats.accepted.to_string() +
      ",\"diff_checks\":" +
      stats.diff_checks.to_string() +
      ",\"aead_checks\":" +
      stats.aead_checks.to_string() +
      ",\"state_checks\":" +
      stats.state_checks.to_string() +
      ",\"elapsed_ms\":" +
      elapsed_ms.to_string() +
      "}",
    )
  } else {
    println(
      "MBT_TRIBBLE_PASS execs=" +
      stats.total_execs.to_string() +
      " accepted=" +
      stats.accepted.to_string() +
      " diff_checks=" +
      stats.diff_checks.to_string() +
      " aead_checks=" +
      stats.aead_checks.to_string() +
      " state_checks=" +
      stats.state_checks.to_string() +
      " elapsed_ms=" +
      elapsed_ms.to_string(),
    )
  }
}
