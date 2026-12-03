// Non-native (wasm, wasm-gc, js) fail-closed stub for PosixCustodyStore.
// Managed targets are explicitly outside v0.1 native signing scope (proposal.md).

///|
fn wipe_fixed_bytes_verified(buf : FixedArray[Byte]) -> Bool {
  for i = 0; i < buf.length(); i = i + 1 {
    buf[i] = b'\x00'
  }
  let mut acc : Byte = b'\x00'
  for i = 0; i < buf.length(); i = i + 1 {
    acc = acc | buf[i]
  }
  acc == b'\x00'
}

///|
#warnings("-unused_value")
fn native_getrandom(_len : Int) -> Result[Bytes, CustodyStatus] {
  Err(Policy)
}

///|
#warnings("-unused_constructor")
#derive(Debug, Eq)
pub(all) enum BarrierWriteOutcome {
  Committed
  DefinitePreBarrier
  AmbiguousPostBarrier
}

///|
#warnings("-struct_never_constructed")
pub struct PosixCustodyStore {
  priv root_dir : String
}

///|
pub fn PosixCustodyStore::open_exclusive(
  _root_dir : String,
) -> Result[PosixCustodyStore, CustodyStatus] {
  Err(Policy)
}

///|
pub fn PosixCustodyStore::verify_lock(
  _self : PosixCustodyStore,
) -> Result[Unit, CustodyStatus] {
  Err(Policy)
}

///|
pub fn PosixCustodyStore::snapshot_path(
  self : PosixCustodyStore,
  snapshot_digest : Bytes32,
) -> String {
  self.root_dir + "/snapshots/" + snapshot_digest.to_hex() + ".pxps"
}

///|
pub fn PosixCustodyStore::write_immutable_snapshot(
  _self : PosixCustodyStore,
  _snapshot_digest : Bytes32,
  _data : Bytes,
) -> BarrierWriteOutcome {
  DefinitePreBarrier
}

///|
pub fn PosixCustodyStore::read_immutable_snapshot(
  _self : PosixCustodyStore,
  _snapshot_digest : Bytes32,
) -> Result[Bytes, CustodyStatus] {
  Err(Policy)
}

///|
pub fn PosixCustodyStore::unlink_snapshot(
  _self : PosixCustodyStore,
  _snapshot_digest : Bytes32,
) -> Bool {
  false
}

///|
pub fn PosixCustodyStore::append_wal_intent(
  _self : PosixCustodyStore,
  _record_bytes : Bytes,
) -> BarrierWriteOutcome {
  DefinitePreBarrier
}

///|
pub fn PosixCustodyStore::truncate_wal(
  _self : PosixCustodyStore,
  _new_size : Int,
) -> Result[Unit, CustodyStatus] {
  Err(Policy)
}

///|
pub fn PosixCustodyStore::read_wal_optional(
  _self : PosixCustodyStore,
) -> Result[Bytes?, CustodyStatus] {
  Err(Policy)
}

///|
pub fn PosixCustodyStore::write_anchor(
  _self : PosixCustodyStore,
  _anchor_bytes : Bytes,
) -> BarrierWriteOutcome {
  DefinitePreBarrier
}

///|
pub fn PosixCustodyStore::read_anchor_optional(
  _self : PosixCustodyStore,
) -> Result[Bytes?, CustodyStatus] {
  Err(Policy)
}

///|
pub fn PosixCustodyStore::close(
  _self : PosixCustodyStore,
) -> Result[Unit, CustodyStatus] {
  Ok(())
}

///|
pub fn PosixCustodyStore::root_dir(self : PosixCustodyStore) -> String {
  self.root_dir
}

///|
pub fn PosixCustodyStore::snapshots_dir(self : PosixCustodyStore) -> String {
  self.root_dir + "/snapshots"
}

///|
pub fn PosixCustodyStore::wal_path(self : PosixCustodyStore) -> String {
  self.root_dir + "/wal.v3"
}

///|
pub fn PosixCustodyStore::anchor_path(self : PosixCustodyStore) -> String {
  self.root_dir + "/.anchor"
}

///|
pub fn PosixCustodyStore::lock_path(self : PosixCustodyStore) -> String {
  self.root_dir + "/custody.lock"
}
