// Native POSIX C11 barrier bindings & crash-safe filesystem store
// (dirfd-relative openat/fstatat/renameat/unlinkat with O_NOFOLLOW|O_NONBLOCK,
// exclusive flock + PID/inode verification, atomic snapshot & .anchor
// write-fsync-renameat-dirfsync, wal.v3 append+fsync+truncate, explicit_bzero wipe).

///|
#borrow(out_buf)
extern "c" fn ffi_pxp_getrandom(out_buf : FixedArray[Byte], len : Int32) -> Int32 = "pxp_posix_getrandom"

///|
#borrow(buf)
extern "c" fn ffi_pxp_wipe_bytes(buf : FixedArray[Byte], len : Int32) -> Int32 = "pxp_posix_wipe_bytes"

///|
#borrow(path)
extern "c" fn ffi_pxp_mkdir_p(
  path : Bytes,
  path_len : Int32,
  mode : Int32,
) -> Int32 = "pxp_posix_mkdir_p"

///|
#borrow(path, data)
extern "c" fn ffi_pxp_atomic_write(
  path : Bytes,
  path_len : Int32,
  data : Bytes,
  data_len : Int32,
) -> Int32 = "pxp_posix_atomic_write"

///|
#borrow(path)
extern "c" fn ffi_pxp_file_size(path : Bytes, path_len : Int32) -> Int32 = "pxp_posix_file_size"

///|
#borrow(path, out_buf)
extern "c" fn ffi_pxp_read_file(
  path : Bytes,
  path_len : Int32,
  out_buf : FixedArray[Byte],
  cap : Int32,
) -> Int32 = "pxp_posix_read_file"

///|
#borrow(path)
extern "c" fn ffi_pxp_acquire_flock(path : Bytes, path_len : Int32) -> Int32 = "pxp_posix_acquire_flock"

///|
#borrow(lock_path)
extern "c" fn ffi_pxp_check_lock_owner(
  fd : Int32,
  lock_path : Bytes,
  lock_path_len : Int32,
) -> Int32 = "pxp_posix_check_lock_owner"

///|
extern "c" fn ffi_pxp_release_flock(fd : Int32) -> Int32 = "pxp_posix_release_flock"

///|
#borrow(wal_path)
extern "c" fn ffi_pxp_wal_open(wal_path : Bytes, wal_path_len : Int32) -> Int32 = "pxp_posix_wal_open"

///|
#borrow(wal_path, data)
extern "c" fn ffi_pxp_wal_append(
  wal_fd : Int32,
  wal_path : Bytes,
  wal_path_len : Int32,
  data : Bytes,
  data_len : Int32,
) -> Int32 = "pxp_posix_wal_append"

///|
#borrow(wal_path)
extern "c" fn ffi_pxp_wal_truncate(
  wal_fd : Int32,
  wal_path : Bytes,
  wal_path_len : Int32,
  new_size : Int32,
) -> Int32 = "pxp_posix_wal_truncate"

///|
extern "c" fn ffi_pxp_wal_close(wal_fd : Int32) -> Int32 = "pxp_posix_wal_close"

///|
#borrow(path)
extern "c" fn ffi_pxp_unlink_regular(path : Bytes, path_len : Int32) -> Int32 = "pxp_posix_unlink_regular"

///|
#borrow(dir_path)
extern "c" fn ffi_pxp_clean_stale_temps(
  dir_path : Bytes,
  dir_len : Int32,
) -> Int32 = "pxp_posix_clean_stale_temps"

///|
/// Explicit zeroization with `explicit_bzero` and volatile readback verification.
/// Returns `true` iff every byte was verified zero.
fn wipe_fixed_bytes_verified(buf : FixedArray[Byte]) -> Bool {
  let n = buf.length()
  if n == 0 {
    return true
  }
  ffi_pxp_wipe_bytes(buf, n) == 0
}

///|
/// Package-private native system CSPRNG read (`getrandom(2)`).
/// Wipes the transient staging buffer via `pxp_posix_wipe_bytes` after copying
/// out and fails closed if wipe verification fails (`F-14`).
#warnings("-unused_value")
fn native_getrandom(len : Int) -> Result[Bytes, CustodyStatus] {
  if len < 0 || len > 1048576 {
    return Err(Invalid)
  }
  let buf = FixedArray::make(len, b'\x00')
  if ffi_pxp_getrandom(buf, len) != 0 {
    if !wipe_fixed_bytes_verified(buf) {
      return Err(Fenced)
    }
    return Err(Entropy)
  }
  let out = Bytes::from_array(buf)
  if !wipe_fixed_bytes_verified(buf) {
    return Err(Fenced)
  }
  Ok(out)
}

///|
/// Distinguishes definite pre-barrier failure from ambiguous post-barrier failure.
#derive(Debug, Eq)
pub(all) enum BarrierWriteOutcome {
  Committed
  DefinitePreBarrier
  AmbiguousPostBarrier
}

///|
/// Native POSIX custody directory store owning `custody.lock`, `snapshots/`,
/// `wal.v3`, and `.anchor`.
pub struct PosixCustodyStore {
  priv root_dir : String
  priv snapshots_dir : String
  priv lock_path : String
  priv wal_path : String
  priv anchor_path : String
  priv mut lock_fd : Int32
  priv mut wal_fd : Int32
  priv mut closed : Bool
}

///|
pub fn PosixCustodyStore::open_exclusive(
  root_dir : String,
) -> Result[PosixCustodyStore, CustodyStatus] {
  if root_dir.length() == 0 {
    return Err(Invalid)
  }
  let snapshots_dir = root_dir + "/snapshots"
  let lock_path = root_dir + "/custody.lock"
  let wal_path = root_dir + "/wal.v3"
  let anchor_path = root_dir + "/.anchor"

  let root_b = @utf8.encode(root_dir)
  if ffi_pxp_mkdir_p(root_b, root_b.length(), 0o700) != 0 {
    return Err(Storage)
  }
  let snaps_b = @utf8.encode(snapshots_dir)
  if ffi_pxp_mkdir_p(snaps_b, snaps_b.length(), 0o700) != 0 {
    return Err(Storage)
  }
  let lock_b = @utf8.encode(lock_path)
  let lock_fd = ffi_pxp_acquire_flock(lock_b, lock_b.length())
  if lock_fd == -2 {
    return Err(Fenced)
  }
  if lock_fd < 0 {
    return Err(Storage)
  }
  // Clean stale temporary files left by any previous interrupted atomic writes;
  // propagate any filesystem error fail-closed (`F-06` / `L-02`).
  if ffi_pxp_clean_stale_temps(root_b, root_b.length()) < 0 {
    if ffi_pxp_release_flock(lock_fd) != 0 {
      return Err(Fenced)
    }
    return Err(Storage)
  }
  if ffi_pxp_clean_stale_temps(snaps_b, snaps_b.length()) < 0 {
    if ffi_pxp_release_flock(lock_fd) != 0 {
      return Err(Fenced)
    }
    return Err(Storage)
  }
  Ok({
    root_dir,
    snapshots_dir,
    lock_path,
    wal_path,
    anchor_path,
    lock_fd,
    wal_fd: -1,
    closed: false,
  })
}

///|
pub fn PosixCustodyStore::verify_lock(
  self : PosixCustodyStore,
) -> Result[Unit, CustodyStatus] {
  if self.closed || self.lock_fd < 0 {
    return Err(Fenced)
  }
  let lock_b = @utf8.encode(self.lock_path)
  let rc = ffi_pxp_check_lock_owner(self.lock_fd, lock_b, lock_b.length())
  if rc != 0 {
    return Err(Fenced)
  }
  Ok(())
}

///|
pub fn PosixCustodyStore::snapshot_path(
  self : PosixCustodyStore,
  snapshot_digest : Bytes32,
) -> String {
  self.snapshots_dir + "/" + snapshot_digest.to_hex() + ".pxps"
}

///|
pub fn PosixCustodyStore::write_immutable_snapshot(
  self : PosixCustodyStore,
  snapshot_digest : Bytes32,
  data : Bytes,
) -> BarrierWriteOutcome {
  match self.verify_lock() {
    Err(_) => return DefinitePreBarrier
    Ok(_) => ()
  }
  let p = @utf8.encode(self.snapshot_path(snapshot_digest))
  let rc = ffi_pxp_atomic_write(p, p.length(), data, data.length())
  if rc == 0 {
    Committed
  } else if rc == -2 {
    AmbiguousPostBarrier
  } else {
    DefinitePreBarrier
  }
}

///|
pub fn PosixCustodyStore::read_immutable_snapshot(
  self : PosixCustodyStore,
  snapshot_digest : Bytes32,
) -> Result[Bytes, CustodyStatus] {
  match self.verify_lock() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let p = @utf8.encode(self.snapshot_path(snapshot_digest))
  let sz = ffi_pxp_file_size(p, p.length())
  if sz < 0 {
    return Err(Storage)
  }
  let buf = FixedArray::make(sz, b'\x00')
  let r = ffi_pxp_read_file(p, p.length(), buf, sz)
  if r != sz {
    return Err(Storage)
  }
  Ok(Bytes::from_array(buf))
}

///|
pub fn PosixCustodyStore::unlink_snapshot(
  self : PosixCustodyStore,
  snapshot_digest : Bytes32,
) -> Bool {
  match self.verify_lock() {
    Err(_) => return false
    Ok(_) => ()
  }
  let p = @utf8.encode(self.snapshot_path(snapshot_digest))
  ffi_pxp_unlink_regular(p, p.length()) == 0
}

///|
pub fn PosixCustodyStore::append_wal_intent(
  self : PosixCustodyStore,
  record_bytes : Bytes,
) -> BarrierWriteOutcome {
  match self.verify_lock() {
    Err(_) => return DefinitePreBarrier
    Ok(_) => ()
  }
  let p = @utf8.encode(self.wal_path)
  if self.wal_fd < 0 {
    let wfd = ffi_pxp_wal_open(p, p.length())
    if wfd < 0 {
      return DefinitePreBarrier
    }
    self.wal_fd = wfd
  }
  let rc = ffi_pxp_wal_append(
    self.wal_fd,
    p,
    p.length(),
    record_bytes,
    record_bytes.length(),
  )
  if rc == 0 {
    Committed
  } else if rc == -2 {
    AmbiguousPostBarrier
  } else {
    DefinitePreBarrier
  }
}

///|
/// Durably truncates `wal.v3` to `new_size` bytes (`ftruncate + fsync + fstat`).
/// Used to checkpoint-truncate the WAL after durable `.anchor` commit and to
/// remove torn WAL tails on recovery (`M-08`).
pub fn PosixCustodyStore::truncate_wal(
  self : PosixCustodyStore,
  new_size : Int,
) -> Result[Unit, CustodyStatus] {
  match self.verify_lock() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let p = @utf8.encode(self.wal_path)
  if ffi_pxp_wal_truncate(self.wal_fd, p, p.length(), new_size) != 0 {
    return Err(Storage)
  }
  Ok(())
}

///|
pub fn PosixCustodyStore::read_wal_optional(
  self : PosixCustodyStore,
) -> Result[Bytes?, CustodyStatus] {
  match self.verify_lock() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let p = @utf8.encode(self.wal_path)
  let sz = ffi_pxp_file_size(p, p.length())
  if sz == -3 {
    return Ok(None)
  }
  if sz < 0 {
    return Err(Storage)
  }
  if sz == 0 {
    return Ok(Some(Bytes::make(0, b'\x00')))
  }
  let buf = FixedArray::make(sz, b'\x00')
  let r = ffi_pxp_read_file(p, p.length(), buf, sz)
  if r != sz {
    return Err(Storage)
  }
  Ok(Some(Bytes::from_array(buf)))
}

///|
pub fn PosixCustodyStore::write_anchor(
  self : PosixCustodyStore,
  anchor_bytes : Bytes,
) -> BarrierWriteOutcome {
  match self.verify_lock() {
    Err(_) => return DefinitePreBarrier
    Ok(_) => ()
  }
  let p = @utf8.encode(self.anchor_path)
  let rc = ffi_pxp_atomic_write(p, p.length(), anchor_bytes, anchor_bytes.length())
  if rc == 0 {
    Committed
  } else if rc == -2 {
    AmbiguousPostBarrier
  } else {
    DefinitePreBarrier
  }
}

///|
pub fn PosixCustodyStore::read_anchor_optional(
  self : PosixCustodyStore,
) -> Result[Bytes?, CustodyStatus] {
  match self.verify_lock() {
    Err(e) => return Err(e)
    Ok(_) => ()
  }
  let p = @utf8.encode(self.anchor_path)
  let sz = ffi_pxp_file_size(p, p.length())
  if sz == -3 {
    return Ok(None)
  }
  if sz < 0 {
    return Err(Storage)
  }
  let buf = FixedArray::make(sz, b'\x00')
  let r = ffi_pxp_read_file(p, p.length(), buf, sz)
  if r != sz {
    return Err(Storage)
  }
  Ok(Some(Bytes::from_array(buf)))
}

///|
/// Releases WAL and exclusive flock descriptors, propagating any close failure
/// instead of silently discarding return status (`F-06` / `L-02`).
pub fn PosixCustodyStore::close(
  self : PosixCustodyStore,
) -> Result[Unit, CustodyStatus] {
  if self.closed {
    return Ok(())
  }
  self.closed = true
  let mut ok = true
  if self.wal_fd >= 0 {
    if ffi_pxp_wal_close(self.wal_fd) != 0 {
      ok = false
    }
    self.wal_fd = -1
  }
  if self.lock_fd >= 0 {
    if ffi_pxp_release_flock(self.lock_fd) != 0 {
      ok = false
    }
    self.lock_fd = -1
  }
  if ok {
    Ok(())
  } else {
    Err(Storage)
  }
}

///|
pub fn PosixCustodyStore::root_dir(self : PosixCustodyStore) -> String {
  self.root_dir
}

///|
pub fn PosixCustodyStore::snapshots_dir(self : PosixCustodyStore) -> String {
  self.snapshots_dir
}

///|
pub fn PosixCustodyStore::wal_path(self : PosixCustodyStore) -> String {
  self.wal_path
}

///|
pub fn PosixCustodyStore::anchor_path(self : PosixCustodyStore) -> String {
  self.anchor_path
}

///|
pub fn PosixCustodyStore::lock_path(self : PosixCustodyStore) -> String {
  self.lock_path
}
