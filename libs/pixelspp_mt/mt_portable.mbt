///|
/// Portable (`wasm`, `wasm-gc`, `js`) fail-closed stub for `hoskinson/pixelspp_mt`.
/// Process-isolated native `blst` BLS12-381 verification requires the `native` target;
/// wire framing (`pack_batch_jobs`) and `PXP-BATCH-v1` digest helpers remain portable.

///|
pub fn sha256_file(_abs_path : String) -> Result[Bytes, PxmtError] {
  Err(UnsupportedBackend)
}

///|
pub fn open_pool(
  _bin_path : String,
  _expected_sha256 : Bytes,
  _worker_count : Int,
) -> Result[PxmtPool, PxmtError] {
  Err(UnsupportedBackend)
}

///|
pub fn PxmtPool::verify_batch(
  _self : PxmtPool,
  _jobs : Array[PxmtJob],
  _timeout_ms : Int64,
) -> Result[PxmtBatchResult, PxmtError] {
  Err(UnsupportedBackend)
}

///|
pub fn verify_batch_serial(
  _jobs : Array[PxmtJob],
) -> Result[PxmtBatchResult, PxmtError] {
  Err(UnsupportedBackend)
}

///|
pub fn PxmtPool::cancel(_self : PxmtPool) -> Result[Unit, PxmtError] {
  Err(UnsupportedBackend)
}

///|
pub fn PxmtPool::close(self : PxmtPool) -> Unit {
  self.handle = 0
}

///|
pub fn PxmtPool::is_alive(_self : PxmtPool) -> Bool {
  false
}

///|
pub fn PxmtPool::worker_count(self : PxmtPool) -> Int {
  self.worker_count
}

///|
pub fn PxmtPool::worker_pid(_self : PxmtPool, _worker_idx : Int) -> Int {
  -1
}

///|
pub fn PxmtPool::reaped_count(_self : PxmtPool) -> Int {
  0
}

///|
pub fn PxmtPool::stale_discarded(_self : PxmtPool) -> Int64 {
  0L
}

///|
pub fn count_open_fds() -> Int {
  -1
}

///|
pub fn pid_is_alive(_pid : Int) -> Bool {
  false
}

///|
pub fn monotonic_us() -> Int64 {
  0L
}
