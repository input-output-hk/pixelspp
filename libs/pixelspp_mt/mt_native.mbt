///|
/// Native MoonBit 1.0 RC1 bindings for the process-isolated `posix_spawn` +
/// `exec` Pixels++ verify-only worker pool (`pixelspp-mcw`).

///|
#borrow(bin_path, expected_sha256)
extern "c" fn ffi_pxmt_pool_open(
  bin_path : Bytes,
  bin_len : Int,
  expected_sha256 : Bytes,
  worker_count : Int,
) -> Int = "pxmt_ffi_pool_open"

///|
#borrow(packed, out_verdicts, out_first_invalid_arr, out_digest32)
extern "c" fn ffi_pxmt_pool_verify_packed(
  handle : Int,
  packed : Bytes,
  packed_len : Int,
  timeout_ms : Int64,
  out_verdicts : FixedArray[Byte],
  out_verdicts_cap : Int,
  out_first_invalid_arr : FixedArray[Int],
  out_digest32 : FixedArray[Byte],
) -> Int = "pxmt_ffi_pool_verify_packed"

///|
#borrow(packed, out_verdicts, out_first_invalid_arr, out_digest32)
extern "c" fn ffi_pxmt_verify_serial_packed(
  packed : Bytes,
  packed_len : Int,
  out_verdicts : FixedArray[Byte],
  out_verdicts_cap : Int,
  out_first_invalid_arr : FixedArray[Int],
  out_digest32 : FixedArray[Byte],
) -> Int = "pxmt_ffi_verify_serial_packed"

///|
extern "c" fn ffi_pxmt_pool_cancel(handle : Int) -> Int = "pxmt_ffi_pool_cancel"

///|
extern "c" fn ffi_pxmt_pool_close(handle : Int) -> Int = "pxmt_ffi_pool_close"

///|
extern "c" fn ffi_pxmt_pool_is_alive(handle : Int) -> Int = "pxmt_ffi_pool_is_alive"

///|
extern "c" fn ffi_pxmt_pool_worker_pid(handle : Int, worker_idx : Int) -> Int = "pxmt_ffi_pool_worker_pid"

///|
extern "c" fn ffi_pxmt_pool_reaped_count(handle : Int) -> Int = "pxmt_ffi_pool_reaped_count"

///|
extern "c" fn ffi_pxmt_pool_stale_discarded(handle : Int) -> Int64 = "pxmt_ffi_pool_stale_discarded"

///|
#borrow(path_bytes, out32)
extern "c" fn ffi_pxmt_sha256_file(
  path_bytes : Bytes,
  path_len : Int,
  out32 : FixedArray[Byte],
) -> Int = "pxmt_ffi_sha256_file"

///|
extern "c" fn ffi_pxmt_pid_is_alive(pid : Int) -> Int = "pxmt_ffi_pid_is_alive"

///|
extern "c" fn ffi_pxmt_count_open_fds() -> Int = "pxmt_ffi_count_open_fds"

///|
extern "c" fn ffi_pxmt_monotonic_us() -> Int64 = "pxmt_ffi_monotonic_us"

///|
/// Compute the SHA-256 digest of a file at an absolute path (for worker binary pinning).
pub fn sha256_file(abs_path : String) -> Result[Bytes, PxmtError] {
  let path_bytes = encode_utf8_path(abs_path)
  let out : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  let rc = ffi_pxmt_sha256_file(path_bytes, path_bytes.length(), out)
  if rc != 0 {
    return Err(pxmt_error_from_code(rc))
  }
  Ok(Bytes::from_array(out))
}

///|
/// Open a persistent process-isolated worker pool (`1 <= worker_count <= 16`)
/// executing the exact SHA-256-pinned `pixelspp-mcw` binary via `posix_spawn`.
pub fn open_pool(
  bin_path : String,
  expected_sha256 : Bytes,
  worker_count : Int,
) -> Result[PxmtPool, PxmtError] {
  if expected_sha256.length() != 32 ||
    worker_count < 1 ||
    worker_count > PXMT_MAX_WORKERS {
    return Err(InvalidArg)
  }
  let path_bytes = encode_utf8_path(bin_path)
  let h = ffi_pxmt_pool_open(
    path_bytes,
    path_bytes.length(),
    expected_sha256,
    worker_count,
  )
  if h <= 0 {
    return Err(pxmt_error_from_code(h))
  }
  Ok({ handle: h, worker_count, bin_path, bin_sha256: expected_sha256 })
}

///|
/// Verify a batch of 1..4096 Pixels++ jobs in parallel across the worker pool.
/// On any fault (timeout, cancel, worker death, protocol error), the entire
/// batch is revoked and all workers are confirmed reaped before returning `Err`.
pub fn PxmtPool::verify_batch(
  self : PxmtPool,
  jobs : Array[PxmtJob],
  timeout_ms : Int64,
) -> Result[PxmtBatchResult, PxmtError] {
  if self.handle <= 0 {
    return Err(PoolClosed)
  }
  if timeout_ms <= 0L {
    return Err(InvalidArg)
  }
  let packed = match pack_batch_jobs(jobs) {
    Ok(b) => b
    Err(e) => return Err(e)
  }
  let count = jobs.length()
  let verdicts : FixedArray[Byte] = FixedArray::make(count, b'\xff')
  let first_inv_arr : FixedArray[Int] = FixedArray::make(1, -1)
  let digest : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  let rc = ffi_pxmt_pool_verify_packed(
    self.handle,
    packed,
    packed.length(),
    timeout_ms,
    verdicts,
    count,
    first_inv_arr,
    digest,
  )
  if rc != 0 {
    return Err(pxmt_error_from_code(rc))
  }
  Ok({
    verdicts: Bytes::from_array(verdicts),
    first_invalid: first_inv_arr[0].reinterpret_as_uint(),
    digest: Bytes::from_array(digest),
  })
}

///|
/// Serial reference verifier producing bit-identical ordered verdicts and digest.
pub fn verify_batch_serial(
  jobs : Array[PxmtJob],
) -> Result[PxmtBatchResult, PxmtError] {
  let packed = match pack_batch_jobs(jobs) {
    Ok(b) => b
    Err(e) => return Err(e)
  }
  let count = jobs.length()
  let verdicts : FixedArray[Byte] = FixedArray::make(count, b'\xff')
  let first_inv_arr : FixedArray[Int] = FixedArray::make(1, -1)
  let digest : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  let rc = ffi_pxmt_verify_serial_packed(
    packed,
    packed.length(),
    verdicts,
    count,
    first_inv_arr,
    digest,
  )
  if rc != 0 {
    return Err(pxmt_error_from_code(rc))
  }
  Ok({
    verdicts: Bytes::from_array(verdicts),
    first_invalid: first_inv_arr[0].reinterpret_as_uint(),
    digest: Bytes::from_array(digest),
  })
}

///|
pub fn PxmtPool::cancel(self : PxmtPool) -> Result[Unit, PxmtError] {
  if self.handle <= 0 {
    return Err(PoolClosed)
  }
  let rc = ffi_pxmt_pool_cancel(self.handle)
  if rc != 0 {
    return Err(pxmt_error_from_code(rc))
  }
  Ok(())
}

///|
pub fn PxmtPool::close(self : PxmtPool) -> Unit {
  if self.handle > 0 {
    ignore(ffi_pxmt_pool_close(self.handle))
    self.handle = 0
  }
}

///|
pub fn PxmtPool::is_alive(self : PxmtPool) -> Bool {
  self.handle > 0 && ffi_pxmt_pool_is_alive(self.handle) == 1
}

///|
pub fn PxmtPool::worker_count(self : PxmtPool) -> Int {
  self.worker_count
}

///|
pub fn PxmtPool::worker_pid(self : PxmtPool, worker_idx : Int) -> Int {
  if self.handle <= 0 {
    return -1
  }
  ffi_pxmt_pool_worker_pid(self.handle, worker_idx)
}

///|
pub fn PxmtPool::reaped_count(self : PxmtPool) -> Int {
  if self.handle <= 0 {
    return 0
  }
  ffi_pxmt_pool_reaped_count(self.handle)
}

///|
pub fn PxmtPool::stale_discarded(self : PxmtPool) -> Int64 {
  if self.handle <= 0 {
    return 0L
  }
  ffi_pxmt_pool_stale_discarded(self.handle)
}

///|
pub fn count_open_fds() -> Int {
  ffi_pxmt_count_open_fds()
}

///|
pub fn pid_is_alive(pid : Int) -> Bool {
  ffi_pxmt_pid_is_alive(pid) == 1
}

///|
pub fn monotonic_us() -> Int64 {
  ffi_pxmt_monotonic_us()
}
