///|
/// Public types, bounds, and error taxonomy for Pixels++ multicore
/// process-isolated verification (`libs/pixelspp_mt`).

///|
pub const PXMT_PARAMS_LEN : Int = 126

///|
pub const PXMT_MAX_ROSTER_LEN : Int = 188418

///|
pub const PXMT_MAX_MSG_LEN : Int = 1048652

///|
pub const PXMT_MAX_CERT_LEN : Int = 2231

///|
pub const PXMT_MAX_BODY_LEN : Int = 2097152

///|
pub const PXMT_MAX_WORKERS : Int = 16

///|
pub const PXMT_MAX_BATCH_SIZE : Int = 4096

///|
pub const PXMT_VERDICT_VALID : Byte = b'\x00'

///|
pub const PXMT_VERDICT_INVALID : Byte = b'\x01'

///|
pub const PXMT_VERDICT_FAULT : Byte = b'\xfe'

///|
pub const PXMT_FIRST_INVALID_NONE : UInt = 0xFFFFFFFFU

///|
#derive(Debug, Eq)
pub(all) enum PxmtError {
  InvalidArg
  BadBinPath
  BadBinHash
  SigchldPolicy
  SpawnFailed
  PoolClosed
  BadBatchSize
  BatchIdExhausted
  BadJobLen
  Timeout
  Cancelled
  WorkerDead
  ProtocolError
  IoError
  OutOfMemory
  UnsupportedBackend
  UnknownError(Int)
}

///|
pub impl Show for PxmtError with output(self, logger) {
  let s = match self {
    InvalidArg => "InvalidArg"
    BadBinPath => "BadBinPath"
    BadBinHash => "BadBinHash"
    SigchldPolicy => "SigchldPolicy"
    SpawnFailed => "SpawnFailed"
    PoolClosed => "PoolClosed"
    BadBatchSize => "BadBatchSize"
    BatchIdExhausted => "BatchIdExhausted"
    BadJobLen => "BadJobLen"
    Timeout => "Timeout"
    Cancelled => "Cancelled"
    WorkerDead => "WorkerDead"
    ProtocolError => "ProtocolError"
    IoError => "IoError"
    OutOfMemory => "OutOfMemory"
    UnsupportedBackend => "UnsupportedBackend"
    UnknownError(code) => "UnknownError(\{code})"
  }
  logger.write_string(s)
}

///|
pub fn pxmt_error_from_code(code : Int) -> PxmtError {
  match code {
    -1 => InvalidArg
    -2 => BadBinPath
    -3 => BadBinHash
    -4 => SigchldPolicy
    -5 => SpawnFailed
    -6 => PoolClosed
    -7 => BadBatchSize
    -8 => BatchIdExhausted
    -9 => BadJobLen
    -10 => Timeout
    -11 => Cancelled
    -12 => WorkerDead
    -13 => ProtocolError
    -14 => IoError
    -15 => OutOfMemory
    other => UnknownError(other)
  }
}

///|
/// A single Pixels++ verification job containing canonical wire bytes for
/// epoch parameters, authenticated roster, framed message, and certificate.
#derive(Debug, Eq)
pub(all) struct PxmtJob {
  params : Bytes
  roster : Bytes
  message : Bytes
  certificate : Bytes
}

///|
/// Canonical batch verification result matching the serial verifier byte-for-byte.
/// `digest` is SHA256("PXP-BATCH-v1" || u32_be(n) || verdicts || u32_be(first_invalid)).
#derive(Debug, Eq)
pub(all) struct PxmtBatchResult {
  verdicts : Bytes
  first_invalid : UInt
  digest : Bytes
}

///|
/// Opaque handle to a persistent process-isolated verify-only worker pool.
pub struct PxmtPool {
  mut handle : Int
  worker_count : Int
  bin_path : String
  bin_sha256 : Bytes
}

///|
/// Construct a closed, non-live pool placeholder (fails closed on verify_batch).
pub fn PxmtPool::closed() -> PxmtPool {
  { handle: 0, worker_count: 0, bin_path: "", bin_sha256: b"" }
}

///|
pub fn PxmtPool::bin_path(self : PxmtPool) -> String {
  self.bin_path
}

///|
pub fn PxmtPool::bin_sha256(self : PxmtPool) -> Bytes {
  self.bin_sha256
}
