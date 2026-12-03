// Pixels++ v0.1 MoonBit 1.0 RC1 Native FFI Wrapper
//
// Secrets never cross the FFI boundary: MoonBit holds only opaque
// generation-counted UInt64 handles referencing guarded mlock C11 arenas.

///|
pub const PXP_OK : Int = 0

///|
pub const PXP_INVALID : Int = 1

///|
pub const PXP_PUNCTURED : Int = 2

///|
pub const PXP_LIMIT : Int = 3

///|
pub const PXP_NOT_READY : Int = 4

///|
pub const PXP_POLICY : Int = 5

///|
pub const PXP_RESOURCE : Int = 6

///|
pub const PXP_ENTROPY : Int = 7

///|
pub const PXP_STORAGE : Int = 8

///|
pub const PXP_FENCED : Int = 9

///|
pub const PXP_CRYPTO_FAULT : Int = 10

///|
pub const PXP_HASH_FAILURE : Int = 11

///|
pub const PXP_PARAMS_LEN : Int = 126

///|
pub const PXP_REG_LEN : Int = 144

///|
pub const PXP_PK_LEN : Int = 96

///|
pub const PXP_SHARE_LEN : Int = 183

///|
pub const PXP_CERT_FIXED_LEN : Int = 183

///|
pub const PXP_ARENA_FLAG_PAGE_ALIGNED : UInt64 = 1UL

///|
pub const PXP_ARENA_FLAG_GUARD_PAGES : UInt64 = 2UL

///|
pub const PXP_ARENA_FLAG_DONTFORK : UInt64 = 4UL

///|
pub const PXP_ARENA_FLAG_DONTDUMP : UInt64 = 8UL

///|
pub const PXP_ARENA_FLAG_MLOCKED : UInt64 = 16UL

///|
pub const PXP_ARENA_FLAG_STACK_GUARD : UInt64 = 32UL

///|
#derive(Eq, Debug)
pub suberror PixelsppError {
  StatusError(code~ : Int)
}

///|
pub struct PublicContext {
  priv raw : UInt64
}

///|
pub struct CustodyHandle {
  priv raw : UInt64
}

///|
#derive(Eq, Debug)
pub struct BatchVerifyResult {
  verdicts : Bytes
  first_invalid : UInt
  digest : Bytes
}

///|
#derive(Eq, Debug)
pub struct CustodyStats {
  ell : UInt64
  slots_locked_bytes : UInt64
  total_locked_bytes : UInt64
  policy_flags : UInt64
  burn_count : UInt64
  occupied_count : UInt64
  live_count : UInt64
  active : UInt64
  fenced : Bool
}

///|
#borrow(data, out32)
extern "c" fn ffi_sha256(
  data : Bytes,
  len : Int,
  out32 : FixedArray[Byte],
) -> Unit = "moonbit_pxp_sha256"

///|
#borrow(bytes)
extern "c" fn ffi_decode_g1_check(bytes : Bytes, len : Int) -> Int = "moonbit_pxp_decode_g1_check"

///|
#borrow(bytes)
extern "c" fn ffi_decode_g2_check(bytes : Bytes, len : Int) -> Int = "moonbit_pxp_decode_g2_check"

///|
#borrow(roster, out32)
extern "c" fn ffi_compute_membership_digest(
  roster : Bytes,
  roster_len : Int,
  out32 : FixedArray[Byte],
) -> Int = "moonbit_pxp_compute_membership_digest"

///|
extern "c" fn ffi_memlock_preflight(needed_bytes : UInt64) -> Int = "moonbit_pxp_memlock_preflight"

///|
#borrow(params, roster, out_status)
extern "c" fn ffi_public_open(
  params : Bytes,
  params_len : Int,
  roster : Bytes,
  roster_len : Int,
  allow_profile : Int,
  out_status : FixedArray[Int],
) -> UInt64 = "moonbit_pxp_public_open"

///|
extern "c" fn ffi_public_close(handle : UInt64) -> Unit = "moonbit_pxp_public_close"

///|
#borrow(out32)
extern "c" fn ffi_public_ppid(
  handle : UInt64,
  out32 : FixedArray[Byte],
) -> Int = "moonbit_pxp_public_ppid"

///|
#borrow(out32)
extern "c" fn ffi_public_roster_digest(
  handle : UInt64,
  out32 : FixedArray[Byte],
) -> Int = "moonbit_pxp_public_roster_digest"

///|
#borrow(reg)
extern "c" fn ffi_key_verify(
  handle : UInt64,
  reg : Bytes,
  reg_len : Int,
) -> Int = "moonbit_pxp_key_verify"

///|
#borrow(sel, out96)
extern "c" fn ffi_key_agg(
  handle : UInt64,
  sel : Bytes,
  sel_len : Int,
  out96 : FixedArray[Byte],
) -> Int = "moonbit_pxp_key_agg"

///|
#borrow(msg, shares, out_cert, out_written)
extern "c" fn ffi_sig_agg(
  handle : UInt64,
  msg : Bytes,
  msg_len : Int,
  shares : Bytes,
  shares_len : Int,
  out_cert : FixedArray[Byte],
  out_cap : Int,
  out_written : FixedArray[Int],
) -> Int = "moonbit_pxp_sig_agg"

///|
#borrow(msg, cert)
extern "c" fn ffi_verify(
  handle : UInt64,
  msg : Bytes,
  msg_len : Int,
  cert : Bytes,
  cert_len : Int,
) -> Int = "moonbit_pxp_verify"

///|
#borrow(msg, share)
extern "c" fn ffi_verify_share(
  handle : UInt64,
  msg : Bytes,
  msg_len : Int,
  share : Bytes,
  share_len : Int,
) -> Int = "moonbit_pxp_verify_share"

///|
#borrow(packed, verdicts_out, first_invalid_out, digest_out)
extern "c" fn ffi_verify_batch_packed(
  handle : UInt64,
  packed : Bytes,
  packed_len : Int,
  use_randomized : Int,
  verdicts_out : FixedArray[Byte],
  verdicts_cap : Int,
  first_invalid_out : FixedArray[UInt],
  digest_out : FixedArray[Byte],
) -> Int = "moonbit_pxp_verify_batch_packed"

///|
#borrow(params, reg_out, out_status)
extern "c" fn ffi_custody_provision(
  params : Bytes,
  params_len : Int,
  member_index : Int,
  allow_profile : Int,
  reg_out : FixedArray[Byte],
  out_status : FixedArray[Int],
) -> UInt64 = "moonbit_pxp_custody_provision"

///|
#borrow(params, roster)
extern "c" fn ffi_custody_activate(
  handle : UInt64,
  params : Bytes,
  params_len : Int,
  roster : Bytes,
  roster_len : Int,
  member_index : Int,
  allow_profile : Int,
) -> Int = "moonbit_pxp_custody_activate"

///|
#borrow(msg, share_out)
extern "c" fn ffi_custody_sign(
  handle : UInt64,
  msg : Bytes,
  msg_len : Int,
  share_out : FixedArray[Byte],
) -> Int = "moonbit_pxp_custody_sign"

///|
#borrow(msg, share_out)
extern "c" fn ffi_custody_sign_candidate(
  handle : UInt64,
  msg : Bytes,
  msg_len : Int,
  share_out : FixedArray[Byte],
) -> Int = "moonbit_pxp_custody_sign_candidate"

///|
#borrow(tag)
extern "c" fn ffi_custody_puncture_commit(
  handle : UInt64,
  tag : Bytes,
  tag_len : Int,
) -> Int = "moonbit_pxp_custody_puncture_commit"

///|
#borrow(out_size)
extern "c" fn ffi_custody_seal_size(
  handle : UInt64,
  out_size : FixedArray[Int],
) -> Int = "moonbit_pxp_custody_seal_size"

///|
#borrow(seal_key, aad, out_blob, out_written)
extern "c" fn ffi_custody_seal_survivors(
  handle : UInt64,
  seal_key : Bytes,
  seal_key_len : Int,
  aad : Bytes,
  aad_len : Int,
  out_blob : FixedArray[Byte],
  out_cap : Int,
  out_written : FixedArray[Int],
) -> Int = "moonbit_pxp_custody_seal_survivors"

///|
#borrow(params, roster, sealed_blob, seal_key, aad, out_status)
extern "c" fn ffi_custody_open_sealed(
  params : Bytes,
  params_len : Int,
  roster : Bytes,
  roster_len : Int,
  member_index : Int,
  allow_profile : Int,
  sealed_blob : Bytes,
  sealed_blob_len : Int,
  seal_key : Bytes,
  seal_key_len : Int,
  aad : Bytes,
  aad_len : Int,
  out_status : FixedArray[Int],
) -> UInt64 = "moonbit_pxp_custody_open_sealed"

///|
#borrow(tag)
extern "c" fn ffi_custody_punc_tag(
  handle : UInt64,
  tag : Bytes,
  tag_len : Int,
) -> Int = "moonbit_pxp_custody_punc_tag"

///|
extern "c" fn ffi_custody_retire(handle : UInt64) -> Int = "moonbit_pxp_custody_retire"

///|
#borrow(tag, out_flag)
extern "c" fn ffi_custody_is_punctured(
  handle : UInt64,
  tag : Bytes,
  tag_len : Int,
  out_flag : FixedArray[Int],
) -> Int = "moonbit_pxp_custody_is_punctured"

///|
extern "c" fn ffi_custody_is_fenced(handle : UInt64) -> Int = "moonbit_pxp_custody_is_fenced"

///|
#borrow(out_fields)
extern "c" fn ffi_custody_stats(
  handle : UInt64,
  out_fields : FixedArray[UInt64],
) -> Int = "moonbit_pxp_custody_stats"

///|
extern "c" fn ffi_custody_close(handle : UInt64) -> Unit = "moonbit_pxp_custody_close"

///|
fn fixed_to_bytes(arr : FixedArray[Byte], len : Int) -> Bytes {
  Bytes::makei(len, fn(i) { arr[i] })
}

///|
fn check_status(st : Int) -> Unit raise PixelsppError {
  if st != PXP_OK {
    raise StatusError(code=st)
  }
}

///|
pub fn sha256(data : Bytes) -> Bytes {
  let out : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  ffi_sha256(data, data.length(), out)
  fixed_to_bytes(out, 32)
}

///|
pub fn decode_g1_check(bytes : Bytes) -> Bool {
  ffi_decode_g1_check(bytes, bytes.length()) == PXP_OK
}

///|
pub fn decode_g2_check(bytes : Bytes) -> Bool {
  ffi_decode_g2_check(bytes, bytes.length()) == PXP_OK
}

///|
pub fn compute_membership_digest(roster : Bytes) -> Bytes raise PixelsppError {
  let out : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  check_status(ffi_compute_membership_digest(roster, roster.length(), out))
  fixed_to_bytes(out, 32)
}

///|
pub fn memlock_preflight(needed_bytes : UInt64) -> Bool {
  ffi_memlock_preflight(needed_bytes) == PXP_OK
}

///|
pub fn PublicContext::open(
  params : Bytes,
  roster : Bytes,
) -> PublicContext raise PixelsppError {
  let st : FixedArray[Int] = FixedArray::make(1, PXP_INVALID)
  let raw = ffi_public_open(
    params,
    params.length(),
    roster,
    roster.length(),
    0,
    st,
  )
  check_status(st[0])
  { raw, }
}

///|
pub fn PublicContext::open_profile(
  params : Bytes,
  roster : Bytes,
) -> PublicContext raise PixelsppError {
  let st : FixedArray[Int] = FixedArray::make(1, PXP_INVALID)
  let raw = ffi_public_open(
    params,
    params.length(),
    roster,
    roster.length(),
    1,
    st,
  )
  check_status(st[0])
  { raw, }
}

///|
pub fn PublicContext::close(self : PublicContext) -> Unit {
  ffi_public_close(self.raw)
}

///|
pub fn PublicContext::ppid(self : PublicContext) -> Bytes raise PixelsppError {
  let out : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  check_status(ffi_public_ppid(self.raw, out))
  fixed_to_bytes(out, 32)
}

///|
pub fn PublicContext::roster_digest(
  self : PublicContext,
) -> Bytes raise PixelsppError {
  let out : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  check_status(ffi_public_roster_digest(self.raw, out))
  fixed_to_bytes(out, 32)
}

///|
pub fn PublicContext::key_verify(
  self : PublicContext,
  reg : Bytes,
) -> Unit raise PixelsppError {
  check_status(ffi_key_verify(self.raw, reg, reg.length()))
}

///|
pub fn PublicContext::key_agg(
  self : PublicContext,
  selection : Bytes,
) -> Bytes raise PixelsppError {
  let out : FixedArray[Byte] = FixedArray::make(PXP_PK_LEN, b'\x00')
  check_status(ffi_key_agg(self.raw, selection, selection.length(), out))
  fixed_to_bytes(out, PXP_PK_LEN)
}

///|
pub fn PublicContext::sig_agg(
  self : PublicContext,
  message : Bytes,
  shares : Bytes,
) -> Bytes raise PixelsppError {
  let max_cert = PXP_CERT_FIXED_LEN + 2048
  let out : FixedArray[Byte] = FixedArray::make(max_cert, b'\x00')
  let written : FixedArray[Int] = FixedArray::make(1, 0)
  check_status(
    ffi_sig_agg(
      self.raw,
      message,
      message.length(),
      shares,
      shares.length(),
      out,
      max_cert,
      written,
    ),
  )
  fixed_to_bytes(out, written[0])
}

///|
pub fn PublicContext::verify(
  self : PublicContext,
  message : Bytes,
  certificate : Bytes,
) -> Unit raise PixelsppError {
  check_status(
    ffi_verify(
      self.raw,
      message,
      message.length(),
      certificate,
      certificate.length(),
    ),
  )
}

///|
pub fn PublicContext::verify_share(
  self : PublicContext,
  message : Bytes,
  share : Bytes,
) -> Unit raise PixelsppError {
  check_status(
    ffi_verify_share(self.raw, message, message.length(), share, share.length()),
  )
}

///|
fn pack_batch_items(
  messages : Array[Bytes],
  certs : Array[Bytes],
) -> Bytes raise PixelsppError {
  let n = messages.length()
  if n == 0 || n != certs.length() {
    raise StatusError(code=PXP_INVALID)
  }
  let mut total = 4
  for i = 0; i < n; i = i + 1 {
    total = total + 8 + messages[i].length() + certs[i].length()
  }
  let buf : FixedArray[Byte] = FixedArray::make(total, b'\x00')
  buf[0] = ((n >> 24) & 0xFF).to_byte()
  buf[1] = ((n >> 16) & 0xFF).to_byte()
  buf[2] = ((n >> 8) & 0xFF).to_byte()
  buf[3] = (n & 0xFF).to_byte()
  let mut off = 4
  for i = 0; i < n; i = i + 1 {
    let m = messages[i]
    let ml = m.length()
    buf[off] = ((ml >> 24) & 0xFF).to_byte()
    buf[off + 1] = ((ml >> 16) & 0xFF).to_byte()
    buf[off + 2] = ((ml >> 8) & 0xFF).to_byte()
    buf[off + 3] = (ml & 0xFF).to_byte()
    off = off + 4
    for j = 0; j < ml; j = j + 1 {
      buf[off + j] = m[j]
    }
    off = off + ml
    let c = certs[i]
    let cl = c.length()
    buf[off] = ((cl >> 24) & 0xFF).to_byte()
    buf[off + 1] = ((cl >> 16) & 0xFF).to_byte()
    buf[off + 2] = ((cl >> 8) & 0xFF).to_byte()
    buf[off + 3] = (cl & 0xFF).to_byte()
    off = off + 4
    for j = 0; j < cl; j = j + 1 {
      buf[off + j] = c[j]
    }
    off = off + cl
  }
  fixed_to_bytes(buf, total)
}

///|
/// Consensus-safe independent per-equation batch verification (`PXP-034`).
pub fn PublicContext::verify_batch(
  self : PublicContext,
  messages : Array[Bytes],
  certs : Array[Bytes],
) -> BatchVerifyResult raise PixelsppError {
  let packed = pack_batch_items(messages, certs)
  let n = messages.length()
  let verdicts : FixedArray[Byte] = FixedArray::make(n, b'\x01')
  let first_inv : FixedArray[UInt] = FixedArray::make(1, 0U)
  let digest : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  check_status(
    ffi_verify_batch_packed(
      self.raw,
      packed,
      packed.length(),
      0,
      verdicts,
      n,
      first_inv,
      digest,
    ),
  )
  {
    verdicts: fixed_to_bytes(verdicts, n),
    first_invalid: first_inv[0],
    digest: fixed_to_bytes(digest, 32),
  }
}

///|
/// NON-CONSENSUS randomized batch verification.
/// Generates fresh 128-bit weights internally from OS CSPRNG mixed with the
/// SHA-256 transcript of all batch inputs (caller weights are never accepted),
/// and falls back to independent `verify_batch` (`PXP-034`) on any failure.
pub fn PublicContext::verify_batch_randomized(
  self : PublicContext,
  messages : Array[Bytes],
  certs : Array[Bytes],
) -> BatchVerifyResult raise PixelsppError {
  let packed = pack_batch_items(messages, certs)
  let n = messages.length()
  let verdicts : FixedArray[Byte] = FixedArray::make(n, b'\x01')
  let first_inv : FixedArray[UInt] = FixedArray::make(1, 0U)
  let digest : FixedArray[Byte] = FixedArray::make(32, b'\x00')
  check_status(
    ffi_verify_batch_packed(
      self.raw,
      packed,
      packed.length(),
      1,
      verdicts,
      n,
      first_inv,
      digest,
    ),
  )
  {
    verdicts: fixed_to_bytes(verdicts, n),
    first_invalid: first_inv[0],
    digest: fixed_to_bytes(digest, 32),
  }
}

///|
pub fn CustodyHandle::provision(
  params : Bytes,
  member_index : Int,
  allow_profile? : Bool = false,
) -> (CustodyHandle, Bytes) raise PixelsppError {
  let reg_out : FixedArray[Byte] = FixedArray::make(PXP_REG_LEN, b'\x00')
  let st : FixedArray[Int] = FixedArray::make(1, PXP_INVALID)
  let raw = ffi_custody_provision(
    params,
    params.length(),
    member_index,
    if allow_profile { 1 } else { 0 },
    reg_out,
    st,
  )
  check_status(st[0])
  ({ raw, }, fixed_to_bytes(reg_out, PXP_REG_LEN))
}

///|
pub fn CustodyHandle::activate(
  self : CustodyHandle,
  params : Bytes,
  roster : Bytes,
  member_index : Int,
  allow_profile? : Bool = false,
) -> Unit raise PixelsppError {
  check_status(
    ffi_custody_activate(
      self.raw,
      params,
      params.length(),
      roster,
      roster.length(),
      member_index,
      if allow_profile { 1 } else { 0 },
    ),
  )
}

///|
pub fn CustodyHandle::sign(
  self : CustodyHandle,
  message : Bytes,
) -> Bytes raise PixelsppError {
  let out : FixedArray[Byte] = FixedArray::make(PXP_SHARE_LEN, b'\x00')
  check_status(ffi_custody_sign(self.raw, message, message.length(), out))
  fixed_to_bytes(out, PXP_SHARE_LEN)
}

///|
/// Phase 1 of two-phase durable signing in the guarded arena: produces a
/// Q4 self-verified 183-byte candidate share WITHOUT wiping/puncturing yet.
/// Caller MUST commit the durable puncture anchor and call `puncture_commit`
/// before releasing the share.
pub fn CustodyHandle::sign_candidate(
  self : CustodyHandle,
  message : Bytes,
) -> Bytes raise PixelsppError {
  let out : FixedArray[Byte] = FixedArray::make(PXP_SHARE_LEN, b'\x00')
  check_status(
    ffi_custody_sign_candidate(self.raw, message, message.length(), out),
  )
  fixed_to_bytes(out, PXP_SHARE_LEN)
}

///|
/// Phase 2 of two-phase durable signing: executes `explicit_bzero` + volatile
/// readback verification across all `k` derived Bloom positions after durable
/// anchor commit.
pub fn CustodyHandle::puncture_commit(
  self : CustodyHandle,
  tag : Bytes,
) -> Unit raise PixelsppError {
  check_status(ffi_custody_puncture_commit(self.raw, tag, tag.length()))
}

///|
/// Authenticated guarded-arena sealing of surviving (non-punctured) slots.
/// Plaintext secret slots never enter the MoonBit managed heap.
pub fn CustodyHandle::seal_survivors(
  self : CustodyHandle,
  seal_key : Bytes,
  aad : Bytes,
) -> Bytes raise PixelsppError {
  let size_arr : FixedArray[Int] = FixedArray::make(1, 0)
  check_status(ffi_custody_seal_size(self.raw, size_arr))
  let needed = size_arr[0]
  if needed <= 0 {
    raise StatusError(code=PXP_INVALID)
  }
  let out : FixedArray[Byte] = FixedArray::make(needed, b'\x00')
  let written : FixedArray[Int] = FixedArray::make(1, 0)
  check_status(
    ffi_custody_seal_survivors(
      self.raw,
      seal_key,
      seal_key.length(),
      aad,
      aad.length(),
      out,
      needed,
      written,
    ),
  )
  fixed_to_bytes(out, written[0])
}

///|
/// Open and authenticate a guarded custody handle directly from a sealed
/// survivor blob (`"PXSS"`). Secret slots are unsealed directly into the
/// mlock/PROT_NONE native arena without ever touching the MoonBit heap.
pub fn CustodyHandle::open_sealed(
  params : Bytes,
  roster : Bytes,
  member_index : Int,
  sealed_blob : Bytes,
  seal_key : Bytes,
  aad : Bytes,
  allow_profile? : Bool = false,
) -> CustodyHandle raise PixelsppError {
  let st : FixedArray[Int] = FixedArray::make(1, PXP_INVALID)
  let raw = ffi_custody_open_sealed(
    params,
    params.length(),
    roster,
    roster.length(),
    member_index,
    if allow_profile { 1 } else { 0 },
    sealed_blob,
    sealed_blob.length(),
    seal_key,
    seal_key.length(),
    aad,
    aad.length(),
    st,
  )
  check_status(st[0])
  { raw, }
}

///|
pub fn CustodyHandle::punc_tag(
  self : CustodyHandle,
  tag : Bytes,
) -> Unit raise PixelsppError {
  check_status(ffi_custody_punc_tag(self.raw, tag, tag.length()))
}

///|
pub fn CustodyHandle::retire(self : CustodyHandle) -> Unit raise PixelsppError {
  check_status(ffi_custody_retire(self.raw))
}

///|
pub fn CustodyHandle::is_punctured(
  self : CustodyHandle,
  tag : Bytes,
) -> Bool raise PixelsppError {
  let flag : FixedArray[Int] = FixedArray::make(1, 0)
  check_status(ffi_custody_is_punctured(self.raw, tag, tag.length(), flag))
  flag[0] != 0
}

///|
pub fn CustodyHandle::is_fenced(self : CustodyHandle) -> Bool {
  ffi_custody_is_fenced(self.raw) != 0
}

///|
pub fn CustodyHandle::stats(
  self : CustodyHandle,
) -> CustodyStats raise PixelsppError {
  let f : FixedArray[UInt64] = FixedArray::make(9, 0UL)
  check_status(ffi_custody_stats(self.raw, f))
  {
    ell: f[0],
    slots_locked_bytes: f[1],
    total_locked_bytes: f[2],
    policy_flags: f[3],
    burn_count: f[4],
    occupied_count: f[5],
    live_count: f[6],
    active: f[7],
    fenced: f[8] != 0UL,
  }
}

///|
pub fn CustodyHandle::close(self : CustodyHandle) -> Unit {
  ffi_custody_close(self.raw)
}
