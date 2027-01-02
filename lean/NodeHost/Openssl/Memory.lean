import NodeHost.Openssl.Basic

/-!
# OpenSSL's memory

`OPENSSL_malloc(3)`, `OPENSSL_secure_malloc(3)` and `CRYPTO_memcmp(3)`. What the pages leave open is from [`crypto/mem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/mem.c) and [`crypto/mem_sec.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/mem_sec.c): no bytes are no memory, and where there is no
more of it, there is an error.
-/

namespace NodeHost.Openssl

open Node.Cpp (M Ptr missing undefined)
open Node.Cpp.Library (bytesFrom)

/-- The error that no memory is left. -/
def orNoMemory (p : Ptr) : M Ptr := do
  if p == .null then raise ofLibrary (fatal 256)  -- `ERR_R_MALLOC_FAILURE`
  return p
def newMemory (n : UInt64) : M Ptr := if n == 0 then pure .null else Node.Cpp.Library.malloc n >>= orNoMemory
def newZeros (n : UInt64) : M Ptr := if n == 0 then pure .null else Node.Cpp.Library.calloc 1 n >>= orNoMemory
/-- `OPENSSL_memdup(3)`: of less than 2^31 - 1 bytes ([`crypto/o_str.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/o_str.c)). -/
def newCopy (p : Ptr) (n : UInt64) : M Ptr := do
  if p == .null || n == 0 || n ≥ 0x7FFFFFFF then return .null
  let to_ ← newMemory n
  if to_ != .null then Node.Cpp.copy n.toNat to_ p
  return to_
/-- `OPENSSL_realloc(3)`: with 0 the memory is given back. -/
def changeMemory (p : Ptr) (n : UInt64) : M Ptr := do
  if p == .null then return ← newMemory n
  if n == 0 then
    Node.Cpp.free p
    return .null
  Node.Cpp.Library.realloc p n
def clearFree (p : Ptr) (n : UInt64) : M Unit := do
  if p == .null then return
  Node.Cpp.zero n.toNat p
  Node.Cpp.free p
/-- `CRYPTO_memcmp(3)`: 0 for the same bytes, and for others 1, where the page says only that it is not 0 ([`crypto/x86_64cpuid.pl`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x86_64cpuid.pl)). -/
def compare (p q : Ptr) (n : UInt64) : M Int32 := return if (← bytesFrom p n.toNat) == (← bytesFrom q n.toNat) then 0 else 1

/-! ## The heap for secrets -/

def secureHeap : M (Option SecureHeap) := return (← library).secureHeap
def setSecureHeap (heap : SecureHeap) : M Unit := modifyLibrary fun l => { l with secureHeap := some heap }

/-- `CRYPTO_secure_malloc_init(3)`, which Node calls for `--secure-heap`. Numbers that are no powers of two end the process. That the memory can't be kept from a disk, for which there is 2, doesn't come here. -/
def initSecureHeap (size least : UInt64) : M Int32 := do
  if (← secureHeap).isSome then return 0
  if size == 0 || size.toNat.nextPowerOfTwo ≠ size.toNat || (16 < least && least.toNat.nextPowerOfTwo ≠ least.toNat) then undefined "a heap for secrets whose size is no power of two"
  let some heap := SecureHeap.new size.toNat least.toNat | return 0
  setSecureHeap heap
  return 1
/-- `CRYPTO_secure_malloc_initialized(3)` -/
def hasSecureHeap : M Int32 := return if (← secureHeap).isSome then 1 else 0
/-- `CRYPTO_secure_used(3)`: without that heap the library asks for a lock that isn't there, and the process ends. -/
def secureUsed : M UInt64 := do match ← secureHeap with
  | some heap => return UInt64.ofNat heap.used
  | none => undefined "how much of a heap for secrets is in use that isn't there"

/-- The chunk that a pointer leads into. -/
def chunkAt (p : Ptr) : M (Option (SecureHeap × Nat × Nat × Nat)) := do
  let (some heap, .to o _) := (← secureHeap, p) | return none
  return (heap.taken[o]?).map fun (at_, level) => (heap, o, at_, level)
/-- `CRYPTO_secure_allocated(3)` -/
def isSecure (p : Ptr) : M Int32 := return if (← chunkAt p).isSome then 1 else 0

/-- `OPENSSL_secure_zalloc(3)` and `OPENSSL_secure_malloc(3)`, whose memory has zeros too; without that heap `plain` gives it. -/
def newSecure (n : UInt64) (plain : UInt64 → M Ptr := newZeros) : M Ptr := do
  let some heap ← secureHeap | return ← plain n
  let some ((at_, level), heap) := heap.take n.toNat
    | raise ofLibrary 111  -- `CRYPTO_R_SECURE_MALLOC_FAILURE`
      return .null
  let p ← Node.Cpp.Library.calloc 1 (UInt64.ofNat (heap.sizeOf level))
  let .to o _ := p | undefined "memory that is none"
  setSecureHeap { heap with taken := heap.taken.insert o (at_, level) }
  return p
/-- `OPENSSL_secure_clear_free(3)` -/
def secureClearFree (p : Ptr) (n : UInt64) : M Unit := do
  let some (heap, o, at_, level) ← chunkAt p | clearFree p n
  setSecureHeap ({ heap with taken := heap.taken.erase o }.giveBack level at_)
  Node.Cpp.free p

end NodeHost.Openssl
