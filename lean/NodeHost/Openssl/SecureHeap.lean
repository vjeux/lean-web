import Std.Data.HashMap

/-!
# OpenSSL's heap for secrets

`OPENSSL_secure_malloc(3)` says that there is one, and that it gives "the requested size, or NULL": which requests find no room, and how much of it is in use, shows how it is divided. That is in
[`crypto/mem_sec.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/mem_sec.c): the heap is halved as often as a request needs it, and two free halves are one again. Here a chunk is known by where it begins in the heap. The bytes of each one are a block of memory of its
own, as those of any other allocation, for where the heap is nobody sees. That it isn't written to a disk and lies between pages that nobody can read has no meaning here.
-/

namespace NodeHost.Openssl

structure SecureHeap where
  /-- How many bytes it has. -/
  size : Nat
  /-- Where the free chunks begin: those of the level `n` have `size / 2^n` bytes, and the one that is given next is the first one. -/
  free : Array (List Nat)
  /-- The chunks that somebody has, by the numbers of their blocks of memory: where each begins, and its level. -/
  taken : Std.HashMap Nat (Nat × Nat) := {}
deriving Inhabited

namespace SecureHeap

def sizeOf (heap : SecureHeap) (level : Nat) : Nat := heap.size / 2 ^ level
def atLevel (heap : SecureHeap) (level : Nat) : List Nat := heap.free.getD level []
def setLevel (heap : SecureHeap) (level : Nat) (all : List Nat) : SecureHeap := { heap with free := heap.free.setIfInBounds level all }
def add (heap : SecureHeap) (level at_ : Nat) : SecureHeap := heap.setLevel level (at_ :: heap.atLevel level)

/-- `sh_init`: both numbers are powers of two, a chunk has 16 bytes at least, and the heap has room for four of them, or there is none. -/
def new (size least : Nat) : Option SecureHeap :=
  let least := max least 16
  let levels := (2 * (size / least)).log2
  if size / least < 4 then none else some { size, free := (List.replicate levels []).toArray.setIfInBounds 0 [0] }

/-- `sh_malloc`: the smallest chunk that is large enough. When none is free, the next larger one is cut in two, and its later half again, until one is. It gives where the chunk begins and its level. -/
def take (heap : SecureHeap) (n : Nat) : Option ((Nat × Nat) × SecureHeap) := do
  let levels := (List.range heap.free.size).reverse
  let wanted ← levels.find? fun level => n ≤ heap.sizeOf level
  let found ← levels.find? fun level => level ≤ wanted && !(heap.atLevel level).isEmpty
  let at_ :: rest := heap.atLevel found | none
  return cut (wanted - found) found at_ (heap.setLevel found rest)
where
  cut : Nat → (level at_ : Nat) → SecureHeap → (Nat × Nat) × SecureHeap
    | 0, level, at_, heap => ((at_, level), heap)
    | n + 1, level, at_, heap => cut n (level + 1) (at_ + heap.sizeOf (level + 1)) (heap.add (level + 1) at_)

/-- `sh_free`: when the other half of what a chunk was cut from is free as a whole, both are one chunk again, and so on. -/
def giveBack (heap : SecureHeap) : (level at_ : Nat) → SecureHeap
  | 0, at_ => heap.add 0 at_
  | level + 1, at_ =>
    let size := heap.sizeOf (level + 1)
    let other := if at_ / size % 2 = 0 then at_ + size else at_ - size
    let free := heap.atLevel (level + 1)
    if free.contains other then giveBack (heap.setLevel (level + 1) (free.erase other)) level (min at_ other) else heap.add (level + 1) at_

/-- `CRYPTO_secure_used(3)`: the chunks count as wholes. -/
def used (heap : SecureHeap) : Nat := heap.taken.fold (fun n _ (_, level) => n + heap.sizeOf level) 0

end SecureHeap

end NodeHost.Openssl
