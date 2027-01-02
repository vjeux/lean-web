/-!
# Strings of bytes

The standards compute with strings of bytes and with the numbers that these stand for. A string of bytes is Lean's
`ByteArray`, which compiled code stores as bytes and the kernel sees as a list; a number is a `Nat`.
-/

namespace Crypto

/-- The bytes `f 0`, `f 1`, …, `f (n - 1)`. -/
@[specialize] def tabulate (n : Nat) (f : Nat → UInt8) : ByteArray :=
  go n 0 .empty
where
  /-- `n` more bytes, from `f i` on. -/
  @[specialize] go : (n i : Nat) → ByteArray → ByteArray
    | 0, _, bytes => bytes
    | n + 1, i, bytes => go n (i + 1) (bytes.push (f i))

/-- `n` bytes 0. -/
def zeros (n : Nat) : ByteArray := tabulate n fun _ => 0

/-- The exclusive or of two strings of bytes, byte by byte; as long as the shorter one. -/
def xor (a b : ByteArray) : ByteArray := tabulate (min a.size b.size) fun i => a[i]! ^^^ b[i]!

/-- The number that bytes stand for, the first one the most significant: OS2IP (RFC 8017, 4.2). [GB/T 32918.1: Part 1, 4.2.2/1, 2; SEC 1: 2.3.8/1, 4 to 6] -/
def toNatBE (bytes : ByteArray) : Nat := go bytes.size 0 0
where
  /-- The number that `n` bytes from the one at `i` on stand for, after the bytes that `before` stands for. -/
  go : (n i before : Nat) → Nat
    -- [SEC 1: 2.3.8/13]
    | 0, _, before => before
    -- [GB/T 32918.1: Part 1, 4.2.2/3 to 5; SEC 1: 2.3.8/2, 11, 12]
    | n + 1, i, before => go n (i + 1) (before * 256 + bytes[i]!.toNat)

/-- The number that bytes stand for, the first one the least significant. -/
def toNatLE (bytes : ByteArray) : Nat := go bytes.size 0
where
  /-- The number that `n` bytes from the one at `i` on stand for. -/
  go : (n i : Nat) → Nat
    | 0, _ => 0
    | n + 1, i => bytes[i]!.toNat + 256 * go n (i + 1)

/-- The `length` bytes of a number, the first one the most significant. More than they have room for is left out. [GB/T 32918.1: Part 1, 4.2.1/1 to 5; SEC 1: 2.3.7/1, 2, 4, 7, 8, 12 to 14] -/
def ofNatBE (length n : Nat) : ByteArray := tabulate length fun i => (n >>> (8 * (length - 1 - i))).toUInt8

/-- The `length` bytes of a number, the first one the least significant. More than they have room for is left out. -/
def ofNatLE (length n : Nat) : ByteArray := tabulate length fun i => (n >>> (8 * i)).toUInt8

/-- A string of bytes and then the fewest zeros that make its length a multiple of `n`. -/
def fillTo (n : Nat) (bytes : ByteArray) : ByteArray := bytes ++ zeros ((n - bytes.size % n) % n)

/-! ## Sizes -/

theorem size_go (f : Nat → UInt8) (n i : Nat) (bytes : ByteArray) : (tabulate.go f n i bytes).size = bytes.size + n := by
  induction n generalizing i bytes with
  | zero => rfl
  | succ n ih => rw [tabulate.go, ih, ByteArray.size_push]; omega

@[simp] theorem size_tabulate (n : Nat) (f : Nat → UInt8) : (tabulate n f).size = n := by
  rw [tabulate, size_go, ByteArray.size_empty, Nat.zero_add]

@[simp] theorem size_zeros (n : Nat) : (zeros n).size = n := size_tabulate n _

@[simp] theorem size_xor (a b : ByteArray) : (xor a b).size = min a.size b.size := size_tabulate _ _

@[simp] theorem size_ofNatBE (length n : Nat) : (ofNatBE length n).size = length := size_tabulate _ _

@[simp] theorem size_ofNatLE (length n : Nat) : (ofNatLE length n).size = length := size_tabulate _ _

end Crypto
