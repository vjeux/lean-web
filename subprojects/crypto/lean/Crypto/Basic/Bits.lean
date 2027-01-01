import Crypto.Basic.Lemmas

/-!
# Strings of bits

A string of bits that does not have to fill its bytes, as the BIT STRING of ASN.1 (X.690, 8.6), the messages of FIPS 180-4 and
the texts of counter mode are: the first bit of a byte is the most significant one.
-/

namespace Crypto

/-- A string of bits. The bits that are not part of it can be anything. -/
structure Bits where
  /-- The bytes that hold it. -/
  bytes : ByteArray
  /-- How many bits of the last byte are not part of it: at most 7, and 0 when there is no byte. -/
  unused : Nat := 0
deriving DecidableEq

namespace Bits

/-- How many bits there are. -/
def length (bits : Bits) : Nat := 8 * bits.bytes.size - bits.unused

/-- The string with a bit 1 after its last bit, and as many bits 0 as fill the last byte. -/
def close (bits : Bits) : ByteArray :=
  match bits.unused, bits.bytes.size with
  | unused + 1, last + 1 =>
    let kept := bits.bytes[last]!.toNat >>> (unused + 1)
    (bits.bytes.extract 0 last).push ((2 * kept + 1) <<< unused).toUInt8
  | _, _ => bits.bytes.push 0x80

/-- The same string, with bits 0 in the place of those that are not part of it. -/
def clear (bits : Bits) : Bits :=
  { bits with bytes := tabulate bits.bytes.size fun i =>
      if i + 1 = bits.bytes.size then bits.bytes[i]! >>> bits.unused.toUInt8 <<< bits.unused.toUInt8 else bits.bytes[i]! }

@[simp] theorem size_clear (bits : Bits) : bits.clear.bytes.size = bits.bytes.size := size_tabulate _ _

/-- The first `n` bits of a string of bytes, which has as many. -/
def first (n : Nat) (bytes : ByteArray) : Bits := clear ⟨bytes.extract 0 ((n + 7) / 8), (8 - n % 8) % 8⟩

/-- A byte without its last bits, whatever they were combined with. -/
theorem cleared_xor (a k u : UInt8) : ((a ^^^ k) >>> u <<< u ^^^ k) >>> u <<< u = a >>> u <<< u := by
  rw [UInt8.shiftRight_xor, UInt8.shiftLeft_xor, UInt8.shiftRight_xor, UInt8.shiftLeft_xor, UInt8.shiftRight_xor,
    UInt8.shiftLeft_xor]
  apply UInt8.toBitVec_inj.mp
  ext i hi
  simp
  grind

theorem getElem!_clear {bits : Bits} {i : Nat} (h : i < bits.bytes.size) : bits.clear.bytes[i]! =
    if i + 1 = bits.bytes.size then bits.bytes[i]! >>> bits.unused.toUInt8 <<< bits.unused.toUInt8 else bits.bytes[i]! :=
  getElem!_tabulate _ h

/-- Combining with the same string of bytes twice changes nothing, if it is long enough. -/
theorem clear_xor_clear_xor (bits : Bits) {key : ByteArray} (h : bits.bytes.size ≤ key.size) :
    clear { bits with bytes := xor (clear { bits with bytes := xor bits.bytes key }).bytes key } = bits.clear := by
  have size : (xor bits.bytes key).size = bits.bytes.size := by rw [size_xor, Nat.min_eq_left h]
  generalize hf : (⟨xor bits.bytes key, bits.unused⟩ : Bits) = first
  have hs : first.bytes.size = bits.bytes.size := by rw [← hf]; exact size
  generalize hg : (⟨xor first.clear.bytes key, bits.unused⟩ : Bits) = second
  have ht : second.bytes.size = bits.bytes.size := by rw [← hg]; simp [hs, Nat.min_eq_left h]
  have unused : second.clear.unused = bits.clear.unused := by rw [← hg]; rfl
  suffices second.clear.bytes = bits.clear.bytes from by
    cases hx : second.clear; cases hy : bits.clear
    simp_all
  refine ext_getElem! (by rw [size_clear, size_clear, ht]) fun i hi => ?_
  rw [size_clear, ht] at hi
  have one : first.bytes[i]! = bits.bytes[i]! ^^^ key[i]! := by rw [← hf]; exact getElem!_xor (by omega)
  have two : second.bytes[i]! = first.clear.bytes[i]! ^^^ key[i]! := by
    rw [← hg]; exact getElem!_xor (by rw [size_clear, hs]; omega)
  have three : first.unused = bits.unused := by rw [← hf]
  have four : second.unused = bits.unused := by rw [← hg]
  rw [getElem!_clear (by omega), getElem!_clear hi, two, getElem!_clear (by omega), one, ht, hs, three, four]
  split
  · rw [cleared_xor]
  · rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

end Bits

end Crypto
