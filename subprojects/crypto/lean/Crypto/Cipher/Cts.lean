import Crypto.Basic.BitList
import Crypto.Cipher.Cbc

/-!
# Ciphertext stealing

The addendum of SP 800-38A: three variants of CBC for a plaintext of a block or more with any number of bits, whose ciphertext is as long. They differ in the order of the last two blocks.
-/

namespace Crypto.Cts

open BlockType (size)

inductive Variant where
  | cs1 | cs2 | cs3
deriving DecidableEq

variable {B : Type} [BlockType B]

/-- The bytes of a list of whole bytes of bits. -/
def bytesOf (bits : List Bool) : ByteArray := (Bits.ofList bits).bytes

/-- The bits of a string of bytes. -/
def bitsOf (bytes : ByteArray) : List Bool := Bits.toList { bytes }

/-- CBC-CS1-Encrypt on bits, for a block of `b` bits (Addendum, 2): what it returns as C_1 || … || C_(n-2), C*_(n-1) and C_n. `none` when the plaintext is shorter than a block. -/
def encrypt1 (cipher : CipherOn B) (iv : B) (p : List Bool) : Option (List Bool × List Bool × List Bool) :=
  let b := 8 * size B
  if p.length < b then none else
    let n := (p.length + b - 1) / b
    let d := p.length - (n - 1) * b
    -- PAD is b - d bits 0 (step 2); then CBC encryption (step 3).
    let c := bitsOf ((Cbc.encrypt cipher iv (bytesOf (p ++ List.replicate (b - d) false))).getD .empty)
    if n = 1 then some ([], [], c) else some (c.take ((n - 2) * b), (c.drop ((n - 2) * b)).take d, c.drop ((n - 1) * b))

/-- CBC-CS1-Decrypt on bits (Addendum, 2), of the three parts. -/
def decrypt1 (cipher : CipherOn B) (iv : B) (start partial' last : List Bool) : List Bool :=
  let d := partial'.length
  -- Z* and Z** (step 2).
  let z := bitsOf (BlockType.bytes (cipher.decrypt (BlockType.read (bytesOf last) 0)))
  let all := bitsOf ((Cbc.decrypt cipher iv (bytesOf (start ++ partial' ++ z.drop d))).getD .empty)
  all ++ List.zipWith (· ^^ ·) partial' (z.take d)

/-- CBC with ciphertext stealing (Addendum, 2 to 4). -/
def encryptBits (cipher : CipherOn B) (variant : Variant) (iv : B) (plaintext : Bits) : Option Bits :=
  (encrypt1 cipher iv plaintext.toList).map fun (start, partial', last) =>
    let swapped := match variant with
      | .cs1 => false
      | .cs2 => partial'.length < 8 * size B
      | .cs3 => true
    .ofList (start ++ if swapped then last ++ partial' else partial' ++ last)

/-- The parts of a ciphertext, whose last two blocks stand in the other order when `swapped`. -/
def parts (b : Nat) (swapped : Bool) (c : List Bool) : List Bool × List Bool × List Bool :=
  let n := (c.length + b - 1) / b
  let d := c.length - (n - 1) * b
  let (start, rest) := (c.take ((n - 2) * b), c.drop ((n - 2) * b))
  if swapped then (start, rest.drop b, rest.take b) else (start, rest.take d, rest.drop d)

/-- Its decryption. -/
def decryptBits (cipher : CipherOn B) (variant : Variant) (iv : B) (ciphertext : Bits) : Option Bits :=
  let b := 8 * size B
  let c := ciphertext.toList
  if c.length < b then none
  else if c.length = b then (Cbc.decrypt cipher iv (bytesOf c)).map fun bytes => { bytes }
  else
    let swapped := match variant with
      | .cs1 => false
      | .cs2 => decide (c.length % b ≠ 0)
      | .cs3 => true
    let (start, partial', last) := parts b swapped c
    some (.ofList (decrypt1 cipher iv start partial' last))

end Crypto.Cts
