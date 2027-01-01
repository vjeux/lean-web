import Crypto.Basic.Lemmas
import Crypto.Cipher.Gen.Blake2
import Crypto.Hash.Sha2

/-!
# BLAKE2

RFC 7693: BLAKE2b on words of 64 bits and BLAKE2s on words of 32, with or without a key; and the salt and the personalization of its parameter block, which the paper of its authors has (2.8) and the RFC leaves out.
The two are one computation over `Words`.
-/

namespace Crypto.Blake2

/-- What differs between the two (RFC 7693, 2.1). -/
class Words (W : Type) extends Add W, XorOp W, Complement W where
  /-- How many bytes a word has: a sixteenth of `bb`. -/
  bytes : Nat
  /-- The rounds in F. -/
  rounds : Nat
  read : ByteArray → Nat → W
  push : ByteArray → W → ByteArray
  ofNat : Nat → W
  /-- The rotations to the right by R1, R2, R3 and R4. -/
  r1 : W → W
  r2 : W → W
  r3 : W → W
  r4 : W → W
  /-- The initialization vector (2.6), which is that of SHA-512 or of SHA-256. -/
  iv : Sha2.State W

instance : Words UInt64 where
  bytes := 8
  rounds := 12
  read := read64LE
  push := push64LE
  ofNat := UInt64.ofNat
  r1 x := rotr64 x 32
  r2 x := rotr64 x 24
  r3 x := rotr64 x 16
  r4 x := rotr64 x 63
  iv := Sha2.initial512

instance : Words UInt32 where
  bytes := 4
  rounds := 10
  read := read32LE
  push := push32LE
  ofNat := UInt32.ofNat
  r1 x := rotr32 x 16
  r2 x := rotr32 x 12
  r3 x := rotr32 x 8
  r4 x := rotr32 x 7
  iv := Sha2.initial256

variable {W : Type} [Words W]

/-- Four words of the working vector. -/
structure Row (W : Type) where
  (a b c d : W)

/-- The mixing function G (3.1). -/
@[inline] def g (a b c d x y : W) : Row W :=
  let a := a + b + x
  let d := Words.r1 (d ^^^ a)
  let c := c + d
  let b := Words.r2 (b ^^^ c)
  let a := a + b + y
  let d := Words.r3 (d ^^^ a)
  let c := c + d
  ⟨a, Words.r4 (b ^^^ c), c, d⟩

/-- The working vector v[0..15] by columns: the words 0 to 3, 4 to 7, 8 to 11 and 12 to 15 are `a`, `b`, `c` and `d` of the four. -/
structure Work (W : Type) where
  (c0 c1 c2 c3 : Row W)

/-- A round (3.2) with its sixteen words of the message: G on the four columns, and then on the four diagonals. -/
@[specialize] def round (v : Work W) (m : Nat → W) : Work W :=
  let c0 := g v.c0.a v.c0.b v.c0.c v.c0.d (m 0) (m 1)
  let c1 := g v.c1.a v.c1.b v.c1.c v.c1.d (m 2) (m 3)
  let c2 := g v.c2.a v.c2.b v.c2.c v.c2.d (m 4) (m 5)
  let c3 := g v.c3.a v.c3.b v.c3.c v.c3.d (m 6) (m 7)
  let d0 := g c0.a c1.b c2.c c3.d (m 8) (m 9)
  let d1 := g c1.a c2.b c3.c c0.d (m 10) (m 11)
  let d2 := g c2.a c3.b c0.c c1.d (m 12) (m 13)
  let d3 := g c3.a c0.b c1.c c2.d (m 14) (m 15)
  ⟨⟨d0.a, d3.b, d2.c, d1.d⟩, ⟨d1.a, d0.b, d3.c, d2.d⟩, ⟨d2.a, d1.b, d0.c, d3.d⟩, ⟨d3.a, d2.b, d1.c, d0.d⟩⟩

/-- SIGMA (2.7), which starts anew after ten rounds. -/
def sigma : Array Nat := Gen.sigma.toArray

/-- The rounds from `i` on. -/
@[specialize] def rounds (m : Nat → W) : (n i : Nat) → Work W → Work W
  | 0, _, v => v
  | n + 1, i, v => rounds m n (i + 1) (round v fun k => m (sigma[16 * (i % 10) + k]!))

/-- The working vector before the rounds (3.2): the state and the initialization vector, with the number of bytes in v[12] and v[13] and the last block's flag in v[14]. -/
@[specialize] def start (h : Sha2.State W) (t : Nat) (isLast : Bool) : Work W :=
  let iv := Words.iv (W := W)
  let low := iv.e ^^^ Words.ofNat t
  let high := iv.f ^^^ Words.ofNat (t / 2 ^ (8 * Words.bytes W))
  ⟨⟨h.a, h.e, iv.a, low⟩, ⟨h.b, h.f, iv.b, high⟩, ⟨h.c, h.g, iv.c, if isLast then ~~~iv.g else iv.g⟩, ⟨h.d, h.h, iv.d, iv.h⟩⟩

/-- The compression function F (3.2): the state, the block of the message at a place in its bytes, how many bytes there are up to its end, and whether it is the last one. -/
@[specialize] def compress (h : Sha2.State W) (padded : ByteArray) (at' : Nat) (t : Nat) (isLast : Bool) : Sha2.State W :=
  let v := rounds (fun k => Words.read padded (at' + Words.bytes W * k)) (Words.rounds W) 0 (start h t isLast)
  ⟨h.a ^^^ v.c0.a ^^^ v.c0.c, h.b ^^^ v.c1.a ^^^ v.c1.c, h.c ^^^ v.c2.a ^^^ v.c2.c, h.d ^^^ v.c3.a ^^^ v.c3.c,
   h.e ^^^ v.c0.b ^^^ v.c0.d, h.f ^^^ v.c1.b ^^^ v.c1.d, h.g ^^^ v.c2.b ^^^ v.c2.d, h.h ^^^ v.c3.b ^^^ v.c3.d⟩

/-- The blocks (3.3): all but the last with the number of bytes so far, and the last with the number of all, `total`. -/
@[specialize] def blocks (padded : ByteArray) (total : Nat) : (n start : Nat) → Sha2.State W → Sha2.State W
  | 0, _, h => h
  | n + 1, start, h =>
    let size := 16 * Words.bytes W
    if n = 0 then compress h padded start total true else blocks padded total n (start + size) (compress h padded start (start + size) false)

/-- What goes into the hash beside the message (BLAKE2, 2.8). A key has up to 64 bytes for BLAKE2b and up to 32 for BLAKE2s, and a salt and a personalization have 16 or 8. -/
structure Parameters where
  key : ByteArray := .empty
  salt : ByteArray := .empty
  personalization : ByteArray := .empty

/-- The parameter block in sequential mode (2.5; BLAKE2, 2.8, Tables 1 and 2): the size of the digest, that of the key, fanout and depth 1, zeros, and the salt and the personalization in its second half, with zeros to their full size. -/
def parameterBlock (w : Nat) (digestSize : Nat) (p : Parameters) : ByteArray :=
  let full := fun (own : ByteArray) => own ++ zeros (2 * w - own.size)
  (((ByteArray.empty.push digestSize.toUInt8).push p.key.size.toUInt8).push 1).push 1 ++ zeros (4 * w - 4) ++ full p.salt ++ full p.personalization

/-- Whether BLAKE2 has a digest of this size with these parameters (2.1; BLAKE2, 2.8). -/
def supported (w digestSize : Nat) (p : Parameters) : Bool :=
  1 ≤ digestSize && digestSize ≤ 8 * w && p.key.size ≤ 8 * w && p.salt.size ≤ 2 * w && p.personalization.size ≤ 2 * w

/-- The digest (3.3) of `digestSize` bytes. A key is a block of its own before the message. -/
@[specialize] def final (W : Type) [Words W] (digestSize : Nat) (p : Parameters) (message : ByteArray) : ByteArray :=
  let w := Words.bytes W
  let data := if p.key.size = 0 then message else p.key ++ zeros (16 * w - p.key.size) ++ message
  let padded := if data.size = 0 then zeros (16 * w) else fillTo (16 * w) data
  let own := parameterBlock w digestSize p
  let iv := Words.iv (W := W)
  let word := fun i => Words.read (W := W) own (w * i)
  let h := blocks padded data.size (padded.size / (16 * w)) 0
    ⟨iv.a ^^^ word 0, iv.b ^^^ word 1, iv.c ^^^ word 2, iv.d ^^^ word 3, iv.e ^^^ word 4, iv.f ^^^ word 5, iv.g ^^^ word 6, iv.h ^^^ word 7⟩
  ([h.a, h.b, h.c, h.d, h.e, h.f, h.g, h.h].foldl Words.push .empty).extract 0 digestSize

/-- BLAKE2b with a digest of 1 to 64 bytes. -/
def blake2b (digestSize : Nat) (message : ByteArray) (p : Parameters := {}) : Option ByteArray :=
  if supported 8 digestSize p then some (final UInt64 digestSize p message) else none

/-- BLAKE2s with a digest of 1 to 32 bytes. -/
def blake2s (digestSize : Nat) (message : ByteArray) (p : Parameters := {}) : Option ByteArray :=
  if supported 4 digestSize p then some (final UInt32 digestSize p message) else none

theorem size_final64 (digestSize : Nat) (p : Parameters) (message : ByteArray) (h : digestSize ≤ 64) : (final UInt64 digestSize p message).size = digestSize := by
  simp [final, Words.push]; omega

theorem size_final32 (digestSize : Nat) (p : Parameters) (message : ByteArray) (h : digestSize ≤ 32) : (final UInt32 digestSize p message).size = digestSize := by
  simp [final, Words.push]; omega

end Crypto.Blake2
