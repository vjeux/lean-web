import Crypto.Cipher.Gen.Sm3
import Crypto.Hash.Sha2

/-!
# SM3

GB/T 32905-2016: a hash function with digests of 256 bits, whose message is padded as SHA-256's is.
-/

namespace Crypto.Sm3

/-- The permutations P_0 and P_1 (4.4). -/
@[inline] def p0 (x : UInt32) : UInt32 := x ^^^ rotl32 x 9 ^^^ rotl32 x 17
@[inline, inherit_doc p0] def p1 (x : UInt32) : UInt32 := x ^^^ rotl32 x 15 ^^^ rotl32 x 23

/-- The Boolean functions FF_j and GG_j (4.3), which the first 16 rounds have another way than the others. -/
@[inline] def ff (early : Bool) (x y z : UInt32) : UInt32 := if early then x ^^^ y ^^^ z else x &&& y ||| x &&& z ||| y &&& z
@[inline, inherit_doc ff] def gg (early : Bool) (x y z : UInt32) : UInt32 := if early then x ^^^ y ^^^ z else x &&& y ||| ~~~x &&& z

/-- The constant T_j, rotated by j mod 32 places (4.2; 5.3.3). -/
def constant (j : Nat) : UInt32 :=
  let t := Gen.constants.getD (if j < 16 then 0 else 1) 0
  if j % 32 = 0 then t else rotl32 t (j % 32).toUInt32

/-- The constants of the 64 rounds, each with whether the round is one of the first 16. -/
def constants : List (Bool × UInt32) := (List.range 64).map fun j => (j < 16, constant j)

/-- The next word of the expanded message, W_(j + 16), from W_j, W_(j + 3), W_(j + 7), W_(j + 10) and W_(j + 13) (5.3.2). -/
@[inline] def nextWord (w0 w3 w7 w10 w13 : UInt32) : UInt32 := p1 (w0 ^^^ w7 ^^^ rotl32 w13 15) ^^^ rotl32 w3 7 ^^^ w10

/-- The rounds that are left (5.3.3). `w0` is the word W_j of the expanded message for the first of them, and `w1` to `w15` are the 15 that come after it (5.3.2). -/
def rounds : List (Bool × UInt32) → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) → Sha2.State UInt32 → Sha2.State UInt32
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, v => v
  | (early, t) :: rest, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, v =>
    let ss1 := rotl32 (rotl32 v.a 12 + v.e + t) 7
    let ss2 := ss1 ^^^ rotl32 v.a 12
    let tt1 := ff early v.a v.b v.c + v.d + ss2 + (w0 ^^^ w4)
    let tt2 := gg early v.e v.f v.g + v.h + ss1 + w0
    rounds rest w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 (nextWord w0 w3 w7 w10 w13)
      ⟨tt1, v.a, rotl32 v.b 9, v.c, p0 tt2, v.e, rotl32 v.f 19, v.g⟩

/-- The compression function CF (5.3.3), for the block at a place in a padded message. -/
def step (v : Sha2.State UInt32) (padded : ByteArray) (start : Nat) : Sha2.State UInt32 :=
  let w := fun i => read32BE padded (start + 4 * i)
  let s := rounds constants (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) v
  ⟨s.a ^^^ v.a, s.b ^^^ v.b, s.c ^^^ v.c, s.d ^^^ v.d, s.e ^^^ v.e, s.f ^^^ v.f, s.g ^^^ v.g, s.h ^^^ v.h⟩

/-- The iteration over `n` blocks (5.3.1). -/
def blocks (padded : ByteArray) : (n start : Nat) → Sha2.State UInt32 → Sha2.State UInt32
  | 0, _, v => v
  | n + 1, start, v => blocks padded n (start + 64) (step v padded start)

/-- The initial value (4.1). -/
def initial : Sha2.State UInt32 :=
  match Gen.initial with
  | [a, b, c, d, e, f, g, h] => ⟨a, b, c, d, e, f, g, h⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- SM3 of a string of bits, of fewer than 2^64 (5). -/
def digest (message : Bits) : ByteArray :=
  let padded := paddedMessage 64 8 message
  let v := blocks padded (padded.size / 64) 0 initial
  [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h].foldl push32BE .empty

@[simp] theorem size_digest (message : Bits) : (digest message).size = 32 := by simp [digest]

end Crypto.Sm3
