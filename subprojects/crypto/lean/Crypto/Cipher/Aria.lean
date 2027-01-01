import Crypto.Cipher.Aes
import Crypto.Cipher.Gen.Aria

/-!
# ARIA

RFC 5794: a block cipher with keys of 128, 192 or 256 bits. Its state is a string of 16 bytes, `x0` to `x15`, which AES's state holds here in the same order.
-/

namespace Crypto.Aria

open Aes (State Word)

/-- The S-boxes SB1, SB2, SB3 and SB4 (2.4.2). -/
@[inline] def sb1 (b : UInt8) : UInt8 := Gen.sb1[b.toNat]!
@[inline, inherit_doc sb1] def sb2 (b : UInt8) : UInt8 := Gen.sb2[b.toNat]!
@[inline, inherit_doc sb1] def sb3 (b : UInt8) : UInt8 := Gen.sb3[b.toNat]!
@[inline, inherit_doc sb1] def sb4 (b : UInt8) : UInt8 := Gen.sb4[b.toNat]!

/-- Four bytes through the S-boxes, in the order of the type 1 substitution layer and in that of type 2. -/
@[inline] def four1 (w : Word) : Word := ⟨sb1 w.a0, sb2 w.a1, sb3 w.a2, sb4 w.a3⟩
@[inline, inherit_doc four1] def four2 (w : Word) : Word := ⟨sb3 w.a0, sb4 w.a1, sb1 w.a2, sb2 w.a3⟩

/-- The type 1 substitution layer SL1, of the odd rounds (2.4.2). -/
def sl1 (s : State) : State := ⟨four1 s.v0, four1 s.v1, four1 s.v2, four1 s.v3⟩

/-- The type 2 substitution layer SL2, of the even rounds (2.4.2). -/
def sl2 (s : State) : State := ⟨four2 s.v0, four2 s.v1, four2 s.v2, four2 s.v3⟩

/-- The diffusion layer A (2.4.3). -/
def a (s : State) : State :=
  let ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩, ⟨x8, x9, x10, x11⟩, ⟨x12, x13, x14, x15⟩⟩ := s
  ⟨⟨x3 ^^^ x4 ^^^ x6 ^^^ x8 ^^^ x9 ^^^ x13 ^^^ x14, x2 ^^^ x5 ^^^ x7 ^^^ x8 ^^^ x9 ^^^ x12 ^^^ x15,
    x1 ^^^ x4 ^^^ x6 ^^^ x10 ^^^ x11 ^^^ x12 ^^^ x15, x0 ^^^ x5 ^^^ x7 ^^^ x10 ^^^ x11 ^^^ x13 ^^^ x14⟩,
   ⟨x0 ^^^ x2 ^^^ x5 ^^^ x8 ^^^ x11 ^^^ x14 ^^^ x15, x1 ^^^ x3 ^^^ x4 ^^^ x9 ^^^ x10 ^^^ x14 ^^^ x15,
    x0 ^^^ x2 ^^^ x7 ^^^ x9 ^^^ x10 ^^^ x12 ^^^ x13, x1 ^^^ x3 ^^^ x6 ^^^ x8 ^^^ x11 ^^^ x12 ^^^ x13⟩,
   ⟨x0 ^^^ x1 ^^^ x4 ^^^ x7 ^^^ x10 ^^^ x13 ^^^ x15, x0 ^^^ x1 ^^^ x5 ^^^ x6 ^^^ x11 ^^^ x12 ^^^ x14,
    x2 ^^^ x3 ^^^ x5 ^^^ x6 ^^^ x8 ^^^ x13 ^^^ x15, x2 ^^^ x3 ^^^ x4 ^^^ x7 ^^^ x9 ^^^ x12 ^^^ x14⟩,
   ⟨x1 ^^^ x2 ^^^ x6 ^^^ x7 ^^^ x9 ^^^ x11 ^^^ x12, x0 ^^^ x3 ^^^ x6 ^^^ x7 ^^^ x8 ^^^ x10 ^^^ x13,
    x0 ^^^ x3 ^^^ x4 ^^^ x5 ^^^ x9 ^^^ x11 ^^^ x14, x1 ^^^ x2 ^^^ x4 ^^^ x5 ^^^ x8 ^^^ x10 ^^^ x15⟩⟩

/-- The odd round function FO and the even one FE (2.4.1). -/
def fo (d rk : State) : State := a (sl1 (d.addRoundKey rk))
@[inherit_doc fo] def fe (d rk : State) : State := a (sl2 (d.addRoundKey rk))

/-- The substitution layer of an odd round or of an even one. -/
def sl (odd : Bool) (s : State) : State := if odd then sl1 s else sl2 s

/-- The rounds but the last (2.3.1), each without its key and with that of the round after it. `odd` says whether the first of them is an odd one. -/
def rounds : (odd : Bool) → (keys : List State) → State → State
  | _, [], s => s
  | odd, k :: keys, s => rounds (!odd) keys ((a (sl odd s)).addRoundKey k)

/-- Round keys: the first, those up to the last round, and the one that is added at the end. -/
structure Keys where
  first : State
  middle : List State
  last : State

/-- The encryption process (2.3.1). The last round has no diffusion layer. -/
def Keys.apply (keys : Keys) (s : State) : State := (sl2 (rounds true keys.middle (s.addRoundKey keys.first))).addRoundKey keys.last

/-- The decryption round keys (2.2), with which the same process decrypts (2.3.2). -/
def Keys.inverse (keys : Keys) : Keys := ⟨keys.last, keys.middle.reverse.map a, keys.first⟩

/-- The constants C1, C2 and C3 (2.2). -/
def c1 : Block := ⟨0x517cc1b727220a94, 0xfe13abe8fa9a6ee0⟩
@[inherit_doc c1] def c2 : Block := ⟨0x6db14acc9e21c820, 0xff28b1d5ef5de2b0⟩
@[inherit_doc c1] def c3 : Block := ⟨0xdb92371d2126e970, 0x0324977504e8c90e⟩

/-- W0, W1, W2 and W3 (2.2): what goes through the rounds of a Feistel cipher of 256 bits that encrypts KL || KR. -/
def generators (key : ByteArray) (ck1 ck2 ck3 : Block) : Block × Block × Block × Block :=
  let filled := key ++ zeros (32 - key.size)
  let (kl, kr) := (Block.read filled 0, Block.read filled 16)
  let w0 := kl
  let w1 := (fo (.ofBlock w0) (.ofBlock ck1)).toBlock.xor kr
  let w2 := (fe (.ofBlock w1) (.ofBlock ck2)).toBlock.xor w0
  let w3 := (fo (.ofBlock w2) (.ofBlock ck3)).toBlock.xor w1
  (w0, w1, w2, w3)

/-- The encryption round keys ek1 to ek17 (2.2). Zeros fill the key to 32 bytes, which are KL and KR. -/
def encryptionKeys (key : ByteArray) (ck1 ck2 ck3 : Block) : List Block :=
  let (w0, w1, w2, w3) := generators key ck1 ck2 ck3
  let four := fun (turn : Block → Block) => [w0.xor (turn w1), w1.xor (turn w2), w2.xor (turn w3), (turn w0).xor w3]
  four (·.rotr 19) ++ four (·.rotr 31) ++ four (·.rotl 61) ++ four (·.rotl 31) ++ [w0.xor (w1.rotl 19)]

/-- The round keys for a number of rounds, which are the first of ek1 to ek17 (2.2). -/
def keysFor (key : ByteArray) (ck1 ck2 ck3 : Block) (rounds : Nat) : Keys :=
  let all := (encryptionKeys key ck1 ck2 ck3).map State.ofBlock
  ⟨all.headD (.ofBlock .zero), (all.drop 1).take (rounds - 1), (all.drop rounds).headD (.ofBlock .zero)⟩

/-! ## The decryption round keys undo the encryption -/

theorem map_sb3 : Gen.sb1.data.toList.map sb3 = (List.range 256).map Nat.toUInt8 := by decide +kernel
theorem map_sb1 : Gen.sb3.data.toList.map sb1 = (List.range 256).map Nat.toUInt8 := by decide +kernel
theorem map_sb4 : Gen.sb2.data.toList.map sb4 = (List.range 256).map Nat.toUInt8 := by decide +kernel
theorem map_sb2 : Gen.sb4.data.toList.map sb2 = (List.range 256).map Nat.toUInt8 := by decide +kernel

/-- SB3 and SB4 are the inverse functions of SB1 and SB2 (2.4.2). -/
@[simp] theorem sb3_sb1 (b : UInt8) : sb3 (sb1 b) = b := Aes.of_map map_sb3 (fun _ => by unfold sb1; rfl) b
@[simp, inherit_doc sb3_sb1] theorem sb1_sb3 (b : UInt8) : sb1 (sb3 b) = b := Aes.of_map map_sb1 (fun _ => by unfold sb3; rfl) b
@[simp, inherit_doc sb3_sb1] theorem sb4_sb2 (b : UInt8) : sb4 (sb2 b) = b := Aes.of_map map_sb4 (fun _ => by unfold sb2; rfl) b
@[simp, inherit_doc sb3_sb1] theorem sb2_sb4 (b : UInt8) : sb2 (sb4 b) = b := Aes.of_map map_sb2 (fun _ => by unfold sb4; rfl) b

/-- SL2 is the inverse of SL1 (2.4.2). -/
theorem sl_sl (odd : Bool) (s : State) : sl odd (sl (!odd) s) = s := by
  cases odd <;> simp [sl, sl1, sl2, four1, four2]

/-- The sum of seven sums of two is the sum of two sums of seven. -/
theorem sum_of_sums (x0 x1 x2 x3 x4 x5 x6 k0 k1 k2 k3 k4 k5 k6 : UInt8) :
    (x0 ^^^ k0) ^^^ (x1 ^^^ k1) ^^^ (x2 ^^^ k2) ^^^ (x3 ^^^ k3) ^^^ (x4 ^^^ k4) ^^^ (x5 ^^^ k5) ^^^ (x6 ^^^ k6) =
      (x0 ^^^ x1 ^^^ x2 ^^^ x3 ^^^ x4 ^^^ x5 ^^^ x6) ^^^ (k0 ^^^ k1 ^^^ k2 ^^^ k3 ^^^ k4 ^^^ k5 ^^^ k6) := by
  ac_rfl

/-- A of a sum is the sum. -/
theorem a_add (s k : State) : a (s.addRoundKey k) = (a s).addRoundKey (a k) := by
  simp only [a, State.addRoundKey, Word.xor, sum_of_sums]

/-! A state is the sum of four that have one word of it and zeros, so A has to undo itself on these only. On a whole state each byte is a sum of 49, which stock Lean gives up. -/

def noWord : Word := ⟨0, 0, 0, 0⟩

local macro "sums" : tactic => `(tactic| simp [a, noWord, UInt8.xor_comm, Aes.xor_left_comm, Aes.xor_cancel_left])

theorem a_a_word0 (v : Word) : a (a ⟨v, noWord, noWord, noWord⟩) = ⟨v, noWord, noWord, noWord⟩ := by sums
theorem a_a_word1 (v : Word) : a (a ⟨noWord, v, noWord, noWord⟩) = ⟨noWord, v, noWord, noWord⟩ := by sums
theorem a_a_word2 (v : Word) : a (a ⟨noWord, noWord, v, noWord⟩) = ⟨noWord, noWord, v, noWord⟩ := by sums
theorem a_a_word3 (v : Word) : a (a ⟨noWord, noWord, noWord, v⟩) = ⟨noWord, noWord, noWord, v⟩ := by sums

/-- A is an involution (2.4.3). -/
theorem a_a (s : State) : a (a s) = s := by
  have h : s = (State.addRoundKey ⟨s.v0, noWord, noWord, noWord⟩ ⟨noWord, s.v1, noWord, noWord⟩).addRoundKey
      (State.addRoundKey ⟨noWord, noWord, s.v2, noWord⟩ ⟨noWord, noWord, noWord, s.v3⟩) := by
    simp [State.addRoundKey, Word.xor, noWord]
  rw [h, a_add, a_add, a_add, a_add, a_add, a_add, a_a_word0, a_a_word1, a_a_word2, a_a_word3]

/-- Whether the round that comes `n` rounds after one is odd. -/
def isOdd (odd : Bool) (n : Nat) : Bool := if n % 2 = 0 then odd else !odd

theorem isOdd_succ (odd : Bool) (n : Nat) : isOdd odd (n + 1) = isOdd (!odd) n := by
  simp only [isOdd]
  by_cases h : n % 2 = 0
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_right h, Bool.not_not]

theorem rounds_append (odd : Bool) (keys more : List State) (s : State) :
    rounds odd (keys ++ more) s = rounds (isOdd odd keys.length) more (rounds odd keys s) := by
  induction keys generalizing odd s with
  | nil => rfl
  | cons k keys ih => rw [List.cons_append, rounds, ih, List.length_cons, isOdd_succ]; rfl

theorem rounds_inverse (odd : Bool) (keys : List State) (s : State) :
    rounds (!isOdd odd keys.length) (keys.reverse.map a) (sl (isOdd odd keys.length) (rounds odd keys s)) = sl odd s := by
  induction keys generalizing odd s with
  | nil => rfl
  | cons k keys ih =>
    have parity : isOdd (!isOdd (!odd) keys.length) keys.length = odd := by
      simp only [isOdd]; split <;> simp
    rw [List.length_cons, isOdd_succ, rounds, List.reverse_cons, List.map_append, rounds_append, ih, List.length_map, List.length_reverse,
      parity]
    simp only [List.map_cons, List.map_nil, rounds]
    rw [sl_sl, a_add, a_a, State.addRoundKey_addRoundKey]

/-- spec 063 FR5: with the decryption round keys the rounds give the plaintext back (2.3.2), for an odd number of rounds between the first and the last. -/
theorem inverse_apply {keys : Keys} (h : keys.middle.length % 2 = 1) (s : State) : keys.inverse.apply (keys.apply s) = s := by
  have even : isOdd true keys.middle.length = false := by simp [isOdd, h]
  have back := rounds_inverse true keys.middle (s.addRoundKey keys.first)
  rw [even] at back
  simp only [Keys.apply, Keys.inverse, State.addRoundKey_addRoundKey]
  have back : rounds true (keys.middle.reverse.map a) (sl2 (rounds true keys.middle (s.addRoundKey keys.first))) =
      sl1 (s.addRoundKey keys.first) := back
  rw [back, show sl2 (sl1 (s.addRoundKey keys.first)) = s.addRoundKey keys.first from sl_sl false _, State.addRoundKey_addRoundKey]

theorem inverse_inverse (keys : Keys) : keys.inverse.inverse = keys := by
  have : a ∘ a = id := funext a_a
  simp [Keys.inverse, this]

/-- The cipher under round keys. -/
def Keys.cipher (keys : Keys) (h : keys.middle.length % 2 = 1) : BlockCipher where
  encrypt b := (keys.apply (.ofBlock b)).toBlock
  decrypt b := (keys.inverse.apply (.ofBlock b)).toBlock
  decrypt_encrypt b := by simp [inverse_apply h]
  encrypt_decrypt b := by
    have : keys.inverse.middle.length % 2 = 1 := by simpa [Keys.inverse] using h
    have := inverse_apply this (.ofBlock b)
    rw [inverse_inverse] at this
    simp [this]

theorem size_middle (key : ByteArray) (ck1 ck2 ck3 : Block) {n : Nat} (h : n ≤ 17) : (keysFor key ck1 ck2 ck3 n).middle.length = n - 1 := by
  simp [keysFor, encryptionKeys]; omega

/-- ARIA under a key of 16, 24 or 32 bytes, with 12, 14 or 16 rounds and the constants CK1 to CK3 for that size (2.2). -/
def withKey (key : ByteArray) : Option BlockCipher :=
  match key.size with
  | 16 => some ((keysFor key c1 c2 c3 12).cipher (by rw [size_middle _ _ _ _ (by decide)]))
  | 24 => some ((keysFor key c2 c3 c1 14).cipher (by rw [size_middle _ _ _ _ (by decide)]))
  | 32 => some ((keysFor key c3 c1 c2 16).cipher (by rw [size_middle _ _ _ _ (by decide)]))
  | _ => none

end Crypto.Aria
