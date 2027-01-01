import Crypto.Cipher.Feistel
import Crypto.Cipher.Gen.Camellia

/-!
# Camellia

RFC 3713: a block cipher with keys of 128, 192 or 256 bits.
-/

namespace Crypto.Camellia

/-- The table SBOX1 (2.4.1). -/
@[inline] def sbox1 (b : UInt8) : UInt8 := Gen.sbox1[b.toNat]!

/-- A byte, rotated to the left by `n` places, 0 < n < 8. -/
@[inline] def turn (b n : UInt8) : UInt8 := b <<< n ||| b >>> (8 - n)

/-- SBOX2, SBOX3 and SBOX4, which SBOX1 gives (2.4.1). -/
@[inline] def sbox2 (b : UInt8) : UInt8 := turn (sbox1 b) 1
@[inline, inherit_doc sbox2] def sbox3 (b : UInt8) : UInt8 := turn (sbox1 b) 7
@[inline, inherit_doc sbox2] def sbox4 (b : UInt8) : UInt8 := sbox1 (turn b 1)

/-- The F-function of 64 bits and a subkey (2.4.1). -/
def f (input ke : UInt64) : UInt64 :=
  let x := input ^^^ ke
  let t1 := sbox1 (x >>> 56).toUInt8
  let t2 := sbox2 (x >>> 48).toUInt8
  let t3 := sbox3 (x >>> 40).toUInt8
  let t4 := sbox4 (x >>> 32).toUInt8
  let t5 := sbox2 (x >>> 24).toUInt8
  let t6 := sbox3 (x >>> 16).toUInt8
  let t7 := sbox4 (x >>> 8).toUInt8
  let t8 := sbox1 x.toUInt8
  let y1 := t1 ^^^ t3 ^^^ t4 ^^^ t6 ^^^ t7 ^^^ t8
  let y2 := t1 ^^^ t2 ^^^ t4 ^^^ t5 ^^^ t7 ^^^ t8
  let y3 := t1 ^^^ t2 ^^^ t3 ^^^ t5 ^^^ t6 ^^^ t8
  let y4 := t2 ^^^ t3 ^^^ t4 ^^^ t5 ^^^ t6 ^^^ t7
  let y5 := t1 ^^^ t2 ^^^ t6 ^^^ t7 ^^^ t8
  let y6 := t2 ^^^ t3 ^^^ t5 ^^^ t7 ^^^ t8
  let y7 := t3 ^^^ t4 ^^^ t5 ^^^ t6 ^^^ t8
  let y8 := t1 ^^^ t4 ^^^ t5 ^^^ t6 ^^^ t7
  (wordBE y1 y2 y3 y4).toUInt64 <<< 32 ||| (wordBE y5 y6 y7 y8).toUInt64

/-- The FL-function on the two halves of 64 bits, with the two halves of a subkey (2.4.2). -/
@[inline] def flHalves (x1 x2 k1 k2 : UInt32) : UInt32 × UInt32 :=
  let x2 := x2 ^^^ rotl32 (x1 &&& k1) 1
  (x1 ^^^ (x2 ||| k2), x2)

/-- The FLINV-function on the halves, the inverse of the FL-function (2.4.2). -/
@[inline] def flInvHalves (y1 y2 k1 k2 : UInt32) : UInt32 × UInt32 :=
  let y1 := y1 ^^^ (y2 ||| k2)
  (y1, y2 ^^^ rotl32 (y1 &&& k1) 1)

/-- FL of 64 bits and a subkey, which are their halves. -/
def fl (x ke : UInt64) : UInt64 :=
  let (x1, x2) := flHalves (x >>> 32).toUInt32 x.toUInt32 (ke >>> 32).toUInt32 ke.toUInt32
  x1.toUInt64 <<< 32 ||| x2.toUInt64

@[inherit_doc fl] def flInv (y ke : UInt64) : UInt64 :=
  let (y1, y2) := flInvHalves (y >>> 32).toUInt32 y.toUInt32 (ke >>> 32).toUInt32 ke.toUInt32
  y1.toUInt64 <<< 32 ||| y2.toUInt64

/-- D1 and D2 (2.3.1). -/
structure State where
  (d1 d2 : UInt64)
deriving DecidableEq

/-- What a step takes: the subkeys of two rounds, or the two of the FL- and the FLINV-function that stand between the rounds 6 and 7, 12 and 13, and 18 and 19. -/
inductive Key where
  | two (k k' : UInt64)
  | layer (ke ke' : UInt64)

/-- Two rounds, or a layer of FL and FLINV (2.3.1, 2.3.2). -/
def step : Key → State → State
  | .two k k', ⟨d1, d2⟩ =>
    let d2 := d2 ^^^ f d1 k
    ⟨d1 ^^^ f d2 k', d2⟩
  | .layer ke ke', ⟨d1, d2⟩ => ⟨fl d1 ke, flInv d2 ke'⟩

/-- The subkeys of the whitening and of the steps. -/
structure Keys where
  before : State
  steps : List Key
  after : State

/-- The encryption of a block (2.3.1, 2.3.2): D1 and D2 with kw1 and kw2, the steps, and then D2 and D1 with kw3 and kw4. -/
def Keys.apply (keys : Keys) (m : Block) : Block :=
  let s := Feistel.run step keys.steps ⟨m.high ^^^ keys.before.d1, m.low ^^^ keys.before.d2⟩
  ⟨s.d2 ^^^ keys.after.d1, s.d1 ^^^ keys.after.d2⟩

/-- The subkeys in the order of the decryption (2.3.3). -/
def Key.other : Key → Key
  | .two k k' => .two k' k
  | .layer ke ke' => .layer ke' ke

/-- Decryption is the encryption with the subkeys in the reverse order: kw1 and kw2 with kw3 and kw4, k1 with k18, and ke1 with ke4, and so on (2.3.3). -/
def Keys.inverse (keys : Keys) : Keys := ⟨keys.after, keys.steps.reverse.map Key.other, keys.before⟩

/-- The constants Sigma1 to Sigma6 (2.2). -/
def sigma1 : UInt64 := 0xA09E667F3BCC908B
@[inherit_doc sigma1] def sigma2 : UInt64 := 0xB67AE8584CAA73B2
@[inherit_doc sigma1] def sigma3 : UInt64 := 0xC6EF372FE94F82BE
@[inherit_doc sigma1] def sigma4 : UInt64 := 0x54FF53A5F1D36F1C
@[inherit_doc sigma1] def sigma5 : UInt64 := 0x10E527FADE682D1D
@[inherit_doc sigma1] def sigma6 : UInt64 := 0xB05688C2B3E6C1FD

/-- The variables KA and KB (2.2). -/
def ka (kl kr : Block) : Block :=
  let d := kl.xor kr
  let d2 := d.low ^^^ f d.high sigma1
  let d1 := d.high ^^^ f d2 sigma2
  let d1 := d1 ^^^ kl.high
  let d2 := d2 ^^^ kl.low
  let d2 := d2 ^^^ f d1 sigma3
  let d1 := d1 ^^^ f d2 sigma4
  ⟨d1, d2⟩

@[inherit_doc ka] def kb (ka kr : Block) : Block :=
  let d := ka.xor kr
  let d2 := d.low ^^^ f d.high sigma5
  ⟨d.high ^^^ f d2 sigma6, d2⟩

/-- The two halves of a variable, rotated, as the keys of two rounds or of a layer. -/
def two (k : Block) (n : Nat) : Key := .two (k.rotl n).high (k.rotl n).low
@[inherit_doc two] def layer (k : Block) (n : Nat) : Key := .layer (k.rotl n).high (k.rotl n).low
@[inherit_doc two] def white (k : Block) (n : Nat) : State := ⟨(k.rotl n).high, (k.rotl n).low⟩

/-- The subkeys of a key of 128 bits (2.2). The round keys k9 and k10 come from two variables. -/
def keys128 (kl : Block) : Keys :=
  let ka := ka kl .zero
  { before := white kl 0
    steps := [two ka 0, two kl 15, two ka 15, layer ka 30, two kl 45, .two (ka.rotl 45).high (kl.rotl 60).low, two ka 60,
      layer kl 77, two kl 94, two ka 94, two kl 111]
    after := white ka 111 }

/-- The subkeys of a key of 192 or 256 bits (2.2). -/
def keys256 (kl kr : Block) : Keys :=
  let ka := ka kl kr
  let kb := kb ka kr
  { before := white kl 0
    steps := [two kb 0, two kr 15, two ka 15, layer kr 30, two kb 30, two kl 45, two ka 45, layer kl 60, two kr 60, two kb 60, two kl 77,
      layer ka 77, two kr 94, two ka 94, two kl 111]
    after := white kb 111 }

/-! ## Decryption undoes encryption -/

theorem word_xor_self (a b : UInt64) : a ^^^ b ^^^ b = a := by simp [UInt64.xor_assoc]

theorem flInvHalves_flHalves (x1 x2 k1 k2 : UInt32) :
    flInvHalves (flHalves x1 x2 k1 k2).1 (flHalves x1 x2 k1 k2).2 k1 k2 = (x1, x2) := by
  simp [flHalves, flInvHalves, UInt32.xor_assoc]

theorem flHalves_flInvHalves (y1 y2 k1 k2 : UInt32) :
    flHalves (flInvHalves y1 y2 k1 k2).1 (flInvHalves y1 y2 k1 k2).2 k1 k2 = (y1, y2) := by
  simp [flHalves, flInvHalves, UInt32.xor_assoc]

/-- The FLINV-function is the inverse function of the FL-function (2.4.2). -/
@[simp] theorem flInv_fl (x ke : UInt64) : flInv (fl x ke) ke = x := by
  have := flInvHalves_flHalves (x >>> 32).toUInt32 x.toUInt32 (ke >>> 32).toUInt32 ke.toUInt32
  simp only [fl, flInv, high_half, low_half, this, halves]

@[simp, inherit_doc flInv_fl] theorem fl_flInv (x ke : UInt64) : fl (flInv x ke) ke = x := by
  have := flHalves_flInvHalves (x >>> 32).toUInt32 x.toUInt32 (ke >>> 32).toUInt32 ke.toUInt32
  simp only [fl, flInv, high_half, low_half, this, halves]

/-- D1 and D2 in the other order, as the ciphertext has them. -/
def State.turn (s : State) : State := ⟨s.d2, s.d1⟩

theorem step_step (k : Key) (s : State) : step k.other (step k s).turn = s.turn := by
  cases k <;> simp [step, Key.other, State.turn, word_xor_self]

/-- spec 063 FR5: with the subkeys in the other order the same rounds give the plaintext back (2.3.3). -/
theorem inverse_apply (keys : Keys) (m : Block) : keys.inverse.apply (keys.apply m) = m := by
  have back := Feistel.run_turn step_step keys.steps ⟨m.high ^^^ keys.before.d1, m.low ^^^ keys.before.d2⟩
  simp only [Keys.apply, Keys.inverse, word_xor_self]
  rw [show (⟨(Feistel.run step keys.steps ⟨m.high ^^^ keys.before.d1, m.low ^^^ keys.before.d2⟩).d2,
      (Feistel.run step keys.steps ⟨m.high ^^^ keys.before.d1, m.low ^^^ keys.before.d2⟩).d1⟩ : State) =
    (Feistel.run step keys.steps ⟨m.high ^^^ keys.before.d1, m.low ^^^ keys.before.d2⟩).turn from rfl, back]
  simp [State.turn, word_xor_self]

theorem inverse_inverse (keys : Keys) : keys.inverse.inverse = keys := by
  have : Key.other ∘ Key.other = id := funext fun k => by cases k <;> rfl
  simp [Keys.inverse, this]

/-- The cipher under subkeys. -/
def Keys.cipher (keys : Keys) : BlockCipher where
  encrypt := keys.apply
  decrypt := keys.inverse.apply
  decrypt_encrypt := inverse_apply keys
  encrypt_decrypt b := by
    have := inverse_apply keys.inverse b
    rwa [inverse_inverse] at this

/-- Camellia under a key of 16, 24 or 32 bytes (2.2). Of a key of 192 bits, KR is the rightmost 64 bits and then their complement. -/
def withKey (key : ByteArray) : Option BlockCipher :=
  match key.size with
  | 16 => some (keys128 (Block.read key 0)).cipher
  | 24 => some (keys256 (Block.read key 0) ⟨read64BE key 16, ~~~read64BE key 16⟩).cipher
  | 32 => some (keys256 (Block.read key 0) (Block.read key 16)).cipher
  | _ => none

end Crypto.Camellia
