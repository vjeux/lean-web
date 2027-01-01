import Crypto.Basic.Lemmas

/-!
# Bits by their places

DES moves bits by tables that say where each one comes from. What moves bits only gives for the exclusive or of two words that of what it gives for each, so that it is known from what it does
with single bits (`Linear.ext`).
-/

namespace Crypto.Places

/-- Which bits of a word of `width` bits make another one, from its first bit on: their places, where 1 is the first. -/
def select (width : Nat) (places : List Nat) (w : UInt64) : UInt64 :=
  places.foldl (fun out place => out <<< 1 ||| (w >>> (width - place).toUInt64 &&& 1)) 0

/-- What takes the exclusive or of two words to that of what it gives for each. -/
def Linear (f : UInt64 → UInt64) : Prop := ∀ a b, f (a ^^^ b) = f a ^^^ f b

theorem Linear.zero {f : UInt64 → UInt64} (h : Linear f) : f 0 = 0 := by
  have := h 0 0
  rwa [UInt64.xor_self, UInt64.xor_self] at this

theorem step_xor (x y a b s : UInt64) : (x ^^^ y) <<< 1 ||| ((a ^^^ b) >>> s &&& (1 : UInt64)) =
    (x <<< 1 ||| (a >>> s &&& (1 : UInt64))) ^^^ (y <<< 1 ||| (b >>> s &&& (1 : UInt64))) := by
  rw [UInt64.shiftRight_xor]
  generalize a >>> s = a
  generalize b >>> s = b
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp
  grind

theorem foldl_xor (width : Nat) (places : List Nat) (a b x y : UInt64) :
    places.foldl (fun (out : UInt64) place => out <<< 1 ||| ((a ^^^ b) >>> (width - place).toUInt64 &&& 1)) (x ^^^ y) =
      places.foldl (fun (out : UInt64) place => out <<< 1 ||| (a >>> (width - place).toUInt64 &&& 1)) x ^^^
        places.foldl (fun (out : UInt64) place => out <<< 1 ||| (b >>> (width - place).toUInt64 &&& 1)) y := by
  induction places generalizing x y with
  | nil => rfl
  | cons place places ih => rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, step_xor, ih]

theorem select_linear (width : Nat) (places : List Nat) : Linear (select width places) := fun a b => by
  have := foldl_xor width places a b 0 0
  rwa [UInt64.xor_zero] at this

theorem Linear.comp {f g : UInt64 → UInt64} (hf : Linear f) (hg : Linear g) : Linear fun w => f (g w) := fun a b => by
  simp only [hg a b, hf (g a) (g b)]

theorem linear_id : Linear fun w => w := fun _ _ => rfl
theorem Linear.xor {f g : UInt64 → UInt64} (hf : Linear f) (hg : Linear g) : Linear fun w => f w ^^^ g w := fun a b => by
  simp only [hf a b, hg a b, UInt64.xor_assoc]
  rw [← UInt64.xor_assoc (f b), UInt64.xor_comm (f b), UInt64.xor_assoc]
theorem Linear.shiftRight {f : UInt64 → UInt64} (h : Linear f) (n : UInt64) : Linear fun w => f w >>> n := fun a b => by simp only [h a b, UInt64.shiftRight_xor]
theorem Linear.shiftLeft {f : UInt64 → UInt64} (h : Linear f) (n : UInt64) : Linear fun w => f w <<< n := fun a b => by simp only [h a b, UInt64.shiftLeft_xor]
theorem xor_and (a b n : UInt64) : (a ^^^ b) &&& n = (a &&& n) ^^^ (b &&& n) := by
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp
  grind

theorem Linear.and {f : UInt64 → UInt64} (h : Linear f) (n : UInt64) : Linear fun w => f w &&& n := fun a b => by simp only [h a b, xor_and]

/-- Of a sum of many, what it gives is the sum of what it gives for each. -/
theorem Linear.foldl {f : UInt64 → UInt64} (h : Linear f) {ι : Type} (g : ι → UInt64) (all : List ι) (start : UInt64) :
    f (all.foldl (fun out i => out ^^^ g i) start) = all.foldl (fun out i => out ^^^ f (g i)) (f start) := by
  induction all generalizing start with
  | nil => rfl
  | cons i all ih => rw [List.foldl_cons, List.foldl_cons, ih, h]

/-- The highest bit of a number apart. -/
theorem split_high {n w : Nat} (high : 2 ^ n ≤ w) (lt : w < 2 ^ (n + 1)) : 2 ^ n ^^^ (w - 2 ^ n) = w := by
  have twice : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have rest : w - 2 ^ n < 2 ^ n := by omega
  have low : w % 2 ^ n = w - 2 ^ n := by
    rw [Nat.mod_eq_sub_mod high, Nat.mod_eq_of_lt rest]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ← low, Nat.testBit_mod_two_pow]
  rcases Nat.lt_trichotomy i n with less | same | more
  · simp [less, show ¬ n = i by omega]
  · subst same
    have : w / 2 ^ i = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [Nat.testBit_eq_decide_div_mod_eq, this]
  · have bound : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) more
    rw [Nat.testBit_lt_two_pow (by omega)]
    simp; omega

/-- Two of them that agree on each single bit are the same. -/
theorem Linear.ext {f g : UInt64 → UInt64} (hf : Linear f) (hg : Linear g)
    (h : ∀ j < 64, f (UInt64.ofNat (2 ^ j)) = g (UInt64.ofNat (2 ^ j))) (w : UInt64) : f w = g w := by
  have below (n : Nat) (le : n ≤ 64) : ∀ w : Nat, w < 2 ^ n → f (UInt64.ofNat w) = g (UInt64.ofNat w) := by
    induction n with
    | zero =>
      intro w lt
      have : w = 0 := by simpa using lt
      subst this
      exact hf.zero.trans hg.zero.symm
    | succ n ih =>
      intro w lt
      by_cases less : w < 2 ^ n
      · exact ih (by omega) w less
      · have twice : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [← split_high (Nat.not_lt.mp less) lt, UInt64.ofNat_xor, hf, hg, h n (by omega), ih (by omega) _ (by omega)]
  have := below 64 (Nat.le_refl _) w.toNat w.toNat_lt
  rwa [UInt64.ofNat_toNat] at this

/-! ## Tables for bytes -/

/-- What `f` gives for each byte in each of its eight places: for the byte `b` in the place `j`, at 256 j + b. -/
def byteTable (f : UInt64 → UInt64) : Array UInt64 := Array.ofFn (n := 2048) fun i => f ((i.val % 256).toUInt64 <<< (8 * (i.val / 256)).toUInt64)

/-- What a table for bytes gives for a word. -/
@[inline] def byBytes (table : Array UInt64) (w : UInt64) : UInt64 :=
  let t := fun (j : Nat) (b : UInt64) => table[256 * j + (b &&& 0xff).toNat]!
  t 0 w ^^^ t 1 (w >>> 8) ^^^ t 2 (w >>> 16) ^^^ t 3 (w >>> 24) ^^^ t 4 (w >>> 32) ^^^ t 5 (w >>> 40) ^^^ t 6 (w >>> 48) ^^^ t 7 (w >>> 56)

theorem getElem!_ofFn {α : Type} [Inhabited α] {n : Nat} (g : Fin n → α) {i : Nat} (h : i < n) : (Array.ofFn g)[i]! = g ⟨i, h⟩ := by
  rw [getElem!_pos (Array.ofFn g) i (by rw [Array.size_ofFn]; exact h), Array.getElem_ofFn]

theorem byteTable_at (f : UInt64 → UInt64) {j : Nat} (h : j < 8) (b : UInt64) :
    (byteTable f)[256 * j + (b &&& 0xff).toNat]! = f ((b &&& 0xff) <<< (8 * j).toUInt64) := by
  have small : (b &&& 0xff).toNat < 256 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have inside : 256 * j + (b &&& 0xff).toNat < 2048 := by omega
  rw [byteTable, getElem!_ofFn _ inside]
  rw [show (256 * j + (b &&& 0xff).toNat) % 256 = (b &&& 0xff).toNat by omega, show (256 * j + (b &&& 0xff).toNat) / 256 = j by omega]
  congr 2
  exact UInt64.ofNat_toNat

set_option maxRecDepth 100000 in
/-- A word is the sum of its bytes, each in its place. -/
theorem sum_of_bytes (w : UInt64) : (w &&& 0xff) <<< 0 ^^^ (w >>> 8 &&& 0xff) <<< 8 ^^^ (w >>> 16 &&& 0xff) <<< 16 ^^^ (w >>> 24 &&& 0xff) <<< 24 ^^^
    (w >>> 32 &&& 0xff) <<< 32 ^^^ (w >>> 40 &&& 0xff) <<< 40 ^^^ (w >>> 48 &&& 0xff) <<< 48 ^^^ (w >>> 56 &&& 0xff) <<< 56 = w := by
  have one (n : UInt64) : Linear fun w => (w >>> n &&& 0xff) <<< n := ((linear_id.shiftRight n).and 0xff).shiftLeft n
  have first : Linear fun w => (w &&& 0xff) <<< 0 := (linear_id.and 0xff).shiftLeft 0
  exact ((((((((first.xor (one 8)).xor (one 16)).xor (one 24)).xor (one 32)).xor (one 40)).xor (one 48)).xor (one 56))).ext linear_id (by decide +kernel) w

/-- The tables give what the function gives. -/
theorem byBytes_eq {f : UInt64 → UInt64} (h : Linear f) (w : UInt64) : byBytes (byteTable f) w = f w := by
  simp only [byBytes, byteTable_at f (show 0 < 8 by decide), byteTable_at f (show 1 < 8 by decide), byteTable_at f (show 2 < 8 by decide), byteTable_at f (show 3 < 8 by decide),
    byteTable_at f (show 4 < 8 by decide), byteTable_at f (show 5 < 8 by decide), byteTable_at f (show 6 < 8 by decide), byteTable_at f (show 7 < 8 by decide), ← h _ _]
  exact congrArg f (sum_of_bytes w)

end Crypto.Places
