import Compression.Encoders.Brotli.StoreLaws

/-!
# The complex codes of Brotli's encoder are those of RFC 7932 §3.5

`BrotliStoreHuffmanTree` writes the lengths of a code as symbols of another code, with runs of lengths and of zeros. What a decoder reads from them is the lengths
that the encoder had, without the zeros at the end, and so the same code.
-/

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure)
open Gen.Brotli (codeSpace)
open Zlib (Shape genCodes)

/-! ## One symbol after the other -/

/-- Where `readLengths` is between two symbols. -/
structure Reading where
  left : Nat
  used : Nat
  previous : Nat
  last : Brotli.Repeat
  read : List Nat

def Reading.go (code : Full) (s : Reading) : Reader Brotli.Error (List Nat) := Brotli.readLengths code s.left 0 s.used s.previous s.last s.read

/-- Some bits bring the reader from one place to another, whatever comes behind them. -/
def Brings (code : Full) (s : Reading) (bits : List Bool) (t : Reading) : Prop :=
  ∀ (pos : Nat) (more : List Bool) (all : List Nat), Finds (t.go code) (pos + bits.length) more all → Finds (s.go code) pos (bits ++ more) all

theorem Brings.refl (code : Full) (s : Reading) : Brings code s [] s := fun pos more all h => by simpa using h

theorem Brings.trans {code : Full} {s t u : Reading} {a b : List Bool} (h : Brings code s a t) (h' : Brings code t b u) : Brings code s (a ++ b) u := by
  intro pos more all hu
  rw [List.append_assoc]
  exact h pos _ _ (h' _ _ _ (by rwa [List.length_append, ← Nat.add_assoc] at hu))

/-- How many extra bits a symbol of the lengths has. -/
def extraOf (symbol : Nat) : Nat := if symbol = 16 then 2 else if symbol = 17 then 3 else 0

/-- The bits of a symbol of the lengths, with its extra bits. -/
def runBits (codes : Array (Nat × Nat)) (run : Run) : List Bool := fieldsBits [codes[run.1]!, (run.2, extraOf run.1)]

/-- What a length takes of the room of a code. -/
def spaceOf (length : Nat) : Nat := if length = 0 then 0 else codeSpace >>> length

variable {codes : Array (Nat × Nat)} {code : Full}

theorem brings_length {l : Nat} (h : Sends codes code l) (hl : l ≤ 15) {s : Reading} (hu : s.used ≠ codeSpace) (hleft : 1 ≤ s.left) :
    Brings code s (runBits codes (l, 0))
      { left := s.left - 1, used := s.used + spaceOf l, previous := if l = 0 then s.previous else l, last := {}, read := l :: s.read } := by
  intro pos more all ht
  obtain ⟨left, used, previous, last, read⟩ := s
  obtain ⟨left, rfl⟩ : ∃ n, left = n + 1 := ⟨left - 1, by simp at hleft; omega⟩
  have bits : runBits codes (l, 0) = numberBits codes[l]!.2 codes[l]!.1 := by
    have : extraOf l = 0 := by unfold extraOf; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold runBits
    rw [fieldsBits_cons, fieldsBits_cons, fieldsBits_nil]
    dsimp only
    rw [this]
    simp [numberBits]
  rw [bits] at ht ⊢
  unfold Reading.go at ht ⊢
  dsimp only at ht ⊢ hu
  unfold Brotli.readLengths
  rw [ite_eq_right hu]
  refine finds_bind (Full.finds_read h.2 pos) ?_
  rw [Nat.add_sub_cancel] at ht
  by_cases h0 : l = 0
  · rw [ite_eq_left h0]
    simpa [h0, spaceOf] using ht
  · rw [ite_eq_right h0, ite_eq_left (show l ≤ Gen.Brotli.mostCodeLength from hl)]
    simpa [h0, spaceOf] using ht

/-- What a repeated length puts is the last one as often as it says. -/
theorem readLengths_again (used previous : Nat) (r : Brotli.Repeat) (v : Nat) : ∀ (n left : Nat) (read : List Nat),
    Brotli.readLengths code (left + n) n used previous r (v :: read) = Brotli.readLengths code left 0 used previous r (List.replicate n v ++ v :: read)
  | 0, _, _ => rfl
  | n + 1, left, read => by
    rw [← Nat.add_assoc, Brotli.readLengths]
    dsimp only [List.headD_cons]
    rw [readLengths_again used previous r v n left (v :: read)]
    congr 1
    rw [List.replicate_succ', List.append_assoc]
    rfl

/-- A 16 (`k` is 0) or a 17 (`k` is 1): as many of the last length, or of 0, as it says more than the one before it did. -/
theorem brings_repeat {k more : Nat} (hk : k ≤ 1) (h : Sends codes code (16 + k)) (hm : more < 2 ^ (2 + k)) {s : Reading} (hu : s.used ≠ codeSpace) {count : Nat}
    (hc : (s.last.again k more).count = count + if s.last.symbol = some k then s.last.count else 0) (h1 : 1 ≤ count) (hleft : count ≤ s.left) :
    Brings code s (runBits codes (16 + k, more))
      { left := s.left - count, used := s.used + (if k = 0 then count * codeSpace >>> s.previous else 0), previous := s.previous, last := s.last.again k more,
        read := List.replicate count (if k = 0 then s.previous else 0) ++ s.read } := by
  intro pos after all ht
  obtain ⟨left, used, previous, last, read⟩ := s
  dsimp only at hu hc hleft ht
  obtain ⟨left, rfl⟩ : ∃ n, left = n + 1 := ⟨left - 1, by omega⟩
  obtain ⟨count, rfl⟩ : ∃ n, count = n + 1 := ⟨count - 1, by omega⟩
  have extra : extraOf (16 + k) = 2 + k := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> rfl
  have repeats : Gen.Brotli.repeats[k]!.2 = 2 + k := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> rfl
  have bits : runBits codes (16 + k, more) = numberBits codes[16 + k]!.2 codes[16 + k]!.1 ++ numberBits (2 + k) more := by
    unfold runBits
    rw [fieldsBits_cons, fieldsBits_cons, fieldsBits_nil]
    dsimp only
    rw [extra, List.append_nil]
  rw [bits] at ht ⊢
  rw [List.append_assoc]
  unfold Reading.go at ht ⊢
  dsimp only at ht ⊢
  unfold Brotli.readLengths
  rw [ite_eq_right hu]
  refine finds_bind (Full.finds_read h.2 pos) ?_
  rw [ite_eq_right (by omega), ite_eq_right (show ¬16 + k ≤ Gen.Brotli.mostCodeLength by show ¬16 + k ≤ 15; omega)]
  dsimp only
  rw [show 16 + k - (Gen.Brotli.mostCodeLength + 1) = k by show 16 + k - 16 = k; omega, repeats]
  refine finds_bind (finds_number hm _) ?_
  rw [hc, Nat.add_sub_cancel, ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [List.length_append, ← Nat.add_assoc] at ht
  obtain ⟨rest, hrest⟩ : ∃ n, left = n + count := ⟨left - count, by omega⟩
  subst hrest
  rw [show rest + count + 1 - (count + 1) = rest by omega] at ht
  have ready (v : Nat) : List.replicate (count + 1) v ++ read = List.replicate count v ++ v :: read := by
    rw [List.replicate_succ', List.append_assoc]; rfl
  by_cases h0 : k = 0
  · rw [ite_eq_left h0, readLengths_again]
    rw [ite_eq_left h0, ite_eq_left h0, ready] at ht
    exact ht
  · rw [ite_eq_right h0, readLengths_again]
    rw [ite_eq_right h0, ite_eq_right h0, ready, Nat.add_zero] at ht
    exact ht

/-! ## Runs of one length -/

/-- So many times the length `w` behind what was read. -/
def Reading.add (s : Reading) (w n : Nat) (last : Brotli.Repeat) : Reading :=
  { left := s.left - n, used := s.used + n * spaceOf w, previous := if w = 0 then s.previous else w, last, read := List.replicate n w ++ s.read }

theorem Reading.add_add (s : Reading) (w n m : Nat) (l l' : Brotli.Repeat) : (s.add w n l).add w m l' = s.add w (n + m) l' := by
  simp only [Reading.add, Reading.mk.injEq]
  refine ⟨by omega, by rw [Nat.add_mul]; omega, by split <;> rfl, trivial, ?_⟩
  rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm]

theorem brings_one {w : Nat} (h : Sends codes code w) (hw : w ≤ 15) {s : Reading} (hu : s.used ≠ codeSpace) (hleft : 1 ≤ s.left) :
    Brings code s (runBits codes (w, 0)) (s.add w 1 {}) := by
  have := brings_length h hw hu hleft
  simpa [Reading.add] using this

/-- Which of the two repeating symbols a length has: 17 for 0, and 16 for the others. -/
def Repeating (w k : Nat) : Prop := (w = 0 ∧ k = 1) ∨ (w ≠ 0 ∧ k = 0)

theorem brings_more {w k more : Nat} (hw : Repeating w k) (h : Sends codes code (16 + k)) (hm : more < 2 ^ (2 + k)) {s : Reading} (hp : w ≠ 0 → s.previous = w)
    (hu : s.used ≠ codeSpace) {count : Nat} (hc : (s.last.again k more).count = count + if s.last.symbol = some k then s.last.count else 0) (h1 : 1 ≤ count)
    (hleft : count ≤ s.left) : Brings code s (runBits codes (16 + k, more)) (s.add w count (s.last.again k more)) := by
  have := brings_repeat (by rcases hw with h | h <;> omega) h hm hu hc h1 hleft
  rcases hw with ⟨rfl, rfl⟩ | ⟨h0, rfl⟩
  · simpa [Reading.add, spaceOf] using this
  · have e := hp h0
    simpa [Reading.add, spaceOf, h0, e] using this

theorem again_eq {k : Nat} (hk : k ≤ 1) (r : Brotli.Repeat) (more : Nat) :
    r.again k more = ⟨some k, (if r.symbol = some k then 2 ^ (2 + k) * (r.count - 2) else 0) + 3 + more⟩ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> rfl

/-- spec 062 FR17: the digits of a number of repetitions say that number: each symbol takes what those before it said as many times more as it has digits. -/
theorem brings_digits {w k : Nat} (hw : Repeating w k) : ∀ (fuel c : Nat) (more : List Nat), c < fuel →
    ∃ ds, digits (2 + k) fuel c more = ds ++ more ∧ ds ≠ [] ∧ (Sends codes code (16 + k) → ∀ s : Reading, (w ≠ 0 → s.previous = w) → s.last.symbol ≠ some k →
      c + 3 ≤ s.left → (∀ j < c + 3, s.used + j * spaceOf w ≠ codeSpace) →
        Brings code s (ds.flatMap fun d => runBits codes (16 + k, d)) (s.add w (c + 3) ⟨some k, c + 3⟩))
  | 0, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, c, more, hf => by
    have hk : k ≤ 1 := by rcases hw with h | h <;> omega
    have small : c % 2 ^ (2 + k) < 2 ^ (2 + k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold digits
    dsimp only
    by_cases h0 : c / 2 ^ (2 + k) = 0
    · rw [ite_eq_left h0]
      have hc : c % 2 ^ (2 + k) = c := Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 h0)
      refine ⟨[c % 2 ^ (2 + k)], rfl, by simp, fun h s hp hl hleft hroom => ?_⟩
      rw [hc] at small ⊢
      have e : s.last.again k c = ⟨some k, c + 3⟩ := by rw [again_eq hk, ite_eq_right hl, Nat.zero_add, Nat.add_comm]
      have := brings_more hw h small hp (by simpa using hroom 0 (by omega)) (count := c + 3) (by rw [e, ite_eq_right hl]) (by omega) hleft
      rw [e] at this
      simpa using this
    · rw [ite_eq_right h0]
      obtain ⟨ds, e1, e2, e3⟩ := brings_digits hw fuel (c / 2 ^ (2 + k) - 1) (c % 2 ^ (2 + k) :: more) (by
        have h1 := Nat.div_le_self c (2 ^ (2 + k))
        generalize c / 2 ^ (2 + k) = q at h1 h0 ⊢
        omega)
      refine ⟨ds ++ [c % 2 ^ (2 + k)], by rw [e1]; simp, by simp, fun h s hp hl hleft hroom => ?_⟩
      have dm := Nat.div_add_mod c (2 ^ (2 + k))
      have four : 4 ≤ 2 ^ (2 + k) := by rw [Nat.pow_add]; have := Nat.two_pow_pos k; omega
      generalize c / 2 ^ (2 + k) = q at *
      generalize c % 2 ^ (2 + k) = r at *
      have big : 4 * q ≤ 2 ^ (2 + k) * q := Nat.mul_le_mul_right _ four
      have first := e3 h s hp hl (by omega) (fun j hj => hroom j (by omega))
      have e : (s.add w (q - 1 + 3) ⟨some k, q - 1 + 3⟩).last.again k r = ⟨some k, c + 3⟩ := by
        rw [again_eq hk]
        simp only [Reading.add, ite_true]
        congr 1
        rw [show q - 1 + 3 - 2 = q by omega]
        omega
      have second := brings_more (s := s.add w (q - 1 + 3) ⟨some k, q - 1 + 3⟩) (more := r) hw h small (fun h0 => by simp [Reading.add, h0])
        (hroom (q - 1 + 3) (by omega)) (count := c + 3 - (q - 1 + 3)) (by rw [e]; simp only [Reading.add, ite_true]; omega) (by omega)
        (by simp only [Reading.add]; omega)
      rw [e, Reading.add_add, show q - 1 + 3 + (c + 3 - (q - 1 + 3)) = c + 3 by omega] at second
      rw [List.flatMap_append]
      have all := first.trans second
      simpa using all

/-- Several times a length as it is. -/
theorem brings_ones {w : Nat} (h : Sends codes code w) (hw : w ≤ 15) : ∀ (n : Nat) (s : Reading), n + 1 ≤ s.left →
    (∀ j < n + 1, s.used + j * spaceOf w ≠ codeSpace) → Brings code s ((List.replicate (n + 1) (w, 0)).flatMap (runBits codes)) (s.add w (n + 1) {})
  | 0, s, hleft, hroom => by
    have := brings_one h hw (by simpa using hroom 0 (by omega)) hleft
    simpa using this
  | n + 1, s, hleft, hroom => by
    have first := brings_one h hw (by simpa using hroom 0 (by omega)) (by omega)
    have second := brings_ones h hw n (s.add w 1 {}) (by simp only [Reading.add]; omega) fun j hj => by
      have := hroom (1 + j) (by omega)
      simp only [Reading.add]
      rwa [Nat.add_mul, ← Nat.add_assoc] at this
    rw [Reading.add_add] at second
    have all := first.trans second
    rw [List.replicate_succ, List.flatMap_cons, show n + 1 + 1 = 1 + (n + 1) by omega]
    exact all

/-- The end of a run: up to two lengths as they are, and more of them as digits. -/
def restOf (w k n : Nat) : List Run := if n < 3 then List.replicate n (w, 0) else (digits (2 + k) n (n - 3) []).map (16 + k, ·)

theorem brings_rest {w k : Nat} (hw : Repeating w k) (hw15 : w ≤ 15) (n : Nat) {s : Reading} (hsend : ∀ r ∈ restOf w k n, Sends codes code r.1)
    (hp : w ≠ 0 → s.previous = w) (hl : s.last.symbol ≠ some k) (h0 : n = 0 → s.last.symbol = none) (hleft : n ≤ s.left)
    (hroom : ∀ j < n, s.used + j * spaceOf w ≠ codeSpace) :
    ∃ last : Brotli.Repeat, last.symbol ≠ some (1 - k) ∧ Brings code s ((restOf w k n).flatMap (runBits codes)) (s.add w n last) := by
  have hk : k ≤ 1 := by rcases hw with h | h <;> omega
  unfold restOf at hsend ⊢
  by_cases h3 : n < 3
  · rw [ite_eq_left h3] at hsend ⊢
    cases n with
    | zero =>
      refine ⟨s.last, by rw [h0 rfl]; simp, ?_⟩
      have : s.add w 0 s.last = s := by
        unfold Reading.add
        obtain ⟨left, used, previous, last, read⟩ := s
        simp only [Reading.mk.injEq]
        refine ⟨by omega, by omega, ?_, trivial, by simp⟩
        split
        · rfl
        · next hw0 => exact (hp hw0).symm
      rw [this]
      exact Brings.refl code s
    | succ n => exact ⟨{}, by simp, brings_ones (hsend (w, 0) (by simp)) hw15 n s hleft hroom⟩
  · rw [ite_eq_right h3] at hsend ⊢
    obtain ⟨ds, e1, e2, e3⟩ := brings_digits (codes := codes) (code := code) hw n (n - 3) [] (by omega)
    rw [e1, List.append_nil] at hsend ⊢
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds e2
    have h := e3 (hsend (16 + k, d) (List.mem_map_of_mem hd)) s hp hl (by omega) (by rw [show n - 3 + 3 = n by omega]; exact hroom)
    rw [show n - 3 + 3 = n by omega] at h
    refine ⟨⟨some k, n⟩, by simp; omega, ?_⟩
    rw [List.flatMap_map]
    exact h

/-- One length as it is, where digits for all would take one more: of `special` lengths the first one. -/
theorem brings_special {w k special : Nat} (hw : Repeating w k) (hw15 : w ≤ 15) (hsp : 3 ≤ special) (n : Nat) {s : Reading}
    (hsend : ∀ r ∈ (if n = special then (w, 0) :: restOf w k (special - 1) else restOf w k n), Sends codes code r.1)
    (hp : w ≠ 0 → s.previous = w) (hl : s.last.symbol ≠ some k) (h0 : n = 0 → s.last.symbol = none) (hleft : n ≤ s.left)
    (hroom : ∀ j < n, s.used + j * spaceOf w ≠ codeSpace) :
    ∃ last : Brotli.Repeat, last.symbol ≠ some (1 - k) ∧
      Brings code s ((if n = special then (w, 0) :: restOf w k (special - 1) else restOf w k n).flatMap (runBits codes)) (s.add w n last) := by
  by_cases hn : n = special
  · rw [ite_eq_left hn] at hsend ⊢
    have first := brings_one (hsend (w, 0) (.head _)) hw15 (by simpa using hroom 0 (by omega)) (by omega)
    obtain ⟨last, h1, h2⟩ := brings_rest (s := s.add w 1 {}) hw hw15 (special - 1) (fun r hr => hsend r (.tail _ hr))
      (fun h0 => by simp [Reading.add, h0]) (by simp [Reading.add]) (fun _ => rfl) (by simp only [Reading.add]; omega) (fun j hj => by
        have := hroom (1 + j) (by omega)
        simp only [Reading.add]
        rwa [Nat.add_mul, ← Nat.add_assoc] at this)
    rw [Reading.add_add, show 1 + (special - 1) = n by omega] at h2
    exact ⟨last, h1, by rw [List.flatMap_cons]; exact first.trans h2⟩
  · rw [ite_eq_right hn] at hsend ⊢
    exact brings_rest hw hw15 n hsend hp hl h0 hleft hroom

theorem repeatedZeros_eq (n : Nat) : repeatedZeros n = if n = 11 then (0, 0) :: restOf 0 1 10 else restOf 0 1 n := by
  unfold repeatedZeros restOf
  by_cases h : n = 11
  · simp [h]
  · simp [h]

theorem repeated_same (w n : Nat) : repeated w w n = if n = 7 then (w, 0) :: restOf w 0 6 else restOf w 0 n := by
  unfold repeated restOf
  by_cases h : n = 7
  · simp [h]
  · simp [h]

theorem repeated_other {previous w : Nat} (hp : previous ≠ w) (n : Nat) :
    repeated previous w n = (w, 0) :: if n - 1 = 7 then (w, 0) :: restOf w 0 6 else restOf w 0 (n - 1) := by
  unfold repeated restOf
  by_cases h : n - 1 = 7
  · simp [h, hp]
  · simp [h, hp]

/-- spec 062 FR17: `BrotliWriteHuffmanTreeRepetitionsZeros` says as many zeros as it is asked for. -/
theorem brings_repeatedZeros {n : Nat} (hn : 1 ≤ n) {s : Reading} (hsend : ∀ r ∈ repeatedZeros n, Sends codes code r.1) (hl : s.last.symbol ≠ some 1)
    (hleft : n ≤ s.left) (hroom : s.used ≠ codeSpace) :
    ∃ last : Brotli.Repeat, last.symbol ≠ some 0 ∧ Brings code s ((repeatedZeros n).flatMap (runBits codes)) (s.add 0 n last) := by
  rw [repeatedZeros_eq] at hsend ⊢
  exact brings_special (w := 0) (k := 1) (special := 11) (.inl ⟨rfl, rfl⟩) (by omega) (by omega) n hsend (fun h => absurd rfl h) hl (by omega) hleft
    fun j _ => by simpa [spaceOf] using hroom

/-- spec 062 FR17: `BrotliWriteHuffmanTreeRepetitions` says a length as often as it is asked for. -/
theorem brings_repeated {w n : Nat} (h0 : w ≠ 0) (hw : w ≤ 15) (hn : 1 ≤ n) {s : Reading} (hsend : ∀ r ∈ repeated s.previous w n, Sends codes code r.1)
    (hl : s.previous = w → s.last.symbol ≠ some 0) (hleft : n ≤ s.left) (hroom : ∀ j < n, s.used + j * spaceOf w ≠ codeSpace) :
    ∃ last : Brotli.Repeat, last.symbol ≠ some 1 ∧ Brings code s ((repeated s.previous w n).flatMap (runBits codes)) (s.add w n last) := by
  by_cases hp : s.previous = w
  · rw [hp, repeated_same] at hsend ⊢
    exact brings_special (w := w) (k := 0) (special := 7) (.inr ⟨h0, rfl⟩) hw (by omega) n hsend (fun _ => hp) (hl hp) (by omega) hleft hroom
  · rw [repeated_other hp] at hsend ⊢
    have first := brings_one (hsend (w, 0) (.head _)) hw (by simpa using hroom 0 (by omega)) (by omega)
    obtain ⟨last, h1, h2⟩ := brings_special (w := w) (k := 0) (special := 7) (s := s.add w 1 {}) (.inr ⟨h0, rfl⟩) hw (by omega) (n - 1)
      (fun r hr => hsend r (.tail _ hr)) (fun h0 => by simp [Reading.add, h0]) (by simp [Reading.add]) (fun _ => rfl) (by simp only [Reading.add]; omega)
      (fun j hj => by
        have := hroom (1 + j) (by omega)
        simp only [Reading.add]
        rwa [Nat.add_mul, ← Nat.add_assoc] at this)
    rw [Reading.add_add, show 1 + (n - 1) = n by omega] at h2
    exact ⟨last, h1, by rw [List.flatMap_cons]; exact first.trans h2⟩

/-! ## All lengths -/

/-- The lengths that some runs stand for. -/
def spread (runs : List (Nat × Nat)) : List Nat := runs.flatMap fun (l, count) => List.replicate count l

/-- Runs that `group` makes: none is empty, and no two beside each other have the same length. -/
def Grouped : List (Nat × Nat) → Prop
  | [] => True
  | [(_, count)] => 1 ≤ count
  | (l, count) :: (l', count') :: rest => 1 ≤ count ∧ l ≠ l' ∧ Grouped ((l', count') :: rest)

theorem group_spec : ∀ lengths : List Nat, spread (group lengths) = lengths ∧ Grouped (group lengths)
  | [] => ⟨rfl, trivial⟩
  | l :: rest => by
    have ⟨h1, h2⟩ := group_spec rest
    unfold group
    cases hg : group rest with
    | nil =>
      rw [hg] at h1
      have : rest = [] := by simpa [spread] using h1.symm
      subst this
      exact ⟨rfl, Nat.le_refl 1⟩
    | cons r more =>
      obtain ⟨m, count⟩ := r
      rw [hg] at h1 h2
      dsimp only
      by_cases h : l = m
      · subst h
        rw [ite_eq_left rfl]
        refine ⟨by rw [← h1]; simp [spread, List.replicate_succ], ?_⟩
        cases more with
        | nil => exact Nat.le_add_left 1 count
        | cons _ _ => exact ⟨Nat.le_add_left 1 count, h2.2⟩
      · rw [ite_eq_right h]
        exact ⟨by rw [← h1]; simp [spread], Nat.le_refl 1, h, h2⟩

/-- The symbols of a run of lengths, by whether runs of zeros and runs of other lengths are worth their codes. -/
def symbolsOfRun (ofLengths ofZeros : Bool) (previous length count : Nat) : List Run :=
  if length = 0 then (if ofZeros then repeatedZeros count else (List.replicate count (repeatedZeros 1)).flatten)
  else if ofLengths then repeated previous length count else repeated previous length 1 ++ (List.replicate (count - 1) (repeated length length 1)).flatten

theorem zeros_one_by_one : ∀ n : Nat, (List.replicate n (repeatedZeros 1)).flatten = List.replicate n (0, 0)
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.flatten_cons, zeros_one_by_one n, List.replicate_succ]; rfl

theorem repeated_one (previous w : Nat) : repeated previous w 1 = [(w, 0)] := by
  unfold repeated
  by_cases h : previous = w <;> simp [h]

theorem lengths_one_by_one (previous w : Nat) {n : Nat} (hn : 1 ≤ n) :
    repeated previous w 1 ++ (List.replicate (n - 1) (repeated w w 1)).flatten = List.replicate n (w, 0) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : ∀ m : Nat, (List.replicate m (repeated w w 1)).flatten = List.replicate m (w, 0) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.flatten_cons, ih, repeated_one, List.replicate_succ]; rfl
  rw [repeated_one, Nat.add_sub_cancel, this, List.replicate_succ]
  rfl

/-- spec 062 FR17: one run of lengths is read as what it stands for, whichever way it is written. -/
theorem brings_run {ofLengths ofZeros : Bool} {w n : Nat} (hw : w ≤ 15) (hn : 1 ≤ n) {s : Reading}
    (hsend : ∀ r ∈ symbolsOfRun ofLengths ofZeros s.previous w n, Sends codes code r.1) (hl0 : w = 0 → s.last.symbol ≠ some 1)
    (hl : w ≠ 0 → s.previous = w → s.last.symbol ≠ some 0) (hleft : n ≤ s.left) (hroom : ∀ j < n, s.used + j * spaceOf w ≠ codeSpace) :
    ∃ last : Brotli.Repeat, last.symbol ≠ some (if w = 0 then 0 else 1) ∧
      Brings code s ((symbolsOfRun ofLengths ofZeros s.previous w n).flatMap (runBits codes)) (s.add w n last) := by
  have alone (h : ∀ r ∈ List.replicate n (w, 0), Sends codes code r.1) : Brings code s ((List.replicate n (w, 0)).flatMap (runBits codes)) (s.add w n {}) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact brings_ones (h (w, 0) (by simp)) hw m s hleft hroom
  unfold symbolsOfRun at hsend ⊢
  by_cases h0 : w = 0
  · rw [ite_eq_left h0] at hsend ⊢
    rw [ite_eq_left h0]
    subst h0
    cases ofZeros with
    | true => exact brings_repeatedZeros hn hsend (hl0 rfl) hleft (by simpa [spaceOf] using hroom 0 (by omega))
    | false =>
      simp only [Bool.false_eq_true, ite_false, zeros_one_by_one] at hsend ⊢
      exact ⟨{}, by simp, alone hsend⟩
  · rw [ite_eq_right h0] at hsend ⊢
    rw [ite_eq_right h0]
    cases ofLengths with
    | true => exact brings_repeated h0 hw hn hsend (hl h0) hleft hroom
    | false =>
      simp only [Bool.false_eq_true, ite_false, lengths_one_by_one _ _ hn] at hsend ⊢
      exact ⟨{}, by simp, alone hsend⟩

/-- The symbols of several runs, each with the last length before it that wasn't 0 (`lengthSymbols`). -/
def symbolsOfRuns (ofLengths ofZeros : Bool) : (previous : Nat) → List (Nat × Nat) → List Run
  | _, [] => []
  | previous, (length, count) :: rest =>
    symbolsOfRun ofLengths ofZeros previous length count ++ symbolsOfRuns ofLengths ofZeros (if length = 0 then previous else length) rest

theorem lengthSymbols_eq (lengths : List Nat) :
    let runs := group (lengths.reverse.dropWhile (· = 0)).reverse
    let (ofLengths, ofZeros) := if 50 < lengths.length then decideRuns runs else (false, false)
    lengthSymbols lengths = symbolsOfRuns ofLengths ofZeros 8 runs := by
  have go : ∀ (ofLengths ofZeros : Bool) (runs : List (Nat × Nat)) (previous : Nat),
      lengthSymbols.go ofLengths ofZeros previous runs = symbolsOfRuns ofLengths ofZeros previous runs := by
    intro ofLengths ofZeros runs
    induction runs with
    | nil => intro previous; rfl
    | cons r rest ih =>
      intro previous
      obtain ⟨length, count⟩ := r
      unfold lengthSymbols.go symbolsOfRuns symbolsOfRun
      by_cases h : length = 0
      · simp [h, ih]
      · simp [h, ih]
  unfold lengthSymbols
  simp only [go]

/-- The room that some lengths take. -/
def spaceOfAll (lengths : List Nat) : Nat := (lengths.map spaceOf).sum

/-- spec 062 FR17: what `readLengths` makes of the symbols of some runs are their lengths, until there is no more room for a code. -/
theorem brings_runs {ofLengths ofZeros : Bool} : ∀ (runs : List (Nat × Nat)) (s : Reading), Grouped runs → (∀ r ∈ runs, r.1 ≤ 15) →
    (∀ r ∈ symbolsOfRuns ofLengths ofZeros s.previous runs, Sends codes code r.1) →
    (∀ r ∈ runs.head?, (r.1 = 0 → s.last.symbol ≠ some 1) ∧ (r.1 ≠ 0 → s.previous = r.1 → s.last.symbol ≠ some 0)) → (spread runs).length ≤ s.left →
    (∀ before, before <+: spread runs → before ≠ spread runs → s.used + spaceOfAll before ≠ codeSpace) →
    ∃ previous last, Brings code s ((symbolsOfRuns ofLengths ofZeros s.previous runs).flatMap (runBits codes))
      { left := s.left - (spread runs).length, used := s.used + spaceOfAll (spread runs), previous, last, read := (spread runs).reverse ++ s.read }
  | [], s, _, _, _, _, _, _ => ⟨s.previous, s.last, by simpa [spread, spaceOfAll, symbolsOfRuns] using Brings.refl code s⟩
  | (w, n) :: rest, s, hg, h15, hsend, hhead, hleft, hroom => by
    have hn : 1 ≤ n := by cases rest with | nil => exact hg | cons _ _ => exact hg.1
    have whole : spread ((w, n) :: rest) = List.replicate n w ++ spread rest := by simp [spread]
    rw [whole] at hleft hroom ⊢
    rw [List.length_append, List.length_replicate] at hleft ⊢
    have space (j : Nat) : spaceOfAll (List.replicate j w) = j * spaceOf w := by simp [spaceOfAll, List.map_replicate]
    unfold symbolsOfRuns at hsend ⊢
    have ⟨head1, head2⟩ := hhead (w, n) rfl
    obtain ⟨last, hlast, first⟩ := brings_run (codes := codes) (code := code) (ofLengths := ofLengths) (ofZeros := ofZeros) (h15 (w, n) (.head _)) hn (s := s)
      (fun r hr => hsend r (List.mem_append_left _ hr)) head1 head2 (by omega) fun j hj => by
        have := hroom (List.replicate j w) ⟨List.replicate (n - j) w ++ spread rest, by
          rw [← List.append_assoc, List.replicate_append_replicate, show j + (n - j) = n by omega]⟩ fun h => by
            have := congrArg List.length h
            simp only [List.length_append, List.length_replicate] at this
            omega
        rwa [space] at this
    obtain ⟨previous, last', second⟩ := brings_runs rest (s.add w n last) (by cases rest with | nil => trivial | cons _ _ => exact hg.2.2)
      (fun r hr => h15 r (.tail _ hr)) (fun r hr => hsend r (List.mem_append_right _ hr)) (fun r hr => by
        cases rest with
        | nil => cases hr
        | cons r' rest =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
          subst hr
          have apart : w ≠ r'.1 := hg.2.1
          simp only [Reading.add]
          refine ⟨fun h => ?_, fun h hp => ?_⟩
          · rw [ite_eq_right (by omega)] at hlast; exact hlast
          · by_cases h0 : w = 0
            · rw [ite_eq_left h0] at hlast; exact hlast
            · rw [ite_eq_right h0] at hp; exact absurd hp apart)
      (by simp only [Reading.add]; omega) fun before hb hne => by
        have := hroom (List.replicate n w ++ before) ((List.prefix_append_right_inj _).2 hb) fun h => hne (List.append_cancel_left h)
        simp only [Reading.add]
        rw [spaceOfAll, List.map_append, List.sum_append] at this
        have e := space n
        unfold spaceOfAll at e
        rw [e, ← Nat.add_assoc] at this
        exact this
    refine ⟨previous, last', ?_⟩
    rw [List.flatMap_append]
    have all := first.trans second
    have e : spaceOfAll (List.replicate n w ++ spread rest) = n * spaceOf w + spaceOfAll (spread rest) := by
      rw [← space, spaceOfAll, List.map_append, List.sum_append]; rfl
    rw [e, List.reverse_append, List.reverse_replicate, List.append_assoc, ← Nat.add_assoc, ← Nat.sub_sub]
    exact all

/-! ## Zeros at the end, which are not written -/

theorem Full.ofLengths?_zeros (most : Nat) (lengths : List Nat) (n : Nat) :
    Full.ofLengths? most (lengths ++ List.replicate n 0) = Full.ofLengths? most lengths := by
  have smallest : ∀ (left length code : Nat), 1 ≤ length → smallestCodes (lengths ++ List.replicate n 0) left length code = smallestCodes lengths left length code := by
    intro left
    induction left with
    | zero => intro _ _ _; rfl
    | succ left ih =>
      intro length code h
      have : (if length = 1 then 0 else (lengths ++ List.replicate n 0).count (length - 1)) = if length = 1 then 0 else lengths.count (length - 1) := by
        by_cases h1 : length = 1
        · rw [ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right h1, List.count_append, List.count_replicate]
          simp; omega
      unfold smallestCodes
      rw [this]
      dsimp only
      rw [ih _ _ (by omega)]
  unfold Full.ofLengths? codesOf
  rw [smallest most 1 0 (Nat.le_refl 1), Zlib.assignCodes_zeros]

/-- A list without the zeros at its end. -/
def trimmed (l : List Nat) : List Nat := (l.reverse.dropWhile (· = 0)).reverse

theorem trimmed_spec (l : List Nat) : ∃ n, l = trimmed l ++ List.replicate n 0 := by
  have : ∀ r : List Nat, ∃ n, r = List.replicate n 0 ++ r.dropWhile (· = 0) := fun r => by
    induction r with
    | nil => exact ⟨0, rfl⟩
    | cons x rest ih =>
      by_cases h : x = 0
      · obtain ⟨n, hn⟩ := ih
        refine ⟨n + 1, ?_⟩
        rw [List.dropWhile_cons, ite_eq_left (by simpa using h), List.replicate_succ, List.cons_append, ← hn, h]
      · exact ⟨0, by rw [List.dropWhile_cons, ite_eq_right (by simpa using h)]; rfl⟩
  obtain ⟨n, hn⟩ := this l.reverse
  refine ⟨n, ?_⟩
  have := congrArg List.reverse hn
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at this
  exact this

theorem trimmed_last (l : List Nat) : ∀ x ∈ (trimmed l).getLast?, x ≠ 0 := by
  intro x hx
  unfold trimmed at hx
  rw [List.getLast?_reverse] at hx
  have : ∀ r : List Nat, ∀ x ∈ (r.dropWhile (· = 0)).head?, x ≠ 0 := fun r => by
    induction r with
    | nil => intro x hx; cases hx
    | cons y rest ih =>
      intro x hx
      by_cases h : y = 0
      · rw [List.dropWhile_cons, ite_eq_left (by simpa using h)] at hx; exact ih x hx
      · rw [List.dropWhile_cons, ite_eq_right (by simpa using h)] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        omega
  exact this _ x hx

/-- When the last of some numbers counts for something, all of them count for more than those before any place. -/
theorem sum_before {f : Nat → Nat} (l : List Nat) (h : ∀ x ∈ l.getLast?, 0 < f x) {before : List Nat} (hb : before <+: l) (hne : before ≠ l) :
    (before.map f).sum < (l.map f).sum := by
  obtain ⟨after, rfl⟩ := hb
  have hn : after ≠ [] := fun h => hne (by rw [h, List.append_nil])
  obtain ⟨rest, x, rfl⟩ : ∃ rest x, after = rest ++ [x] := ⟨after.dropLast, after.getLast hn, (List.dropLast_concat_getLast hn).symm⟩
  have := h x (by rw [← List.append_assoc, List.getLast?_concat]; rfl)
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem sum_zeros {f : Nat → Nat} (h0 : f 0 = 0) (l : List Nat) (n : Nat) : ((l ++ List.replicate n 0).map f).sum = (l.map f).sum := by
  have : ∀ n : Nat, (List.replicate n 0).sum = 0 := fun n => by induction n <;> simp_all [List.replicate_succ]
  rw [List.map_append, List.sum_append, List.map_replicate, h0, this, Nat.add_zero]

theorem getD_drop (l : List Nat) (k j : Nat) : (l.drop k).getD j 0 = l.getD (k + j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_append (a b : List Nat) (j : Nat) : (a ++ b).getD j 0 = if j < a.length then a.getD j 0 else b.getD (j - a.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rw [List.getD_eq_getElem?_getD]

theorem getD_zeros (n j : Nat) : (List.replicate n 0).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem getD_eq {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, h]

theorem firsts_zip : ∀ a b : List Nat, (a.zip b).map (·.1) = a.take b.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: a, _ :: b => by simp [firsts_zip a b]

/-! ## The code of the lengths -/

theorem room_pos {l : Nat} (h0 : l ≠ 0) (h5 : l ≤ 5) : 0 < room l := by
  have : ∀ l ≤ 5, l ≠ 0 → 0 < room l := by decide
  exact this l h5 h0

theorem order_perm : Gen.Brotli.order.Perm (List.range 18) := by decide

theorem eq_map_range (l : List Nat) : l = (List.range l.length).map (l.getD · 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h1]

/-- What `codeLengthFields` writes behind the number of lengths that it skips. -/
def sentLengths (lengths : List Nat) (skipped : Nat) (isOne : Bool) : List Nat :=
  let inOrder := Gen.Brotli.order.map fun s => lengths.getD s 0
  (if isOne then inOrder else trimmed inOrder).drop skipped

def skippedOf (lengths : List Nat) : Nat :=
  let inOrder := Gen.Brotli.order.map fun s => lengths.getD s 0
  if inOrder.getD 0 0 = 0 ∧ inOrder.getD 1 0 = 0 then if inOrder.getD 2 0 = 0 then 3 else 2 else 0

theorem codeLengthFields_eq (lengths : List Nat) (isOne : Bool) :
    codeLengthFields lengths isOne = (skippedOf lengths, 2) :: (sentLengths lengths (skippedOf lengths) isOne).map codeLengthField := rfl

theorem skippedOf_lt (lengths : List Nat) : skippedOf lengths < 4 ∧ skippedOf lengths ≠ 1 := by
  unfold skippedOf
  dsimp only
  split
  · split <;> omega
  · omega

/-- The lengths that are skipped are 0. -/
theorem skipped_zero (lengths : List Nat) : ∀ i < skippedOf lengths, (Gen.Brotli.order.map fun s => lengths.getD s 0).getD i 0 = 0 := by
  unfold skippedOf
  dsimp only
  intro i hi
  split at hi
  · next h =>
    split at hi
    · next h2 =>
      match i, hi with
      | 0, _ => exact h.1
      | 1, _ => exact h.2
      | 2, _ => exact h2
    · match i, hi with
      | 0, _ => exact h.1
      | 1, _ => exact h.2
  · omega

/-- The lengths that the reader sets, for the symbols in their order, are those of the code. -/
theorem set_order {lengths : List Nat} (h18 : lengths.length = 18) {skipped : Nat} {sent : List Nat} {n : Nat}
    (hs : ∀ i < skipped, (Gen.Brotli.order.map fun s => lengths.getD s 0).getD i 0 = 0)
    (he : (Gen.Brotli.order.map fun s => lengths.getD s 0).drop skipped = sent ++ List.replicate n 0) :
    ((Gen.Brotli.order.drop skipped).zip sent).foldl (fun all (s, length) => all.set s length) (List.replicate 18 0) = lengths := by
  have nodup : Gen.Brotli.order.Nodup := by decide
  have below : ∀ s ∈ Gen.Brotli.order, s < 18 := by decide
  have hlen : sent.length ≤ (Gen.Brotli.order.drop skipped).length := by
    have := congrArg List.length he
    simp only [List.length_drop, List.length_map, List.length_append, List.length_replicate] at this ⊢
    omega
  have firsts : ((Gen.Brotli.order.drop skipped).zip sent).map (·.1) = (Gen.Brotli.order.drop skipped).take sent.length := firsts_zip _ _
  have ⟨a, b, c⟩ := set_foldl_getD ((Gen.Brotli.order.drop skipped).zip sent) (List.replicate 18 0)
    (by rw [firsts]; exact (nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)) (fun p hp => by
      have := List.of_mem_zip hp
      simpa using below p.1 (List.mem_of_mem_drop this.1))
  apply List.ext_getElem
  · rw [c, List.length_replicate, h18]
  · intro s h1 h2
    rw [← getD_eq h1, ← getD_eq h2]
    have hs18 : s < 18 := by omega
    -- Where the symbol stands in the order.
    obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem (order_perm.mem_iff.2 (List.mem_range.2 hs18))
    have val : (Gen.Brotli.order.map fun s => lengths.getD s 0).getD i 0 = lengths.getD s 0 := by
      rw [getD_eq (by rw [List.length_map]; exact hi), List.getElem_map, hsi]
    have there (j : Nat) := congrArg (fun l => l.getD j 0) he
    simp only [getD_drop, getD_append, getD_zeros] at there
    generalize (Gen.Brotli.order.map fun s => lengths.getD s 0) = inOrder at val there hs
    have unset (h : s ∉ (Gen.Brotli.order.drop skipped).take sent.length) (h0 : lengths.getD s 0 = 0) :
        (((Gen.Brotli.order.drop skipped).zip sent).foldl (fun all (s, length) => all.set s length) (List.replicate 18 0)).getD s 0 = lengths.getD s 0 := by
      rw [b s (by rw [firsts]; exact h), h0, getD_zeros]
    have uniq : ∀ j (hj : j < Gen.Brotli.order.length), Gen.Brotli.order[j] = s → j = i := fun j hj h => by
      exact nodup.getElem_inj.1 (h.trans hsi.symm)
    by_cases hlow : i < skipped
    · refine unset (fun hm => ?_) (by rw [← val]; exact hs i hlow)
      obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem (List.mem_of_mem_take hm)
      rw [List.getElem_drop] at hjs
      have := uniq (skipped + j) (by rw [List.length_drop] at hj; omega) hjs
      omega
    · by_cases hhigh : i < skipped + sent.length
      · have hk : i - skipped < sent.length := by omega
        have at_ : sent[i - skipped] = lengths.getD s 0 := by
          have := there (i - skipped)
          rw [ite_eq_left hk, show skipped + (i - skipped) = i by omega, val, getD_eq hk] at this
          exact this.symm
        have hp : (s, lengths.getD s 0) ∈ (Gen.Brotli.order.drop skipped).zip sent := by
          have hz : i - skipped < ((Gen.Brotli.order.drop skipped).zip sent).length := by rw [List.length_zip]; omega
          have := List.getElem_mem hz
          rw [List.getElem_zip, List.getElem_drop, at_] at this
          simpa [show skipped + (i - skipped) = i by omega, hsi] using this
        exact a _ hp
      · refine unset (fun hm => ?_) ?_
        · obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hm
          rw [List.getElem_take, List.getElem_drop] at hjs
          rw [List.length_take] at hj
          have := uniq (skipped + j) (by rw [List.length_drop] at hj; omega) hjs
          omega
        · have := there (i - skipped)
          rw [ite_eq_right (by omega), show skipped + (i - skipped) = i by omega, val] at this
          exact this

/-! ## The code of the lengths, read whole -/

theorem room_eq {l : Nat} (h : l ≤ 5) : (if l = 0 then 0 else 2 ^ (5 - l)) = room l := by
  have : ∀ l ≤ 5, (if l = 0 then 0 else 2 ^ (5 - l)) = room l := by decide
  exact this l h

theorem spaceOf_eq {l : Nat} (h : l ≤ 15) : (if l = 0 then 0 else 2 ^ (15 - l)) = spaceOf l := by
  have : ∀ l ≤ 15, (if l = 0 then 0 else 2 ^ (15 - l)) = spaceOf l := by decide
  exact this l h

theorem kraft_room {lengths : List Nat} (h : ∀ l ∈ lengths, l ≤ 5) : kraft 5 lengths = (lengths.map room).sum := by
  unfold kraft
  rw [List.map_congr_left fun l hl => room_eq (h l hl)]

theorem kraft_space {lengths : List Nat} (h : ∀ l ∈ lengths, l ≤ 15) : kraft 15 lengths = spaceOfAll lengths := by
  unfold kraft spaceOfAll
  rw [List.map_congr_left fun l hl => spaceOf_eq (h l hl)]

theorem sum_filter (f : Nat → Nat) (h0 : f 0 = 0) : ∀ l : List Nat, ((l.filter (· ≠ 0)).map f).sum = (l.map f).sum
  | [] => rfl
  | x :: l => by
    have ih := sum_filter f h0 l
    by_cases h : x = 0
    · rw [List.filter_cons_of_neg (by simpa using h), ih, h]
      simp [h0]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]

/-- The lengths in their order: what is skipped, what is sent, and zeros. -/
theorem sent_spec (lengths : List Nat) (isOne : Bool) : ∃ n, (Gen.Brotli.order.map fun s => lengths.getD s 0).drop (skippedOf lengths) =
    sentLengths lengths (skippedOf lengths) isOne ++ List.replicate n 0 := by
  unfold sentLengths
  dsimp only
  generalize (Gen.Brotli.order.map fun s => lengths.getD s 0) = inOrder
  cases isOne with
  | true => exact ⟨0, by simp⟩
  | false =>
    obtain ⟨n, hn⟩ := trimmed_spec inOrder
    refine ⟨n - (skippedOf lengths - (trimmed inOrder).length), ?_⟩
    rw [ite_eq_right Bool.false_ne_true]
    conv => lhs; rw [hn]
    rw [List.drop_append, List.drop_replicate]

theorem sum_drop {f : Nat → Nat} (h0 : f 0 = 0) : ∀ (k : Nat) (l : List Nat), (∀ i < k, l.getD i 0 = 0) → ((l.drop k).map f).sum = (l.map f).sum
  | 0, _, _ => rfl
  | k + 1, [], _ => rfl
  | k + 1, x :: l, h => by
    have hx : x = 0 := h 0 (by omega)
    rw [List.drop_succ_cons, sum_drop h0 k l fun i hi => h (i + 1) (by omega)]
    simp [hx, h0]

/-- What the lengths that are sent take of the room is what all take. -/
theorem sent_room {lengths : List Nat} (h18 : lengths.length = 18) (isOne : Bool) :
    ((sentLengths lengths (skippedOf lengths) isOne).map room).sum = (lengths.map room).sum := by
  obtain ⟨n, hn⟩ := sent_spec lengths isOne
  rw [← sum_zeros (f := room) rfl _ n, ← hn, sum_drop rfl _ _ (skipped_zero lengths)]
  have h : lengths = (List.range 18).map fun s => lengths.getD s 0 := h18 ▸ eq_map_range lengths
  conv => rhs; rw [h]
  rw [List.map_map, List.map_map]
  exact (order_perm.map _).sum_nat

theorem mem_sent {lengths : List Nat} {isOne : Bool} {x : Nat} (hx : x ∈ sentLengths lengths (skippedOf lengths) isOne) : x = 0 ∨ x ∈ lengths := by
  obtain ⟨n, hn⟩ := sent_spec lengths isOne
  have : x ∈ Gen.Brotli.order.map fun s => lengths.getD s 0 := List.mem_of_mem_drop (hn ▸ List.mem_append_left _ hx)
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 this
  by_cases h : s < lengths.length
  · exact .inr (by rw [getD_eq h]; exact List.getElem_mem h)
  · exact .inl (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)])

/-- What the reader makes of the lengths, when it stops where they end. -/
theorem finds_lengths_set {lengths : List Nat} (h18 : lengths.length = 18) (h5 : ∀ l ∈ lengths, l ≤ 5) (isOne : Bool)
    (hend : (sentLengths lengths (skippedOf lengths) isOne).length = 18 - skippedOf lengths ∨ (lengths.map room).sum = 32)
    (hroom : ∀ before, before <+: sentLengths lengths (skippedOf lengths) isOne → before ≠ sentLengths lengths (skippedOf lengths) isOne →
      (before.map room).sum < 32)
    (hne : sentLengths lengths (skippedOf lengths) isOne ≠ []) (pos : Nat) :
    Finds (Brotli.readCodeLengthLengths (Gen.Brotli.order.drop (skippedOf lengths)) 0 (List.replicate Gen.Brotli.order.length 0) :
      Reader Brotli.Error (List Nat)) pos (fieldsBits ((sentLengths lengths (skippedOf lengths) isOne).map codeLengthField)) lengths := by
  obtain ⟨n, hn⟩ := sent_spec lengths isOne
  have ho : Gen.Brotli.order.length = 18 := rfl
  have hlen : (sentLengths lengths (skippedOf lengths) isOne).length ≤ (Gen.Brotli.order.drop (skippedOf lengths)).length := by
    have := congrArg List.length hn
    simp only [List.length_drop, List.length_map, List.length_append, List.length_replicate] at this ⊢
    omega
  have := finds_codeLengthLengths (Gen.Brotli.order.drop (skippedOf lengths)) (sentLengths lengths (skippedOf lengths) isOne) 0
    (List.replicate Gen.Brotli.order.length 0) pos (fun l hl => by rcases mem_sent hl with h | h; omega; exact h5 l h) hlen
    (by
      rw [List.length_drop, ho, sent_room h18]
      rcases hend with h | h
      · exact .inl h
      · exact .inr (by rw [h]; decide))
    (fun before hb hne => by rw [Nat.zero_add]; exact hroom before hb hne) (.inl hne)
  rw [ho, set_order h18 (skipped_zero lengths) hn] at this
  exact this

/-- spec 062 FR17: the code of the lengths is read, when it uses every sequence of bits. -/
theorem finds_codeLengthCode {lengths : List Nat} (h18 : lengths.length = 18) (h5 : ∀ l ∈ lengths, l ≤ 5) {c : Full}
    (hc : Full.ofLengths? 5 lengths = some c) (pos : Nat) :
    Finds (Brotli.readCodeLengthCode (skippedOf lengths) : Reader Brotli.Error Brotli.Code) pos
      (fieldsBits ((sentLengths lengths (skippedOf lengths) false).map codeLengthField)) c := by
  have sum : (lengths.map room).sum = 32 := by
    rw [← kraft_room h5]; exact (Full.ofLengths?_isSome h5).1 (by rw [hc]; rfl)
  have sumSent := sent_room h18 false
  rw [sum] at sumSent
  have hne : sentLengths lengths (skippedOf lengths) false ≠ [] := fun h => by rw [h] at sumSent; cases sumSent
  have read := finds_lengths_set h18 h5 false (.inr sum) (fun before hb hne' => by
    rw [← sumSent]
    refine sum_before _ (fun x hx => ?_) hb hne'
    have h5x : x ≤ 5 := by rcases mem_sent (List.mem_of_getLast? hx) with h | h; omega; exact h5 x h
    refine room_pos (fun h0 => ?_) h5x
    unfold sentLengths at hx hne
    simp only [Bool.false_eq_true, ite_false] at hx hne
    rw [List.getLast?_drop] at hx
    split at hx
    · cases hx
    · exact trimmed_last _ x hx h0) hne pos
  unfold Brotli.readCodeLengthCode
  refine finds_map read ?_
  have used : ((lengths.filter (· ≠ 0)).map (Gen.Brotli.codeLengthSpace >>> ·)).sum = 32 := by
    have : (lengths.filter (· ≠ 0)).map (Gen.Brotli.codeLengthSpace >>> ·) = (lengths.filter (· ≠ 0)).map room :=
      List.map_congr_left fun l hl => by
        have := (List.mem_filter.1 hl).2
        unfold room
        rw [ite_eq_right (by simpa using this)]
    rw [this, sum_filter room rfl, sum]
  have several : ((lengths.filter (· ≠ 0)).map (Gen.Brotli.codeLengthSpace >>> ·)).length ≠ 1 := fun h => by
    rw [List.length_map] at h
    obtain ⟨l, hl⟩ := List.length_eq_one_iff.1 h
    have mem : l ∈ lengths.filter (· ≠ 0) := by rw [hl]; exact .head _
    have ⟨m1, m2⟩ := List.mem_filter.1 mem
    rw [hl] at used
    have all : ∀ l ≤ 5, l ≠ 0 → Gen.Brotli.codeLengthSpace >>> l ≠ 32 := by decide
    exact all l (h5 l m1) (by simpa using m2) (by simpa using used)
  rw [ite_eq_right several, ite_eq_left (show _ = Gen.Brotli.codeLengthSpace from used)]
  unfold Brotli.codeOf
  rw [show Gen.Brotli.longestLengthCode = 5 from rfl, hc]
  exact finds_pure _ _

/-- spec 062 FR17: and when all lengths are the same symbol, whose code takes no bits. -/
theorem finds_codeLengthCode_one {s : Nat} (hs : s < 18) (pos : Nat) :
    let lengths := (List.replicate 18 0).set s 1
    Finds (Brotli.readCodeLengthCode (skippedOf lengths) : Reader Brotli.Error Brotli.Code) pos
      (fieldsBits ((sentLengths lengths (skippedOf lengths) true).map codeLengthField)) (.symbol s) := by
  show Finds (Brotli.readCodeLengthCode (skippedOf ((List.replicate 18 0).set s 1)) : Reader Brotli.Error Brotli.Code) pos
    (fieldsBits ((sentLengths ((List.replicate 18 0).set s 1) (skippedOf ((List.replicate 18 0).set s 1)) true).map codeLengthField)) (.symbol s)
  have facts : ∀ s < 18, (∀ l ∈ (List.replicate 18 0).set s 1, l ≤ 5) ∧ (((List.replicate 18 0).set s 1).map room).sum = 16 ∧
      (sentLengths ((List.replicate 18 0).set s 1) (skippedOf ((List.replicate 18 0).set s 1)) true).length = 18 - skippedOf ((List.replicate 18 0).set s 1) ∧
      (((List.replicate 18 0).set s 1).filter (· ≠ 0)).length = 1 ∧ ((List.replicate 18 0).set s 1).findIdx (· ≠ 0) = s := by decide
  have ⟨f1, f2, f3, f4, f5⟩ := facts s hs
  clear facts
  generalize hg : (List.replicate 18 0).set s 1 = lengths at *
  have h18 : lengths.length = 18 := by simp [← hg]
  have small := skippedOf_lt lengths
  have read := finds_lengths_set h18 f1 true (.inl f3) (fun before hb _ => by
    have all := sent_room h18 true
    obtain ⟨after, h⟩ := hb
    rw [← h, List.map_append, List.sum_append, f2] at all
    omega) (fun h => by rw [h] at f3; simp at f3; omega) pos
  unfold Brotli.readCodeLengthCode
  refine finds_map read ?_
  rw [ite_eq_left (by rw [List.length_map]; exact f4), f5]
  exact finds_pure _ _

/-! ## The symbols of the lengths -/

theorem digits_small (bits : Nat) : ∀ (fuel c : Nat) (more : List Nat), ∀ d ∈ digits bits fuel c more, d < 2 ^ bits ∨ d ∈ more
  | 0, _, _, d, hd => .inr hd
  | fuel + 1, c, more, d, hd => by
    have small : c % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold digits at hd
    dsimp only at hd
    split at hd
    · rcases List.mem_cons.1 hd with rfl | h
      · exact .inl small
      · exact .inr h
    · rcases digits_small bits fuel _ _ d hd with h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl small
        · exact .inr h

/-- One of the 18 symbols, with no more than its extra bits say. -/
def Small (r : Run) : Prop := r.1 < 18 ∧ r.2 < 2 ^ extraOf r.1

theorem small_alone {w : Nat} (hw : w ≤ 15) : Small (w, 0) := ⟨by dsimp only; omega, Nat.two_pow_pos _⟩

theorem small_rest {w k n : Nat} (hk : k ≤ 1) (hw : w ≤ 15) : ∀ r ∈ restOf w k n, Small r := by
  intro r hr
  unfold restOf at hr
  split at hr
  · rw [(List.mem_replicate.1 hr).2]; exact small_alone hw
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
    have small := (digits_small (2 + k) _ _ [] d hd).resolve_right (by simp)
    have e : extraOf (16 + k) = 2 + k := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> rfl
    exact ⟨by dsimp only; omega, by dsimp only; rw [e]; exact small⟩

theorem small_special {w k n special : Nat} (hk : k ≤ 1) (hw : w ≤ 15) :
    ∀ r ∈ (if n = special then (w, 0) :: restOf w k (special - 1) else restOf w k n), Small r := by
  intro r hr
  split at hr
  · rcases List.mem_cons.1 hr with rfl | h
    · exact small_alone hw
    · exact small_rest hk hw r h
  · exact small_rest hk hw r hr

theorem small_run {ofLengths ofZeros : Bool} {previous w n : Nat} (hw : w ≤ 15) (hn : 1 ≤ n) : ∀ r ∈ symbolsOfRun ofLengths ofZeros previous w n, Small r := by
  intro r hr
  unfold symbolsOfRun at hr
  by_cases h0 : w = 0
  · rw [ite_eq_left h0] at hr
    cases ofZeros with
    | true =>
      rw [ite_eq_left rfl, repeatedZeros_eq] at hr
      exact small_special (k := 1) (special := 11) (by omega) (by omega) r hr
    | false =>
      rw [ite_eq_right Bool.false_ne_true, zeros_one_by_one] at hr
      rw [(List.mem_replicate.1 hr).2]; exact small_alone (by omega)
  · rw [ite_eq_right h0] at hr
    cases ofLengths with
    | true =>
      rw [ite_eq_left rfl] at hr
      by_cases hp : previous = w
      · rw [hp, repeated_same] at hr
        exact small_special (k := 0) (special := 7) (by omega) hw r hr
      · rw [repeated_other hp] at hr
        rcases List.mem_cons.1 hr with rfl | h
        · exact small_alone hw
        · exact small_special (k := 0) (special := 7) (by omega) hw r h
    | false =>
      rw [ite_eq_right Bool.false_ne_true, lengths_one_by_one _ _ hn] at hr
      rw [(List.mem_replicate.1 hr).2]; exact small_alone hw

theorem mem_spread : ∀ {runs : List (Nat × Nat)}, Grouped runs → ∀ r ∈ runs, r.1 ∈ spread runs ∧ 1 ≤ r.2
  | [(l, count)], h, r, hr => by
    rw [List.mem_singleton] at hr
    subst hr
    have h : 1 ≤ count := h
    exact ⟨by simp [spread]; omega, h⟩
  | (l, count) :: r' :: rest, h, r, hr => by
    have h1 : 1 ≤ count := h.1
    have whole : spread ((l, count) :: r' :: rest) = List.replicate count l ++ spread (r' :: rest) := by simp [spread]
    rw [whole]
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨List.mem_append_left _ (by simp; omega), h1⟩
    · have ⟨a, b⟩ := mem_spread h.2.2 r hr
      exact ⟨List.mem_append_right _ a, b⟩

theorem small_runs {ofLengths ofZeros : Bool} : ∀ (runs : List (Nat × Nat)) (previous : Nat), (∀ r ∈ runs, r.1 ≤ 15 ∧ 1 ≤ r.2) →
    ∀ r ∈ symbolsOfRuns ofLengths ofZeros previous runs, Small r
  | [], _, _, r, hr => by cases hr
  | (w, n) :: rest, previous, h, r, hr => by
    unfold symbolsOfRuns at hr
    have ⟨a, b⟩ := h (w, n) (.head _)
    rcases List.mem_append.1 hr with hr | hr
    · exact small_run a b r hr
    · exact small_runs rest _ (fun r hr => h r (.tail _ hr)) r hr

/-- The symbols of the lengths of a code are those of the runs that its lengths have without the zeros at the end. -/
theorem lengthSymbols_runs (lengths : List Nat) : ∃ ofLengths ofZeros, lengthSymbols lengths = symbolsOfRuns ofLengths ofZeros 8 (group (trimmed lengths)) := by
  have := lengthSymbols_eq lengths
  dsimp only at this
  exact ⟨_, _, this⟩

theorem runs_small {lengths : List Nat} (h15 : ∀ l ∈ lengths, l ≤ 15) : ∀ r ∈ group (trimmed lengths), r.1 ≤ 15 ∧ 1 ≤ r.2 := by
  intro r hr
  have ⟨g1, g2⟩ := group_spec (trimmed lengths)
  have ⟨a, b⟩ := mem_spread g2 r hr
  rw [g1] at a
  obtain ⟨n, hn⟩ := trimmed_spec lengths
  exact ⟨h15 _ (by rw [hn]; exact List.mem_append_left _ a), b⟩

theorem small_symbols {lengths : List Nat} (h15 : ∀ l ∈ lengths, l ≤ 15) : ∀ r ∈ lengthSymbols lengths, Small r := by
  obtain ⟨ofLengths, ofZeros, e⟩ := lengthSymbols_runs lengths
  rw [e]
  exact small_runs _ _ (runs_small h15)

theorem spaceOf_pos {l : Nat} (h0 : l ≠ 0) (h15 : l ≤ 15) : 0 < spaceOf l := by
  have : ∀ l ≤ 15, l ≠ 0 → 0 < spaceOf l := by decide
  exact this l h15 h0

/-- spec 062 FR17: the lengths of a code are read from the symbols that the encoder writes for them, but for the zeros at the end. -/
theorem finds_readLengths {lengths : List Nat} (h15 : ∀ l ∈ lengths, l ≤ 15) (hk : spaceOfAll lengths = codeSpace)
    (hsend : ∀ r ∈ lengthSymbols lengths, Sends codes code r.1) (pos : Nat) :
    Finds (Brotli.readLengths code lengths.length 0 0 Gen.Brotli.firstCodeLength {} [] : Reader Brotli.Error (List Nat)) pos
      ((lengthSymbols lengths).flatMap (runBits codes)) (trimmed lengths) := by
  obtain ⟨n, hn⟩ := trimmed_spec lengths
  have ⟨g1, g2⟩ := group_spec (trimmed lengths)
  have hkt : spaceOfAll (trimmed lengths) = codeSpace := by
    have := sum_zeros (f := spaceOf) rfl (trimmed lengths) n
    rw [← hn] at this
    exact this.symm.trans hk
  have hlen : (trimmed lengths).length ≤ lengths.length := by conv => rhs; rw [hn, List.length_append]
                                                              exact Nat.le_add_right _ _
  obtain ⟨ofLengths, ofZeros, e⟩ := lengthSymbols_runs lengths
  rw [e] at hsend ⊢
  obtain ⟨previous, last, h⟩ := brings_runs (codes := codes) (code := code) (ofLengths := ofLengths) (ofZeros := ofZeros) (group (trimmed lengths))
    { left := lengths.length, used := 0, previous := 8, last := {}, read := [] } g2 (fun r hr => (runs_small h15 r hr).1) hsend
    (fun r _ => ⟨fun _ => by simp, fun _ _ => by simp⟩) (by rw [g1]; exact hlen) fun before hb hne => by
      rw [g1] at hb hne
      have := sum_before (f := spaceOf) (trimmed lengths) (fun x hx => spaceOf_pos (trimmed_last _ x hx)
        (h15 x (by rw [hn]; exact List.mem_append_left _ (List.mem_of_getLast? hx)))) hb hne
      have hkt' : ((trimmed lengths).map spaceOf).sum = codeSpace := hkt
      show 0 + (before.map spaceOf).sum ≠ codeSpace
      omega
  have := h pos [] (trimmed lengths) (by
    unfold Reading.go
    dsimp only
    rw [g1, hkt, Nat.zero_add, List.append_nil]
    cases lengths.length - (trimmed lengths).length with
    | zero =>
      unfold Brotli.readLengths
      rw [ite_eq_left rfl, List.reverse_reverse]
      exact finds_pure _ _
    | succ left =>
      unfold Brotli.readLengths
      rw [ite_eq_left rfl, List.reverse_reverse]
      exact finds_pure _ _)
  rwa [List.append_nil] at this

/-! ## How often symbols come up -/

theorem countsOf_get (size : Nat) (symbols : List Nat) {s : Nat} (hs : s < size) : (countsOf size symbols)[s]! = symbols.count s := by
  have : ∀ (symbols : List Nat) (counts : Array Nat), s < counts.size →
      (symbols.foldl (fun counts s => counts.modify s (· + 1)) counts)[s]! = counts[s]! + symbols.count s := by
    intro symbols
    induction symbols with
    | nil => intro counts _; simp
    | cons x rest ih =>
      intro counts hc
      rw [List.foldl_cons, ih _ (by rw [Array.size_modify]; exact hc), List.count_cons,
        getElem!_pos (counts.modify x (· + 1)) s (by rw [Array.size_modify]; exact hc), Array.getElem_modify, getElem!_pos counts s hc]
      by_cases h : x = s
      · simp [h]; omega
      · simp [h]
  unfold countsOf
  rw [this symbols _ (by simpa using hs), getElem!_pos (Array.replicate size 0) s (by simpa using hs)]
  simp

theorem countsOf_ne_zero {size : Nat} {symbols : List Nat} {s : Nat} (hs : s < size) (h : s ∈ symbols) : (countsOf size symbols)[s]! ≠ 0 := by
  rw [countsOf_get size symbols hs]
  exact Nat.ne_of_gt (List.count_pos_iff.2 h)

/-! ## The code of a tree -/

theorem leaves_deep : ∀ (t : Shape) (d : Nat), ∀ leaf ∈ t.leaves d, d ≤ leaf.2
  | .symbol _, d, leaf, h => by simp [Shape.leaves] at h; subst h; exact Nat.le_refl d
  | .father a b, d, leaf, h => by
    simp only [Shape.leaves, List.mem_append] at h
    rcases h with h | h
    · exact Nat.le_trans (Nat.le_succ d) (leaves_deep a (d + 1) leaf h)
    · exact Nat.le_trans (Nat.le_succ d) (leaves_deep b (d + 1) leaf h)

/-- spec 062 FR17: what `depths` gives for two symbols or more is a code that uses every sequence of bits, with lengths up to `most`, which has each of the symbols. -/
theorem depths_code {most size : Nat} (hm : most ≤ 15) {used : List (Nat × Nat)} (h2 : 2 ≤ used.length) (hn : (used.map (·.1)).Nodup)
    (hs : ∀ p ∈ used, p.1 < size) {fuel least : Nat} {leaves : List (Nat × Nat)} (h : depths most used fuel least = some leaves) :
    ∃ (tree : Shape) (f : Full), leaves = tree.leaves 0 ∧ (used.map (·.1)).Perm tree.symbols ∧ ((tree.leaves 0).map (·.1)).Nodup ∧
      (∀ leaf ∈ tree.leaves 0, leaf.1 < size ∧ 1 ≤ leaf.2) ∧ Full.ofLengths? most (lengthsBy leaves size) = some f ∧
      (∀ l ∈ lengthsBy leaves size, l ≤ most) ∧ (lengthsBy leaves size).length = size ∧ ∀ p ∈ used, Sends (genCodes (lengthsBy leaves size)) f p.1 := by
  obtain ⟨tree, least', ht, rfl, hle⟩ := depths_spec h
  have perm := (treeOf_symbols ht).symm
  have nodup : ((tree.leaves 0).map (·.1)).Nodup := by rw [leaves_symbols]; exact perm.nodup_iff.1 hn
  have deep : ∀ leaf ∈ tree.leaves 0, 1 ≤ leaf.2 := by
    have len := perm.length_eq
    rw [List.length_map] at len
    cases tree with
    | symbol s => simp [Shape.symbols] at len; omega
    | father a b =>
      intro leaf hl
      simp only [Shape.leaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact leaves_deep a 1 leaf hl
      · exact leaves_deep b 1 leaf hl
  have below : ∀ leaf ∈ tree.leaves 0, leaf.1 < size ∧ 1 ≤ leaf.2 := fun leaf hl => by
    have : leaf.1 ∈ used.map (·.1) := perm.symm.subset (by rw [← leaves_symbols]; exact List.mem_map_of_mem hl)
    obtain ⟨p, hp, e⟩ := List.mem_map.1 this
    exact ⟨e ▸ hs p hp, deep leaf hl⟩
  have ⟨g1, g2, g3⟩ := lengthsBy_getD nodup below
  have all : ∀ l ∈ lengthsBy (tree.leaves 0) size, l ≤ most := fun l hl => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    rw [← getD_eq hi]
    by_cases hin : i ∈ (tree.leaves 0).map (·.1)
    · obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.1 hin
      rw [g1 leaf hleaf]; exact hle leaf hleaf
    · rw [g2 i hin]; exact Nat.zero_le _
  obtain ⟨f, hf⟩ := lengthsBy_full nodup below hle
  refine ⟨tree, f, rfl, perm, nodup, below, hf, all, g3, fun p hp => ?_⟩
  have : p.1 ∈ (tree.leaves 0).map (·.1) := by rw [leaves_symbols]; exact perm.subset (List.mem_map_of_mem hp)
  obtain ⟨leaf, hleaf, e⟩ := List.mem_map.1 this
  rw [← e]
  exact genCodes_sends hm all hf (by rw [g3]; exact (below leaf hleaf).1) (by rw [g1 leaf hleaf]; have := (below leaf hleaf).2; omega)

/-! ## A complex code -/

theorem fieldsBits_flatMap {α : Type} (l : List α) (g : α → List Field) : fieldsBits (l.flatMap g) = l.flatMap fun x => fieldsBits (g x) := by
  simp [fieldsBits, List.flatMap_assoc]

theorem fit_flatMap {α : Type} {l : List α} {g : α → List Field} (h : ∀ x ∈ l, Fit (g x)) : Fit (l.flatMap g) := fun f hf => by
  obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
  exact h x hx f hf

theorem fit_codeLength (l : Nat) : (codeLengthField l).1 < 2 ^ (codeLengthField l).2 := by unfold codeLengthField; split <;> decide

/-- spec 062 FR17: a complex code, as `BrotliStoreHuffmanTree` writes it, is read as the code of its lengths (RFC 7932 §3.5). -/
theorem finds_complex (a : Brotli.Alphabet) {lengths : List Nat} (hlen : lengths.length = a.size) (h15 : ∀ l ∈ lengths, l ≤ 15) {f : Full}
    (hf : Full.ofLengths? 15 lengths = some f) {fields : List Field} (h : complexFields lengths = some fields) :
    Fit fields ∧ ∀ pos, Finds (Brotli.readCode a : Reader Brotli.Error Brotli.Code) pos (fieldsBits fields) f := by
  have hk : spaceOfAll lengths = codeSpace := by
    rw [← kraft_space h15]; exact (Full.ofLengths?_isSome h15).1 (by rw [hf]; rfl)
  have small := small_symbols h15
  -- What both ways to write the code of the lengths come to.
  have common (own : List Nat) (isOne : Bool) (codes : Array (Nat × Nat)) (c : Full)
      (hc : ∀ pos, Finds (Brotli.readCodeLengthCode (skippedOf own) : Reader Brotli.Error Brotli.Code) pos
        (fieldsBits ((sentLengths own (skippedOf own) isOne).map codeLengthField)) c)
      (hs : ∀ r ∈ lengthSymbols lengths, Sends codes c r.1)
      (e : fields = codeLengthFields own isOne ++ (lengthSymbols lengths).flatMap fun r => [codes[r.1]!, (r.2, extraOf r.1)]) :
      Fit fields ∧ ∀ pos, Finds (Brotli.readCode a : Reader Brotli.Error Brotli.Code) pos (fieldsBits fields) f := by
    have skip := skippedOf_lt own
    rw [codeLengthFields_eq] at e
    refine ⟨?_, fun pos => ?_⟩
    · rw [e, fit_append]
      refine ⟨fun x hx => ?_, fit_flatMap fun r hr x hx => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact skip.1
        · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx
          exact fit_codeLength l
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact (hs r hr).1
        · exact (small r hr).2
    · rw [e, List.cons_append, fieldsBits_cons, fieldsBits_append, fieldsBits_flatMap]
      unfold Brotli.readCode
      refine finds_bind (finds_number skip.1 pos) ?_
      rw [ite_eq_right (show ¬skippedOf own = Gen.Brotli.simpleKind from skip.2)]
      unfold Brotli.readComplex
      refine finds_bind (hc _) ?_
      rw [← hlen]
      refine finds_map (finds_readLengths h15 hk hs _) ?_
      unfold Brotli.codeOf
      obtain ⟨n, hn⟩ := trimmed_spec lengths
      have : Full.ofLengths? Gen.Brotli.mostCodeLength (trimmed lengths) = some f := by
        rw [← Full.ofLengths?_zeros _ _ n, ← hn]; exact hf
      rw [this]
      exact finds_pure _ _
  have counts : (lengthSymbols lengths).foldl (fun (counts : Array Nat) s => counts.modify s.1 (· + 1)) (.replicate 18 0) =
      countsOf 18 ((lengthSymbols lengths).map (·.1)) := by
    unfold countsOf; rw [List.foldl_map]
  unfold complexFields at h
  dsimp only at h
  rw [counts] at h
  have ⟨u1, u2⟩ := usedOf_spec (countsOf 18 ((lengthSymbols lengths).map (·.1))) 18
  have inside : ∀ r ∈ lengthSymbols lengths, ∃ n, (r.1, n) ∈ usedOf (countsOf 18 ((lengthSymbols lengths).map (·.1))) 18 := fun r hr =>
    ⟨_, mem_usedOf (small r hr).1 (countsOf_ne_zero (small r hr).1 (List.mem_map_of_mem hr))⟩
  generalize usedOf (countsOf 18 ((lengthSymbols lengths).map (·.1))) 18 = used at h u1 u2 inside
  have several (h2 : 2 ≤ used.length) {leaves : List (Nat × Nat)} (hd : depths 5 used 32 1 = some leaves)
      (e : fields = codeLengthFields (lengthsBy leaves 18) false ++ (lengthSymbols lengths).flatMap fun r =>
        [(genCodes (lengthsBy leaves 18))[r.1]!, (r.2, extraOf r.1)]) :
      Fit fields ∧ ∀ pos, Finds (Brotli.readCode a : Reader Brotli.Error Brotli.Code) pos (fieldsBits fields) f := by
    obtain ⟨_, c, _, _, _, _, d1, d2, d3, d4⟩ := depths_code (most := 5) (size := 18) (by decide) h2 u1 (fun p hp => (u2 p hp).1) hd
    exact common _ false _ c (finds_codeLengthCode d3 d2 d1) (fun r hr => by obtain ⟨n, hn⟩ := inside r hr; exact d4 (r.1, n) hn) e
  rcases used with _ | ⟨⟨s, n⟩, _ | ⟨q, rest⟩⟩
  · simp [depths, treeOf, union, takeLeast] at h
  ·
    have hs : s < 18 := (u2 (s, n) (.head _)).1
    cases h
    refine common _ true (genCodes (List.replicate 18 0)) (.symbol s) (finds_codeLengthCode_one hs) (fun r hr => ?_) rfl
    obtain ⟨m, hm⟩ := inside r hr
    have e : r.1 = s := by simpa using congrArg Prod.fst (List.mem_singleton.1 hm)
    rw [e]
    have zero : ∀ s < 18, (genCodes (List.replicate 18 0))[s]! = (0, 0) := by decide +kernel
    unfold Sends
    rw [zero s hs]
    exact ⟨by decide, rfl⟩
  · obtain ⟨leaves, hd, e⟩ := Option.map_eq_some_iff.1 h
    exact several (by simp) hd e.symm

/-! ## Any code -/

/-- How many bits a symbol of an alphabet has in a simple code. -/
theorem lt_bits {size s : Nat} (h : s < size) : s < 2 ^ (if size ≤ 1 then 0 else Nat.log2 (size - 1) + 1) := by
  split
  · rw [Nat.pow_zero]; omega
  · exact Nat.lt_of_le_of_lt (by omega) Nat.lt_log2_self

/-- spec 062 FR17: what `BuildAndStoreHuffmanTree` writes is read as a code under which each symbol that comes up is the bits that it is sent as. -/
theorem codingOf_spec {counts : Array Nat} {size : Nat} (h1 : 1 ≤ size) {c : Coding} (h : codingOf counts size = some c) :
    Fit c.fields ∧ ∃ f : Full, (∀ pos, Finds (Brotli.readCode { size } : Reader Brotli.Error Brotli.Code) pos (fieldsBits c.fields) f) ∧
      ∀ s < size, counts[s]! ≠ 0 → Sends c.codes f s := by
  have ⟨u1, u2⟩ := usedOf_spec counts size
  have inside : ∀ s < size, counts[s]! ≠ 0 → ∃ n, (s, n) ∈ usedOf counts size := fun s hs h0 => ⟨_, mem_usedOf hs h0⟩
  have bitsEq : (if size ≤ 1 then 0 else Nat.log2 (size - 1) + 1) = (Brotli.Alphabet.mk size size).bits := rfl
  have bitsLt := fun s (hs : s < size) => lt_bits hs
  rw [bitsEq] at bitsLt
  have none (s : Nat) (hs : s < size) : Sends (.replicate size (0, 0)) (.symbol s) s := by
    unfold Sends
    rw [getElem!_pos (Array.replicate size (0, 0)) s (by simpa using hs), Array.getElem_replicate]
    exact ⟨by decide, rfl⟩
  unfold codingOf at h
  dsimp only at h
  rw [bitsEq] at h
  generalize usedOf counts size = used at h u1 u2 inside
  have fitOne (s : Nat) (hs : s < size) : Fit [(1, 4), (s, (Brotli.Alphabet.mk size size).bits)] := fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · decide
    · exact bitsLt s hs
  have several (h2 : 2 ≤ used.length) {leaves : List (Nat × Nat)} (hd : depths 15 used 32 1 = some leaves)
      (h : (if used.length ≤ 4 then
        some ({ codes := genCodes (lengthsBy leaves size), fields := [(1, 2), ((sortByLength ((lengthsBy leaves size).getD · 0) 4 (used.map (·.1))).length - 1, 2)] ++
          (sortByLength ((lengthsBy leaves size).getD · 0) 4 (used.map (·.1))).map (·, (Brotli.Alphabet.mk size size).bits) ++
          if (sortByLength ((lengthsBy leaves size).getD · 0) 4 (used.map (·.1))).length = 4 then
            [(if (lengthsBy leaves size).getD ((sortByLength ((lengthsBy leaves size).getD · 0) 4 (used.map (·.1))).headD 0) 0 = 1 then 1 else 0, 1)] else [] } : Coding)
        else (complexFields (lengthsBy leaves size)).map fun fields => { codes := genCodes (lengthsBy leaves size), fields }) = some c) :
      Fit c.fields ∧ ∃ f : Full, (∀ pos, Finds (Brotli.readCode { size } : Reader Brotli.Error Brotli.Code) pos (fieldsBits c.fields) f) ∧
        ∀ s < size, counts[s]! ≠ 0 → Sends c.codes f s := by
    obtain ⟨tree, f, rfl, t1, t2, t3, d1, d2, d3, d4⟩ := depths_code (most := 15) (size := size) (by decide) h2 u1 (fun p hp => (u2 p hp).1) hd
    have sends : ∀ s < size, counts[s]! ≠ 0 → Sends (genCodes (lengthsBy (tree.leaves 0) size)) f s := fun s hs h0 => by
      obtain ⟨n, hn⟩ := inside s hs h0; exact d4 _ hn
    have tl := t1.length_eq
    rw [List.length_map] at tl
    split at h
    · next h4 =>
      have same := simple_lengths (size := size) t1 t2 t3 (by omega) (by omega)
      dsimp only at same
      have hsort := (sortByLength_spec ((lengthsBy (tree.leaves 0) size).getD · 0) 4 (used.map (·.1)) (by rw [List.length_map]; exact h4)).1
      cases h
      generalize sortByLength ((lengthsBy (tree.leaves 0) size).getD · 0) 4 (used.map (·.1)) = sorted at same hsort ⊢
      have sl := hsort.length_eq
      rw [List.length_map] at sl
      have below : ∀ s ∈ sorted, s < size := fun s hs => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hsort.subset hs)
        exact (u2 p hp).1
      generalize hsel : (decide (sorted.length = 4) && decide ((lengthsBy (tree.leaves 0) size).getD (sorted.headD 0) 0 = 1)) = select at same
      have e : ([(1, 2), (sorted.length - 1, 2)] ++ sorted.map (·, (Brotli.Alphabet.mk size size).bits) ++
          if sorted.length = 4 then [(if (lengthsBy (tree.leaves 0) size).getD (sorted.headD 0) 0 = 1 then 1 else 0, 1)] else [] : List Field) =
          simpleFields (Brotli.Alphabet.mk size size).bits sorted select := by
        unfold simpleFields
        by_cases h4' : sorted.length = 4
        · rw [ite_eq_left h4', ite_eq_left h4', ← hsel]
          by_cases h1' : (lengthsBy (tree.leaves 0) size).getD (sorted.headD 0) 0 = 1
          · rw [ite_eq_left h1', decide_eq_true h4', decide_eq_true h1']; rfl
          · rw [ite_eq_right h1', decide_eq_true h4', decide_eq_false h1']; rfl
        · rw [ite_eq_right h4', ite_eq_right h4']
      dsimp only
      rw [e]
      refine ⟨?_, f, fun pos => ?_, sends⟩
      · unfold simpleFields
        rw [fit_append, fit_append]
        refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · decide
          · show sorted.length - 1 < 4; omega
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
          exact bitsLt s (below s hs)
        · split at hx
          · rw [List.mem_singleton] at hx; subst hx; cases select <;> decide
          · cases hx
      · refine finds_simple (Brotli.Alphabet.mk size size) (by omega) (by omega) (hsort.nodup_iff.2 u1) (fun s hs => ⟨below s hs, bitsLt s (below s hs)⟩) select ?_ ?_ pos
        · by_cases h4' : sorted.length = 4
          · exact .inl h4'
          · exact .inr (by rw [← hsel, decide_eq_false h4']; rfl)
        · rw [same]; exact d1
    · obtain ⟨fields, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      have ⟨c1, c2⟩ := finds_complex { size } d3 d2 d1 hc
      exact ⟨c1, f, c2, sends⟩
  rcases used with _ | ⟨⟨s, n⟩, _ | ⟨q, rest⟩⟩
  · cases h
    exact ⟨fitOne 0 h1, .symbol 0, finds_one_symbol _ h1 (bitsLt 0 h1), fun s hs h0 => by obtain ⟨n, hn⟩ := inside s hs h0; cases hn⟩
  · cases h
    have hs : s < size := (u2 (s, n) (.head _)).1
    refine ⟨fitOne s hs, .symbol s, finds_one_symbol _ hs (bitsLt s hs), fun t ht h0 => ?_⟩
    obtain ⟨m, hm⟩ := inside t ht h0
    have e : t = s := by simpa using congrArg Prod.fst (List.mem_singleton.1 hm)
    rw [e]
    exact none s hs
  · obtain ⟨leaves, hd, e⟩ := Option.bind_eq_some_iff.1 h
    exact several (by simp) hd e

end Compression.Encoders.Brotli
