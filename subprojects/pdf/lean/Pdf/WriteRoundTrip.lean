import Pdf.Reader
import Pdf.Write

/-!
# Round-trip theorems for PDF writing and parsing (ISO 32000-2, 7.2, 7.3, 7.9.2)

Proofs for `spec 070 FR1, FR2`:
- `Write.twoHexadecimal` and `Token.hexadecimal` (hexadecimal digits and strings)
- `Write.digits`, `Write.integer`, `Write.real?` and `Pdf.Number` (`natural`, `integer?`, `real?`,
  `objectNumber?`, `generationNumber?`, `Object.ofRegular?`)
- `Write.name?` and `Pdf.nameOf` / `Pdf.tokenAt`
- `Write.string` and `Pdf.literal` / `Pdf.tokenAt`
- `Write.text` and `Pdf.characters` (UTF-8 BOM, UTF-16BE BOM including surrogate pairs, and
  PDFDocEncoding plain branch — universally for every `String`)
- `Write.object?` and `Pdf.objects` / `Pdf.objectsAt` (all object kinds including nested arrays
  and duplicate-free, null-free dictionaries, both with and without references enabled)
-/

namespace Pdf.WriteRoundTrip

open Pdf

/-! ## 1. ByteArray and UInt8 helpers -/

private theorem u8_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.toNat_inj.mp h

private theorem u8_toUInt8_toNat (c : UInt8) : c.toNat.toUInt8 = c :=
  u8_eq (Nat.mod_eq_of_lt c.toNat_lt)

private theorem ba_size_mk (l : List UInt8) : ByteArray.size ⟨l.toArray⟩ = l.length :=
  List.size_toArray

private theorem ba_getElem?_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]? = a[i]? := by
  have hi : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem?_pos (a ++ b) i hi, getElem?_pos a i h, ByteArray.getElem_append_left h]

private theorem ba_getElem?_append_right {a b : ByteArray} {i : Nat} (h : a.size ≤ i) :
    (a ++ b)[i]? = b[i - a.size]? := by
  by_cases hb : i - a.size < b.size
  · have hi : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    rw [getElem?_pos (a ++ b) i hi, getElem?_pos b (i - a.size) hb, ByteArray.getElem_append_right h]
  · have hi : ¬(i < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    rw [getElem?_neg (a ++ b) i hi, getElem?_neg b (i - a.size) hb]

private theorem ba_of_list_nil : (⟨([] : List UInt8).toArray⟩ : ByteArray) = .empty := rfl

private theorem ba_of_list_append (a b : List UInt8) :
    (⟨(a ++ b).toArray⟩ : ByteArray) = ⟨a.toArray⟩ ++ ⟨b.toArray⟩ := by
  apply ByteArray.ext
  simp

private theorem ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) :=
  ByteArray.append_assoc

private theorem ba_append_empty (a : ByteArray) : a ++ .empty = a := ByteArray.append_empty

private theorem ba_empty_append (a : ByteArray) : .empty ++ a = a := ByteArray.empty_append

private theorem ba_list_getElem?_zero (c : UInt8) (rest : List UInt8) :
    (⟨(c :: rest).toArray⟩ : ByteArray)[0]? = some c := by
  rw [getElem?_pos _ 0 (by rw [ba_size_mk]; exact Nat.succ_pos _)]
  rfl

private theorem ba_list_getElem?_idx (l : List UInt8) (i : Nat) (h : i < l.length) :
    (⟨l.toArray⟩ : ByteArray)[i]? = some (l[i]'h) := by
  rw [getElem?_pos _ i (by rw [ba_size_mk]; exact h)]
  exact congrArg some (List.getElem_toArray h)

private theorem ba_data_length (a : ByteArray) : a.data.toList.length = a.size :=
  Array.length_toList

private theorem ba_toList_loop_eq (a : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop a i acc = acc.reverse ++ a.data.toList.drop i := by
  induction hn : a.size - i generalizing i acc with
  | zero =>
    unfold ByteArray.toList.loop
    rw [ite_eq_right (by omega : ¬(i < a.size))]
    rw [List.drop_eq_nil_of_le (by rw [ba_data_length]; omega), List.append_nil]
  | succ rem ih =>
    unfold ByteArray.toList.loop
    have hlt : i < a.size := by omega
    rw [ite_eq_left hlt]
    have hidx : i < a.data.toList.length := by rw [ba_data_length]; omega
    rw [ih (i + 1) (a.get! i :: acc) (by omega), List.reverse_cons, List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons hidx, List.singleton_append]
    congr 1
    show a.data[i]! = a.data.toList[i]
    rw [getElem!_pos a.data i hlt, Array.getElem_toList]

private theorem ba_of_list_toList (l : List UInt8) : (⟨l.toArray⟩ : ByteArray).toList = l := by
  show ByteArray.toList.loop ⟨l.toArray⟩ 0 [] = l
  rw [ba_toList_loop_eq]
  simp

private theorem ba_of_toList (a : ByteArray) : (⟨a.toList.toArray⟩ : ByteArray) = a := by
  apply ByteArray.ext
  show (ByteArray.toList.loop a 0 []).toArray = a.data
  rw [ba_toList_loop_eq]
  simp

private theorem ba_toList_length (a : ByteArray) : a.toList.length = a.size := by
  show (ByteArray.toList.loop a 0 []).length = a.size
  rw [ba_toList_loop_eq]
  simp

private theorem ba_extract_append_left (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract a.size (a ++ b).size).size = b.size
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i h1 h2
    change ((a ++ b).extract a.size (a ++ b).size)[i]'h1 = b[i]'h2
    rw [ByteArray.getElem_extract, ByteArray.getElem_append_right (by omega)]
    congr 1; omega

private theorem ba_getElem?_mid (pre : ByteArray) (mid : List UInt8) (suf : ByteArray) (i : Nat)
    (hi : i < mid.length) :
    (pre ++ ⟨mid.toArray⟩ ++ suf)[pre.size + i]? = some (mid[i]'hi) := by
  have h1 : pre.size + i < (pre ++ ⟨mid.toArray⟩).size := by
    rw [ByteArray.size_append, ba_size_mk mid]; omega
  rw [ba_getElem?_append_left h1, ba_getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ba_list_getElem?_idx mid i hi]

private theorem ba_getElem?_mid_zero (pre : ByteArray) (c : UInt8) (rest : List UInt8) (suf : ByteArray) :
    (pre ++ ⟨(c :: rest).toArray⟩ ++ suf)[pre.size]? = some c := by
  have h := ba_getElem?_mid pre (c :: rest) suf 0 (Nat.succ_pos _)
  rw [Nat.add_zero] at h
  exact h

private theorem ba_push_mid (pre : ByteArray) (c : UInt8) (rest : List UInt8) (suf : ByteArray) :
    pre ++ ⟨(c :: rest).toArray⟩ ++ suf = pre.push c ++ ⟨rest.toArray⟩ ++ suf := by
  apply ByteArray.ext
  apply Array.toList_inj.1
  simp [ByteArray.push]

private theorem ba_mid_after (pre : ByteArray) (mid : List UInt8) (suf : ByteArray) (k : Nat) :
    (pre ++ ⟨mid.toArray⟩ ++ suf)[pre.size + mid.length + k]? = suf[k]? := by
  have hsz : (pre ++ ⟨mid.toArray⟩).size = pre.size + mid.length := by
    rw [ByteArray.size_append, ba_size_mk mid]
  rw [ba_getElem?_append_right (by rw [hsz]; omega),
      show pre.size + mid.length + k - (pre ++ ⟨mid.toArray⟩).size = k by rw [hsz]; omega]

private theorem ba_mid_end (pre : ByteArray) (mid : List UInt8) (suf : ByteArray) :
    (pre ++ ⟨mid.toArray⟩ ++ suf)[pre.size + mid.length]? = suf[0]? := by
  have h := ba_mid_after pre mid suf 0
  rw [Nat.add_zero] at h
  exact h

private theorem ba_size_mid (pre : ByteArray) (mid : List UInt8) (suf : ByteArray) :
    (pre ++ ⟨mid.toArray⟩ ++ suf).size = pre.size + mid.length + suf.size := by
  rw [ByteArray.size_append, ByteArray.size_append, ba_size_mk mid]

private theorem ba_eq_of_list_eq {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [← ba_of_toList a, ← ba_of_toList b, h]

private theorem nodup_reverse_of {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    simp only [List.nodup_cons] at h
    rw [List.reverse_cons]
    have hmem : ∀ x ∈ rest.reverse, x ≠ a := fun x hx e => h.1 (e ▸ List.mem_reverse.mp hx)
    have hpair : List.Pairwise (· ≠ ·) (rest.reverse ++ [a]) := by
      rw [List.pairwise_append]
      exact ⟨ih h.2, List.pairwise_singleton _ _, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]; exact hmem x hx⟩
    exact hpair

/-! ## 2. Character classification helpers -/

private theorem isWhite_eq_of (c : UInt8) : isWhite c = (Class.of false c.toNat == .whiteSpace) := by
  unfold isWhite Class.inFile Class.all
  rw [getElem!_pos _ c.toNat (by rw [Array.size_ofFn]; exact c.toNat_lt), Array.getElem_ofFn]

private theorem isRegular_eq_of (c : UInt8) : isRegular c = (Class.of false c.toNat == .regular) := by
  unfold isRegular Class.inFile Class.all
  rw [getElem!_pos _ c.toNat (by rw [Array.size_ofFn]; exact c.toNat_lt), Array.getElem_ofFn]

private theorem isRegular_eq_inFile (c : UInt8) : (Class.inFile[c.toNat]! == .regular) = isRegular c := by
  unfold isRegular
  rfl

private theorem isWhite_false_of_isRegular {c : UInt8} (h : isRegular c = true) :
    isWhite c = false := by
  rw [isRegular_eq_of] at h
  rw [isWhite_eq_of]
  have hcls : Class.of false c.toNat = .regular := beq_iff_eq.mp h
  rw [hcls]; rfl

private theorem isRegular_space : isRegular ' '.toUInt8 = false := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isWhite_space : isWhite ' '.toUInt8 = true := by
  rw [isWhite_eq_of]; decide +kernel

private theorem isRegular_hash : isRegular '#'.toUInt8 = true := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_minus : isRegular '-'.toUInt8 = true := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_point : isRegular '.'.toUInt8 = true := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_slash : isRegular '/'.toUInt8 = false := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_lparen : isRegular '('.toUInt8 = false := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_lbracket : isRegular '['.toUInt8 = false := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_rbracket : isRegular ']'.toUInt8 = false := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_langle : isRegular '<'.toUInt8 = false := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_rangle : isRegular '>'.toUInt8 = false := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_percent : isRegular '%'.toUInt8 = false := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_n : isRegular 'n'.toUInt8 = true := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_t : isRegular 't'.toUInt8 = true := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_f : isRegular 'f'.toUInt8 = true := by
  rw [isRegular_eq_of]; decide +kernel

private theorem isRegular_of_digit {c : UInt8} (h : isDigit c = true) : isRegular c = true := by
  rw [isRegular_eq_of]
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  have h0 : '0'.toUInt8.toNat = 48 := rfl
  have h9 : '9'.toUInt8.toNat = 57 := rfl
  have hcheck : ∀ n < 58, 48 ≤ n → (Class.of false n == .regular) = true := by decide +kernel
  exact hcheck c.toNat (by omega) (by omega)

private theorem isRegular_ascii_word (l : List UInt8)
    (h : ∀ c ∈ l, (Class.of false c.toNat == .regular) = true) :
    ∀ c ∈ l, isRegular c = true := by
  intro c hc; rw [isRegular_eq_of]; exact h c hc

private theorem isRegular_null_bytes : ∀ c ∈ Write.ascii "null", isRegular c = true :=
  isRegular_ascii_word _ (by decide +kernel)

private theorem isRegular_true_bytes : ∀ c ∈ Write.ascii "true", isRegular c = true :=
  isRegular_ascii_word _ (by decide +kernel)

private theorem isRegular_false_bytes : ∀ c ∈ Write.ascii "false", isRegular c = true :=
  isRegular_ascii_word _ (by decide +kernel)

private theorem isRegular_R_bytes : ∀ c ∈ ['R'.toUInt8], isRegular c = true :=
  isRegular_ascii_word _ (by decide +kernel)

private theorem isRegular_ne_special {c : UInt8} (h : isRegular c = true) :
    c ≠ ' '.toUInt8 ∧ c ≠ '/'.toUInt8 ∧ c ≠ '('.toUInt8 ∧ c ≠ '['.toUInt8 ∧
    c ≠ ']'.toUInt8 ∧ c ≠ '<'.toUInt8 ∧ c ≠ '>'.toUInt8 ∧ c ≠ '%'.toUInt8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; subst e; rw [isRegular_space] at h; contradiction
  · intro e; subst e; rw [isRegular_slash] at h; contradiction
  · intro e; subst e; rw [isRegular_lparen] at h; contradiction
  · intro e; subst e; rw [isRegular_lbracket] at h; contradiction
  · intro e; subst e; rw [isRegular_rbracket] at h; contradiction
  · intro e; subst e; rw [isRegular_langle] at h; contradiction
  · intro e; subst e; rw [isRegular_rangle] at h; contradiction
  · intro e; subst e; rw [isRegular_percent] at h; contradiction

private theorem isWhite_false_ne_percent_of_delim {c : UInt8}
    (h : c = '/'.toUInt8 ∨ c = '('.toUInt8 ∨ c = '['.toUInt8 ∨ c = ']'.toUInt8 ∨
         c = '<'.toUInt8 ∨ c = '>'.toUInt8) :
    isWhite c = false ∧ c ≠ '%'.toUInt8 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by rw [isWhite_eq_of]; decide +kernel, by decide⟩

private theorem escapes_special :
    escapes.lookup '('.toUInt8 = some '('.toUInt8 ∧
    escapes.lookup ')'.toUInt8 = some ')'.toUInt8 ∧
    escapes.lookup '\\'.toUInt8 = some '\\'.toUInt8 := by
  decide +kernel

/-! ## 3. Scanning helpers (`skip`, `regular`) -/

private theorem regular_step_some (bytes : ByteArray) (fuel pos : Nat) (acc : List UInt8) (c : UInt8)
    (hget : bytes[pos]? = some c) :
    regular bytes Class.inFile (fuel + 1) pos acc =
      if isRegular c = true then regular bytes Class.inFile fuel (pos + 1) (c :: acc)
      else (acc.reverse, pos) := by
  rw [regular, hget]
  dsimp only
  rw [isRegular_eq_inFile]

private theorem regular_step_none (bytes : ByteArray) (fuel pos : Nat) (acc : List UInt8)
    (hget : bytes[pos]? = none) :
    regular bytes Class.inFile (fuel + 1) pos acc = (acc.reverse, pos) := by
  rw [regular, hget]

private theorem regular_run (chars : List UInt8) (pre suf : ByteArray) (acc : List UInt8) (fuel : Nat)
    (hreg : ∀ c ∈ chars, isRegular c = true)
    (hf : chars.length ≤ fuel) :
    regular (pre ++ ⟨chars.toArray⟩ ++ suf) Class.inFile fuel pre.size acc =
      regular (pre ++ ⟨chars.toArray⟩ ++ suf) Class.inFile (fuel - chars.length)
        (pre.size + chars.length) (chars.reverse ++ acc) := by
  induction chars generalizing pre acc fuel with
  | nil => simp
  | cons c rest ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hc : isRegular c = true := hreg c (by simp)
      rw [regular_step_some _ fuel pre.size acc c (ba_getElem?_mid_zero pre c rest suf), hc]
      simp only [↓reduceIte]
      rw [ba_push_mid]
      have hrec := ih (pre.push c) (c :: acc) fuel (fun x hx => hreg x (by simp [hx])) (by simp at hf; omega)
      rw [ByteArray.size_push] at hrec
      rw [hrec]
      rw [show fuel - rest.length = fuel + 1 - (c :: rest).length by simp [List.length_cons],
          show pre.size + 1 + rest.length = pre.size + (c :: rest).length by simp [List.length_cons]; omega,
          show rest.reverse ++ c :: acc = (c :: rest).reverse ++ acc by simp [List.reverse_cons, List.append_assoc]]

private theorem regular_stop (bytes : ByteArray) (pos fuel : Nat) (acc : List UInt8)
    (hstop : match bytes[pos]? with | none => True | some c => isRegular c = false) :
    regular bytes Class.inFile fuel pos acc = (acc.reverse, pos) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    cases h : bytes[pos]? with
    | none => exact regular_step_none bytes fuel pos acc h
    | some c =>
      rw [h] at hstop
      rw [regular_step_some bytes fuel pos acc c h, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]

private theorem regular_exact (chars : List UInt8) (pre suf : ByteArray) (fuel : Nat)
    (hreg : ∀ c ∈ chars, isRegular c = true)
    (hf : chars.length ≤ fuel)
    (hstop : match suf[0]? with | none => True | some c => isRegular c = false) :
    regular (pre ++ ⟨chars.toArray⟩ ++ suf) Class.inFile fuel pre.size [] =
      (chars, pre.size + chars.length) := by
  rw [regular_run chars pre suf [] fuel hreg hf, List.append_nil]
  have hstop' : match (pre ++ ⟨chars.toArray⟩ ++ suf)[pre.size + chars.length]? with
      | none => True | some c => isRegular c = false := by
    rw [ba_mid_end]; exact hstop
  rw [regular_stop _ _ _ _ hstop', List.reverse_reverse]

private theorem skip_stop (bytes : ByteArray) (pos fuel : Nat) (hf : 0 < fuel)
    (hstop : match bytes[pos]? with | none => True | some c => isWhite c = false ∧ c ≠ '%'.toUInt8) :
    skip bytes fuel pos = pos := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [skip]
    cases h : bytes[pos]? with
    | none => rfl
    | some c =>
      rw [h] at hstop
      simp only [hstop.1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hstop.2]

private theorem skip_space_stop (bytes : ByteArray) (pos fuel : Nat) (hf : 1 < fuel)
    (hspace : bytes[pos]? = some ' '.toUInt8)
    (hstop : match bytes[pos + 1]? with | none => True | some c => isWhite c = false ∧ c ≠ '%'.toUInt8) :
    skip bytes fuel pos = pos + 1 := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [skip, hspace]
    simp only [isWhite_space, ↓reduceIte]
    exact skip_stop bytes (pos + 1) fuel (by omega) hstop

private theorem regular_prefix_of_cons (bytes : ByteArray) (fuel pos : Nat) (acc : List UInt8) :
    acc.reverse <+: (regular bytes Class.inFile fuel pos acc).1 := by
  induction fuel generalizing pos acc with
  | zero => exact List.prefix_refl _
  | succ fuel ih =>
    cases h : bytes[pos]? with
    | none =>
      rw [regular_step_none bytes fuel pos acc h]
      exact List.prefix_refl _
    | some d =>
      rw [regular_step_some bytes fuel pos acc d h]
      by_cases hreg : isRegular d = true
      · rw [ite_eq_left hreg]
        have h1 : acc.reverse <+: (d :: acc).reverse := by
          rw [List.reverse_cons]; exact List.prefix_append _ _
        exact h1.trans (ih (pos + 1) (d :: acc))
      · rw [ite_eq_right hreg]
        exact List.prefix_refl _

/-! ## 4. Hexadecimal digits and strings (`Write.twoHexadecimal` & `Token.hexadecimal`) -/

private def hexDigitByte (n : Nat) : UInt8 :=
  (if n < 10 then '0'.toNat + n else 'A'.toNat + n - 10).toUInt8

private theorem hexDigitByte_props (n : Nat) (hn : n < 16) :
    hexadecimalDigit? (hexDigitByte n) = some n ∧
    isRegular (hexDigitByte n) = true ∧
    isWhite (hexDigitByte n) = false ∧
    (hexDigitByte n == '>'.toUInt8) = false := by
  rw [isRegular_eq_of, isWhite_eq_of]
  revert n hn
  decide +kernel

/-- spec 070 FR1, FR2: `Write.twoHexadecimal` produces two hex digits that decode back to the byte. -/
theorem twoHexadecimal_decode (c : UInt8) :
    ∃ a b, Write.twoHexadecimal c = [a, b] ∧
      hexadecimalDigit? a = some (c.toNat / 16) ∧
      hexadecimalDigit? b = some (c.toNat % 16) ∧
      (16 * (c.toNat / 16) + c.toNat % 16).toUInt8 = c := by
  refine ⟨hexDigitByte (c.toNat / 16), hexDigitByte (c.toNat % 16), rfl, ?_, ?_, ?_⟩
  · exact (hexDigitByte_props _ (by have := c.toNat_lt; omega)).1
  · exact (hexDigitByte_props _ (Nat.mod_lt _ (by decide))).1
  · rw [show 16 * (c.toNat / 16) + c.toNat % 16 = c.toNat by omega]
    exact u8_toUInt8_toNat c

/-- spec 070 FR1, FR2: both bytes emitted by `Write.twoHexadecimal` are regular PDF characters. -/
theorem twoHexadecimal_isRegular (c : UInt8) :
    ∀ b ∈ Write.twoHexadecimal c, isRegular b = true := by
  intro b hb
  change b ∈ [hexDigitByte (c.toNat / 16), hexDigitByte (c.toNat % 16)] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (hexDigitByte_props _ (by have := c.toNat_lt; omega)).2.1
  · exact (hexDigitByte_props _ (Nat.mod_lt _ (by decide))).2.1

private theorem hexadecimal_twoHex_go (l : List UInt8) (pre suf out : ByteArray) (fuel : Nat)
    (hf : 2 * l.length < fuel) :
    hexadecimal (pre ++ ⟨(l.flatMap Write.twoHexadecimal).toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ suf))
      fuel pre.size none out =
    .ok (out ++ ⟨l.toArray⟩, pre.size + 2 * l.length + 1) := by
  induction l generalizing pre out fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.flatMap_nil, ba_of_list_nil, ba_append_empty, List.length_nil, Nat.mul_zero, Nat.add_zero]
      have hgt : (pre ++ (⟨#['>'.toUInt8]⟩ ++ suf))[pre.size]? = some '>'.toUInt8 := by
        rw [ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self, ba_getElem?_append_left (by decide)]
        rfl
      rw [hexadecimal, hgt]; simp
  | cons c rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases fuel with
      | zero => simp at hf
      | succ fuel =>
        obtain ⟨d1, d2, hd, hdec1, hdec2, hbyte⟩ := twoHexadecimal_decode c
        have hreg1 := twoHexadecimal_isRegular c d1 (by rw [hd]; simp)
        have hreg2 := twoHexadecimal_isRegular c d2 (by rw [hd]; simp)
        have hne1 : (d1 == '>'.toUInt8) = false := beq_false_of_ne (isRegular_ne_special hreg1).2.2.2.2.2.2.1
        have hne2 : (d2 == '>'.toUInt8) = false := beq_false_of_ne (isRegular_ne_special hreg2).2.2.2.2.2.2.1
        have hw1 := isWhite_false_of_isRegular hreg1
        have hw2 := isWhite_false_of_isRegular hreg2
        let tail := rest.flatMap Write.twoHexadecimal
        let enc := pre ++ ⟨(d1 :: d2 :: tail).toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ suf)
        have heq_enc : pre ++ ⟨((c :: rest).flatMap Write.twoHexadecimal).toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ suf) = enc := by
          simp [List.flatMap_cons, hd, enc, tail]
        have h1 : enc[pre.size]? = some d1 :=
          ba_getElem?_mid_zero pre d1 (d2 :: tail) (⟨#['>'.toUInt8]⟩ ++ suf)
        have h2 : enc[pre.size + 1]? = some d2 :=
          ba_getElem?_mid pre (d1 :: d2 :: tail) (⟨#['>'.toUInt8]⟩ ++ suf) 1 (by simp)
        have hrew : enc = (pre.push d1).push d2 ++ ⟨tail.toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ suf) := by
          dsimp [enc]; apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]
        have hsz : ((pre.push d1).push d2).size = pre.size + 2 := by
          rw [ByteArray.size_push, ByteArray.size_push]
        rw [heq_enc, hexadecimal, h1]
        simp only [hne1, Bool.false_eq_true, ↓reduceIte, hw1, hdec1]
        rw [hexadecimal, h2]
        simp only [hne2, Bool.false_eq_true, ↓reduceIte, hw2, hdec2, hbyte]
        rw [hrew, show pre.size + 1 + 1 = ((pre.push d1).push d2).size from hsz.symm]
        have hrec := ih ((pre.push d1).push d2) (out.push c) fuel (by simp [List.length_cons] at hf; omega)
        rw [hrec, hsz]
        refine congrArg Except.ok (Prod.ext ?_ ?_)
        · apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]
        · simp [List.length_cons]; omega

private theorem twoHexadecimal_flatMap_length (l : List UInt8) :
    (l.flatMap Write.twoHexadecimal).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨d1, d2, hd, _⟩ := twoHexadecimal_decode c
    simp [List.flatMap_cons, hd, ih]; omega

/-- spec 070 FR1, FR2: `hexadecimal` decodes `Write.twoHexadecimal`-encoded bytes back to the original `ByteArray`. -/
theorem hexadecimal_write_twoHexadecimal (bytes : ByteArray) :
    let body := bytes.toList.flatMap Write.twoHexadecimal
    let encoded : ByteArray := ⟨(body ++ ['>'.toUInt8]).toArray⟩
    hexadecimal encoded encoded.size 0 none .empty = .ok (bytes, body.length + 1) := by
  intro body encoded
  have hlen : body.length = 2 * bytes.size := by
    show (bytes.toList.flatMap Write.twoHexadecimal).length = 2 * bytes.size
    rw [twoHexadecimal_flatMap_length, ba_toList_length]
  have henc : encoded = .empty ++ ⟨body.toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ .empty) := by
    dsimp [encoded]; rw [ba_empty_append, ba_append_empty, ba_of_list_append]
  have hsz : encoded.size = 2 * bytes.size + 1 := by
    dsimp [encoded]; rw [ba_size_mk, List.length_append]
    change body.length + 1 = 2 * bytes.size + 1
    omega
  rw [hsz, henc]
  have h := hexadecimal_twoHex_go bytes.toList .empty .empty .empty (2 * bytes.size + 1) (by rw [ba_toList_length]; omega)
  rw [ByteArray.size_empty, Nat.zero_add, ba_empty_append, ba_of_toList, ba_toList_length] at h
  rw [show body.length = 2 * bytes.size from hlen]
  exact h

/-- spec 070 FR1, FR2: `tokenAt` round-trips a hexadecimal string encoded with `Write.twoHexadecimal`. -/
theorem tokenAt_hex_string (bytes : ByteArray) :
    let encoded : ByteArray := ⟨('<'.toUInt8 :: bytes.toList.flatMap Write.twoHexadecimal ++ ['>'.toUInt8]).toArray⟩
    tokenAt encoded 0 = .ok (.string bytes, encoded.size) := by
  intro encoded
  let body := bytes.toList.flatMap Write.twoHexadecimal
  have hlen : body.length = 2 * bytes.size := by
    show (bytes.toList.flatMap Write.twoHexadecimal).length = 2 * bytes.size
    rw [twoHexadecimal_flatMap_length, ba_toList_length]
  have hsz : encoded.size = 2 * bytes.size + 2 := by
    dsimp [encoded]; rw [ba_size_mk, List.length_cons, List.length_append]
    change body.length + 1 + 1 = 2 * bytes.size + 2
    omega
  have h0 : encoded[0]? = some '<'.toUInt8 := by
    dsimp [encoded]; exact ba_list_getElem?_zero _ _
  have h1 : encoded[1]? ≠ some '<'.toUInt8 := by
    cases hb : bytes.toList with
    | nil =>
      have : encoded[1]? = some '>'.toUInt8 := by
        dsimp [encoded]; simp [hb]
        exact ba_list_getElem?_idx _ 1 (by decide)
      rw [this]; decide
    | cons c rest =>
      obtain ⟨d1, d2, hd, _⟩ := twoHexadecimal_decode c
      have hreg1 := twoHexadecimal_isRegular c d1 (by rw [hd]; simp)
      have hne := (isRegular_ne_special hreg1).2.2.2.2.2.1
      have : encoded[1]? = some d1 := by
        dsimp [encoded]; simp [hb, List.flatMap_cons, hd]
        exact ba_list_getElem?_idx _ 1 (by simp)
      rw [this]; intro h; exact hne (Option.some.inj h)
  have hrew : encoded = ⟨#['<'.toUInt8]⟩ ++ ⟨body.toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ .empty) := by
    dsimp [encoded]; rw [ba_append_empty]; apply ByteArray.ext; apply Array.toList_inj.1; simp [body]
  have hhex := hexadecimal_twoHex_go bytes.toList ⟨#['<'.toUInt8]⟩ .empty .empty (2 * bytes.size + 2)
    (by rw [ba_toList_length]; omega)
  rw [show (⟨#['<'.toUInt8]⟩ : ByteArray).size = 1 from rfl, ba_empty_append, ba_of_toList, ba_toList_length] at hhex
  rw [tokenAt, h0]
  simp only [isRegular_langle, Bool.false_eq_true, ↓reduceIte,
    show ('<'.toUInt8 == '/'.toUInt8) = false by decide,
    show ('<'.toUInt8 == '('.toUInt8) = false by decide,
    show ('<'.toUInt8 == '['.toUInt8) = false by decide,
    show ('<'.toUInt8 == ']'.toUInt8) = false by decide,
    beq_self_eq_true, h1, hsz]
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [hrew, hhex]
  dsimp only
  rw [show 1 + 2 * bytes.size + 1 = 2 * bytes.size + 2 by omega]

/-! ## 5. Digits and numbers (`Write.digits`, `Write.integer`, `Write.real?`, `Pdf.Number`) -/

private theorem digitChar_toNat_props (d : Nat) (hd : d < 10) :
    let c := (Nat.digitChar d).toNat.toUInt8
    isDigit c = true ∧ c.toNat - '0'.toNat = d := by
  revert d hd
  decide +kernel

private theorem foldl_replicate_zero (k m : Nat) :
    (List.replicate m '0'.toUInt8).foldl (fun v c => 10 * v + (c.toNat - '0'.toNat)) k =
      k * 10 ^ m := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons, show ('0'.toUInt8.toNat - '0'.toNat) = 0 by decide,
        Nat.add_zero, ih, Nat.pow_succ]
    calc (10 * k) * 10 ^ m = k * (10 * 10 ^ m) := by rw [Nat.mul_comm 10 k, Nat.mul_assoc]
      _ = k * (10 ^ m * 10) := by rw [Nat.mul_comm 10 (10 ^ m)]

private theorem toDigitsCore_all_isDigit (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, isDigit c.toNat.toUInt8 = true) :
    ∀ c ∈ (Nat.toDigitsCore 10 fuel n acc).map (fun ch => ch.toNat.toUInt8), isDigit c = true := by
  induction fuel generalizing n acc with
  | zero =>
    rw [Nat.toDigitsCore.eq_1]
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨ch, hch, rfl⟩ := hc
    exact hacc ch hch
  | succ fuel ih =>
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    have hd : isDigit (Nat.digitChar (n % 10)).toNat.toUInt8 = true :=
      (digitChar_toNat_props (n % 10) (Nat.mod_lt _ (by decide))).1
    have hacc' : ∀ c ∈ Nat.digitChar (n % 10) :: acc, isDigit c.toNat.toUInt8 = true := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hd
      · exact hacc c hc'
    split
    · intro c hc
      rw [List.mem_map] at hc
      obtain ⟨ch, hch, rfl⟩ := hc
      exact hacc' ch hch
    · exact ih (n / 10) (Nat.digitChar (n % 10) :: acc) hacc'

private theorem toDigitsCore_nonempty (fuel n : Nat) (acc : List Char) :
    fuel ≠ 0 ∨ acc ≠ [] → Nat.toDigitsCore 10 fuel n acc ≠ [] := by
  induction fuel generalizing n acc with
  | zero =>
    intro h
    rw [Nat.toDigitsCore.eq_1]
    rcases h with h | h
    · exact absurd rfl h
    · exact h
  | succ fuel ih =>
    intro _
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · exact List.cons_ne_nil _ _
    · exact ih (n / 10) _ (Or.inr (List.cons_ne_nil _ _))

private theorem toDigitsCore_foldl (fuel n : Nat) (acc : List Char) (hf : n < fuel) :
    ((Nat.toDigitsCore 10 fuel n acc).map (fun c => c.toNat.toUInt8)).foldl
      (fun v c => 10 * v + (c.toNat - '0'.toNat)) 0 =
    (acc.map (fun c => c.toNat.toUInt8)).foldl
      (fun v c => 10 * v + (c.toNat - '0'.toNat)) n := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.toDigitsCore.eq_2]
    have hval := (digitChar_toNat_props (n % 10) (Nat.mod_lt _ (by decide))).2
    dsimp only
    split
    · next hq =>
      simp only [List.map_cons, List.foldl_cons, Nat.mul_zero, Nat.zero_add, hval]
      have : n = n % 10 := by omega
      rw [← this]
    · next hq =>
      have hlt : n / 10 < fuel := by omega
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: acc) hlt]
      simp only [List.map_cons, List.foldl_cons, hval]
      rw [show 10 * (n / 10) + n % 10 = n by omega]

private theorem toDigitsCore_head_ne_zero (fuel n : Nat) (acc : List Char) (hn : n ≠ 0) (hf : n < fuel) :
    ∃ d rest, Nat.toDigitsCore 10 fuel n acc = d :: rest ∧ d.toNat.toUInt8 ≠ '0'.toUInt8 := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · next hq =>
      have hmod : n % 10 ≠ 0 := by omega
      have hlt10 : n % 10 < 10 := Nat.mod_lt _ (by decide)
      refine ⟨Nat.digitChar (n % 10), acc, rfl, ?_⟩
      intro heq
      have hsub := congrArg (fun c : UInt8 => c.toNat - '0'.toNat) heq
      rw [(digitChar_toNat_props (n % 10) hlt10).2] at hsub
      exact hmod (by
        have hzero : ('0'.toUInt8.toNat - '0'.toNat) = 0 := by decide
        rw [hzero] at hsub; exact hsub)
    · next hq =>
      exact ih (n / 10) _ (by omega) (by omega)

private theorem toDigitsCore_length_le (fuel n k : Nat) (acc : List Char)
    (hk : n < 10 ^ k) (hpos : 0 < k) :
    (Nat.toDigitsCore 10 fuel n acc).length ≤ acc.length + k := by
  induction fuel generalizing n k acc with
  | zero =>
    rw [Nat.toDigitsCore.eq_1]; omega
  | succ fuel ih =>
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · simp; omega
    · next hq =>
      match k with
      | 0 => omega
      | 1 => simp at hk; omega
      | k + 2 =>
        have hlt : n / 10 < 10 ^ (k + 1) := by
          have : 10 ^ (k + 2) = 10 ^ (k + 1) * 10 := Nat.pow_succ 10 (k + 1)
          omega
        have hrec := ih (n / 10) (k + 1) (Nat.digitChar (n % 10) :: acc) hlt (Nat.succ_pos _)
        simp only [List.length_cons] at hrec
        omega

/-- spec 070 FR1, FR2: `Write.digits` is always nonempty. -/
theorem digits_nonempty (n atLeast : Nat) : Write.digits n atLeast ≠ [] := by
  unfold Write.digits Nat.toDigits
  intro h
  have := List.append_eq_nil_iff.mp h
  have hne := toDigitsCore_nonempty (n + 1) n [] (Or.inl (Nat.succ_ne_zero _))
  exact hne (List.map_eq_nil_iff.mp this.2)

/-- spec 070 FR1, FR2: every byte of `Write.digits` is an ASCII decimal digit. -/
theorem digits_all_isDigit (n atLeast : Nat) : ∀ c ∈ Write.digits n atLeast, isDigit c = true := by
  unfold Write.digits Nat.toDigits
  intro c hc
  rcases List.mem_append.mp hc with hrep | hdig
  · rw [List.mem_replicate] at hrep; rw [hrep.2]; decide
  · exact toDigitsCore_all_isDigit (n + 1) n [] (by simp) c hdig

/-- spec 070 FR1, FR2: every byte of `Write.digits` is a regular PDF character. -/
theorem digits_all_isRegular (n atLeast : Nat) : ∀ c ∈ Write.digits n atLeast, isRegular c = true :=
  fun _ hc => isRegular_of_digit (digits_all_isDigit n atLeast _ hc)

/-- spec 070 FR1, FR2: `Write.digits n k` has exact length `k` whenever `n < 10 ^ k` and `0 < k`. -/
theorem digits_length_of_lt (n k : Nat) (hn : n < 10 ^ k) (hk : 0 < k) :
    (Write.digits n k).length = k := by
  unfold Write.digits Nat.toDigits
  have hle : (Nat.toDigitsCore 10 (n + 1) n []).length ≤ k := by
    simpa using toDigitsCore_length_le (n + 1) n k [] hn hk
  simp [List.length_append, List.length_replicate, List.length_map]
  omega

/-- spec 070 FR1, FR2: `Pdf.natural` inverts `Write.digits` for every natural number and padding width. -/
theorem natural_digits (n atLeast : Nat) : natural (Write.digits n atLeast) = n := by
  unfold Write.digits natural Nat.toDigits
  rw [List.foldl_append, foldl_replicate_zero, Nat.zero_mul]
  exact toDigitsCore_foldl (n + 1) n [] (Nat.lt_succ_self n)

/-- spec 070 FR1, FR2: `Write.digits n 1` starts with a non-zero digit when `n ≠ 0`. -/
theorem digits_head_ne_zero (n : Nat) (hn : n ≠ 0) :
    ∃ d rest, Write.digits n 1 = d :: rest ∧ isDigit d = true ∧ d ≠ '0'.toUInt8 ∧
      ∀ c ∈ rest, isDigit c = true := by
  obtain ⟨ch, chars, hcore, hne⟩ := toDigitsCore_head_ne_zero (n + 1) n [] hn (Nat.lt_succ_self n)
  have hlen : 1 - ((Nat.toDigitsCore 10 (n + 1) n []).map (fun c => c.toNat.toUInt8)).length = 0 := by
    rw [hcore]; simp
  have hdig : Write.digits n 1 = ch.toNat.toUInt8 :: chars.map (fun c => c.toNat.toUInt8) := by
    unfold Write.digits Nat.toDigits
    dsimp only
    rw [hlen, List.replicate_zero, List.nil_append, hcore]; rfl
  have hall := digits_all_isDigit n 1
  rw [hdig] at hall
  exact ⟨ch.toNat.toUInt8, chars.map (fun c => c.toNat.toUInt8), hdig, hall _ (by simp), hne,
    fun c hc => hall c (by simp [hc])⟩

/-- spec 070 FR1, FR2: `Write.integer` produces only regular PDF characters. -/
theorem integer_all_isRegular (n : Int) : ∀ c ∈ Write.integer n, isRegular c = true := by
  unfold Write.integer
  intro c hc
  rcases List.mem_append.mp hc with hsign | hdig
  · split at hsign
    · simp only [List.mem_singleton] at hsign; rw [hsign]; exact isRegular_minus
    · simp at hsign
  · exact digits_all_isRegular n.natAbs 1 c hdig

/-- spec 070 FR1, FR2: `Write.integer` is always nonempty. -/
theorem integer_nonempty (n : Int) : Write.integer n ≠ [] := by
  unfold Write.integer
  intro h
  exact digits_nonempty n.natAbs 1 (List.append_eq_nil_iff.mp h).2

/-- spec 070 FR1, FR2: `Pdf.integer?` inverts `Write.integer` for every `n : Int`. -/
theorem integer?_integer (n : Int) : integer? (Write.integer n) = some n := by
  have hne : Write.digits n.natAbs 1 ≠ [] := digits_nonempty n.natAbs 1
  have hall : (Write.digits n.natAbs 1).all isDigit = true :=
    List.all_eq_true.mpr (digits_all_isDigit n.natAbs 1)
  have hnat : natural (Write.digits n.natAbs 1) = n.natAbs := natural_digits n.natAbs 1
  have hne_b : (!(Write.digits n.natAbs 1).isEmpty) = true := by
    cases hd : Write.digits n.natAbs 1 with
    | nil => exact absurd hd hne
    | cons _ _ => rfl
  unfold integer? Write.integer
  by_cases hneg : n < 0
  · simp only [hneg, ↓reduceIte, List.singleton_append, signed, beq_self_eq_true, hne_b, hall,
      Bool.and_self, hnat]
    congr 1; omega
  · simp only [hneg, ↓reduceIte, List.nil_append]
    obtain ⟨d, rest, hd⟩ := List.exists_cons_of_ne_nil hne
    have hns := no_sign (digits_all_isDigit n.natAbs 1 d (by rw [hd]; simp))
    have hs : signed (Write.digits n.natAbs 1) = (false, Write.digits n.natAbs 1) := by
      rw [hd]; simp [signed, hns.1, hns.2]
    rw [hs]; simp only [hne_b, hall, Bool.and_self, ↓reduceIte, Bool.false_eq_true, hnat]
    congr 1; omega

/-- spec 070 FR1, FR2: `Pdf.objectNumber?` inverts `Write.digits` for every nonzero `n : Nat`. -/
theorem objectNumber?_digits (n : Nat) (hn : n ≠ 0) : objectNumber? (Write.digits n 1) = some n := by
  obtain ⟨d, rest, hd, hd_dig, hd_ne, hrest⟩ := digits_head_ne_zero n hn
  have hnat := natural_digits n 1
  rw [hd] at hnat ⊢
  unfold objectNumber?
  dsimp only
  have hcond : (d != '0'.toUInt8 && isDigit d && rest.all isDigit) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨hd_ne, hd_dig⟩, List.all_eq_true.mpr hrest⟩
  rw [ite_eq_left hcond, hnat]

/-- spec 070 FR1, FR2: `Pdf.generationNumber?` inverts `Write.digits` for every `n : Nat`. -/
theorem generationNumber?_digits (n : Nat) : generationNumber? (Write.digits n 1) = some n := by
  unfold generationNumber?
  by_cases h0 : n = 0
  · subst h0; decide +kernel
  · have hne : (Write.digits n 1 == ['0'.toUInt8]) = false := by
      obtain ⟨d, rest, hd, _, hd_ne, _⟩ := digits_head_ne_zero n h0
      rw [hd]; exact beq_false_of_ne (fun h => hd_ne (List.cons.inj h).1)
    rw [hne, ite_eq_right (by decide)]
    exact objectNumber?_digits n h0

/-- spec 070 FR1, FR2: `Write.real?` emits only regular PDF characters when it succeeds. -/
theorem real?_all_isRegular (x : Rat) (out : List UInt8) (h : Write.real? x = some out) :
    ∀ c ∈ out, isRegular c = true := by
  unfold Write.real? at h
  cases hf : (List.range (x.den.log2 + 1)).find? (fun k => 10 ^ k % x.den == 0) with
  | none => rw [hf] at h; simp at h
  | some k =>
    rw [hf] at h
    have hout := (Option.some.inj h).symm
    subst hout
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with ((hsign | hw) | rfl) | hfrac
    · split at hsign
      · simp only [List.mem_singleton] at hsign; rw [hsign]; exact isRegular_minus
      · simp at hsign
    · exact digits_all_isRegular _ 1 c hw
    · exact isRegular_point
    · exact digits_all_isRegular _ _ c hfrac

/-- spec 070 FR1, FR2: `Write.real?` is always nonempty when it succeeds. -/
theorem real?_nonempty (x : Rat) (out : List UInt8) (h : Write.real? x = some out) : out ≠ [] := by
  unfold Write.real? at h
  cases hf : (List.range (x.den.log2 + 1)).find? (fun k => 10 ^ k % x.den == 0) with
  | none => rw [hf] at h; simp at h
  | some k =>
    rw [hf] at h
    have hout := (Option.some.inj h).symm
    subst hout
    simp

/-- spec 070 FR1, FR2: `Pdf.integer?` rejects every output of `Write.real?` (because of the decimal point). -/
theorem real?_write_real_not_integer (x : Rat) (out : List UInt8) (h : Write.real? x = some out) :
    integer? out = none := by
  unfold Write.real? at h
  cases hf : (List.range (x.den.log2 + 1)).find? (fun k => 10 ^ k % x.den == 0) with
  | none => rw [hf] at h; simp at h
  | some k =>
    rw [hf] at h
    have hout := (Option.some.inj h).symm
    subst hout
    let whole := Write.digits (x.num.natAbs * (10 ^ max k 1 / x.den) / 10 ^ max k 1) 1
    let frac := Write.digits (x.num.natAbs * (10 ^ max k 1 / x.den) % 10 ^ max k 1) (max k 1)
    have hmem : '.'.toUInt8 ∈ whole ++ '.'.toUInt8 :: frac := by simp
    have hns_signed : (signed ((if x.num < 0 then ['-'.toUInt8] else []) ++ whole ++ '.'.toUInt8 :: frac)).2 =
        whole ++ '.'.toUInt8 :: frac := by
      by_cases hneg : x.num < 0
      · simp [hneg, signed]
      · rw [ite_eq_right hneg, List.nil_append]
        obtain ⟨d, rest, hd⟩ := List.exists_cons_of_ne_nil (digits_nonempty (x.num.natAbs * (10 ^ max k 1 / x.den) / 10 ^ max k 1) 1)
        have hns := no_sign (digits_all_isDigit _ 1 d (by rw [hd]; simp))
        have hsd : (signed (d :: (rest ++ '.'.toUInt8 :: frac))).2 = d :: (rest ++ '.'.toUInt8 :: frac) := by
          unfold signed
          simp [hns.1, hns.2]
        rw [show whole ++ '.'.toUInt8 :: frac = d :: (rest ++ '.'.toUInt8 :: frac) by dsimp [whole]; rw [hd]; rfl, hsd]
    have hnotall : ((whole ++ '.'.toUInt8 :: frac).all isDigit) = false := by
      cases ha : (whole ++ '.'.toUInt8 :: frac).all isDigit with
      | false => rfl
      | true =>
        have hp := List.all_eq_true.mp ha '.'.toUInt8 hmem
        rw [point_is_no_digit] at hp; contradiction
    unfold integer?
    rw [show (if x.num < 0 then ['-'.toUInt8] else []) ++ whole ++ ['.'.toUInt8] ++ frac =
        (if x.num < 0 then ['-'.toUInt8] else []) ++ whole ++ '.'.toUInt8 :: frac by simp]
    dsimp only
    rw [hns_signed, hnotall]; simp

private theorem natural_append (a b : List UInt8) :
    natural (a ++ b) = natural a * 10 ^ b.length + natural b := by
  have hgen : ∀ (k : Nat) (bs : List UInt8),
      bs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) k =
        k * 10 ^ bs.length + bs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0 := by
    intro k bs
    induction bs generalizing k with
    | nil => simp
    | cons c rest ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
      rw [ih (10 * k + (c.toNat - '0'.toNat)), ih (c.toNat - '0'.toNat), Nat.pow_succ]
      have hmul : (10 * k + (c.toNat - '0'.toNat)) * 10 ^ rest.length =
          k * (10 ^ rest.length * 10) + (c.toNat - '0'.toNat) * 10 ^ rest.length := by
        rw [Nat.add_mul]
        congr 1
        calc 10 * k * 10 ^ rest.length = k * (10 * 10 ^ rest.length) := by rw [Nat.mul_comm 10 k, Nat.mul_assoc]
          _ = k * (10 ^ rest.length * 10) := by rw [Nat.mul_comm 10 (10 ^ rest.length)]
      omega
  unfold natural
  rw [List.foldl_append, hgen]

/-- spec 070 FR1, FR2: `Pdf.real?` inverts `Write.real?` for every representable rational `x : Rat`. -/
theorem real?_write_real (x : Rat) (out : List UInt8) (h : Write.real? x = some out) :
    real? out = some x := by
  unfold Write.real? at h
  cases hf : (List.range (x.den.log2 + 1)).find? (fun k => 10 ^ k % x.den == 0) with
  | none => rw [hf] at h; simp at h
  | some k =>
    have hdiv_k : 10 ^ k % x.den = 0 := by
      have hfind := List.find?_some (p := fun k => 10 ^ k % x.den == 0) hf
      change (10 ^ k % x.den == 0) = true at hfind
      exact beq_iff_eq.mp hfind
    rw [hf] at h
    have hout := (Option.some.inj h).symm
    subst hout
    let k' := max k 1
    have hk'_pos : 0 < k' := by dsimp [k']; omega
    have hk_le : k ≤ k' := Nat.le_max_left k 1
    have hdvd_k' : x.den ∣ 10 ^ k' :=
      Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hdiv_k) (Nat.pow_dvd_pow 10 hk_le)
    let m := 10 ^ k' / x.den
    have hm_mul : x.den * m = 10 ^ k' := Nat.mul_div_cancel' hdvd_k'
    have hm_pos : 0 < m := by
      have h10 : 0 < 10 ^ k' := Nat.pow_pos (by decide)
      cases hm : m with
      | zero => rw [hm, Nat.mul_zero] at hm_mul; omega
      | succ _ => exact Nat.succ_pos _
    have hm_ne : m ≠ 0 := Nat.ne_of_gt hm_pos
    let all := x.num.natAbs * m
    let whole := Write.digits (all / 10 ^ k') 1
    let frac := Write.digits (all % 10 ^ k') k'
    have hwhole_dig : ∀ c ∈ whole, isDigit c = true := digits_all_isDigit _ 1
    have hfrac_dig : ∀ c ∈ frac, isDigit c = true := digits_all_isDigit _ k'
    have hfrac_len : frac.length = k' :=
      digits_length_of_lt _ k' (Nat.mod_lt _ (Nat.pow_pos (by decide))) hk'_pos
    have htake : (whole ++ '.'.toUInt8 :: frac).takeWhile isDigit = whole := by
      simp [List.takeWhile_append_of_pos hwhole_dig, point_is_no_digit]
    have hdrop : (whole ++ '.'.toUInt8 :: frac).dropWhile isDigit = '.'.toUInt8 :: frac := by
      simp [List.dropWhile_append_of_pos hwhole_dig, point_is_no_digit]
    have hnat : natural (whole ++ frac) = all := by
      rw [natural_append, hfrac_len, natural_digits, natural_digits]
      exact Nat.div_add_mod' all (10 ^ k')
    have hne_both : (!(whole.isEmpty && frac.isEmpty)) = true := by
      cases hw : whole with
      | cons _ _ => rfl
      | nil =>
        cases hfr : frac with
        | nil => exact absurd hfr (digits_nonempty _ k')
        | cons _ _ => rfl
    have hrat_pos : mkRat (natural (whole ++ frac) : Int) (10 ^ frac.length) = mkRat x.num.natAbs x.den := by
      rw [hnat, hfrac_len, ← hm_mul]
      change mkRat ((x.num.natAbs : Int) * (m : Int)) (x.den * m) = mkRat x.num.natAbs x.den
      exact Rat.mkRat_mul_right hm_ne
    have hsigned : signed ((if x.num < 0 then ['-'.toUInt8] else []) ++ whole ++ '.'.toUInt8 :: frac) =
        (decide (x.num < 0), whole ++ '.'.toUInt8 :: frac) := by
      by_cases hneg : x.num < 0
      · simp [hneg, signed]
      · rw [ite_eq_right hneg, List.nil_append, show decide (x.num < 0) = false by exact decide_eq_false hneg]
        obtain ⟨d, rest, hd⟩ := List.exists_cons_of_ne_nil (digits_nonempty (all / 10 ^ k') 1)
        have hns := no_sign (hwhole_dig d (by dsimp [whole]; rw [hd]; simp))
        have hsd : signed (d :: (rest ++ '.'.toUInt8 :: frac)) = (false, d :: (rest ++ '.'.toUInt8 :: frac)) := by
          unfold signed
          simp [hns.1, hns.2]
        rw [show whole ++ '.'.toUInt8 :: frac = d :: (rest ++ '.'.toUInt8 :: frac) by dsimp [whole]; rw [hd]; rfl, hsd]
    show real? ((if x.num < 0 then ['-'.toUInt8] else []) ++ whole ++ ['.'.toUInt8] ++ frac) = some x
    rw [show (if x.num < 0 then ['-'.toUInt8] else []) ++ whole ++ ['.'.toUInt8] ++ frac =
        (if x.num < 0 then ['-'.toUInt8] else []) ++ whole ++ '.'.toUInt8 :: frac by simp]
    unfold real?
    rw [hsigned]
    dsimp only
    rw [htake, hdrop]
    simp only [beq_self_eq_true, List.all_eq_true.mpr hfrac_dig, hne_both, Bool.and_self, ↓reduceIte]
    rw [hrat_pos]
    by_cases hneg : x.num < 0
    · simp only [hneg, decide_true, ↓reduceIte, Rat.neg_mkRat]
      rw [show -(x.num.natAbs : Int) = x.num by omega, Rat.mkRat_self]
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show (x.num.natAbs : Int) = x.num by omega, Rat.mkRat_self]

/-- spec 070 FR1, FR2: `Object.ofRegular?` inverts `Write.integer`. -/
theorem ofRegular?_integer (n : Int) : Object.ofRegular? (Write.integer n) = some (.integer n) := by
  simp [Object.ofRegular?, integer?_integer]

/-- spec 070 FR1, FR2: `Object.ofRegular?` inverts `Write.real?`. -/
theorem ofRegular?_real (x : Rat) (out : List UInt8) (h : Write.real? x = some out) :
    Object.ofRegular? out = some (.real x) := by
  simp [Object.ofRegular?, real?_write_real_not_integer x out h, real?_write_real x out h]

/-- spec 070 FR1, FR2: `Object.ofRegular?` inverts `Write.ascii` for booleans. -/
theorem ofRegular?_boolean (b : Bool) :
    Object.ofRegular? (Write.ascii (if b then "true" else "false")) = some (.boolean b) := by
  cases b <;> decide +kernel

/-- spec 070 FR1, FR2: `Object.ofRegular?` inverts `Write.ascii "null"`. -/
theorem ofRegular?_null : Object.ofRegular? (Write.ascii "null") = some .null := by
  decide +kernel

/-! ## 6. Names (`Write.name?`, `Pdf.nameOf`, `Pdf.tokenAt`) -/

private theorem name_char_encode_props (c : Char) (hn0 : c.toNat ≠ 0) (hlt : c.toNat < 256) :
    let b := c.toNat.toUInt8
    let enc := if isRegular b && '!'.toUInt8 ≤ b && b ≤ '~'.toUInt8 && b != '#'.toUInt8
               then [b] else '#'.toUInt8 :: Write.twoHexadecimal b
    enc ≠ [] ∧
    (∀ x ∈ enc, isRegular x = true) ∧
    (∀ (rest : List UInt8) (place : Nat) (before : List UInt8),
      nameOf (enc ++ rest) place before = nameOf rest (place + enc.length) (b :: before)) := by
  intro b enc
  have hb_nat : b.toNat = c.toNat := Nat.mod_eq_of_lt hlt
  by_cases hplain : (isRegular b && '!'.toUInt8 ≤ b && b ≤ '~'.toUInt8 && b != '#'.toUInt8) = true
  · have hparts : isRegular b = true ∧ b ≠ '#'.toUInt8 := by
      simp only [Bool.and_eq_true, bne_iff_ne] at hplain
      exact ⟨hplain.1.1.1, hplain.2⟩
    have henc : enc = [b] := ite_eq_left hplain
    rw [henc]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · intro x hx; rw [List.mem_singleton.mp hx]; exact hparts.1
    · intro rest place before
      have hne : (b != '#'.toUInt8) = true := bne_iff_ne.mpr hparts.2
      rw [List.singleton_append]
      rw [nameOf.eq_def (b :: rest) place before]
      dsimp only
      rw [ite_eq_left hne]
      rfl
  · have henc : enc = '#'.toUInt8 :: Write.twoHexadecimal b :=
      ite_eq_right hplain
    obtain ⟨d1, d2, hd, hdec1, hdec2, hbyte⟩ := twoHexadecimal_decode b
    have hreg1 := twoHexadecimal_isRegular b d1 (by rw [hd]; simp)
    have hreg2 := twoHexadecimal_isRegular b d2 (by rw [hd]; simp)
    rw [henc, hd]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact isRegular_hash
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hreg1
        · rw [List.mem_singleton.mp hx2]; exact hreg2
    · intro rest place before
      have hnz : ¬(b.toNat / 16 = 0 ∧ b.toNat % 16 = 0) := by omega
      rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, nameOf]
      have hhash : ('#'.toUInt8 != '#'.toUInt8) = false := bne_self_eq_false '#'.toUInt8
      rw [hhash, ite_eq_right (by decide), hdec1, hdec2]
      cases hq : b.toNat / 16 with
      | zero =>
        cases hr : b.toNat % 16 with
        | zero => exact absurd ⟨hq, hr⟩ hnz
        | succ r =>
          change nameOf rest (place + 3) ((16 * 0 + (r + 1)).toUInt8 :: before) =
            nameOf rest (place + ['#'.toUInt8, d1, d2].length) (b :: before)
          have hb' : (16 * 0 + (r + 1)).toUInt8 = b := by rw [← hq, ← hr]; exact hbyte
          rw [hb']; rfl
      | succ q =>
        change nameOf rest (place + 3) ((16 * (q + 1) + b.toNat % 16).toUInt8 :: before) =
          nameOf rest (place + ['#'.toUInt8, d1, d2].length) (b :: before)
        have hb' : (16 * (q + 1) + b.toNat % 16).toUInt8 = b := by rw [← hq]; exact hbyte
        rw [hb']; rfl

private theorem nameOf_write_go (chars : List Char) (place : Nat) (before : List UInt8)
    (hvalid : ∀ c ∈ chars, c.toNat ≠ 0 ∧ c.toNat < 256) :
    let one (b : UInt8) := if isRegular b && '!'.toUInt8 ≤ b && b ≤ '~'.toUInt8 && b != '#'.toUInt8
                         then [b] else '#'.toUInt8 :: Write.twoHexadecimal b
    let body := chars.flatMap fun c => one c.toNat.toUInt8
    (∀ x ∈ body, isRegular x = true) ∧
    nameOf body place before = .ok (text (before.reverse ++ chars.map fun c => c.toNat.toUInt8)) := by
  induction chars generalizing place before with
  | nil =>
    exact ⟨by simp, by simp [nameOf]⟩
  | cons c rest ih =>
    have hc := hvalid c (by simp)
    obtain ⟨_, hreg_c, hstep⟩ := name_char_encode_props c hc.1 hc.2
    have hrec := ih (place + (if isRegular c.toNat.toUInt8 && '!'.toUInt8 ≤ c.toNat.toUInt8 &&
        c.toNat.toUInt8 ≤ '~'.toUInt8 && c.toNat.toUInt8 != '#'.toUInt8
        then [c.toNat.toUInt8] else '#'.toUInt8 :: Write.twoHexadecimal c.toNat.toUInt8).length)
      (c.toNat.toUInt8 :: before) (fun x hx => hvalid x (by simp [hx]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [List.flatMap_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hreg_c x hx
      · exact hrec.1 x hx
    · rw [List.flatMap_cons, hstep, hrec.2]
      simp [List.reverse_cons, List.append_assoc]

/-- spec 070 FR1, FR2: `Write.name?` succeeds iff every character of the name lies in `1..255`. -/
theorem write_name?_isSome_iff (name : String) :
    (Write.name? name).isSome = true ↔ ∀ c ∈ name.toList, c.toNat ≠ 0 ∧ c.toNat < 256 := by
  unfold Write.name?
  by_cases h : (name.toList.all fun c => c.toNat ≠ 0 && c.toNat < 256) = true
  · have hg : (guard (name.toList.all fun c => c.toNat ≠ 0 && c.toNat < 256) : Option Unit) = some () := by
      unfold guard; rw [ite_eq_left h]; rfl
    rw [hg]; dsimp only [bind, Option.bind, pure]
    constructor
    · intro _ c hc
      have := List.all_eq_true.mp h c hc
      simpa using this
    · intro _; rfl
  · have hg : (guard (name.toList.all fun c => c.toNat ≠ 0 && c.toNat < 256) : Option Unit) = none := by
      unfold guard; rw [ite_eq_right h]; rfl
    rw [hg]; dsimp only [bind, Option.bind]
    constructor
    · intro hf; cases hf
    · intro hall
      exact absurd (List.all_eq_true.mpr fun c hc => by simpa using hall c hc) h

private theorem text_map_toUInt8 (s : String) (h : ∀ c ∈ s.toList, c.toNat < 256) :
    text (s.toList.map fun c => c.toNat.toUInt8) = s := by
  have hmap : (s.toList.map fun c => c.toNat.toUInt8).map (fun b => Char.ofNat b.toNat) = s.toList := by
    rw [List.map_map]
    calc s.toList.map (fun c => Char.ofNat c.toNat.toUInt8.toNat)
      _ = s.toList.map id := by
            apply List.map_congr_left
            intro c hc
            simp [Nat.mod_eq_of_lt (h c hc), Char.ofNat_toNat]
      _ = s.toList := List.map_id _
  unfold text
  rw [hmap, String.ofList_toList]

/-- spec 070 FR1, FR2: `Pdf.nameOf` inverts `Write.name?`, and every body byte is regular. -/
theorem nameOf_write_name (name : String) (out : List UInt8) (h : Write.name? name = some out) :
    ∃ body, out = '/'.toUInt8 :: body ∧ (∀ b ∈ body, isRegular b = true) ∧
      nameOf body 1 [] = .ok name := by
  have hvalid := (write_name?_isSome_iff name).mp (by simp [h])
  unfold Write.name? at h
  have hall : (name.toList.all fun c => c.toNat ≠ 0 && c.toNat < 256) = true :=
    List.all_eq_true.mpr fun c hc => by simpa using hvalid c hc
  simp only [hall, guard, ↓reduceIte, pure] at h
  have hout := (Option.some.inj h).symm
  subst hout
  obtain ⟨hreg, hname⟩ := nameOf_write_go name.toList 1 [] hvalid
  refine ⟨_, rfl, hreg, ?_⟩
  rw [hname, List.reverse_nil, List.nil_append, text_map_toUInt8 name (fun c hc => (hvalid c hc).2)]

private theorem nameOf_pos_indep (cs : List UInt8) (p1 p2 : Nat) (bf : List UInt8) (res : String)
    (h : nameOf cs p1 bf = .ok res) :
    nameOf cs p2 bf = .ok res := by
  match cs with
  | [] =>
    rw [nameOf] at h ⊢; exact h
  | c :: rs =>
    by_cases hhash : (c != '#'.toUInt8) = true
    · unfold nameOf at h ⊢
      simp only [hhash, ↓reduceIte] at h ⊢
      exact nameOf_pos_indep rs _ _ _ _ h
    · unfold nameOf at h ⊢
      simp only [hhash, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases rs with
      | nil => cases h
      | cons a rs' =>
        cases rs' with
        | nil => cases h
        | cons b rs'' =>
          match hda : hexadecimalDigit? a, hdb : hexadecimalDigit? b with
          | some 0, some 0 =>
            simp only [hda, hdb] at h; cases h
          | some 0, some (db + 1) =>
            simp only [hda, hdb] at h ⊢
            exact nameOf_pos_indep rs'' _ _ _ _ h
          | some (da + 1), some db =>
            simp only [hda, hdb] at h ⊢
            exact nameOf_pos_indep rs'' _ _ _ _ h
          | none, _ =>
            simp only [hda] at h; cases h
          | some _, none =>
            simp only [hda, hdb] at h; cases h
termination_by cs.length

/-- spec 070 FR1, FR2: `tokenAt` round-trips every name written by `Write.name?`. -/
theorem tokenAt_name (name : String) (out : List UInt8) (h : Write.name? name = some out) :
    tokenAt ⟨out.toArray⟩ 0 = .ok (.name name, out.length) := by
  obtain ⟨body, rfl, hreg, hname⟩ := nameOf_write_name name out h
  have hrew : (⟨('/'.toUInt8 :: body).toArray⟩ : ByteArray) =
      ⟨#['/'.toUInt8]⟩ ++ ⟨body.toArray⟩ ++ .empty := by
    rw [ba_append_empty]; apply ByteArray.ext; apply Array.toList_inj.1; simp
  have hreg_run := regular_exact body ⟨#['/'.toUInt8]⟩ .empty (body.length + 1) hreg
    (Nat.le_succ _) (by simp)
  rw [show (⟨#['/'.toUInt8]⟩ : ByteArray).size = 1 from rfl] at hreg_run
  rw [tokenAt, ba_list_getElem?_zero]
  simp only [isRegular_slash, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, ba_size_mk,
    List.length_cons]
  rw [hrew, hreg_run]
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [hname]
  dsimp only
  rw [show 1 + body.length = body.length + 1 by omega]

/-! ## 7. Literal strings (`Write.string`, `Pdf.literal`, `Pdf.tokenAt`) -/

private def writeStringChar (c : UInt8) : List UInt8 :=
  if c == '('.toUInt8 || c == ')'.toUInt8 || c == '\\'.toUInt8 then ['\\'.toUInt8, c]
  else if ' '.toUInt8 ≤ c && c ≤ '~'.toUInt8 then [c]
  else '\\'.toUInt8 :: ([c.toNat / 64, c.toNat / 8 % 8, c.toNat % 8].map fun n => ('0'.toNat + n).toUInt8)

private theorem isOctal_digit (n : Nat) (hn : n < 8) :
    isOctal ('0'.toNat + n).toUInt8 = true ∧ ('0'.toNat + n).toUInt8.toNat - '0'.toNat = n := by
  revert n hn
  decide +kernel

private theorem literal_char_step (c : UInt8) (pre suf out : ByteArray) (start fuel : Nat)
    (hf : 1 < fuel) :
    literal (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf) start fuel pre.size 0 out =
      literal (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf) start (fuel - 1)
        (pre.size + (writeStringChar c).length) 0 (out.push c) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    have h0_of : ∀ (w : UInt8) (ws : List UInt8), writeStringChar c = w :: ws →
        (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf)[pre.size]? = some w := by
      intro w ws hws; rw [hws]; exact ba_getElem?_mid_zero pre w ws suf
    by_cases hsp : (c == '('.toUInt8 || c == ')'.toUInt8 || c == '\\'.toUInt8) = true
    · have hw : writeStringChar c = ['\\'.toUInt8, c] := by unfold writeStringChar; simp [hsp]
      have h0 := h0_of '\\'.toUInt8 [c] hw
      have h1 : (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf)[pre.size + 1]? = some c := by
        simpa [hw] using ba_getElem?_mid pre ['\\'.toUInt8, c] suf 1 (by simp)
      have hcases : c = '('.toUInt8 ∨ c = ')'.toUInt8 ∨ c = '\\'.toUInt8 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hsp; rcases hsp with (h | h) | h <;> simp [h]
      have hesc : escape (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf) (pre.size + 1) = (some c, pre.size + 2) := by
        unfold escape
        rw [h1]
        rcases hcases with rfl | rfl | rfl
        · simp [show isOctal '('.toUInt8 = false by decide,
                show isLineEnd '('.toUInt8 = false by decide,
                escapes_special.1]
        · simp [show isOctal ')'.toUInt8 = false by decide,
                show isLineEnd ')'.toUInt8 = false by decide,
                escapes_special.2.1]
        · simp [show isOctal '\\'.toUInt8 = false by decide,
                show isLineEnd '\\'.toUInt8 = false by decide,
                escapes_special.2.2]
      rw [literal, h0]
      simp only [show ('\\'.toUInt8 == ')'.toUInt8) = false by decide,
        show ('\\'.toUInt8 == '('.toUInt8) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hesc]
      rw [hw]; rfl
    · by_cases hpr : (' '.toUInt8 ≤ c && c ≤ '~'.toUInt8) = true
      · have hw : writeStringChar c = [c] := by unfold writeStringChar; simp [hsp, hpr]
        have h0 := h0_of c [] hw
        have hne_lp : (c == '('.toUInt8) = false := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsp; exact beq_false_of_ne hsp.1.1
        have hne_rp : (c == ')'.toUInt8) = false := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsp; exact beq_false_of_ne hsp.1.2
        have hne_bs : (c == '\\'.toUInt8) = false := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsp; exact beq_false_of_ne hsp.2

        rw [literal, h0]
        simp only [hne_rp, hne_lp, hne_bs, Bool.false_eq_true, ↓reduceIte]
        rw [hw]; rfl
      · let d0 := ('0'.toNat + c.toNat / 64).toUInt8
        let d1 := ('0'.toNat + c.toNat / 8 % 8).toUInt8
        let d2 := ('0'.toNat + c.toNat % 8).toUInt8
        have hw : writeStringChar c = ['\\'.toUInt8, d0, d1, d2] := by
          unfold writeStringChar; simp [hsp, hpr, d0, d1, d2]
        have h0 := h0_of '\\'.toUInt8 [d0, d1, d2] hw
        have hlt0 : c.toNat / 64 < 8 := by have := c.toNat_lt; omega
        have hlt1 : c.toNat / 8 % 8 < 8 := Nat.mod_lt _ (by decide)
        have hlt2 : c.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
        have hp0 := isOctal_digit _ hlt0
        have hp1 := isOctal_digit _ hlt1
        have hp2 := isOctal_digit _ hlt2
        have hg1 : (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf)[pre.size + 1]? = some d0 := by
          simpa [hw] using ba_getElem?_mid pre ['\\'.toUInt8, d0, d1, d2] suf 1 (by simp)
        have hg2 : (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf)[pre.size + 2]? = some d1 := by
          simpa [hw] using ba_getElem?_mid pre ['\\'.toUInt8, d0, d1, d2] suf 2 (by simp)
        have hg3 : (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf)[pre.size + 3]? = some d2 := by
          simpa [hw] using ba_getElem?_mid pre ['\\'.toUInt8, d0, d1, d2] suf 3 (by simp)
        have hoct : octal (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf) 3 (pre.size + 1) 0 =
            (c.toNat, pre.size + 4) := by
          rw [octal, hg1]; simp only [d0, hp0.1, ↓reduceIte, hp0.2]
          rw [octal, show pre.size + 1 + 1 = pre.size + 2 by omega, hg2]
          simp only [d1, hp1.1, ↓reduceIte, hp1.2]
          rw [octal, show pre.size + 2 + 1 = pre.size + 3 by omega, hg3]
          simp only [d2, hp2.1, ↓reduceIte, hp2.2]
          rw [octal]
          congr 1; omega
        have hesc : escape (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf) (pre.size + 1) =
            (some c, pre.size + 4) := by
          unfold escape
          rw [hg1]; simp only [d0, hp0.1, ↓reduceIte, hoct, u8_toUInt8_toNat]
        rw [literal, h0]
        simp only [show ('\\'.toUInt8 == ')'.toUInt8) = false by decide,
          show ('\\'.toUInt8 == '('.toUInt8) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hesc]
        rw [hw]; rfl

private theorem literal_write_go (l : List UInt8) (pre suf out : ByteArray) (start fuel : Nat)
    (hf : l.length < fuel) :
    let body := l.flatMap writeStringChar
    literal (pre ++ ⟨body.toArray⟩ ++ (⟨#[')'.toUInt8]⟩ ++ suf)) start fuel pre.size 0 out =
      .ok (out ++ ⟨l.toArray⟩, pre.size + body.length + 1) := by
  induction l generalizing pre out fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.flatMap_nil, ba_of_list_nil, ba_append_empty, List.length_nil, Nat.add_zero]
      have hclose : (pre ++ (⟨#[')'.toUInt8]⟩ ++ suf))[pre.size]? = some ')'.toUInt8 := by
        rw [ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self, ba_getElem?_append_left (by decide)]
        rfl
      rw [literal, hclose]; simp
  | cons c rest ih =>
    have hf1 : 1 < fuel := by simp [List.length_cons] at hf; omega
    let tail := rest.flatMap writeStringChar
    let suf' := ⟨tail.toArray⟩ ++ (⟨#[')'.toUInt8]⟩ ++ suf)
    dsimp only
    have hrew : pre ++ ⟨((c :: rest).flatMap writeStringChar).toArray⟩ ++ (⟨#[')'.toUInt8]⟩ ++ suf) =
        pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf' := by
      dsimp [suf', tail]
      simp only [List.flatMap_cons, ba_of_list_append, ba_append_assoc]
    have hrec_eq : literal (pre ++ ⟨((c :: rest).flatMap writeStringChar).toArray⟩ ++ (⟨#[')'.toUInt8]⟩ ++ suf))
        start fuel pre.size 0 out =
      literal (pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf') start (fuel - 1)
        (pre.size + (writeStringChar c).length) 0 (out.push c) := by
      rw [hrew]; exact literal_char_step c pre suf' out start fuel hf1
    rw [hrec_eq]
    have hrew2 : pre ++ ⟨(writeStringChar c).toArray⟩ ++ suf' =
        (pre ++ ⟨(writeStringChar c).toArray⟩) ++ ⟨tail.toArray⟩ ++ (⟨#[')'.toUInt8]⟩ ++ suf) := by
      simp only [suf', ba_append_assoc]
    have hsz : (pre ++ ⟨(writeStringChar c).toArray⟩).size = pre.size + (writeStringChar c).length := by
      rw [ByteArray.size_append]
      exact congrArg (pre.size + ·) (ba_size_mk (writeStringChar c))
    rw [hrew2, ← hsz]
    have hrec := ih (pre ++ ⟨(writeStringChar c).toArray⟩) (out.push c) (fuel - 1)
      (by simp [List.length_cons] at hf; omega)
    dsimp only at hrec
    rw [hrec, hsz]
    refine congrArg Except.ok (Prod.ext ?_ ?_)
    · apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]
    · dsimp only [tail]; rw [List.flatMap_cons, List.length_append]; omega

private theorem write_string_eq (bytes : ByteArray) :
    Write.string bytes = '('.toUInt8 :: bytes.toList.flatMap writeStringChar ++ [')'.toUInt8] := rfl

private theorem writeStringChar_len_ge (c : UInt8) : 1 ≤ (writeStringChar c).length := by
  unfold writeStringChar; split <;> (try split) <;> simp

private theorem flatMap_writeStringChar_len_ge (l : List UInt8) :
    l.length ≤ (l.flatMap writeStringChar).length := by
  induction l with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    have := writeStringChar_len_ge c
    omega

/-- spec 070 FR1, FR2: `Pdf.literal` inverts `Write.string` for every `ByteArray`. -/
theorem literal_write_string (bytes : ByteArray) :
    let encoded : ByteArray := ⟨(Write.string bytes).toArray⟩
    literal encoded 0 encoded.size 1 0 .empty = .ok (bytes, encoded.size) := by
  intro encoded
  let body := bytes.toList.flatMap writeStringChar
  have hrew : encoded = ⟨#['('.toUInt8]⟩ ++ ⟨body.toArray⟩ ++ (⟨#[')'.toUInt8]⟩ ++ .empty) := by
    dsimp [encoded]; rw [write_string_eq, ba_append_empty]
    apply ByteArray.ext; apply Array.toList_inj.1; simp [body]
  have hsz : encoded.size = body.length + 2 := by
    dsimp [encoded]; rw [write_string_eq, ba_size_mk, List.length_append, List.length_cons]
    change body.length + 1 + 1 = body.length + 2; rfl
  have hlen : bytes.toList.length < body.length + 2 := by
    have := flatMap_writeStringChar_len_ge bytes.toList
    change bytes.toList.length < (bytes.toList.flatMap writeStringChar).length + 2; omega
  rw [hsz, hrew]
  have h := literal_write_go bytes.toList ⟨#['('.toUInt8]⟩ .empty .empty 0 (body.length + 2) hlen
  dsimp only at h
  rw [show (⟨#['('.toUInt8]⟩ : ByteArray).size = 1 from rfl, ba_empty_append, ba_of_toList] at h
  rw [h, show 1 + body.length + 1 = body.length + 2 by omega]

/-- spec 070 FR1, FR2: `tokenAt` round-trips every literal string written by `Write.string`. -/
theorem tokenAt_string (bytes : ByteArray) :
    let encoded : ByteArray := ⟨(Write.string bytes).toArray⟩
    tokenAt encoded 0 = .ok (.string bytes, encoded.size) := by
  intro encoded
  have h0 : encoded[0]? = some '('.toUInt8 := by
    dsimp [encoded]; rw [write_string_eq]; exact ba_list_getElem?_zero _ _
  rw [tokenAt, h0]
  simp only [isRegular_lparen, Bool.false_eq_true, ↓reduceIte,
    show ('('.toUInt8 == '/'.toUInt8) = false by decide,
    beq_self_eq_true]
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [literal_write_string bytes]

/-! ## 8. Text strings (`Write.text`, `Pdf.characters`, `Pdf.nameText`) -/

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8?
  rw [String.toUTF8_eq_toByteArray, dite_eq_left s.isValidUTF8]
  rfl

/-- spec 070 FR1, FR2: `Pdf.characters` inverts UTF-8 BOM encoding for every `String`. -/
theorem characters_utf8_bom (s : String) :
    characters (⟨#[239, 187, 191]⟩ ++ s.toUTF8) = s.toList := by
  have htoList : (⟨#[239, 187, 191]⟩ ++ s.toUTF8).toList = 239 :: 187 :: 191 :: s.toUTF8.toList := by
    have h1 := ba_of_list_append [239, 187, 191] s.toUTF8.toList
    rw [ba_of_toList] at h1
    rw [show (⟨#[239, 187, 191]⟩ : ByteArray) = ⟨([239, 187, 191] : List UInt8).toArray⟩ from rfl, ← h1,
        ba_of_list_toList]
    rfl
  unfold characters
  rw [htoList]
  have hext : (⟨#[239, 187, 191]⟩ ++ s.toUTF8).extract 3 (⟨#[239, 187, 191]⟩ ++ s.toUTF8).size = s.toUTF8 :=
    ba_extract_append_left ⟨#[239, 187, 191]⟩ s.toUTF8
  rw [hext, fromUTF8?_toUTF8]
  rfl

private def utf16Units (c : Char) : List Nat :=
  if c.toNat < 0x10000 then [c.toNat]
  else [0xD800 + (c.toNat - 0x10000) / 1024, 0xDC00 + (c.toNat - 0x10000) % 1024]

private def utf16Bytes (unit : Nat) : List UInt8 :=
  [(unit / 256).toUInt8, (unit % 256).toUInt8]

private theorem units_flatMap_utf16Bytes (us : List Nat) (h : ∀ u ∈ us, u < 0x10000) :
    units (us.flatMap utf16Bytes) = us := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    have hu : u < 0x10000 := h u (by simp)
    simp only [List.flatMap_cons, utf16Bytes, List.cons_append, List.nil_append, units]
    have hhi : (u / 256).toUInt8.toNat = u / 256 := Nat.mod_eq_of_lt (by omega)
    have hlo : (u % 256).toUInt8.toNat = u % 256 := Nat.mod_eq_of_lt (by omega)
    rw [hhi, hlo, show u / 256 * 256 + u % 256 = u by omega]
    exact congrArg (u :: ·) (ih fun x hx => h x (by simp [hx]))

private theorem char_valid_bounds (c : Char) :
    c.toNat < 0xD800 ∨ (0xE000 ≤ c.toNat ∧ c.toNat < 0x110000) := by
  have hv : Nat.isValidChar c.toNat := c.valid
  unfold Nat.isValidChar at hv
  rcases hv with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨by omega, h2⟩

private theorem utf16Units_bounds (c : Char) : ∀ u ∈ utf16Units c, u < 0x10000 := by
  have hv := char_valid_bounds c
  intro u hu
  unfold utf16Units at hu
  by_cases hbmp : c.toNat < 0x10000
  · rw [ite_eq_left hbmp] at hu; rw [List.mem_singleton.mp hu]; exact hbmp
  · rw [ite_eq_right hbmp] at hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · omega
    · rw [List.mem_singleton.mp hu']; omega

private theorem utf16_utf16Units_step (c : Char) (rest : List Nat) :
    utf16 (utf16Units c ++ rest) = c :: utf16 rest := by
  have hv := char_valid_bounds c
  unfold utf16Units
  by_cases hbmp : c.toNat < 0x10000
  · rw [ite_eq_left hbmp, List.singleton_append]
    have hnot_surr : (0xD800 ≤ c.toNat && c.toNat < 0xE000) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hnot_hi : (0xD800 ≤ c.toNat && c.toNat < 0xDC00) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    cases rest with
    | nil =>
      simp [utf16, utf16.one, hnot_surr, Char.ofNat_toNat]
    | cons r rs =>
      simp [utf16, utf16.one, hnot_surr, hnot_hi, Char.ofNat_toNat]
  · rw [ite_eq_right hbmp]
    have hhi_lo : 0xD800 ≤ 0xD800 + (c.toNat - 0x10000) / 1024 := by omega
    have hhi_hi : 0xD800 + (c.toNat - 0x10000) / 1024 < 0xDC00 := by omega
    have hlo_lo : 0xDC00 ≤ 0xDC00 + (c.toNat - 0x10000) % 1024 := by omega
    have hlo_hi : 0xDC00 + (c.toNat - 0x10000) % 1024 < 0xE000 := by omega
    simp only [List.cons_append, List.nil_append, utf16, hhi_lo, hhi_hi, hlo_lo, hlo_hi,
      decide_true, Bool.and_self, ↓reduceIte]
    rw [show 0x10000 + (0xD800 + (c.toNat - 0x10000) / 1024 - 0xD800) * 0x400 +
          (0xDC00 + (c.toNat - 0x10000) % 1024 - 0xDC00) = c.toNat by omega,
        Char.ofNat_toNat]

private theorem utf16_flatMap_utf16Units (chars : List Char) :
    utf16 (chars.flatMap utf16Units) = chars := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatMap_cons]
    rw [utf16_utf16Units_step, ih]

private theorem flatMap_utf16Bytes_length_mod (us : List Nat) :
    (us.flatMap utf16Bytes).length % 2 = 0 := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.flatMap_cons, List.length_append, utf16Bytes, List.length_cons, List.length_nil]
    omega

/-- spec 070 FR1, FR2: `Pdf.characters` inverts UTF-16BE BOM encoding for every `String`,
including characters above U+FFFF (encoded as surrogate pairs). -/
theorem characters_utf16_bom (s : String) :
    let encoded : ByteArray := ⟨((0xFEFF :: s.toList.flatMap utf16Units).flatMap utf16Bytes).toArray⟩
    characters encoded = s.toList := by
  intro encoded
  have hlist : encoded.toList = 254 :: 255 :: (s.toList.flatMap utf16Units).flatMap utf16Bytes := by
    dsimp [encoded]
    rw [ba_of_list_toList]
    rw [List.flatMap_cons]; rfl
  have hbounds : ∀ u ∈ s.toList.flatMap utf16Units, u < 0x10000 := by
    intro u hu
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hu
    exact utf16Units_bounds c u hc
  unfold characters
  rw [hlist]
  change utf16 (units ((s.toList.flatMap utf16Units).flatMap utf16Bytes)) ++
      (if ((s.toList.flatMap utf16Units).flatMap utf16Bytes).length % 2 = 1 then [noCharacter] else []) = s.toList
  rw [units_flatMap_utf16Bytes _ hbounds, utf16_flatMap_utf16Units]
  have hmod := flatMap_utf16Bytes_length_mod (s.toList.flatMap utf16Units)
  rw [ite_eq_right (by omega : ¬(((s.toList.flatMap utf16Units).flatMap utf16Bytes).length % 2 = 1)),
      List.append_nil]

private theorem utf8Encode_of_ascii (chars : List Char) (h : ∀ c ∈ chars, c.toNat < 128) :
    chars.utf8Encode.toList = chars.map (fun c => c.toNat.toUInt8) := by
  have hflat : chars.flatMap String.utf8EncodeChar = chars.map (fun c => c.toNat.toUInt8) := by
    induction chars with
    | nil => rfl
    | cons c rest ih =>
      have hc : c.val.toNat ≤ 127 := by
        have hcn : c.toNat < 128 := h c (by simp)
        unfold Char.toNat at hcn; omega
      simp only [List.flatMap_cons, List.map_cons, String.utf8EncodeChar, hc, ↓reduceIte,
        List.singleton_append]
      exact congrArg (c.toNat.toUInt8 :: ·) (ih fun x hx => h x (by simp [hx]))
  show (⟨(chars.flatMap String.utf8EncodeChar).toArray⟩ : ByteArray).toList = _
  rw [ba_of_list_toList, hflat]

/-- spec 070 FR1, FR2: for every `s : String`, `Write.text s` produces a `.string bytes`
that `Pdf.characters` decodes back to `s.toList` (covering both PDFDocEncoding and UTF-16BE). -/
theorem characters_write_text (s : String) :
    ∃ bytes, Write.text s = .string bytes ∧ characters bytes = s.toList := by
  let isPlain (c : Char) : Bool := c.toNat < 128 && docCharacter? c.toNat.toUInt8 = some c
  by_cases hp : s.toList.all isPlain = true
  · refine ⟨s.toUTF8, ?_, ?_⟩
    · unfold Write.text; simp [isPlain, hp]
    · have hall : ∀ c ∈ s.toList, c.toNat < 128 ∧ docCharacter? c.toNat.toUInt8 = some c := by
        intro c hc
        have := List.all_eq_true.mp hp c hc
        simpa [isPlain] using this
      have hbytes : s.toUTF8.toList = s.toList.map (fun c => c.toNat.toUInt8) := by
        rw [String.toUTF8_eq_toByteArray, show s.toByteArray = s.toList.utf8Encode by
          rw [← String.toByteArray_ofList, String.ofList_toList]]
        exact utf8Encode_of_ascii s.toList (fun c hc => (hall c hc).1)
      have hlt128 : ∀ b ∈ s.toUTF8.toList, b.toNat < 128 := by
        intro b hb
        rw [hbytes, List.mem_map] at hb
        obtain ⟨c, hc, rfl⟩ := hb
        have hcn : c.toNat < 128 := (hall c hc).1
        show c.toNat % 256 < 128
        omega
      have hmap : s.toUTF8.toList.map (fun code => (docCharacter? code).getD noCharacter) = s.toList := by
        rw [hbytes, List.map_map]
        calc s.toList.map (fun c => (docCharacter? c.toNat.toUInt8).getD noCharacter)
          _ = s.toList.map id := by
                apply List.map_congr_left
                intro c hc
                simp [(hall c hc).2]
          _ = s.toList := List.map_id _
      unfold characters
      have hmatch : ∀ (l : List UInt8), (∀ x ∈ l, x.toNat < 128) →
          (match l with
           | 254 :: 255 :: rest => utf16 (units rest) ++ if rest.length % 2 = 1 then [noCharacter] else []
           | 239 :: 187 :: 191 :: _ => ((String.fromUTF8? (s.toUTF8.extract 3 s.toUTF8.size)).map String.toList).getD [noCharacter]
           | all => all.map fun code => (docCharacter? code).getD noCharacter) =
          l.map fun code => (docCharacter? code).getD noCharacter := by
        intro l hl
        cases l with
        | nil => rfl
        | cons a rest =>
          have ha : a.toNat < 128 := hl a (by simp)
          cases rest with
          | nil =>
            split
            · next h => cases (List.cons.inj h).2
            · next h => cases (List.cons.inj h).2
            · rfl
          | cons b rest' =>
            have hne254 : a ≠ 254 := by intro e; rw [e] at ha; exact absurd ha (by decide)
            have hne239 : a ≠ 239 := by intro e; rw [e] at ha; exact absurd ha (by decide)
            cases rest' with
            | nil =>
              split
              · exact absurd (List.cons.inj ‹_›).1 hne254
              · exact absurd (List.cons.inj ‹_›).1 hne239
              · rfl
            | cons c rest'' =>
              split
              · exact absurd (List.cons.inj ‹_›).1 hne254
              · exact absurd (List.cons.inj ‹_›).1 hne239
              · rfl
      exact (hmatch s.toUTF8.toList hlt128).trans hmap
  · refine ⟨⟨((0xFEFF :: s.toList.flatMap utf16Units).flatMap utf16Bytes).toArray⟩, ?_, ?_⟩
    · unfold Write.text
      rw [ite_eq_right hp]
      rfl
    · exact characters_utf16_bom s

/-- spec 070 FR1, FR2: `Pdf.nameText` returns any ASCII string unchanged. -/
theorem nameText_of_ascii (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    nameText s = s := by
  have heq : (⟨(s.toList.map fun c => c.toNat.toUInt8).toArray⟩ : ByteArray) = s.toUTF8 := by
    rw [String.toUTF8_eq_toByteArray, show s.toByteArray = s.toList.utf8Encode by
      rw [← String.toByteArray_ofList, String.ofList_toList]]
    rw [← ba_of_toList s.toList.utf8Encode, utf8Encode_of_ascii s.toList h]
  unfold nameText
  rw [heq, fromUTF8?_toUTF8]
  rfl
/-! ## 9. Objects and reader (`Write.object?`, `Pdf.objects`, `Pdf.objectsAt`) -/

private theorem ascii_null : Write.ascii "null" = ['n'.toUInt8, 'u'.toUInt8, 'l'.toUInt8, 'l'.toUInt8] := by decide +kernel
private theorem ascii_true : Write.ascii "true" = ['t'.toUInt8, 'r'.toUInt8, 'u'.toUInt8, 'e'.toUInt8] := by decide +kernel
private theorem ascii_false : Write.ascii "false" = ['f'.toUInt8, 'a'.toUInt8, 'l'.toUInt8, 's'.toUInt8, 'e'.toUInt8] := by decide +kernel
private theorem ascii_lbracket : Write.ascii "[" = ['['.toUInt8] := by decide +kernel
private theorem ascii_rbracket : Write.ascii "]" = [']'.toUInt8] := by decide +kernel
private theorem ascii_openDict : Write.ascii "<<" = ['<'.toUInt8, '<'.toUInt8] := by decide +kernel
private theorem ascii_closeDict : Write.ascii ">>" = ['>'.toUInt8, '>'.toUInt8] := by decide +kernel
private theorem ascii_R : Write.ascii "R" = ['R'.toUInt8] := by decide +kernel
private theorem space_eq : Write.space = [' '.toUInt8] := rfl
private theorem ba_size_space : ByteArray.size ⟨Write.space.toArray⟩ = 1 := rfl

private theorem ba_size_append_mk (p : ByteArray) (l : List UInt8) :
    (p ++ ⟨l.toArray⟩).size = p.size + l.length := by
  rw [ByteArray.size_append]
  exact congrArg (p.size + ·) (ba_size_mk l)

private theorem ba_size_append_space (p : ByteArray) :
    (p ++ ⟨Write.space.toArray⟩).size = p.size + 1 :=
  ba_size_append_mk p Write.space

private theorem ba_space_getElem?_zero :
    (⟨Write.space.toArray⟩ : ByteArray)[0]? = some ' '.toUInt8 := by
  rw [space_eq]; exact ba_list_getElem?_zero ' '.toUInt8 []

private theorem ba_cons_split (b : ByteArray) (c : UInt8) (h : b[0]? = some c) :
    ∃ rest, b = ⟨[c].toArray⟩ ++ rest := by
  cases hl : b.toList with
  | nil =>
    have hsz : b.size = 0 := by rw [← ba_toList_length, hl]; rfl
    rw [getElem?_neg b 0 (by omega)] at h; simp at h
  | cons a rs =>
    have h0 : b[0]? = some a := by
      rw [← ba_of_toList b, hl]; exact ba_list_getElem?_zero a rs
    have hac : a = c := by rw [h] at h0; exact (Option.some.inj h0).symm
    subst hac
    refine ⟨⟨rs.toArray⟩, ?_⟩
    rw [← ba_of_toList b, hl]
    apply ByteArray.ext; apply Array.toList_inj.1; simp

private theorem tokenAt_openArray (b : ByteArray) (pos : Nat) (h : b[pos]? = some '['.toUInt8) :
    tokenAt b pos = .ok (.openArray, pos + 1) := by
  rw [tokenAt, h]
  simp only [isRegular_lbracket, Bool.false_eq_true, ↓reduceIte,
    show ('['.toUInt8 == '/'.toUInt8) = false by decide,
    show ('['.toUInt8 == '('.toUInt8) = false by decide,
    beq_self_eq_true]

private theorem tokenAt_closeArray (b : ByteArray) (pos : Nat) (h : b[pos]? = some ']'.toUInt8) :
    tokenAt b pos = .ok (.closeArray, pos + 1) := by
  rw [tokenAt, h]
  simp only [isRegular_rbracket, Bool.false_eq_true, ↓reduceIte,
    show (']'.toUInt8 == '/'.toUInt8) = false by decide,
    show (']'.toUInt8 == '('.toUInt8) = false by decide,
    show (']'.toUInt8 == '['.toUInt8) = false by decide,
    beq_self_eq_true]

private theorem tokenAt_openDictionary (b : ByteArray) (pos : Nat)
    (h0 : b[pos]? = some '<'.toUInt8) (h1 : b[pos + 1]? = some '<'.toUInt8) :
    tokenAt b pos = .ok (.openDictionary, pos + 2) := by
  rw [tokenAt, h0]
  simp only [isRegular_langle, Bool.false_eq_true, ↓reduceIte,
    show ('<'.toUInt8 == '/'.toUInt8) = false by decide,
    show ('<'.toUInt8 == '('.toUInt8) = false by decide,
    show ('<'.toUInt8 == '['.toUInt8) = false by decide,
    show ('<'.toUInt8 == ']'.toUInt8) = false by decide,
    beq_self_eq_true, h1]

private theorem tokenAt_closeDictionary (b : ByteArray) (pos : Nat)
    (h0 : b[pos]? = some '>'.toUInt8) (h1 : b[pos + 1]? = some '>'.toUInt8) :
    tokenAt b pos = .ok (.closeDictionary, pos + 2) := by
  rw [tokenAt, h0]
  simp only [isRegular_rangle, Bool.false_eq_true, ↓reduceIte,
    show ('>'.toUInt8 == '/'.toUInt8) = false by decide,
    show ('>'.toUInt8 == '('.toUInt8) = false by decide,
    show ('>'.toUInt8 == '['.toUInt8) = false by decide,
    show ('>'.toUInt8 == ']'.toUInt8) = false by decide,
    show ('>'.toUInt8 == '<'.toUInt8) = false by decide,
    beq_self_eq_true, h1]

private theorem ba_getElem?_mid_closeDict (a suf : ByteArray) :
    (a ++ ⟨(Write.ascii ">>").toArray⟩ ++ suf)[a.size]? = some '>'.toUInt8 ∧
    (a ++ ⟨(Write.ascii ">>").toArray⟩ ++ suf)[a.size + 1]? = some '>'.toUInt8 := by
  rw [ascii_closeDict]
  exact ⟨ba_getElem?_mid_zero a '>'.toUInt8 ['>'.toUInt8] suf,
         ba_getElem?_mid a ['>'.toUInt8, '>'.toUInt8] suf 1 (by decide)⟩

private theorem ba_getElem?_mid_openDict (pre suf : ByteArray) (eb : List UInt8) :
    (pre ++ ⟨(Write.ascii "<<" ++ eb ++ Write.ascii ">>").toArray⟩ ++ suf)[pre.size]? = some '<'.toUInt8 ∧
    (pre ++ ⟨(Write.ascii "<<" ++ eb ++ Write.ascii ">>").toArray⟩ ++ suf)[pre.size + 1]? = some '<'.toUInt8 := by
  have heq : Write.ascii "<<" ++ eb ++ Write.ascii ">>" = '<'.toUInt8 :: '<'.toUInt8 :: (eb ++ ['>'.toUInt8, '>'.toUInt8]) := by
    rw [ascii_openDict, ascii_closeDict]; simp
  rw [heq]
  exact ⟨ba_getElem?_mid_zero pre '<'.toUInt8 _ suf,
         ba_getElem?_mid pre _ suf 1 (by simp)⟩

private theorem ba_getElem?_mid_closeArray (a suf : ByteArray) :
    (a ++ ⟨(Write.ascii "]").toArray⟩ ++ suf)[a.size]? = some ']'.toUInt8 := by
  rw [ascii_rbracket]
  exact ba_getElem?_mid_zero a ']'.toUInt8 [] suf

mutual

/-- Well-formed objects accepted by `Write.object?` and preserved by `Pdf.objects`:
no streams, duplicate-free null-free dictionaries, and references only when `hasRefs = true`
(with nonzero object numbers per ISO 32000-2, 7.3.10). -/
def ValidObject (hasRefs : Bool) : Object → Prop
  | .null | .boolean _ | .integer _ | .real _ | .string _ | .name _ => True
  | .reference n _ => hasRefs = true ∧ n ≠ 0
  | .array items => ValidItems hasRefs items
  | .dictionary entries => (entries.map Prod.fst).Nodup ∧ ValidEntries hasRefs entries
  | .stream _ _ => False

def ValidItems (hasRefs : Bool) : List Object → Prop
  | [] => True
  | o :: rest => ValidObject hasRefs o ∧ ValidItems hasRefs rest

def ValidEntries (hasRefs : Bool) : Dictionary → Prop
  | [] => True
  | (_, v) :: rest => v ≠ .null ∧ ValidObject hasRefs v ∧ ValidEntries hasRefs rest

end

mutual

/-- Nesting depth of arrays and dictionaries in an object. -/
def objectDepth : Object → Nat
  | .array items => itemsDepth items + 1
  | .dictionary entries => entriesDepth entries + 1
  | _ => 0

def itemsDepth : List Object → Nat
  | [] => 0
  | o :: rest => max (objectDepth o) (itemsDepth rest)

def entriesDepth : Dictionary → Nat
  | [] => 0
  | (_, v) :: rest => max (objectDepth v) (entriesDepth rest)

end

mutual

/-- Exact number of recursive `Pdf.objects` steps needed to read an object emitted by `Write.object?`. -/
def objectSteps : Object → Nat
  | .array items => itemsSteps items + 2
  | .dictionary entries => entriesSteps entries + 2
  | _ => 1

def itemsSteps : List Object → Nat
  | [] => 0
  | o :: rest => objectSteps o + itemsSteps rest

def entriesSteps : Dictionary → Nat
  | [] => 0
  | (_, v) :: rest => objectSteps v + 1 + entriesSteps rest

end

mutual

private theorem objectSteps_le_length : ∀ (o : Object) (out : List UInt8),
    Write.object? o = some out → objectSteps o ≤ out.length
  | .null, out, h => by simp [Write.object?] at h; subst h; rw [ascii_null]; decide
  | .boolean b, out, h => by
    simp [Write.object?] at h; subst h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ascii_false]; decide
    · simp only [↓reduceIte, ascii_true]; decide
  | .integer n, out, h => by
    simp [Write.object?] at h; subst h
    exact List.length_pos_iff.mpr (integer_nonempty n)
  | .real x, out, h => by
    simp [Write.object?] at h
    exact List.length_pos_iff.mpr (real?_nonempty x out h)
  | .string b, out, h => by
    simp [Write.object?] at h; subst h
    rw [write_string_eq]; show 1 ≤ _; simp
  | .name s, out, h => by
    simp [Write.object?] at h
    obtain ⟨body, rfl, _⟩ := nameOf_write_name s out h
    show 1 ≤ ('/'.toUInt8 :: body).length; simp
  | .reference n g, out, h => by
    simp [Write.object?] at h; subst h
    show 1 ≤ (Write.reference n g "R").length
    rw [Write.reference, space_eq, ascii_R]
    simp only [List.length_append, List.length_singleton]; omega
  | .array items, out, h => by
    simp only [Write.object?, Option.map_eq_some_iff] at h
    obtain ⟨ib, hib, rfl⟩ := h
    have hi := itemsSteps_le_length items ib hib
    have hlen : (Write.ascii "[" ++ ib ++ Write.ascii "]").length = 1 + ib.length + 1 := by
      simp only [List.length_append, ascii_lbracket, ascii_rbracket, List.length_singleton]
    show itemsSteps items + 2 ≤ (Write.ascii "[" ++ ib ++ Write.ascii "]").length
    omega
  | .dictionary entries, out, h => by
    simp only [Write.object?, Option.map_eq_some_iff] at h
    obtain ⟨eb, heb, rfl⟩ := h
    have he := entriesSteps_le_length entries eb heb
    have hlen : (Write.ascii "<<" ++ eb ++ Write.ascii ">>").length = 2 + eb.length + 2 := by
      simp only [List.length_append, ascii_openDict, ascii_closeDict, List.length_cons, List.length_nil]
    show entriesSteps entries + 2 ≤ (Write.ascii "<<" ++ eb ++ Write.ascii ">>").length
    omega
  | .stream _ _, _, h => by simp [Write.object?] at h

private theorem itemsSteps_le_length : ∀ (items : List Object) (out : List UInt8),
    Write.items? items = some out → itemsSteps items ≤ out.length
  | [], out, h => by simp [Write.items?] at h; subst h; simp [itemsSteps]
  | o :: rest, out, h => by
    unfold Write.items? at h
    cases ho : Write.object? o with
    | none => rw [ho] at h; simp at h
    | some ob =>
      cases hr : Write.items? rest with
      | none => rw [ho, hr] at h; simp at h
      | some rb =>
        rw [ho, hr] at h
        have hout : out = ob ++ Write.space ++ rb := by
          change some (ob ++ Write.space ++ rb) = some out at h
          exact (Option.some.inj h).symm
        subst hout
        have h1 := objectSteps_le_length o ob ho
        have h2 := itemsSteps_le_length rest rb hr
        rw [space_eq]
        simp only [itemsSteps, List.length_append, List.length_singleton]; omega

private theorem entriesSteps_le_length : ∀ (entries : Dictionary) (out : List UInt8),
    Write.entries? entries = some out → entriesSteps entries ≤ out.length
  | [], out, h => by simp [Write.entries?] at h; subst h; simp [entriesSteps]
  | (k, v) :: rest, out, h => by
    unfold Write.entries? at h
    cases hk : Write.name? k with
    | none => rw [hk] at h; simp at h
    | some kb =>
      cases hv : Write.object? v with
      | none => rw [hk, hv] at h; simp at h
      | some vb =>
        cases hr : Write.entries? rest with
        | none => rw [hk, hv, hr] at h; simp at h
        | some rb =>
          rw [hk, hv, hr] at h
          have hout : out = kb ++ Write.space ++ vb ++ Write.space ++ rb := by
            change some (kb ++ Write.space ++ vb ++ Write.space ++ rb) = some out at h
            exact (Option.some.inj h).symm
          subst hout
          obtain ⟨body, rfl, _⟩ := nameOf_write_name k kb hk
          have h1 := objectSteps_le_length v vb hv
          have h2 := entriesSteps_le_length rest rb hr
          rw [space_eq]
          simp only [entriesSteps, List.length_append, List.length_cons]; omega

end

private theorem validEntries_nonnull {hasRefs : Bool} :
    ∀ (es : Dictionary), ValidEntries hasRefs es → ∀ kv ∈ es, kv.2 ≠ .null
  | [], _, _, h => by cases h
  | (_, _) :: rest, hve, kv, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact hve.1
    · exact validEntries_nonnull rest hve.2.2 kv h'

private theorem entriesOf_roundtrip (start : Nat) (entries : Dictionary)
    (behind : Dictionary) (keys : Std.TreeSet String)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hnonnull : ∀ kv ∈ entries, kv.2 ≠ .null)
    (hdisj : ∀ k ∈ entries.map Prod.fst, k ∉ keys) :
    entriesOf start (entries.reverse.flatMap fun (k, v) => [v, .name k]) behind keys =
      .ok (entries ++ behind) := by
  have hgen : ∀ (rev : Dictionary) (b : Dictionary) (ks : Std.TreeSet String),
      (rev.map Prod.fst).Nodup →
      (∀ kv ∈ rev, kv.2 ≠ .null) →
      (∀ k ∈ rev.map Prod.fst, k ∉ ks) →
      entriesOf start (rev.flatMap fun (k, v) => [v, .name k]) b ks = .ok (rev.reverse ++ b) := by
    intro rev
    induction rev with
    | nil => intro b ks _ _ _; rfl
    | cons kv rest ih =>
      intro b ks hnd hnn hdj
      obtain ⟨k, v⟩ := kv
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hv_ne : (v == .null) = false := beq_false_of_ne (hnn (k, v) (by simp))
      have hk_nin : ks.contains k = false := by
        cases hc : ks.contains k with
        | false => rfl
        | true => exact absurd (Std.TreeSet.contains_iff_mem.mp hc) (hdj k (by simp))
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, entriesOf, hk_nin,
        Bool.false_eq_true, ↓reduceIte, hv_ne]
      rw [ih ((k, v) :: b) (ks.insert k) hnd.2
        (fun x hx => hnn x (by simp [hx]))
        (fun k' hk' hmem => by
          rw [Std.TreeSet.mem_insert] at hmem
          rcases hmem with hcmp | hmem'
          · have heq : k = k' := (Std.LawfulEqCmp.compare_eq_iff_eq).mp hcmp
            subst heq; exact hnd.1 hk'
          · exact hdj k' (by simp [hk']) hmem')]
      simp [List.reverse_cons, List.append_assoc]
  have h := hgen entries.reverse behind keys
    (by rw [List.map_reverse]; exact nodup_reverse_of hnodup)
    (fun kv hkv => hnonnull kv (List.mem_reverse.mp hkv))
    (fun k hk => hdisj k (by rw [List.map_reverse] at hk; exact List.mem_reverse.mp hk))
  simpa using h

private theorem object_first_props (o : Object) (out : List UInt8) (h : Write.object? o = some out) :
    ∃ c rest, out = c :: rest ∧ isWhite c = false ∧ c ≠ '%'.toUInt8 ∧ c ≠ 'R'.toUInt8 := by
  cases o with
  | null =>
    simp [Write.object?] at h; subst h; rw [ascii_null]
    exact ⟨'n'.toUInt8, _, rfl, isWhite_false_of_isRegular isRegular_n, by decide, by decide⟩
  | boolean b =>
    simp [Write.object?] at h; subst h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ascii_false]
      exact ⟨'f'.toUInt8, _, rfl, isWhite_false_of_isRegular isRegular_f, by decide, by decide⟩
    · simp only [↓reduceIte, ascii_true]
      exact ⟨'t'.toUInt8, _, rfl, isWhite_false_of_isRegular isRegular_t, by decide, by decide⟩
  | integer n =>
    simp [Write.object?] at h; subst h
    obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil (integer_nonempty n)
    have hreg := integer_all_isRegular n c (by rw [hc]; simp)
    have hneR : c ≠ 'R'.toUInt8 := by
      unfold Write.integer at hc
      by_cases hneg : n < 0
      · rw [ite_eq_left hneg, List.singleton_append] at hc
        rw [(List.cons.inj hc).1.symm]; decide
      · rw [ite_eq_right hneg, List.nil_append] at hc
        have hd := digits_all_isDigit n.natAbs 1 c (by rw [hc]; simp)
        intro e; rw [e] at hd; exact absurd hd (by decide)
    exact ⟨c, rest, hc, isWhite_false_of_isRegular hreg, (isRegular_ne_special hreg).2.2.2.2.2.2.2, hneR⟩
  | real x =>
    simp [Write.object?] at h
    obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil (real?_nonempty x out h)
    have hreg := real?_all_isRegular x out h c (by rw [hc]; simp)
    have hneR : c ≠ 'R'.toUInt8 := by
      unfold Write.real? at h
      cases hf : (List.range (x.den.log2 + 1)).find? (fun k => 10 ^ k % x.den == 0) with
      | none => rw [hf] at h; simp at h
      | some k =>
        rw [hf] at h
        have hout := (Option.some.inj h).symm
        rw [hout] at hc
        by_cases hneg : x.num < 0
        · rw [ite_eq_left hneg] at hc
          rw [(List.cons.inj hc).1.symm]; decide
        · rw [ite_eq_right hneg, List.nil_append] at hc
          obtain ⟨d, rs, hd⟩ := List.exists_cons_of_ne_nil
            (digits_nonempty (x.num.natAbs * (10 ^ max k 1 / x.den) / 10 ^ max k 1) 1)
          rw [hd] at hc
          have hcd : d = c := (List.cons.inj hc).1
          have hdig := digits_all_isDigit _ 1 d (by rw [hd]; simp)
          intro e; rw [e] at hcd; rw [hcd] at hdig; exact absurd hdig (by decide)
    exact ⟨c, rest, hc, isWhite_false_of_isRegular hreg, (isRegular_ne_special hreg).2.2.2.2.2.2.2, hneR⟩
  | string b =>
    simp [Write.object?] at h; subst h
    refine ⟨'('.toUInt8, _, by rw [write_string_eq]; rfl, ?_, by decide, by decide⟩
    exact (isWhite_false_ne_percent_of_delim (Or.inr (Or.inl rfl))).1
  | name s =>
    simp [Write.object?] at h
    obtain ⟨body, rfl, _⟩ := nameOf_write_name s out h
    exact ⟨'/'.toUInt8, body, rfl, (isWhite_false_ne_percent_of_delim (Or.inl rfl)).1, by decide, by decide⟩
  | array items =>
    simp only [Write.object?, Option.map_eq_some_iff] at h
    obtain ⟨ib, _, rfl⟩ := h
    have hrew : Write.ascii "[" ++ ib ++ Write.ascii "]" = '['.toUInt8 :: (ib ++ [']'.toUInt8]) := by
      rw [ascii_lbracket, ascii_rbracket]; simp
    exact ⟨'['.toUInt8, ib ++ [']'.toUInt8], hrew,
      (isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inl rfl)))).1, by decide, by decide⟩
  | dictionary entries =>
    simp only [Write.object?, Option.map_eq_some_iff] at h
    obtain ⟨eb, _, rfl⟩ := h
    have hrew : Write.ascii "<<" ++ eb ++ Write.ascii ">>" =
        '<'.toUInt8 :: '<'.toUInt8 :: (eb ++ ['>'.toUInt8, '>'.toUInt8]) := by
      rw [ascii_openDict, ascii_closeDict]; simp
    exact ⟨'<'.toUInt8, '<'.toUInt8 :: (eb ++ ['>'.toUInt8, '>'.toUInt8]), hrew,
      (isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1, by decide, by decide⟩
  | reference n g =>
    simp [Write.object?] at h; subst h
    obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil (digits_nonempty n 1)
    have hdig := digits_all_isDigit n 1 c (by rw [hc]; simp)
    have hreg := isRegular_of_digit hdig
    have hneR : c ≠ 'R'.toUInt8 := by intro e; rw [e] at hdig; exact absurd hdig (by decide)
    exact ⟨c, rest ++ Write.space ++ Write.digits g 1 ++ Write.space ++ Write.ascii "R",
      by rw [Write.reference, hc]; simp, isWhite_false_of_isRegular hreg,
      (isRegular_ne_special hreg).2.2.2.2.2.2.2, hneR⟩
  | stream _ _ => simp [Write.object?] at h

private theorem items_first_props (elems : List Object) (out : List UInt8) (suf : ByteArray)
    (ho : Write.items? elems = some out)
    (hend : match suf[0]? with
           | none => True
           | some c => isWhite c = false ∧ c ≠ '%'.toUInt8 ∧ c ≠ 'R'.toUInt8) :
    match (⟨out.toArray⟩ ++ suf)[0]? with
    | none => True
    | some c => isWhite c = false ∧ c ≠ '%'.toUInt8 ∧ c ≠ 'R'.toUInt8 := by
  cases elems with
  | nil =>
    simp [Write.items?] at ho; subst ho
    rw [ba_of_list_nil, ba_empty_append]; exact hend
  | cons o rest =>
    unfold Write.items? at ho
    cases hob : Write.object? o with
    | none => rw [hob] at ho; simp at ho
    | some ob =>
      cases hrb : Write.items? rest with
      | none => rw [hob, hrb] at ho; simp at ho
      | some rb =>
        rw [hob, hrb] at ho
        have hout : out = ob ++ Write.space ++ rb := by
          change some (ob ++ Write.space ++ rb) = some out at ho
          exact (Option.some.inj ho).symm
        subst hout
        obtain ⟨c, rs, hc, hw, hpc, hR⟩ := object_first_props o ob hob
        rw [ba_getElem?_append_left (by rw [ba_size_mk]; simp [hc])]
        have h0 : (⟨(ob ++ Write.space ++ rb).toArray⟩ : ByteArray)[0]? = some c := by
          rw [hc]; exact ba_list_getElem?_zero c _
        rw [h0]; exact ⟨hw, hpc, hR⟩

private theorem regular_first_ne_R (bytes : ByteArray) (pos fuel : Nat)
    (h : match bytes[pos]? with | none => True | some c => c ≠ 'R'.toUInt8) :
    (regular bytes Class.inFile fuel pos []).1 ≠ ['R'.toUInt8] := by
  cases fuel with
  | zero => simp [regular]
  | succ fuel =>
    cases hg : bytes[pos]? with
    | none => rw [regular_step_none bytes fuel pos [] hg]; simp
    | some c =>
      rw [hg] at h
      rw [regular_step_some bytes fuel pos [] c hg]
      by_cases hreg : isRegular c = true
      · rw [ite_eq_left hreg]
        have hp := regular_prefix_of_cons bytes fuel (pos + 1) [c]
        intro heq
        rw [heq] at hp
        obtain ⟨t, ht⟩ := hp
        simp only [List.reverse_singleton, List.singleton_append] at ht
        exact h (List.cons.inj ht).1
      · rw [ite_eq_right hreg]; simp

private theorem regular_first_eq_of_isRegular (bytes : ByteArray) (pos fuel : Nat) (c : UInt8)
    (hf : 0 < fuel) (hg : bytes[pos]? = some c) (hreg : isRegular c = true) :
    ∃ rest, (regular bytes Class.inFile fuel pos []).1 = c :: rest := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [regular_step_some bytes fuel pos [] c hg, ite_eq_left hreg]
    obtain ⟨t, ht⟩ := regular_prefix_of_cons bytes fuel (pos + 1) [c]
    simp only [List.reverse_singleton, List.singleton_append] at ht
    exact ⟨t, ht.symm⟩

/-- Predicate guaranteeing that after reading a token ending at `pos`, `reference?` cannot
accidentally consume the following tokens as `gen R`. -/
private def safeTail (bytes : ByteArray) (pos : Nat) : Prop :=
  match bytes[pos]? with
  | none => True
  | some c =>
    c = ' '.toUInt8 ∧
    (let (gen, pos1) := regular bytes Class.inFile bytes.size (skip bytes bytes.size pos) []
     (generationNumber? gen).isSome = true →
       let (word, _) := regular bytes Class.inFile bytes.size (skip bytes bytes.size pos1) []
       word ≠ ['R'.toUInt8])

private theorem safeTail_of_empty (pre : ByteArray) : safeTail pre pre.size := by
  unfold safeTail
  rw [getElem?_neg pre pre.size (Nat.lt_irrefl _)]; trivial

private theorem safeTail_of_space_nondigit (pre suf : ByteArray)
    (hnext : match suf[0]? with
             | none => True
             | some c => isWhite c = false ∧ c ≠ '%'.toUInt8 ∧ isDigit c = false) :
    safeTail (pre ++ ⟨Write.space.toArray⟩ ++ suf) pre.size := by
  let b := pre ++ ⟨Write.space.toArray⟩ ++ suf
  have hspace : b[pre.size]? = some ' '.toUInt8 :=
    ba_getElem?_mid_zero pre ' '.toUInt8 [] suf
  have hb1 : b[pre.size + 1]? = suf[0]? := by
    have := ba_mid_end pre Write.space suf
    rw [space_eq, List.length_singleton] at this; exact this
  have hbsz : b.size = pre.size + 1 + suf.size := by
    rw [show b.size = pre.size + Write.space.length + suf.size from ba_size_mid pre Write.space suf,
        space_eq, List.length_singleton]
  have hskip : skip b b.size pre.size = pre.size + 1 := by
    cases hs : suf[0]? with
    | none =>
      have hsz_suf : suf.size = 0 := by
        cases hss : suf.size with
        | zero => rfl
        | succ m => rw [getElem?_pos suf 0 (by omega)] at hs; simp at hs
      have hfb : b.size = pre.size + 1 := by omega
      rw [hfb, skip, hspace]; dsimp only
      rw [ite_eq_left isWhite_space]
      cases hps : pre.size with
      | zero => rfl
      | succ p =>
        rw [skip, getElem?_neg b (p + 1 + 1) (by omega)]
    | some c =>
      have hs0 : 0 < suf.size := Nat.pos_of_ne_zero fun h0 => by
        rw [getElem?_neg suf 0 (by omega)] at hs; simp at hs
      apply skip_space_stop b pre.size b.size (by omega) hspace
      rw [hb1, hs]; rw [hs] at hnext; exact ⟨hnext.1, hnext.2.1⟩
  unfold safeTail
  change match b[pre.size]? with | none => True | some c => _
  rw [hspace]
  refine ⟨rfl, ?_⟩
  rw [hskip]
  cases hs : suf[0]? with
  | none =>
    rw [regular_stop b (pre.size + 1) b.size [] (by rw [hb1, hs]; trivial)]
    simp [generationNumber?, objectNumber?]
  | some c =>
    rw [hs] at hnext
    by_cases hreg : isRegular c = true
    · obtain ⟨t, ht⟩ := regular_first_eq_of_isRegular b (pre.size + 1) b.size c
        (by
          have hs0 : 0 < suf.size := Nat.pos_of_ne_zero fun h0 => by
            rw [getElem?_neg suf 0 (by omega)] at hs; simp at hs
          omega)
        (by rw [hb1, hs]) hreg
      have hgen_none : generationNumber? (c :: t) = none := by
        unfold generationNumber?
        have hne0 : (c :: t == ['0'.toUInt8]) = false := by
          apply beq_false_of_ne; intro e
          have hc0 : c = '0'.toUInt8 := (List.cons.inj e).1
          rw [hc0] at hnext; exact absurd (by decide : isDigit '0'.toUInt8 = true) (by rw [hnext.2.2]; decide)
        rw [hne0, ite_eq_right (by decide)]
        simp [objectNumber?, hnext.2.2]
      cases hr : regular b Class.inFile b.size (pre.size + 1) [] with
      | mk g p1 =>
        have hge : g = c :: t := by rw [← ht, hr]
        dsimp only
        rw [hge, hgen_none]; simp
    · have hr := regular_stop b (pre.size + 1) b.size [] (by rw [hb1, hs]; exact Bool.eq_false_iff.mpr hreg)
      rw [hr]; simp [generationNumber?, objectNumber?]

private theorem safeTail_of_space_digits_then_not_R (pre suf : ByteArray) (ds : List UInt8)
    (hne : ds ≠ []) (hreg : ∀ c ∈ ds, isRegular c = true)
    (hsuf : match suf[0]? with | none => True | some c => c = ' '.toUInt8)
    (hafter : match suf[1]? with
              | none => True
              | some c => isWhite c = false ∧ c ≠ '%'.toUInt8 ∧ c ≠ 'R'.toUInt8) :
    safeTail (pre ++ ⟨Write.space.toArray⟩ ++ (⟨ds.toArray⟩ ++ suf)) pre.size := by
  let p1 := pre ++ ⟨Write.space.toArray⟩
  let b := pre ++ ⟨Write.space.toArray⟩ ++ (⟨ds.toArray⟩ ++ suf)
  have hp1sz : p1.size = pre.size + 1 := by
    dsimp [p1]; rw [ByteArray.size_append]; exact congrArg (pre.size + ·) (by decide +kernel : ByteArray.size ⟨Write.space.toArray⟩ = 1)
  have hb1 : b = p1 ++ ⟨ds.toArray⟩ ++ suf := by dsimp [b, p1]; rw [← ba_append_assoc]
  have hbsz : b.size = p1.size + ds.length + suf.size := by rw [hb1, ba_size_mid]
  have hds_pos : 0 < ds.length := List.length_pos_iff.mpr hne
  have hspace : b[pre.size]? = some ' '.toUInt8 :=
    ba_getElem?_mid_zero pre ' '.toUInt8 [] (⟨ds.toArray⟩ ++ suf)
  have hskip : skip b b.size pre.size = p1.size := by
    rw [hp1sz]
    apply skip_space_stop b pre.size b.size (by omega) hspace
    rw [hb1, ← hp1sz]
    obtain ⟨d, rs, hd⟩ := List.exists_cons_of_ne_nil hne
    have hget : (p1 ++ ⟨ds.toArray⟩ ++ suf)[p1.size]? = some d := by
      rw [hd]; exact ba_getElem?_mid_zero p1 d rs suf
    have hrd := hreg d (by rw [hd]; simp)
    rw [hget]
    exact ⟨isWhite_false_of_isRegular hrd, (isRegular_ne_special hrd).2.2.2.2.2.2.2⟩
  have hgen_read : regular b Class.inFile b.size p1.size [] = (ds, p1.size + ds.length) := by
    have hr := regular_exact ds p1 suf b.size hreg (by omega) (by
      cases hs : suf[0]? with
      | none => trivial
      | some c => rw [hs] at hsuf; subst hsuf; exact isRegular_space)
    rw [← hb1] at hr; exact hr
  unfold safeTail
  change match b[pre.size]? with | none => True | some c => _
  rw [hspace]
  refine ⟨rfl, ?_⟩
  rw [hskip, hgen_read]
  dsimp only
  intro _
  have hb_end : b[p1.size + ds.length]? = suf[0]? := by rw [hb1]; exact ba_mid_end p1 ds suf
  have hb_end1 : b[p1.size + ds.length + 1]? = suf[1]? := by rw [hb1]; exact ba_mid_after p1 ds suf 1
  cases hs : suf[0]? with
  | none =>
    have hsk2 : skip b b.size (p1.size + ds.length) = p1.size + ds.length :=
      skip_stop b _ _ (by omega) (by rw [hb_end, hs]; trivial)
    rw [hsk2, regular_stop b _ _ _ (by rw [hb_end, hs]; trivial)]; simp
  | some c =>
    rw [hs] at hsuf; subst hsuf
    cases hs1 : suf[1]? with
    | none =>
      have hs0 : 0 < suf.size := Nat.pos_of_ne_zero fun h0 => by
        rw [getElem?_neg suf 0 (by omega)] at hs; simp at hs
      have hsk2 : skip b b.size (p1.size + ds.length) = p1.size + ds.length + 1 :=
        skip_space_stop b _ _ (by omega) (by rw [hb_end, hs]) (by rw [hb_end1, hs1]; trivial)
      rw [hsk2, regular_stop b _ _ _ (by rw [hb_end1, hs1]; trivial)]; simp
    | some d =>
      rw [hs1] at hafter
      have hs1_pos : 1 < suf.size := by
        cases hsz_s : suf.size with
        | zero => rw [getElem?_neg suf 1 (by omega)] at hs1; simp at hs1
        | succ k =>
          cases k with
          | zero => rw [getElem?_neg suf 1 (by omega)] at hs1; simp at hs1
          | succ m => omega
      have hsk2 : skip b b.size (p1.size + ds.length) = p1.size + ds.length + 1 :=
        skip_space_stop b _ _ (by omega) (by rw [hb_end, hs]) (by rw [hb_end1, hs1]; exact ⟨hafter.1, hafter.2.1⟩)
      rw [hsk2]
      exact regular_first_ne_R b _ _ (by rw [hb_end1, hs1]; exact hafter.2.2)

private theorem safeTail_of_space_object (pre suf : ByteArray) (o : Object) (out : List UInt8)
    (ho : Write.object? o = some out)
    (hsuf : match suf[0]? with | none => True | some c => c = ' '.toUInt8)
    (hafter : match suf[1]? with
              | none => True
              | some c => isWhite c = false ∧ c ≠ '%'.toUInt8 ∧ c ≠ 'R'.toUInt8) :
    safeTail (pre ++ ⟨Write.space.toArray⟩ ++ (⟨out.toArray⟩ ++ suf)) pre.size := by
  cases o with
  | null =>
    simp [Write.object?] at ho; subst ho
    apply safeTail_of_space_nondigit pre _
    rw [ascii_null, ba_getElem?_append_left (by rw [ba_size_mk]; decide), ba_list_getElem?_zero]
    exact ⟨isWhite_false_of_isRegular isRegular_n, by decide, by decide⟩
  | boolean bv =>
    simp [Write.object?] at ho; subst ho
    apply safeTail_of_space_nondigit pre _
    cases bv
    · simp only [Bool.false_eq_true, ↓reduceIte, ascii_false]
      rw [ba_getElem?_append_left (by rw [ba_size_mk]; decide), ba_list_getElem?_zero]
      exact ⟨isWhite_false_of_isRegular isRegular_f, by decide, by decide⟩
    · simp only [↓reduceIte, ascii_true]
      rw [ba_getElem?_append_left (by rw [ba_size_mk]; decide), ba_list_getElem?_zero]
      exact ⟨isWhite_false_of_isRegular isRegular_t, by decide, by decide⟩
  | integer n =>
    simp [Write.object?] at ho; subst ho
    exact safeTail_of_space_digits_then_not_R pre suf (Write.integer n)
      (integer_nonempty n) (integer_all_isRegular n) hsuf hafter
  | real x =>
    simp [Write.object?] at ho
    exact safeTail_of_space_digits_then_not_R pre suf out
      (real?_nonempty x out ho) (real?_all_isRegular x out ho) hsuf hafter
  | string sb =>
    simp [Write.object?] at ho; subst ho
    apply safeTail_of_space_nondigit pre _
    have hrew : Write.string sb = '('.toUInt8 :: (sb.toList.flatMap writeStringChar ++ [')'.toUInt8]) := by
      rw [write_string_eq]; rfl
    rw [hrew, ba_getElem?_append_left (by rw [ba_size_mk]; simp), ba_list_getElem?_zero]
    have h := isWhite_false_ne_percent_of_delim (Or.inr (Or.inl rfl))
    exact ⟨h.1, h.2, by decide⟩
  | name s =>
    simp [Write.object?] at ho
    obtain ⟨body, rfl, _⟩ := nameOf_write_name s out ho
    apply safeTail_of_space_nondigit pre _
    rw [ba_getElem?_append_left (by rw [ba_size_mk]; simp), ba_list_getElem?_zero]
    have h := isWhite_false_ne_percent_of_delim (Or.inl rfl)
    exact ⟨h.1, h.2, by decide⟩
  | array items =>
    simp only [Write.object?, Option.map_eq_some_iff] at ho
    obtain ⟨ib, _, rfl⟩ := ho
    apply safeTail_of_space_nondigit pre _
    have hrew : Write.ascii "[" ++ ib ++ Write.ascii "]" = '['.toUInt8 :: (ib ++ [']'.toUInt8]) := by
      rw [ascii_lbracket, ascii_rbracket]; simp
    rw [hrew, ba_getElem?_append_left (by rw [ba_size_mk]; simp), ba_list_getElem?_zero]
    have h := isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inl rfl)))
    exact ⟨h.1, h.2, by decide⟩
  | dictionary entries =>
    simp only [Write.object?, Option.map_eq_some_iff] at ho
    obtain ⟨eb, _, rfl⟩ := ho
    apply safeTail_of_space_nondigit pre _
    have hrew : Write.ascii "<<" ++ eb ++ Write.ascii ">>" =
        '<'.toUInt8 :: '<'.toUInt8 :: (eb ++ ['>'.toUInt8, '>'.toUInt8]) := by
      rw [ascii_openDict, ascii_closeDict]; simp
    rw [hrew, ba_getElem?_append_left (by rw [ba_size_mk]; simp), ba_list_getElem?_zero]
    have h := isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    exact ⟨h.1, h.2, by decide⟩
  | reference n g =>
    simp [Write.object?] at ho; subst ho
    let d1 := Write.digits n 1
    let d2 := Write.digits g 1
    let suf' := ⟨(Write.space ++ d2 ++ Write.space ++ Write.ascii "R").toArray⟩ ++ suf
    have hrew : pre ++ ⟨Write.space.toArray⟩ ++ (⟨(Write.reference n g "R").toArray⟩ ++ suf) =
        pre ++ ⟨Write.space.toArray⟩ ++ (⟨d1.toArray⟩ ++ suf') := by
      dsimp [suf', d1, d2]; rw [Write.reference]
      apply ByteArray.ext; apply Array.toList_inj.1; simp [Write.space]
    rw [hrew]
    apply safeTail_of_space_digits_then_not_R pre suf' d1 (digits_nonempty n 1) (digits_all_isRegular n 1)
    · dsimp [suf']
      rw [space_eq, ba_getElem?_append_left (by rw [ba_size_mk]; simp)]
      have h0 : (⟨([' '.toUInt8] ++ d2 ++ [' '.toUInt8] ++ Write.ascii "R").toArray⟩ : ByteArray)[0]? =
          some ' '.toUInt8 := ba_list_getElem?_zero ' '.toUInt8 _
      rw [h0]
    · dsimp [suf']
      obtain ⟨d, rs, hd⟩ := List.exists_cons_of_ne_nil (digits_nonempty g 1)
      have hlist : Write.space ++ d2 ++ Write.space ++ Write.ascii "R" =
          ' '.toUInt8 :: d :: (rs ++ [' '.toUInt8, 'R'.toUInt8]) := by
        rw [space_eq, ascii_R]; change [' '.toUInt8] ++ Write.digits g 1 ++ [' '.toUInt8] ++ ['R'.toUInt8] = _
        rw [hd]; simp
      have hget : (⟨(Write.space ++ d2 ++ Write.space ++ Write.ascii "R").toArray⟩ ++ suf)[1]? = some d := by
        rw [hlist, ba_getElem?_append_left (by rw [ba_size_mk]; simp)]
        exact ba_list_getElem?_idx _ 1 (by simp)
      have hdig := digits_all_isDigit g 1 d (by rw [hd]; simp)
      have hreg := isRegular_of_digit hdig
      have hneR : d ≠ 'R'.toUInt8 := by intro e; rw [e] at hdig; exact absurd hdig (by decide)
      rw [hget]
      exact ⟨isWhite_false_of_isRegular hreg, (isRegular_ne_special hreg).2.2.2.2.2.2.2, hneR⟩
  | stream _ _ => simp [Write.object?] at ho

private theorem safeTail_of_space_delim (pre suf : ByteArray) (c : UInt8) (rest : List UInt8)
    (hc : c = '/'.toUInt8 ∨ c = '('.toUInt8 ∨ c = '['.toUInt8 ∨ c = ']'.toUInt8 ∨
          c = '<'.toUInt8 ∨ c = '>'.toUInt8) :
    safeTail (pre ++ ⟨Write.space.toArray⟩ ++ (⟨(c :: rest).toArray⟩ ++ suf)) pre.size := by
  apply safeTail_of_space_nondigit pre _
  rw [ba_getElem?_append_left (by rw [ba_size_mk]; simp), ba_list_getElem?_zero]
  have hd := isWhite_false_ne_percent_of_delim hc
  have hnd : isDigit c = false := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hd.1, hd.2, hnd⟩

private theorem skip_space_nonempty_eq (b p suf : ByteArray) (ds : List UInt8) (pos : Nat)
    (hb : b = p ++ ⟨Write.space.toArray⟩ ++ (⟨ds.toArray⟩ ++ suf)) (hpos : pos = p.size)
    (hne : ds ≠ []) (hreg : ∀ c ∈ ds, isRegular c = true) (hp : 0 < p.size ∨ 0 < suf.size) :
    skip b b.size pos = pos + 1 := by
  subst hb; subst hpos
  have hbsz : (p ++ ⟨Write.space.toArray⟩ ++ (⟨ds.toArray⟩ ++ suf)).size =
      p.size + 1 + ds.length + suf.size := by
    rw [← ba_append_assoc, ba_size_mid, ba_size_append_space]
  have hd_pos : 0 < ds.length := List.length_pos_iff.mpr hne
  have h1 : 1 < (p ++ ⟨Write.space.toArray⟩ ++ (⟨ds.toArray⟩ ++ suf)).size := by
    rw [hbsz]; rcases hp with h | h <;> omega
  apply skip_space_stop _ p.size _ h1
  · rw [space_eq]; exact ba_getElem?_mid_zero p ' '.toUInt8 [] (⟨ds.toArray⟩ ++ suf)
  · obtain ⟨d, rs, hd⟩ := List.exists_cons_of_ne_nil hne
    have hget : (p ++ ⟨Write.space.toArray⟩ ++ (⟨ds.toArray⟩ ++ suf))[p.size + 1]? = some d := by
      rw [hd, ← ba_append_assoc, ← ba_size_append_space p]
      exact ba_getElem?_mid_zero (p ++ ⟨Write.space.toArray⟩) d rs suf
    have hrd := hreg d (by rw [hd]; simp)
    rw [hget]
    exact ⟨isWhite_false_of_isRegular hrd, (isRegular_ne_special hrd).2.2.2.2.2.2.2⟩

private theorem regular_exact_eq (b p suf : ByteArray) (chars : List UInt8) (pos : Nat)
    (hb : b = p ++ ⟨chars.toArray⟩ ++ suf) (hpos : pos = p.size)
    (hreg : ∀ c ∈ chars, isRegular c = true)
    (hstop : match suf[0]? with | none => True | some c => isRegular c = false) :
    regular b Class.inFile b.size pos [] = (chars, pos + chars.length) := by
  subst hb; subst hpos
  exact regular_exact chars p suf (p ++ ⟨chars.toArray⟩ ++ suf).size hreg
    (by rw [ba_size_mid]; omega) hstop

private theorem reference?_parts (pre suf : ByteArray) (d1 d2 : List UInt8) (n g : Nat)
    (hn : objectNumber? d1 = some n) (hg : generationNumber? d2 = some g)
    (hd1 : d1 ≠ []) (hd2 : d2 ≠ [])
    (hr2 : ∀ c ∈ d2, isRegular c = true)
    (hstop : match suf[0]? with | none => True | some c => isRegular c = false) :
    reference? (pre ++ ⟨(d1 ++ Write.space ++ d2 ++ Write.space ++ Write.ascii "R").toArray⟩ ++ suf)
      d1 (pre.size + d1.length) =
      some (.reference n g, pre.size + (d1 ++ Write.space ++ d2 ++ Write.space ++ Write.ascii "R").length) := by
  have hd1_pos : 0 < d1.length := List.length_pos_iff.mpr hd1
  have hsp1_eq : pre ++ ⟨(d1 ++ Write.space ++ d2 ++ Write.space ++ Write.ascii "R").toArray⟩ ++ suf =
      (pre ++ ⟨d1.toArray⟩) ++ ⟨Write.space.toArray⟩ ++
      (⟨d2.toArray⟩ ++ (⟨(Write.space ++ Write.ascii "R").toArray⟩ ++ suf)) := by
    apply ByteArray.ext; apply Array.toList_inj.1; simp [space_eq, ascii_R]
  have hgen_eq : pre ++ ⟨(d1 ++ Write.space ++ d2 ++ Write.space ++ Write.ascii "R").toArray⟩ ++ suf =
      (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩) ++ ⟨d2.toArray⟩ ++
      (⟨(Write.space ++ Write.ascii "R").toArray⟩ ++ suf) := by
    rw [hsp1_eq, ← ba_append_assoc]
  have hsp2_eq : pre ++ ⟨(d1 ++ Write.space ++ d2 ++ Write.space ++ Write.ascii "R").toArray⟩ ++ suf =
      (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩ ++ ⟨d2.toArray⟩) ++ ⟨Write.space.toArray⟩ ++
      (⟨(Write.ascii "R").toArray⟩ ++ suf) := by
    apply ByteArray.ext; apply Array.toList_inj.1; simp [space_eq, ascii_R]
  have hR_eq : pre ++ ⟨(d1 ++ Write.space ++ d2 ++ Write.space ++ Write.ascii "R").toArray⟩ ++ suf =
      (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩ ++ ⟨d2.toArray⟩ ++ ⟨Write.space.toArray⟩) ++
      ⟨['R'.toUInt8].toArray⟩ ++ suf := by
    rw [hsp2_eq, ← ba_append_assoc, ascii_R]
  have hsz1 : pre.size + d1.length = (pre ++ ⟨d1.toArray⟩).size := (ba_size_append_mk pre d1).symm
  have hsz2 : pre.size + d1.length + 1 = (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩).size := by
    rw [ba_size_append_space, ba_size_append_mk]
  have hsz3 : pre.size + d1.length + 1 + d2.length =
      (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩ ++ ⟨d2.toArray⟩).size := by
    rw [ba_size_append_mk, ba_size_append_space, ba_size_append_mk]
  have hsz4 : pre.size + d1.length + 1 + d2.length + 1 =
      (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩ ++ ⟨d2.toArray⟩ ++ ⟨Write.space.toArray⟩).size := by
    rw [ba_size_append_space, ba_size_append_mk, ba_size_append_space, ba_size_append_mk]
  have hsk1 := skip_space_nonempty_eq _ (pre ++ ⟨d1.toArray⟩)
    (⟨(Write.space ++ Write.ascii "R").toArray⟩ ++ suf) d2 (pre.size + d1.length)
    hsp1_eq hsz1 hd2 hr2 (Or.inl (by rw [ba_size_append_mk]; omega))
  have htail_stop : match (⟨(Write.space ++ Write.ascii "R").toArray⟩ ++ suf)[0]? with
      | none => True | some c => isRegular c = false := by
    rw [space_eq, ascii_R, ba_getElem?_append_left (by rw [ba_size_mk]; decide)]
    change match (⟨(' '.toUInt8 :: ['R'.toUInt8]).toArray⟩ : ByteArray)[0]? with
           | none => True | some c => isRegular c = false
    rw [ba_list_getElem?_zero]
    exact isRegular_space
  have hgen := regular_exact_eq _ (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩)
    (⟨(Write.space ++ Write.ascii "R").toArray⟩ ++ suf) d2 (pre.size + d1.length + 1)
    hgen_eq hsz2 hr2 htail_stop
  have hsk2 := skip_space_nonempty_eq _
    (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩ ++ ⟨d2.toArray⟩) suf (Write.ascii "R")
    (pre.size + d1.length + 1 + d2.length)
    hsp2_eq hsz3 (by rw [ascii_R]; decide) (by rw [ascii_R]; exact isRegular_R_bytes)
    (Or.inl (by rw [ba_size_append_mk, ba_size_append_space, ba_size_append_mk]; omega))
  have hword := regular_exact_eq _
    (pre ++ ⟨d1.toArray⟩ ++ ⟨Write.space.toArray⟩ ++ ⟨d2.toArray⟩ ++ ⟨Write.space.toArray⟩)
    suf ['R'.toUInt8] (pre.size + d1.length + 1 + d2.length + 1)
    hR_eq hsz4 isRegular_R_bytes hstop
  unfold reference?
  rw [hn]
  dsimp only [bind, Option.bind]
  rw [hsk1, hgen, hg]
  dsimp only [bind, Option.bind]
  rw [hsk2, hword]
  simp only [beq_self_eq_true, ↓reduceIte]
  apply congrArg (fun k => some (Object.reference n g, k))
  rw [space_eq, ascii_R]
  simp only [List.length_append, List.length_singleton]
  omega

private theorem reference?_write_reference (pre suf : ByteArray) (n g : Nat) (hn : n ≠ 0)
    (hstop : match suf[0]? with | none => True | some c => isRegular c = false) :
    let out := Write.reference n g "R"
    let b := pre ++ ⟨out.toArray⟩ ++ suf
    reference? b (Write.digits n 1) (pre.size + (Write.digits n 1).length) =
      some (.reference n g, pre.size + out.length) :=
  reference?_parts pre suf (Write.digits n 1) (Write.digits g 1) n g
    (objectNumber?_digits n hn) (generationNumber?_digits g)
    (digits_nonempty n 1) (digits_nonempty g 1) (digits_all_isRegular g 1) hstop

private theorem reference?_none_of_safeTail (b : ByteArray) (tok : List UInt8) (pos : Nat)
    (hsafe : safeTail b pos) :
    reference? b tok pos = none := by
  unfold reference?
  cases hn : objectNumber? tok with
  | none => rfl
  | some n =>
    simp only [bind, Option.bind]
    cases hp : b[pos]? with
    | none =>
      have hsk_none : b[skip b b.size pos]? = none := by
        have hge : b.size ≤ pos := Nat.le_of_not_lt fun hlt => by
          rw [getElem?_pos b pos hlt] at hp; simp at hp
        have hmono : ∀ (f p : Nat), b.size ≤ p → b.size ≤ skip b f p := by
          intro f; induction f with
          | zero => intro p h; exact h
          | succ f ih =>
            intro p h; rw [skip]
            rw [getElem?_neg b p (Nat.not_lt_of_ge h)]; exact h
        exact getElem?_neg b _ (Nat.not_lt_of_ge (hmono b.size pos hge))
      have hr : (regular b Class.inFile b.size (skip b b.size pos) []).1 = [] := by
        rw [regular_stop b _ b.size [] (by rw [hsk_none]; trivial)]; rfl
      cases hreg : regular b Class.inFile b.size (skip b b.size pos) [] with
      | mk gen pos1 =>
        have hgen_nil : gen = [] := by rw [← hr, hreg]
        rw [hgen_nil]; rfl
    | some c =>
      unfold safeTail at hsafe
      rw [hp] at hsafe
      cases hr : regular b Class.inFile b.size (skip b b.size pos) [] with
      | mk gen pos1 =>
        dsimp only
        cases hgen : generationNumber? gen with
        | none => rfl
        | some g =>
          have hnotR := hsafe.2 (by rw [hr]; simp [hgen])
          rw [hr] at hnotR
          cases hw : regular b Class.inFile b.size (skip b b.size pos1) [] with
          | mk word pos2 =>
            rw [hw] at hnotR
            have hne : (word == ['R'.toUInt8]) = false := beq_false_of_ne hnotR
            simp [hne]

private theorem items_first_nonwhite (elems : List Object) (out : List UInt8) (suf : ByteArray)
    (ho : Write.items? elems = some out)
    (hend : match suf[0]? with | none => True | some c => isWhite c = false ∧ c ≠ '%'.toUInt8) :
    match (⟨out.toArray⟩ ++ suf)[0]? with
    | none => True | some c => isWhite c = false ∧ c ≠ '%'.toUInt8 := by
  cases elems with
  | nil =>
    simp [Write.items?] at ho; subst ho
    rw [ba_of_list_nil, ba_empty_append]; exact hend
  | cons o rest =>
    unfold Write.items? at ho
    cases hob : Write.object? o with
    | none => rw [hob] at ho; simp at ho
    | some ob =>
      cases hrb : Write.items? rest with
      | none => rw [hob, hrb] at ho; simp at ho
      | some rb =>
        rw [hob, hrb] at ho
        have hout : out = ob ++ Write.space ++ rb := by
          change some (ob ++ Write.space ++ rb) = some out at ho
          exact (Option.some.inj ho).symm
        subst hout
        obtain ⟨c, rs, hc, hw, hpc, _⟩ := object_first_props o ob hob
        rw [ba_getElem?_append_left (by rw [ba_size_mk]; simp [hc])]
        have h0 : (⟨(ob ++ Write.space ++ rb).toArray⟩ : ByteArray)[0]? = some c := by
          rw [hc]; exact ba_list_getElem?_zero c _
        rw [h0]; exact ⟨hw, hpc⟩

private theorem entries_first_nonwhite (entries : Dictionary) (out : List UInt8) (suf : ByteArray)
    (ho : Write.entries? entries = some out)
    (hend : match suf[0]? with | none => True | some c => isWhite c = false ∧ c ≠ '%'.toUInt8) :
    match (⟨out.toArray⟩ ++ suf)[0]? with
    | none => True | some c => isWhite c = false ∧ c ≠ '%'.toUInt8 := by
  cases entries with
  | nil =>
    simp [Write.entries?] at ho; subst ho
    rw [ba_of_list_nil, ba_empty_append]; exact hend
  | cons kv rest =>
    cases kv with
    | mk k v =>
    unfold Write.entries? at ho
    cases hk : Write.name? k with
    | none => rw [hk] at ho; simp at ho
    | some kb =>
      cases hv : Write.object? v with
      | none => rw [hk, hv] at ho; simp at ho
      | some vb =>
        cases hr : Write.entries? rest with
        | none => rw [hk, hv, hr] at ho; simp at ho
        | some rb =>
          rw [hk, hv, hr] at ho
          have hout : out = kb ++ Write.space ++ vb ++ Write.space ++ rb := by
            change some (kb ++ Write.space ++ vb ++ Write.space ++ rb) = some out at ho
            exact (Option.some.inj ho).symm
          subst hout
          obtain ⟨body, rfl, _⟩ := nameOf_write_name k kb hk
          rw [ba_getElem?_append_left (by rw [ba_size_mk]; simp)]
          have h0 : (⟨(('/'.toUInt8 :: body) ++ Write.space ++ vb ++ Write.space ++ rb).toArray⟩ : ByteArray)[0]? =
              some '/'.toUInt8 := ba_list_getElem?_zero '/'.toUInt8 _
          rw [h0]; exact isWhite_false_ne_percent_of_delim (Or.inl rfl)
private theorem objects_step_tok (b : ByteArray) (hr : Bool) (am k pos0 pos : Nat)
    (items : List Object) (ab : List Open) (tok : Token) (next : Nat)
    (hsk : skip b b.size pos0 = pos)
    (htok : tokenAt b pos = .ok (tok, next)) :
    objects b hr am (k + 1) pos0 items ab =
      (match tok with
       | .string s => objects b hr am k next (.string s :: items) ab
       | .name s => objects b hr am k next (.name s :: items) ab
       | .openArray =>
         match objects.opened am ⟨false, pos, items⟩ ab with
         | .error e => .error e
         | .ok ab' => objects b hr am k next [] ab'
       | .openDictionary =>
         match objects.opened am ⟨true, pos, items⟩ ab with
         | .error e => .error e
         | .ok ab' => objects b hr am k next [] ab'
       | .closeArray =>
         match ab with
         | ⟨false, _, bef⟩ :: ab' => objects b hr am k next (.array items.reverse :: bef) ab'
         | _ => .error (.wrong ⟨pos, .bracket⟩)
       | .closeDictionary =>
         match ab with
         | ⟨true, st, bef⟩ :: ab' =>
           match (liftM (entriesOf st items [] {}) : Except Stop Dictionary) with
           | .error e => .error e
           | .ok es => objects b hr am k next (.dictionary es :: bef) ab'
         | _ => .error (.wrong ⟨pos, .bracket⟩)
       | .regular cs =>
         match if hr = true then reference? b cs next else none with
         | some (r, next') => objects b hr am k next' (r :: items) ab
         | none =>
           match Object.ofRegular? cs, ab with
           | some o, _ => objects b hr am k next (o :: items) ab
           | none, [] => .ok ((items.reverse, .word (text cs)), next)
           | none, _ => .error (.wrong ⟨pos, .word (text cs)⟩)
       | .dataEnd =>
         match ab with
         | [] => .ok ((items.reverse, .dataEnd), next)
         | ⟨isDict, st, _⟩ :: _ =>
           .error (.wrong ⟨st, if isDict = true then .openDictionary else .openArray⟩)) := by
  rw [objects.eq_2, hsk]
  have hlift : (liftM (tokenAt b pos) : Except Stop (Token × Nat)) = .ok (tok, next) := by
    rw [htok]; rfl
  simp only [bind, Except.bind, hlift]
  cases tok with
  | string _ | name _ | dataEnd => rfl
  | openArray => dsimp only; cases objects.opened am ⟨false, pos, items⟩ ab <;> rfl
  | openDictionary => dsimp only; cases objects.opened am ⟨true, pos, items⟩ ab <;> rfl
  | closeArray => rfl
  | closeDictionary =>
    dsimp only
    cases ab with
    | nil => rfl
    | cons hd tl =>
      cases hd with
      | mk isDict st bef =>
        cases isDict with
        | false => rfl
        | true => dsimp only; cases (liftM (entriesOf st items [] {}) : Except Stop Dictionary) <;> rfl
  | regular _ => rfl

mutual

/-- Step lemmas for `Pdf.objects` over `Write.object?`, `Write.items?`, and `Write.entries?`,
parameterized by `pos0` with `skip bytes bytes.size pos0 = pre.size` so separating spaces are
consumed cleanly without redundant unwinding. -/
private theorem objects_write_step (hasRefs : Bool) (atMost : Nat) (o : Object) (out : List UInt8)
    (pre suf : ByteArray) (fuel pos0 : Nat) (items : List Object) (above : List Open)
    (hv : ValidObject hasRefs o)
    (ho : Write.object? o = some out)
    (hdepth : above.length + objectDepth o ≤ atMost)
    (hf : objectSteps o ≤ fuel)
    (hskip0 : skip (pre ++ ⟨out.toArray⟩ ++ suf) (pre ++ ⟨out.toArray⟩ ++ suf).size pos0 = pre.size)
    (hstop : match suf[0]? with | none => True | some c => isRegular c = false)
    (hsafe : hasRefs = true → (match o with | .integer _ | .real _ => True | _ => False) →
      safeTail (pre ++ ⟨out.toArray⟩ ++ suf) (pre.size + out.length)) :
    objects (pre ++ ⟨out.toArray⟩ ++ suf) hasRefs atMost fuel pos0 items above =
      objects (pre ++ ⟨out.toArray⟩ ++ suf) hasRefs atMost (fuel - objectSteps o)
        (pre.size + out.length) (o :: items) above := by
  let b := pre ++ ⟨out.toArray⟩ ++ suf
  have hsz : b.size = pre.size + out.length + suf.size := ba_size_mid pre out suf
  cases o with
  | null =>
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      simp [Write.object?] at ho; subst ho
      have hb_eq : b = pre ++ ⟨['n'.toUInt8, 'u'.toUInt8, 'l'.toUInt8, 'l'.toUInt8].toArray⟩ ++ suf := by
        dsimp [b]; rw [ascii_null]
      have h0 : b[pre.size]? = some 'n'.toUInt8 := by rw [hb_eq]; exact ba_getElem?_mid_zero pre 'n'.toUInt8 _ suf
      have hreg : regular b Class.inFile b.size pre.size [] =
          (Write.ascii "null", pre.size + (Write.ascii "null").length) :=
        regular_exact (Write.ascii "null") pre suf b.size isRegular_null_bytes
          (by have : b.size = pre.size + 4 + suf.size := by rw [hsz, ascii_null]; rfl
              rw [ascii_null]; simp; omega) hstop
      have htok : tokenAt b pre.size = .ok (.regular (Write.ascii "null"), pre.size + (Write.ascii "null").length) := by
        unfold tokenAt; rw [h0]; dsimp only; rw [ite_eq_left isRegular_n, hreg]
      rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok]
      dsimp only
      have href : (if hasRefs = true then reference? b (Write.ascii "null") (pre.size + (Write.ascii "null").length) else none) = none := by
        cases hasRefs
        · rfl
        · rw [ite_eq_left rfl]; unfold reference?; rw [ascii_null]; simp [objectNumber?, show isDigit 'n'.toUInt8 = false by decide]
      rw [href, ofRegular?_null]; rfl
  | boolean bv =>
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      simp [Write.object?] at ho; subst ho
      cases bv
      · have hb_eq : b = pre ++ ⟨['f'.toUInt8, 'a'.toUInt8, 'l'.toUInt8, 's'.toUInt8, 'e'.toUInt8].toArray⟩ ++ suf := by
          dsimp [b]; rw [ascii_false]
        have h0 : b[pre.size]? = some 'f'.toUInt8 := by rw [hb_eq]; exact ba_getElem?_mid_zero pre 'f'.toUInt8 _ suf
        have hreg : regular b Class.inFile b.size pre.size [] =
            (Write.ascii "false", pre.size + (Write.ascii "false").length) :=
          regular_exact (Write.ascii "false") pre suf b.size isRegular_false_bytes
            (by have : b.size = pre.size + 5 + suf.size := by
                  rw [hsz]; dsimp [b]; change pre.size + (Write.ascii "false").length + suf.size = _
                  rw [ascii_false]; rfl
                rw [ascii_false]; simp; omega) hstop
        have htok : tokenAt b pre.size = .ok (.regular (Write.ascii "false"), pre.size + (Write.ascii "false").length) := by
          unfold tokenAt; rw [h0]; dsimp only; rw [ite_eq_left isRegular_f, hreg]
        rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok]
        dsimp only
        have href : (if hasRefs = true then reference? b (Write.ascii "false") (pre.size + (Write.ascii "false").length) else none) = none := by
          cases hasRefs
          · rfl
          · rw [ite_eq_left rfl]; unfold reference?; rw [ascii_false]; simp [objectNumber?, show isDigit 'f'.toUInt8 = false by decide]
        rw [href]
        change (match Object.ofRegular? (Write.ascii "false"), above with
                | some o, _ => _ | none, [] => _ | none, _ => _) = _
        have hof : Object.ofRegular? (Write.ascii "false") = some (.boolean false) := ofRegular?_boolean false
        rw [hof]; rfl
      · have hb_eq : b = pre ++ ⟨['t'.toUInt8, 'r'.toUInt8, 'u'.toUInt8, 'e'.toUInt8].toArray⟩ ++ suf := by
          dsimp [b]; rw [ascii_true]
        have h0 : b[pre.size]? = some 't'.toUInt8 := by rw [hb_eq]; exact ba_getElem?_mid_zero pre 't'.toUInt8 _ suf
        have hreg : regular b Class.inFile b.size pre.size [] =
            (Write.ascii "true", pre.size + (Write.ascii "true").length) :=
          regular_exact (Write.ascii "true") pre suf b.size isRegular_true_bytes
            (by have : b.size = pre.size + 4 + suf.size := by
                  rw [hsz]; dsimp [b]; change pre.size + (Write.ascii "true").length + suf.size = _
                  rw [ascii_true]; rfl
                rw [ascii_true]; simp; omega) hstop
        have htok : tokenAt b pre.size = .ok (.regular (Write.ascii "true"), pre.size + (Write.ascii "true").length) := by
          unfold tokenAt; rw [h0]; dsimp only; rw [ite_eq_left isRegular_t, hreg]
        rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok]
        dsimp only
        have href : (if hasRefs = true then reference? b (Write.ascii "true") (pre.size + (Write.ascii "true").length) else none) = none := by
          cases hasRefs
          · rfl
          · rw [ite_eq_left rfl]; unfold reference?; rw [ascii_true]; simp [objectNumber?, show isDigit 't'.toUInt8 = false by decide]
        rw [href]
        change (match Object.ofRegular? (Write.ascii "true"), above with
                | some o, _ => _ | none, [] => _ | none, _ => _) = _
        have hof : Object.ofRegular? (Write.ascii "true") = some (.boolean true) := ofRegular?_boolean true
        rw [hof]; rfl
  | integer n =>
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      simp [Write.object?] at ho; subst ho
      obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil (integer_nonempty n)
      have hreg_c := integer_all_isRegular n c (by rw [hc]; simp)
      have h0 : b[pre.size]? = some c := by
        rw [show b = pre ++ ⟨(c :: rest).toArray⟩ ++ suf by simp [b, hc]]
        exact ba_getElem?_mid_zero pre c rest suf
      have hreg : regular b Class.inFile b.size pre.size [] = (Write.integer n, pre.size + (Write.integer n).length) :=
        regular_exact (Write.integer n) pre suf b.size (integer_all_isRegular n)
          (by have := List.length_pos_iff.mpr (integer_nonempty n); rw [hsz]; omega) hstop
      have htok : tokenAt b pre.size = .ok (.regular (Write.integer n), pre.size + (Write.integer n).length) := by
        unfold tokenAt; rw [h0]; dsimp only; rw [ite_eq_left hreg_c, hreg]
      rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok]
      dsimp only
      have href : (if hasRefs = true then reference? b (Write.integer n) (pre.size + (Write.integer n).length) else none) = none := by
        cases hasRefs
        · rfl
        · exact reference?_none_of_safeTail b (Write.integer n) (pre.size + (Write.integer n).length) (hsafe rfl trivial)
      rw [href, ofRegular?_integer]; rfl
  | real x =>
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      simp [Write.object?] at ho
      obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil (real?_nonempty x out ho)
      have hreg_c := real?_all_isRegular x out ho c (by rw [hc]; simp)
      have h0 : b[pre.size]? = some c := by
        rw [show b = pre ++ ⟨(c :: rest).toArray⟩ ++ suf by simp [b, hc]]
        exact ba_getElem?_mid_zero pre c rest suf
      have hreg : regular b Class.inFile b.size pre.size [] = (out, pre.size + out.length) :=
        regular_exact out pre suf b.size (real?_all_isRegular x out ho)
          (by have := List.length_pos_iff.mpr (real?_nonempty x out ho); rw [hsz]; omega) hstop
      have htok : tokenAt b pre.size = .ok (.regular out, pre.size + out.length) := by
        unfold tokenAt; rw [h0]; dsimp only; rw [ite_eq_left hreg_c, hreg]
      rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok]
      dsimp only
      have href : (if hasRefs = true then reference? b out (pre.size + out.length) else none) = none := by
        cases hasRefs
        · rfl
        · exact reference?_none_of_safeTail b out (pre.size + out.length) (hsafe rfl trivial)
      rw [href, ofRegular?_real x out ho]; rfl
  | string sb =>
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      simp [Write.object?] at ho; subst ho
      let body := sb.toList.flatMap writeStringChar
      have h0 : b[pre.size]? = some '('.toUInt8 := by
        rw [show b = pre ++ ⟨(Write.string sb).toArray⟩ ++ suf from rfl, write_string_eq]
        exact ba_getElem?_mid_zero pre '('.toUInt8 _ suf
      have hrew : b = (pre.push '('.toUInt8) ++ ⟨body.toArray⟩ ++ (⟨#[')'.toUInt8]⟩ ++ suf) := by
        dsimp [b]; rw [write_string_eq]; apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push, body]
      have hlen : sb.toList.length < b.size := by
        have hge : sb.toList.length ≤ body.length := flatMap_writeStringChar_len_ge sb.toList
        have hwlen : (Write.string sb).length = body.length + 2 := by
          rw [write_string_eq, List.length_append, List.length_cons, List.length_singleton]
        rw [hsz, hwlen]; omega
      have hlit := literal_write_go sb.toList (pre.push '('.toUInt8) suf .empty pre.size b.size hlen
      dsimp only at hlit
      rw [ByteArray.size_push, ba_empty_append, ba_of_toList] at hlit
      have hlit' : literal b pre.size b.size (pre.size + 1) 0 .empty =
          .ok (sb, pre.size + (Write.string sb).length) := by
        rw [show literal b pre.size b.size (pre.size + 1) 0 .empty =
            literal (pre.push '('.toUInt8 ++ ⟨body.toArray⟩ ++ (⟨#[')'.toUInt8]⟩ ++ suf)) pre.size b.size (pre.size + 1) 0 .empty by
          rw [← hrew]]
        rw [hlit, write_string_eq, List.length_append, List.length_cons, List.length_singleton]
        exact congrArg (fun k => Except.ok (sb, k)) (by omega)
      have htok : tokenAt b pre.size = .ok (.string sb, pre.size + (Write.string sb).length) := by
        rw [tokenAt, h0]
        simp only [isRegular_lparen, Bool.false_eq_true, ↓reduceIte,
          show ('('.toUInt8 == '/'.toUInt8) = false by decide, beq_self_eq_true, hlit']
        rfl
      rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok]
      rfl
  | name s =>
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      simp [Write.object?] at ho
      obtain ⟨body, rfl, hreg_body, hname⟩ := nameOf_write_name s out ho
      have h0 : b[pre.size]? = some '/'.toUInt8 :=
        ba_getElem?_mid_zero pre '/'.toUInt8 body suf
      have hrew : b = (pre.push '/'.toUInt8) ++ ⟨body.toArray⟩ ++ suf :=
        ba_push_mid pre '/'.toUInt8 body suf
      have hreg := regular_exact body (pre.push '/'.toUInt8) suf b.size hreg_body
        (by rw [hsz, List.length_cons]; omega) hstop
      rw [ByteArray.size_push] at hreg
      have hr' : regular b Class.inFile b.size (pre.size + 1) [] = (body, pre.size + 1 + body.length) := by
        rw [← hrew] at hreg; exact hreg
      have hname' := nameOf_pos_indep body 1 (pre.size + 1) [] s hname
      have htok : tokenAt b pre.size = .ok (.name s, pre.size + ('/'.toUInt8 :: body).length) := by
        rw [tokenAt, h0]
        simp only [isRegular_slash, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hr']
        dsimp only [bind, Except.bind, pure, Except.pure]
        rw [hname']; dsimp only
        rw [show pre.size + 1 + body.length = pre.size + ('/'.toUInt8 :: body).length by simp; omega]
      rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok]
      rfl
  | reference n g =>
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      simp [Write.object?] at ho; subst ho
      have hr_eq : hasRefs = true := hv.1
      have hn : n ≠ 0 := hv.2
      subst hr_eq
      obtain ⟨d, rest, hd⟩ := List.exists_cons_of_ne_nil (digits_nonempty n 1)
      have hreg_d := digits_all_isRegular n 1 d (by rw [hd]; simp)
      let sufR := ⟨(Write.space ++ Write.digits g 1 ++ Write.space ++ Write.ascii "R").toArray⟩ ++ suf
      have hb_d : b = pre ++ ⟨(Write.digits n 1).toArray⟩ ++ sufR := by
        dsimp [b, sufR]; rw [Write.reference]
        apply ByteArray.ext; apply Array.toList_inj.1; simp [Write.space]
      have h0 : b[pre.size]? = some d := by
        rw [hb_d, hd]; exact ba_getElem?_mid_zero pre d rest sufR
      have hreg := regular_exact (Write.digits n 1) pre sufR b.size (digits_all_isRegular n 1)
        (by rw [hsz, Write.reference, space_eq, ascii_R]; simp; omega)
        (by dsimp [sufR]; rw [space_eq, ba_getElem?_append_left (by rw [ba_size_mk]; simp)]
            exact isRegular_space)
      have hreg' : regular b Class.inFile b.size pre.size [] = (Write.digits n 1, pre.size + (Write.digits n 1).length) := by
        rw [← hb_d] at hreg; exact hreg
      have htok : tokenAt b pre.size = .ok (.regular (Write.digits n 1), pre.size + (Write.digits n 1).length) := by
        unfold tokenAt; rw [h0]; dsimp only; rw [ite_eq_left hreg_d, hreg']
      rw [objects_step_tok b true atMost fuel' pos0 pre.size items above _ _ hskip0 htok]
      dsimp only
      rw [ite_eq_left rfl, reference?_write_reference pre suf n g hn hstop]
      rfl
  | array elems =>
    simp only [Write.object?, Option.map_eq_some_iff] at ho
    obtain ⟨ib, hib, rfl⟩ := ho
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      have hb_eq : b = pre ++ ⟨('['.toUInt8 :: (ib ++ [']'.toUInt8])).toArray⟩ ++ suf := by
        dsimp [b]; rw [ascii_lbracket, ascii_rbracket]; simp
      have hopen : b[pre.size]? = some '['.toUInt8 := by
        rw [hb_eq]; exact ba_getElem?_mid_zero pre '['.toUInt8 _ suf
      have hlt : above.length < atMost := by simp [objectDepth] at hdepth; omega
      have htok_open : tokenAt b pre.size = .ok (.openArray, pre.size + 1) :=
        tokenAt_openArray b pre.size hopen
      rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok_open]
      dsimp only
      rw [objects.opened, ite_eq_left hlt]
      have hrew_items : b = (pre ++ ⟨(Write.ascii "[").toArray⟩) ++ ⟨ib.toArray⟩ ++ (⟨(Write.ascii "]").toArray⟩ ++ suf) := by
        dsimp [b]; rw [ascii_lbracket, ascii_rbracket]; apply ByteArray.ext; apply Array.toList_inj.1; simp
      have hsz_open : (pre ++ ⟨(Write.ascii "[").toArray⟩).size = pre.size + 1 := by
        rw [ByteArray.size_append, ba_size_mk, ascii_lbracket]; rfl
      have hskip_first : skip b b.size (pre.size + 1) = (pre ++ ⟨(Write.ascii "[").toArray⟩).size := by
        rw [hsz_open]
        apply skip_stop b (pre.size + 1) b.size (by rw [hsz, ascii_lbracket, ascii_rbracket]; simp; omega)
        have hpos : b[pre.size + 1]? = (⟨ib.toArray⟩ ++ (⟨(Write.ascii "]").toArray⟩ ++ suf))[0]? := by
          rw [hrew_items, ← hsz_open, ba_append_assoc, ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rw [hpos]
        exact items_first_nonwhite elems ib (⟨(Write.ascii "]").toArray⟩ ++ suf) hib (by
          rw [ascii_rbracket, ba_getElem?_append_left (by rw [ba_size_mk]; decide), ba_list_getElem?_zero]
          exact isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      rw [hrew_items]
      have hitems := items_write_step hasRefs atMost elems ib
        (pre ++ ⟨(Write.ascii "[").toArray⟩) (⟨(Write.ascii "]").toArray⟩ ++ suf)
        fuel' (pre.size + 1) [] (⟨false, pre.size, items⟩ :: above)
        hv hib (by simp [objectDepth] at hdepth ⊢; omega)
        (by simp [objectSteps] at hf; omega)
        (by rw [← hrew_items]; exact hskip_first)
        (by rw [ascii_rbracket, ba_getElem?_append_left (by rw [ba_size_mk]; decide)]
            exact ba_list_getElem?_zero _ _)
      dsimp only
      rw [hitems]
      have hfuel_close : 0 < fuel' - itemsSteps elems := by simp [objectSteps] at hf; omega
      obtain ⟨fuel'', hfuel''⟩ : ∃ k, fuel' - itemsSteps elems = k + 1 :=
        ⟨fuel' - itemsSteps elems - 1, by omega⟩
      rw [hfuel'']
      have hpos_close : (pre ++ ⟨(Write.ascii "[").toArray⟩).size + ib.length =
          (pre ++ ⟨(Write.ascii "[").toArray⟩ ++ ⟨ib.toArray⟩).size :=
        (ba_size_append_mk (pre ++ ⟨(Write.ascii "[").toArray⟩) ib).symm
      have hclose_get : b[(pre ++ ⟨(Write.ascii "[").toArray⟩).size + ib.length]? = some ']'.toUInt8 := by
        rw [hrew_items, hpos_close, ← ba_append_assoc]
        exact ba_getElem?_mid_closeArray _ suf
      have hskip_close : skip b b.size ((pre ++ ⟨(Write.ascii "[").toArray⟩).size + ib.length) =
          (pre ++ ⟨(Write.ascii "[").toArray⟩).size + ib.length := by
        apply skip_stop b _ b.size
          (by have hblen : b.size = pre.size + (1 + ib.length + 1) + suf.size := by
                rw [hsz, ascii_lbracket, ascii_rbracket]; simp; omega
              omega)
        rw [hclose_get]
        exact isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have htok_close : tokenAt b ((pre ++ ⟨(Write.ascii "[").toArray⟩).size + ib.length) =
          .ok (.closeArray, (pre ++ ⟨(Write.ascii "[").toArray⟩).size + ib.length + 1) :=
        tokenAt_closeArray b _ hclose_get
      rw [← hrew_items, objects_step_tok b hasRefs atMost fuel'' _ _ _ _ _ _ hskip_close htok_close]
      dsimp only
      rw [List.append_nil, List.reverse_reverse]
      have hpos_fin : (pre ++ ⟨(Write.ascii "[").toArray⟩).size + ib.length + 1 =
          pre.size + (Write.ascii "[" ++ ib ++ Write.ascii "]").length := by
        rw [hsz_open, ascii_lbracket, ascii_rbracket]; simp; omega
      have hfuel_fin : fuel'' = fuel' + 1 - objectSteps (.array elems) := by
        simp [objectSteps] at hf ⊢; omega
      rw [hpos_fin, hfuel_fin]
  | dictionary entries =>
    simp only [Write.object?, Option.map_eq_some_iff] at ho
    obtain ⟨eb, heb, rfl⟩ := ho
    cases fuel with
    | zero => simp [objectSteps] at hf
    | succ fuel' =>
      have ⟨hopen0, hopen1⟩ := ba_getElem?_mid_openDict pre suf eb
      have hlt : above.length < atMost := by simp [objectDepth] at hdepth; omega
      have htok_open : tokenAt b pre.size = .ok (.openDictionary, pre.size + 2) :=
        tokenAt_openDictionary b pre.size hopen0 hopen1
      rw [objects_step_tok b hasRefs atMost fuel' pos0 pre.size items above _ _ hskip0 htok_open]
      dsimp only
      rw [objects.opened, ite_eq_left hlt]
      dsimp only
      have hrew_ent : b = (pre ++ ⟨(Write.ascii "<<").toArray⟩) ++ ⟨eb.toArray⟩ ++ (⟨(Write.ascii ">>").toArray⟩ ++ suf) := by
        dsimp [b]; rw [ascii_openDict, ascii_closeDict]; apply ByteArray.ext; apply Array.toList_inj.1; simp
      have hsz_open : (pre ++ ⟨(Write.ascii "<<").toArray⟩).size = pre.size + 2 := by
        rw [ByteArray.size_append, ba_size_mk, ascii_openDict]; rfl
      have hskip_first : skip b b.size (pre.size + 2) = (pre ++ ⟨(Write.ascii "<<").toArray⟩).size := by
        rw [hsz_open]
        apply skip_stop b (pre.size + 2) b.size (by rw [hsz, ascii_openDict, ascii_closeDict]; simp; omega)
        have hpos : b[pre.size + 2]? = (⟨eb.toArray⟩ ++ (⟨(Write.ascii ">>").toArray⟩ ++ suf))[0]? := by
          rw [hrew_ent, ← hsz_open, ba_append_assoc, ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rw [hpos]
        exact entries_first_nonwhite entries eb (⟨(Write.ascii ">>").toArray⟩ ++ suf) heb (by
          rw [ascii_closeDict, ba_getElem?_append_left (by rw [ba_size_mk]; decide), ba_list_getElem?_zero]
          exact isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      rw [hrew_ent]
      have hent := entries_write_step hasRefs atMost entries eb
        (pre ++ ⟨(Write.ascii "<<").toArray⟩) (⟨(Write.ascii ">>").toArray⟩ ++ suf)
        fuel' (pre.size + 2) [] (⟨true, pre.size, items⟩ :: above)
        hv.2 heb (by simp [objectDepth] at hdepth ⊢; omega)
        (by simp [objectSteps] at hf; omega)
        (by rw [← hrew_ent]; exact hskip_first)
        (by rw [ascii_closeDict, ba_getElem?_append_left (by rw [ba_size_mk]; decide)]
            exact ba_list_getElem?_zero _ _)
        (by rw [ascii_closeDict, ba_getElem?_append_left (by rw [ba_size_mk]; decide)]
            exact ba_list_getElem?_idx _ 1 (by decide))
      dsimp only at hent
      rw [hent]
      have hfuel_close : 0 < fuel' - entriesSteps entries := by simp [objectSteps] at hf; omega
      obtain ⟨fuel'', hfuel''⟩ : ∃ k, fuel' - entriesSteps entries = k + 1 :=
        ⟨fuel' - entriesSteps entries - 1, by omega⟩
      rw [hfuel'']
      have hpos_close : (pre ++ ⟨(Write.ascii "<<").toArray⟩).size + eb.length =
          (pre ++ ⟨(Write.ascii "<<").toArray⟩ ++ ⟨eb.toArray⟩).size :=
        (ba_size_append_mk (pre ++ ⟨(Write.ascii "<<").toArray⟩) eb).symm
      have ⟨hclose0, hclose1⟩ :
          b[(pre ++ ⟨(Write.ascii "<<").toArray⟩).size + eb.length]? = some '>'.toUInt8 ∧
          b[(pre ++ ⟨(Write.ascii "<<").toArray⟩).size + eb.length + 1]? = some '>'.toUInt8 := by
        rw [hrew_ent, hpos_close, ← ba_append_assoc]
        exact ba_getElem?_mid_closeDict _ suf
      have hskip_close : skip b b.size ((pre ++ ⟨(Write.ascii "<<").toArray⟩).size + eb.length) =
          (pre ++ ⟨(Write.ascii "<<").toArray⟩).size + eb.length := by
        apply skip_stop b _ b.size
          (by have hblen : b.size = pre.size + (2 + eb.length + 2) + suf.size := by
                rw [hsz, ascii_openDict, ascii_closeDict]; simp; omega
              omega)
        rw [hclose0]
        exact isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      have htok_close : tokenAt b ((pre ++ ⟨(Write.ascii "<<").toArray⟩).size + eb.length) =
          .ok (.closeDictionary, (pre ++ ⟨(Write.ascii "<<").toArray⟩).size + eb.length + 2) :=
        tokenAt_closeDictionary b _ hclose0 hclose1
      rw [← hrew_ent, objects_step_tok b hasRefs atMost fuel'' _ _ _ _ _ _ hskip_close htok_close]
      dsimp only
      have hentries_ok := entriesOf_roundtrip pre.size entries [] {} hv.1
        (validEntries_nonnull entries hv.2)
        (fun _ _ => Std.TreeSet.not_mem_emptyc)
      rw [List.append_nil] at hentries_ok
      rw [List.append_nil, show (liftM (entriesOf pre.size (entries.reverse.flatMap fun (k, v) => [v, .name k]) [] {}) :
          Except Stop Dictionary) = .ok entries by rw [hentries_ok]; rfl]
      dsimp only
      have hpos_fin : (pre ++ ⟨(Write.ascii "<<").toArray⟩).size + eb.length + 2 =
          pre.size + (Write.ascii "<<" ++ eb ++ Write.ascii ">>").length := by
        rw [hsz_open, ascii_openDict, ascii_closeDict]; simp; omega
      have hfuel_fin : fuel'' = fuel' + 1 - objectSteps (.dictionary entries) := by
        simp [objectSteps] at hf ⊢; omega
      rw [hpos_fin, hfuel_fin]
  | stream _ _ => exact False.elim hv
termination_by sizeOf o

private theorem items_write_step (hasRefs : Bool) (atMost : Nat) (elems : List Object) (out : List UInt8)
    (pre suf : ByteArray) (fuel pos0 : Nat) (items : List Object) (above : List Open)
    (hv : ValidItems hasRefs elems)
    (ho : Write.items? elems = some out)
    (hdepth : above.length + itemsDepth elems ≤ atMost)
    (hf : itemsSteps elems < fuel)
    (hskip0 : skip (pre ++ ⟨out.toArray⟩ ++ suf) (pre ++ ⟨out.toArray⟩ ++ suf).size pos0 = pre.size)
    (hend : suf[0]? = some ']'.toUInt8) :
    objects (pre ++ ⟨out.toArray⟩ ++ suf) hasRefs atMost fuel pos0 items above =
      objects (pre ++ ⟨out.toArray⟩ ++ suf) hasRefs atMost (fuel - itemsSteps elems)
        (pre.size + out.length) (elems.reverse ++ items) above := by
  cases elems with
  | nil =>
    simp [Write.items?] at ho; subst ho
    simp only [itemsSteps, Nat.sub_zero, List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append]
    cases fuel with
    | zero => omega
    | succ k =>
      let b := pre ++ ⟨([] : List UInt8).toArray⟩ ++ suf
      have hc : b[pre.size]? = some ']'.toUInt8 := by
        dsimp [b]; rw [ba_of_list_nil, ba_append_empty, ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self]; exact hend
      have hsk_id : skip b b.size pre.size = pre.size := by
        apply skip_stop b pre.size b.size (by
          dsimp [b]; rw [ba_size_mid]; simp
          exact Nat.pos_of_ne_zero fun h0 => by rw [getElem?_neg suf 0 (by omega)] at hend; simp at hend)
        rw [hc]; exact isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have htok : tokenAt b pre.size = .ok (.closeArray, pre.size + 1) :=
        tokenAt_closeArray b pre.size hc
      rw [objects_step_tok b hasRefs atMost k pos0 pre.size items above _ _ hskip0 htok,
          objects_step_tok b hasRefs atMost k pre.size pre.size items above _ _ hsk_id htok]
  | cons o rest =>
    unfold Write.items? at ho
    cases hob : Write.object? o with
    | none => rw [hob] at ho; simp at ho
    | some ob =>
      cases hrb : Write.items? rest with
      | none => rw [hob, hrb] at ho; simp at ho
      | some rb =>
        rw [hob, hrb] at ho
        have hout : out = ob ++ Write.space ++ rb := by
          change some (ob ++ Write.space ++ rb) = some out at ho
          exact (Option.some.inj ho).symm
        subst hout
        let suf1 := ⟨Write.space.toArray⟩ ++ (⟨rb.toArray⟩ ++ suf)
        have hrew1 : pre ++ ⟨(ob ++ Write.space ++ rb).toArray⟩ ++ suf = pre ++ ⟨ob.toArray⟩ ++ suf1 := by
          dsimp [suf1]; apply ByteArray.ext; apply Array.toList_inj.1; simp
        have hsafe1 : hasRefs = true → safeTail (pre ++ ⟨ob.toArray⟩ ++ suf1) (pre.size + ob.length) := by
          intro _
          have hsz_ob : (pre ++ ⟨ob.toArray⟩).size = pre.size + ob.length := ba_size_append_mk pre ob
          rw [show pre ++ ⟨ob.toArray⟩ ++ suf1 = (pre ++ ⟨ob.toArray⟩) ++ ⟨Write.space.toArray⟩ ++ (⟨rb.toArray⟩ ++ suf) by
            dsimp [suf1]; rw [← ba_append_assoc], ← hsz_ob]
          cases rest with
          | nil =>
            simp [Write.items?] at hrb; subst hrb
            obtain ⟨sr, hsr⟩ := ba_cons_split suf ']'.toUInt8 hend
            rw [ba_of_list_nil, ba_empty_append, hsr]
            exact safeTail_of_space_delim _ sr ']'.toUInt8 [] (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          | cons o2 rest2 =>
            unfold Write.items? at hrb
            cases hob2 : Write.object? o2 with
            | none => rw [hob2] at hrb; simp at hrb
            | some ob2 =>
              cases hrb2 : Write.items? rest2 with
              | none => rw [hob2, hrb2] at hrb; simp at hrb
              | some rb2 =>
                rw [hob2, hrb2] at hrb
                have hrb_eq : rb = ob2 ++ Write.space ++ rb2 := by
                  change some (ob2 ++ Write.space ++ rb2) = some rb at hrb
                  exact (Option.some.inj hrb).symm
                subst hrb_eq
                have hrew_o2 : ⟨(ob2 ++ Write.space ++ rb2).toArray⟩ ++ suf =
                    ⟨ob2.toArray⟩ ++ (⟨Write.space.toArray⟩ ++ (⟨rb2.toArray⟩ ++ suf)) := by
                  apply ByteArray.ext; apply Array.toList_inj.1; simp
                rw [hrew_o2]
                apply safeTail_of_space_object _ _ o2 ob2 hob2
                · rw [space_eq, ba_getElem?_append_left (by rw [ba_size_mk]; decide)]
                  change match (⟨[' '.toUInt8].toArray⟩ : ByteArray)[0]? with
                         | none => True | some c => c = ' '.toUInt8
                  rw [ba_list_getElem?_zero]
                · rw [space_eq, ba_getElem?_append_right (by rw [ba_size_mk]; decide),
                      show (1 : Nat) - (⟨[' '.toUInt8].toArray⟩ : ByteArray).size = 0 from rfl]
                  exact items_first_props rest2 rb2 suf hrb2 (by
                    rw [hend]
                    exact ⟨(isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1,
                           by decide, by decide⟩)
        rw [hrew1]
        have hstep1 := objects_write_step hasRefs atMost o ob pre suf1 fuel pos0 items above
          hv.1 hob (by simp [itemsDepth] at hdepth; omega) (by simp [itemsSteps] at hf; omega)
          (by rw [← hrew1]; exact hskip0)
          (by dsimp [suf1]; rw [space_eq, ba_getElem?_append_left (by rw [ba_size_mk]; decide), ba_list_getElem?_zero]
              exact isRegular_space)
          (by intro _ _; exact hsafe1 (by assumption))
        rw [hstep1]
        let p_next := pre ++ ⟨ob.toArray⟩ ++ ⟨Write.space.toArray⟩
        have hrew2 : pre ++ ⟨ob.toArray⟩ ++ suf1 = p_next ++ ⟨rb.toArray⟩ ++ suf := by
          dsimp [p_next, suf1]; apply ByteArray.ext; apply Array.toList_inj.1; simp
        have hpn_sz : p_next.size = pre.size + ob.length + 1 := by
          dsimp [p_next]; rw [ba_size_append_space, ba_size_append_mk]
        have hskip_sp : skip (p_next ++ ⟨rb.toArray⟩ ++ suf) (p_next ++ ⟨rb.toArray⟩ ++ suf).size
            (pre.size + ob.length) = p_next.size := by
          have hsuf_pos : 0 < suf.size := Nat.pos_of_ne_zero fun h0 => by
            rw [getElem?_neg suf 0 (by omega)] at hend; simp at hend
          have hsp : (p_next ++ ⟨rb.toArray⟩ ++ suf)[pre.size + ob.length]? = some ' '.toUInt8 := by
            rw [show p_next ++ ⟨rb.toArray⟩ ++ suf = (pre ++ ⟨ob.toArray⟩) ++ ⟨Write.space.toArray⟩ ++ (⟨rb.toArray⟩ ++ suf) by
              dsimp [p_next]; rw [ba_append_assoc]]
            have hsz_ob : (pre ++ ⟨ob.toArray⟩).size = pre.size + ob.length := ba_size_append_mk pre ob
            rw [← hsz_ob, space_eq]; exact ba_getElem?_mid_zero (pre ++ ⟨ob.toArray⟩) ' '.toUInt8 [] _
          rw [hpn_sz]
          apply skip_space_stop _ _ _ (by rw [ba_size_mid, hpn_sz]; omega) hsp
          rw [← hpn_sz, ba_append_assoc, ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          exact items_first_nonwhite rest rb suf hrb (by
            rw [hend]; exact isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        rw [hrew2]
        have hrec := items_write_step hasRefs atMost rest rb p_next suf (fuel - objectSteps o)
          (pre.size + ob.length) (o :: items) above
          hv.2 hrb (by simp [itemsDepth] at hdepth; omega) (by simp [itemsSteps] at hf; omega) hskip_sp hend
        rw [hrec]
        rw [show fuel - objectSteps o - itemsSteps rest = fuel - itemsSteps (o :: rest) by simp [itemsSteps]; omega,
            show p_next.size + rb.length = pre.size + (ob ++ Write.space ++ rb).length by
              rw [hpn_sz, space_eq]; simp; omega,
            show rest.reverse ++ o :: items = (o :: rest).reverse ++ items by simp [List.reverse_cons, List.append_assoc]]
termination_by sizeOf elems

private theorem entries_write_step (hasRefs : Bool) (atMost : Nat) (entries : Dictionary) (out : List UInt8)
    (pre suf : ByteArray) (fuel pos0 : Nat) (items : List Object) (above : List Open)
    (hv : ValidEntries hasRefs entries)
    (ho : Write.entries? entries = some out)
    (hdepth : above.length + entriesDepth entries ≤ atMost)
    (hf : entriesSteps entries < fuel)
    (hskip0 : skip (pre ++ ⟨out.toArray⟩ ++ suf) (pre ++ ⟨out.toArray⟩ ++ suf).size pos0 = pre.size)
    (hend : suf[0]? = some '>'.toUInt8)
    (hend1 : suf[1]? = some '>'.toUInt8) :
    objects (pre ++ ⟨out.toArray⟩ ++ suf) hasRefs atMost fuel pos0 items above =
      objects (pre ++ ⟨out.toArray⟩ ++ suf) hasRefs atMost (fuel - entriesSteps entries)
        (pre.size + out.length) ((entries.reverse.flatMap fun (k, v) => [v, .name k]) ++ items) above := by
  cases entries with
  | nil =>
    simp [Write.entries?] at ho; subst ho
    simp only [entriesSteps, Nat.sub_zero, List.length_nil, Nat.add_zero, List.reverse_nil,
      List.flatMap_nil, List.nil_append]
    cases fuel with
    | zero => omega
    | succ k =>
      let b := pre ++ ⟨([] : List UInt8).toArray⟩ ++ suf
      have hc : b[pre.size]? = some '>'.toUInt8 := by
        dsimp [b]; rw [ba_of_list_nil, ba_append_empty, ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self]; exact hend
      have hc1 : b[pre.size + 1]? = some '>'.toUInt8 := by
        dsimp [b]; rw [ba_of_list_nil, ba_append_empty, ba_getElem?_append_right (by omega),
          show pre.size + 1 - pre.size = 1 by omega]; exact hend1
      have hsk_id : skip b b.size pre.size = pre.size := by
        apply skip_stop b pre.size b.size (by
          dsimp [b]; rw [ba_size_mid]; simp
          exact Nat.pos_of_ne_zero fun h0 => by rw [getElem?_neg suf 0 (by omega)] at hend; simp at hend)
        rw [hc]; exact isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      have htok : tokenAt b pre.size = .ok (.closeDictionary, pre.size + 2) :=
        tokenAt_closeDictionary b pre.size hc hc1
      rw [objects_step_tok b hasRefs atMost k pos0 pre.size items above _ _ hskip0 htok,
          objects_step_tok b hasRefs atMost k pre.size pre.size items above _ _ hsk_id htok]
  | cons kv rest =>
    cases kv with
    | mk k v =>
    unfold Write.entries? at ho
    cases hk : Write.name? k with
    | none => rw [hk] at ho; simp at ho
    | some kb =>
      cases hvb : Write.object? v with
      | none => rw [hk, hvb] at ho; simp at ho
      | some vb =>
        cases hrb : Write.entries? rest with
        | none => rw [hk, hvb, hrb] at ho; simp at ho
        | some rb =>
          rw [hk, hvb, hrb] at ho
          have hout : out = kb ++ Write.space ++ vb ++ Write.space ++ rb := by
            change some (kb ++ Write.space ++ vb ++ Write.space ++ rb) = some out at ho
            exact (Option.some.inj ho).symm
          subst hout
          have hname_obj : Write.object? (.name k) = some kb := hk
          let suf_k := ⟨Write.space.toArray⟩ ++ (⟨vb.toArray⟩ ++ (⟨Write.space.toArray⟩ ++ (⟨rb.toArray⟩ ++ suf)))
          have hrew_k : pre ++ ⟨(kb ++ Write.space ++ vb ++ Write.space ++ rb).toArray⟩ ++ suf =
              pre ++ ⟨kb.toArray⟩ ++ suf_k := by
            dsimp [suf_k]; apply ByteArray.ext; apply Array.toList_inj.1; simp
          rw [hrew_k]
          have hname_step : objectSteps (.name k) = 1 := rfl
          have hent_step : entriesSteps ((k, v) :: rest) = objectSteps v + 1 + entriesSteps rest := rfl
          have hstep_k := objects_write_step hasRefs atMost (.name k) kb pre suf_k fuel pos0 items above
            trivial hname_obj (by simp [objectDepth] at hdepth ⊢; omega) (by rw [hname_step]; rw [hent_step] at hf; omega)
            (by rw [← hrew_k]; exact hskip0)
            (by dsimp [suf_k]; rw [space_eq, ba_getElem?_append_left (by rw [ba_size_mk]; decide), ba_list_getElem?_zero]
                exact isRegular_space)
            (by intro _ hfalse; cases hfalse)
          rw [hstep_k]
          let p_v := pre ++ ⟨kb.toArray⟩ ++ ⟨Write.space.toArray⟩
          let suf_v := ⟨Write.space.toArray⟩ ++ (⟨rb.toArray⟩ ++ suf)
          have hrew_v : pre ++ ⟨kb.toArray⟩ ++ suf_k = p_v ++ ⟨vb.toArray⟩ ++ suf_v := by
            dsimp [p_v, suf_k, suf_v]; apply ByteArray.ext; apply Array.toList_inj.1; simp
          have hpv_sz : p_v.size = pre.size + kb.length + 1 := by
            dsimp [p_v]; rw [ba_size_append_space, ba_size_append_mk]
          have hskip_v : skip (p_v ++ ⟨vb.toArray⟩ ++ suf_v) (p_v ++ ⟨vb.toArray⟩ ++ suf_v).size
              (pre.size + kb.length) = p_v.size := by
            obtain ⟨c, rs, hc, hw, hpc, _⟩ := object_first_props v vb hvb
            have hvb_pos : 0 < vb.length := by rw [hc]; simp
            have hsp : (p_v ++ ⟨vb.toArray⟩ ++ suf_v)[pre.size + kb.length]? = some ' '.toUInt8 := by
              rw [show p_v ++ ⟨vb.toArray⟩ ++ suf_v = (pre ++ ⟨kb.toArray⟩) ++ ⟨Write.space.toArray⟩ ++ (⟨vb.toArray⟩ ++ suf_v) by
                dsimp [p_v]; rw [ba_append_assoc]]
              have hsz_k : (pre ++ ⟨kb.toArray⟩).size = pre.size + kb.length := ba_size_append_mk pre kb
              rw [← hsz_k, space_eq]; exact ba_getElem?_mid_zero (pre ++ ⟨kb.toArray⟩) ' '.toUInt8 [] _
            rw [hpv_sz]
            apply skip_space_stop _ _ _ (by rw [ba_size_mid, hpv_sz]; omega) hsp
            rw [← hpv_sz, show p_v ++ ⟨vb.toArray⟩ ++ suf_v = p_v ++ ⟨(c :: rs).toArray⟩ ++ suf_v by rw [hc]]
            rw [ba_getElem?_mid_zero p_v c rs suf_v]; exact ⟨hw, hpc⟩
          have hsafe_v : hasRefs = true → safeTail (p_v ++ ⟨vb.toArray⟩ ++ suf_v) (p_v.size + vb.length) := by
            intro _
            have hsz_v : (p_v ++ ⟨vb.toArray⟩).size = p_v.size + vb.length := ba_size_append_mk p_v vb
            rw [show p_v ++ ⟨vb.toArray⟩ ++ suf_v = (p_v ++ ⟨vb.toArray⟩) ++ ⟨Write.space.toArray⟩ ++ (⟨rb.toArray⟩ ++ suf) by
              dsimp [suf_v]; rw [← ba_append_assoc], ← hsz_v]
            cases rest with
            | nil =>
              simp [Write.entries?] at hrb; subst hrb
              obtain ⟨sr, hsr⟩ := ba_cons_split suf '>'.toUInt8 hend
              rw [ba_of_list_nil, ba_empty_append, hsr]
              exact safeTail_of_space_delim _ sr '>'.toUInt8 [] (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
            | cons kv2 rest2 =>
              obtain ⟨k2, v2⟩ := kv2
              unfold Write.entries? at hrb
              cases hk2 : Write.name? k2 with
              | none => rw [hk2] at hrb; simp at hrb
              | some kb2 =>
                cases hv2 : Write.object? v2 with
                | none => rw [hk2, hv2] at hrb; simp at hrb
                | some vb2 =>
                  cases hr2 : Write.entries? rest2 with
                  | none => rw [hk2, hv2, hr2] at hrb; simp at hrb
                  | some rb2 =>
                    rw [hk2, hv2, hr2] at hrb
                    have hrb_eq : rb = kb2 ++ Write.space ++ vb2 ++ Write.space ++ rb2 := by
                      change some (kb2 ++ Write.space ++ vb2 ++ Write.space ++ rb2) = some rb at hrb
                      exact (Option.some.inj hrb).symm
                    obtain ⟨body2, rfl, _⟩ := nameOf_write_name k2 kb2 hk2
                    have : ⟨rb.toArray⟩ ++ suf =
                        ⟨('/'.toUInt8 :: (body2 ++ Write.space ++ vb2 ++ Write.space ++ rb2)).toArray⟩ ++ suf := by
                      rw [hrb_eq]; simp
                    rw [this]
                    exact safeTail_of_space_delim _ suf '/'.toUInt8 _ (Or.inl rfl)
          rw [hrew_v]
          have hstep_v := objects_write_step hasRefs atMost v vb p_v suf_v (fuel - objectSteps (.name k))
            (pre.size + kb.length) (.name k :: items) above
            hv.2.1 hvb (by simp [entriesDepth] at hdepth; omega) (by rw [hname_step]; rw [hent_step] at hf; omega)
            hskip_v
            (by dsimp [suf_v]; rw [space_eq, ba_getElem?_append_left (by rw [ba_size_mk]; decide), ba_list_getElem?_zero]
                exact isRegular_space)
            (by intro _ _; exact hsafe_v (by assumption))
          rw [hstep_v]
          let p_r := p_v ++ ⟨vb.toArray⟩ ++ ⟨Write.space.toArray⟩
          have hrew_r : p_v ++ ⟨vb.toArray⟩ ++ suf_v = p_r ++ ⟨rb.toArray⟩ ++ suf := by
            dsimp [p_r, suf_v]; apply ByteArray.ext; apply Array.toList_inj.1; simp
          have hpr_sz : p_r.size = p_v.size + vb.length + 1 := by
            dsimp [p_r]; rw [ba_size_append_space, ba_size_append_mk]
          have hskip_r : skip (p_r ++ ⟨rb.toArray⟩ ++ suf) (p_r ++ ⟨rb.toArray⟩ ++ suf).size
              (p_v.size + vb.length) = p_r.size := by
            have hsuf_pos : 0 < suf.size := Nat.pos_of_ne_zero fun h0 => by
              rw [getElem?_neg suf 0 (by omega)] at hend; simp at hend
            have hsp : (p_r ++ ⟨rb.toArray⟩ ++ suf)[p_v.size + vb.length]? = some ' '.toUInt8 := by
              rw [show p_r ++ ⟨rb.toArray⟩ ++ suf = (p_v ++ ⟨vb.toArray⟩) ++ ⟨Write.space.toArray⟩ ++ (⟨rb.toArray⟩ ++ suf) by
                dsimp [p_r]; rw [ba_append_assoc]]
              have hsz_v : (p_v ++ ⟨vb.toArray⟩).size = p_v.size + vb.length := ba_size_append_mk p_v vb
              rw [← hsz_v, space_eq]; exact ba_getElem?_mid_zero (p_v ++ ⟨vb.toArray⟩) ' '.toUInt8 [] _
            rw [hpr_sz]
            apply skip_space_stop _ _ _ (by rw [ba_size_mid, hpr_sz]; omega) hsp
            rw [← hpr_sz, ba_append_assoc, ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            exact entries_first_nonwhite rest rb suf hrb (by
              rw [hend]; exact isWhite_false_ne_percent_of_delim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
          rw [hrew_r]
          have hrec := entries_write_step hasRefs atMost rest rb p_r suf (fuel - objectSteps (.name k) - objectSteps v)
            (p_v.size + vb.length) (v :: .name k :: items) above
            hv.2.2 hrb (by simp [entriesDepth] at hdepth; omega) (by rw [hname_step]; rw [hent_step] at hf; omega) hskip_r hend hend1
          rw [hrec]
          rw [show fuel - objectSteps (.name k) - objectSteps v - entriesSteps rest = fuel - entriesSteps ((k, v) :: rest) by
                rw [hname_step, hent_step]; omega,
              show p_r.size + rb.length = pre.size + (kb ++ Write.space ++ vb ++ Write.space ++ rb).length by
                rw [hpr_sz, hpv_sz, space_eq]; simp; omega,
              show (rest.reverse.flatMap fun (k, v) => [v, .name k]) ++ v :: .name k :: items =
                (((k, v) :: rest).reverse.flatMap fun (k, v) => [v, .name k]) ++ items by
                simp [List.reverse_cons, List.flatMap_append, List.append_assoc]]
termination_by sizeOf entries

end

/-- Generic `objectsAt` round-trip theorem for any valid object written by `Write.object?`,
valid for both `hasRefs = true` (default PDF files) and `hasRefs = false` (content streams). -/
private theorem objectsAt_write_object (hasRefs : Bool) (o : Object) (out : List UInt8)
    (hv : ValidObject hasRefs o)
    (ho : Write.object? o = some out)
    (hdepth : objectDepth o ≤ ({} : Limits).depth) :
    objectsAt ⟨out.toArray⟩ 0 hasRefs = .ok (([o], .dataEnd), out.length) := by
  let b : ByteArray := ⟨out.toArray⟩
  have hrew : b = .empty ++ ⟨out.toArray⟩ ++ .empty := by
    rw [ba_empty_append, ba_append_empty]
  have hsz : b.size = out.length := ba_size_mk out
  have hsteps : objectSteps o ≤ out.length := objectSteps_le_length o out ho
  obtain ⟨c0, rest0, hc0, hw0, hpc0, _⟩ := object_first_props o out ho
  have hskip0 : skip b b.size 0 = 0 := by
    apply skip_stop b 0 b.size (by rw [hsz, hc0]; simp)
    rw [show b = ⟨(c0 :: rest0).toArray⟩ by dsimp [b]; rw [hc0], ba_list_getElem?_zero]
    exact ⟨hw0, hpc0⟩
  unfold objectsAt
  rw [hsz]
  have hstep := objects_write_step hasRefs ({} : Limits).depth o out .empty .empty
    (out.length + 1) 0 [] [] hv ho (by change 0 + objectDepth o ≤ ({} : Limits).depth; rw [Nat.zero_add]; exact hdepth) (by omega)
    (by rw [ba_empty_append, ba_append_empty]; exact hskip0)
    (by simp)
    (by intro _ _; rw [ByteArray.size_empty, Nat.zero_add, ba_empty_append, ba_append_empty]
        rw [← hsz]; exact safeTail_of_empty b)
  rw [ByteArray.size_empty, Nat.zero_add, ba_empty_append, ba_append_empty] at hstep
  rw [hstep]
  obtain ⟨k, hk⟩ : ∃ k, out.length + 1 - objectSteps o = k + 1 :=
    ⟨out.length - objectSteps o, by omega⟩
  rw [hk]
  have hsk_end : skip b b.size out.length = out.length :=
    skip_stop b out.length b.size (by rw [hsz, hc0]; simp) (by rw [getElem?_neg b out.length (by rw [hsz]; omega)]; trivial)
  have htok_end : tokenAt b out.length = .ok (.dataEnd, out.length) := by
    rw [tokenAt, getElem?_neg b out.length (by rw [hsz]; omega)]
  rw [objects_step_tok b hasRefs ({} : Limits).depth k out.length out.length [o] [] _ _ hsk_end htok_end]
  rfl

/-- spec 070 FR1, FR2: `Pdf.objectsAt` (with references enabled, the default) inverts
`Write.object?` for every valid object within the default nesting depth limit. -/
theorem objectsAt_object (o : Object) (out : List UInt8)
    (hv : ValidObject true o)
    (ho : Write.object? o = some out)
    (hdepth : objectDepth o ≤ ({} : Limits).depth := by decide) :
    objectsAt ⟨out.toArray⟩ 0 = .ok (([o], .dataEnd), out.length) :=
  objectsAt_write_object true o out hv ho hdepth

/-- spec 070 FR1, FR2: `Pdf.objectsAt` (with references disabled, as in content streams) inverts
`Write.object?` for every reference-free valid object within the default nesting depth limit. -/
theorem objectsAt_object_noRefs (o : Object) (out : List UInt8)
    (hv : ValidObject false o)
    (ho : Write.object? o = some out)
    (hdepth : objectDepth o ≤ ({} : Limits).depth := by decide) :
    objectsAt ⟨out.toArray⟩ 0 false = .ok (([o], .dataEnd), out.length) :=
  objectsAt_write_object false o out hv ho hdepth

/-- spec 070 FR1, FR2: `Pdf.objectsAt` round-trips `Object.null`. -/
theorem objectsAt_null :
    objectsAt ⟨(Write.ascii "null").toArray⟩ 0 = .ok (([.null], .dataEnd), 4) := by
  have h := objectsAt_object .null (Write.ascii "null") trivial rfl (Nat.zero_le _)
  rwa [show (Write.ascii "null").length = 4 by rw [ascii_null]; rfl] at h

/-- spec 070 FR1, FR2: `Pdf.objectsAt` round-trips every `Object.boolean`. -/
theorem objectsAt_boolean (b : Bool) :
    let out := Write.ascii (if b then "true" else "false")
    objectsAt ⟨out.toArray⟩ 0 = .ok (([.boolean b], .dataEnd), out.length) :=
  objectsAt_object (.boolean b) (Write.ascii (if b then "true" else "false")) trivial rfl (Nat.zero_le _)

/-- spec 070 FR1, FR2: `Pdf.objectsAt` round-trips every `Object.integer`. -/
theorem objectsAt_integer (n : Int) :
    objectsAt ⟨(Write.integer n).toArray⟩ 0 = .ok (([.integer n], .dataEnd), (Write.integer n).length) :=
  objectsAt_object (.integer n) (Write.integer n) trivial rfl (Nat.zero_le _)

/-- spec 070 FR1, FR2: `Pdf.objectsAt` round-trips every representable `Object.real`. -/
theorem objectsAt_real (x : Rat) (out : List UInt8) (h : Write.real? x = some out) :
    objectsAt ⟨out.toArray⟩ 0 = .ok (([.real x], .dataEnd), out.length) :=
  objectsAt_object (.real x) out trivial h (Nat.zero_le _)

/-- spec 070 FR1, FR2: `Pdf.objectsAt` round-trips every `Object.string`. -/
theorem objectsAt_string (bytes : ByteArray) :
    objectsAt ⟨(Write.string bytes).toArray⟩ 0 = .ok (([.string bytes], .dataEnd), (Write.string bytes).length) :=
  objectsAt_object (.string bytes) (Write.string bytes) trivial rfl (Nat.zero_le _)

/-- spec 070 FR1, FR2: `Pdf.objectsAt` round-trips every valid `Object.name`. -/
theorem objectsAt_name (name : String) (out : List UInt8) (h : Write.name? name = some out) :
    objectsAt ⟨out.toArray⟩ 0 = .ok (([.name name], .dataEnd), out.length) :=
  objectsAt_object (.name name) out trivial h (Nat.zero_le _)

/-- spec 070 FR1, FR2: `Pdf.objectsAt` round-trips every indirect reference with nonzero object number. -/
theorem objectsAt_reference (n g : Nat) (hn : n ≠ 0) :
    let out := Write.reference n g "R"
    objectsAt ⟨out.toArray⟩ 0 = .ok (([.reference n g], .dataEnd), out.length) :=
  objectsAt_object (.reference n g) (Write.reference n g "R") ⟨rfl, hn⟩ rfl (Nat.zero_le _)

end Pdf.WriteRoundTrip
