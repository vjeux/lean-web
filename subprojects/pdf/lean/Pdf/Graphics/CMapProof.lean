import Pdf.Graphics.CMap

/-!
# Theorems of codes, ranges and CMaps (ISO 32000-2, 9.7.5, 9.7.6 and 9.10.3)

Proofs for spec 070 FR10, FR11 and FR22 of `codeNumber`, `CodeRange.has`, `CodeRange.fitting`,
`CMap.next`, `CMap.codes`, `CMap.lookup`, `CMap.character`, `CMap.substitute` and `CMap.identity`.
-/

namespace Pdf

/-! ## `codeNumber` -/

private def codeFold (n : Nat) (c : UInt8) : Nat := 256 * n + c.toNat

private theorem codeNumber_eq_fold (code : List UInt8) : codeNumber code = code.foldl codeFold 0 :=
  rfl

/-- The fold of a code from `init` is `init` shifted by the length, plus the number of the code. -/
private theorem foldl_codeFold_shift (init : Nat) : ∀ code : List UInt8,
    code.foldl codeFold init = init * 256 ^ code.length + code.foldl codeFold 0
  | [] => by simp
  | c :: rest => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_codeFold_shift (codeFold init c) rest, foldl_codeFold_shift (codeFold 0 c) rest]
    simp only [codeFold, Nat.pow_succ']
    rw [Nat.add_mul, Nat.mul_left_comm init 256, Nat.mul_zero, Nat.zero_add, Nat.mul_assoc, Nat.add_assoc]

/-- The fold of a code from `init` is strictly below the next multiple of `256 ^ length`. -/
private theorem foldl_codeFold_lt (init : Nat) : ∀ code : List UInt8,
    code.foldl codeFold init < (init + 1) * 256 ^ code.length
  | [] => by
    simp
  | c :: rest => by
    have hc : c.toNat + 1 ≤ 256 := Nat.succ_le_of_lt (UInt8.toNat_lt c)
    have ih := foldl_codeFold_lt (codeFold init c) rest
    have hbound : codeFold init c + 1 ≤ 256 * (init + 1) := by
      simp only [codeFold, Nat.mul_succ]
      exact Nat.add_le_add_left hc (256 * init)
    have hmul : (codeFold init c + 1) * 256 ^ rest.length ≤ (256 * (init + 1)) * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ hbound
    have hpow : (256 * (init + 1)) * 256 ^ rest.length = (init + 1) * 256 ^ (rest.length + 1) := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm (init + 1)]
    simp only [List.foldl_cons, List.length_cons]
    exact Nat.lt_of_lt_of_le ih (hpow ▸ hmul)

/-- spec 070 FR10, FR22: the empty code is the number 0. -/
theorem codeNumber_nil : codeNumber [] = 0 :=
  rfl

/-- spec 070 FR10, FR22: a code of one byte is that byte. -/
theorem codeNumber_singleton (c : UInt8) : codeNumber [c] = c.toNat := by
  simp [codeNumber]

/-- spec 070 FR10, FR22: a byte in front multiplies the rest by 256 and adds the byte. -/
theorem codeNumber_cons (c : UInt8) (rest : List UInt8) :
    codeNumber (c :: rest) = c.toNat * 256 ^ rest.length + codeNumber rest := by
  simp only [codeNumber_eq_fold, List.foldl_cons]
  have h0 : codeFold 0 c = c.toNat := by simp [codeFold]
  rw [h0, foldl_codeFold_shift]

/-- spec 070 FR10, FR22: a byte at the end multiplies the number so far by 256 and adds the byte. -/
theorem codeNumber_append_singleton (code : List UInt8) (c : UInt8) :
    codeNumber (code ++ [c]) = 256 * codeNumber code + c.toNat := by
  simp [codeNumber, List.foldl_append]

/-- spec 070 FR10, FR22: the number of two codes joined is the first shifted by the length of the second. -/
theorem codeNumber_append (left right : List UInt8) :
    codeNumber (left ++ right) = codeNumber left * 256 ^ right.length + codeNumber right := by
  simp only [codeNumber_eq_fold, List.foldl_append]
  exact foldl_codeFold_shift (left.foldl codeFold 0) right

/-- spec 070 FR10, FR22: a code of `n` bytes is a number below `256 ^ n`. -/
theorem codeNumber_lt_pow (code : List UInt8) : codeNumber code < 256 ^ code.length := by
  simpa [codeNumber_eq_fold] using foldl_codeFold_lt 0 code

/-! ## `CodeRange.has` and `CodeRange.fitting` -/

/-- spec 070 FR10, FR22: a code that a range has is as long as the low end of that range. -/
theorem CodeRange.has_length {range : CodeRange} {code : List UInt8} (h : range.has code = true) :
    code.length = range.low.length := by
  simp only [CodeRange.has, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- spec 070 FR10, FR22: a code of another length is not in the range. -/
theorem CodeRange.has_eq_false_of_length_ne {range : CodeRange} {code : List UInt8}
    (h : code.length ≠ range.low.length) : range.has code = false := by
  simp [CodeRange.has, h]

/-- spec 070 FR10, FR22: the empty list of bytes fits no range. -/
theorem CodeRange.fitting_nil (range : CodeRange) : range.fitting [] = 0 := by
  simp [CodeRange.fitting]

private theorem length_takeWhile_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.takeWhile p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    cases hp : p x
    · simp [hp]
    · simp [hp, Nat.succ_le_succ (length_takeWhile_le p xs)]

private theorem takeWhile_eq_self_of_all {α : Type} {p : α → Bool} {xs : List α}
    (h : xs.all p = true) : xs.takeWhile p = xs := by
  simpa using List.takeWhile_append_of_pos (l₂ := []) (List.all_eq_true.mp h)

/-- spec 070 FR10, FR22: at most as many bytes fit as the input has. -/
theorem CodeRange.fitting_le_bytes (range : CodeRange) (bytes : List UInt8) :
    range.fitting bytes ≤ bytes.length := by
  have hzip : ((range.low.zip range.high).zip bytes).length ≤ bytes.length := by
    rw [List.length_zip]
    exact Nat.min_le_right _ _
  exact Nat.le_trans (length_takeWhile_le _ _) hzip

/-- spec 070 FR10, FR22: at most as many bytes fit as the low end of the range has. -/
theorem CodeRange.fitting_le_low (range : CodeRange) (bytes : List UInt8) :
    range.fitting bytes ≤ range.low.length := by
  have hzip : ((range.low.zip range.high).zip bytes).length ≤ range.low.length := by
    rw [List.length_zip, List.length_zip]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  exact Nat.le_trans (length_takeWhile_le _ _) hzip

/-- spec 070 FR10, FR22: the bytes that fit are at most the shorter of the low end and the input. -/
theorem CodeRange.fitting_le_min (range : CodeRange) (bytes : List UInt8) :
    range.fitting bytes ≤ min range.low.length bytes.length :=
  Nat.le_min.mpr ⟨range.fitting_le_low bytes, range.fitting_le_bytes bytes⟩

/-- spec 070 FR10, FR22: if a range has a code and its high end is as long as its low end, every byte of the code fits. -/
theorem CodeRange.fitting_eq_length_of_has {range : CodeRange} {code : List UInt8}
    (h : range.has code = true) (hhigh : range.low.length ≤ range.high.length) :
    range.fitting code = code.length := by
  have hlen : code.length = range.low.length := CodeRange.has_length h
  have hall : ((range.low.zip range.high).zip code).all
      (fun ((low, high), c) => low ≤ c && c ≤ high) = true := by
    simp only [CodeRange.has, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hlenzip : ((range.low.zip range.high).zip code).length = code.length := by
    rw [List.length_zip, List.length_zip, Nat.min_eq_left hhigh, hlen, Nat.min_self]
  have htake := takeWhile_eq_self_of_all hall
  simp [CodeRange.fitting, htake, hlenzip]

/-! ## `CMap.next` -/

private theorem mem_one_to_four {n : Nat} (h : n ∈ [1, 2, 3, 4]) : 1 ≤ n ∧ n ≤ 4 := by
  simp at h
  rcases h with h | h | h | h <;> subst h <;> decide

/-- spec 070 FR10, FR22: no bytes give no code, and that code is not one of the map. -/
theorem CMap.next_nil (map : CMap) : map.next [] = ([], false) := by
  simp [CMap.next, CodeRange.fitting]

/-- spec 070 FR10, FR22: the code that `next` takes is a prefix of the bytes. -/
theorem CMap.next_fst_prefix (map : CMap) (bytes : List UInt8) : (map.next bytes).1 <+: bytes := by
  unfold CMap.next
  split
  · exact List.take_prefix _ _
  · exact List.take_prefix _ _

/-- spec 070 FR10, FR22: `next` never takes more bytes than it is given. -/
theorem CMap.next_fst_length_le (map : CMap) (bytes : List UInt8) :
    (map.next bytes).1.length ≤ bytes.length :=
  (CMap.next_fst_prefix map bytes).length_le

/-- spec 070 FR10, FR22: the bytes that `next` takes, then those that remain, are the input again. -/
theorem CMap.next_append_drop (map : CMap) (bytes : List UInt8) :
    (map.next bytes).1 ++ bytes.drop (map.next bytes).1.length = bytes := by
  have hp := CMap.next_fst_prefix map bytes
  calc
    (map.next bytes).1 ++ bytes.drop (map.next bytes).1.length
        = bytes.take (map.next bytes).1.length ++ bytes.drop (map.next bytes).1.length := by
          rw [← List.prefix_iff_eq_take.mp hp]
    _ = bytes := List.take_append_drop _ _

/-- spec 070 FR10, FR22: of nonempty bytes, `next` takes at least one and at most all of them. -/
theorem CMap.next_length_bounds (map : CMap) (c : UInt8) (rest : List UInt8) :
    1 ≤ (map.next (c :: rest)).1.length ∧ (map.next (c :: rest)).1.length ≤ (c :: rest).length := by
  refine ⟨?_, CMap.next_fst_length_le map (c :: rest)⟩
  unfold CMap.next
  split
  · rename_i n hfind
    have hmem : n ∈ [1, 2, 3, 4] := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    have hnle : n ≤ (c :: rest).length := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1
    have hn1 : 1 ≤ n := (mem_one_to_four hmem).1
    simp [List.length_take]
    have hnle' : n ≤ rest.length + 1 := by simpa using hnle
    rw [Nat.min_eq_left hnle']
    exact hn1
  · have hlen : 1 ≤ (c :: rest).length := Nat.succ_le_succ (Nat.zero_le _)
    simp [List.length_take]
    exact Nat.le_min.mpr ⟨Nat.le_max_left _ _, hlen⟩

/-- spec 070 FR10, FR22: of nonempty bytes, `next` takes a nonempty prefix. -/
theorem CMap.next_fst_ne_nil (map : CMap) (c : UInt8) (rest : List UInt8) :
    (map.next (c :: rest)).1 ≠ [] := by
  intro h
  have := (CMap.next_length_bounds map c rest).1
  simp [h] at this

/-- spec 070 FR10, FR22: dropping the code of nonempty bytes leaves a shorter list. -/
theorem CMap.next_drop_length_lt (map : CMap) (c : UInt8) (rest : List UInt8) :
    ((c :: rest).drop (map.next (c :: rest)).1.length).length < (c :: rest).length := by
  have hpos := (CMap.next_length_bounds map c rest).1
  have hbytes : 0 < (c :: rest).length := Nat.succ_pos _
  have hcode : 0 < (map.next (c :: rest)).1.length := Nat.succ_le_iff.mp hpos
  simpa [List.length_drop] using Nat.sub_lt hbytes hcode

/-- spec 070 FR10, FR22: when a codespace range has a prefix of length 1 to 4, `next` reports a known code. -/
theorem CMap.next_snd_true_of_find (map : CMap) (bytes : List UInt8) {n : Nat}
    (h : [1, 2, 3, 4].find? (fun n => n ≤ bytes.length && map.codespace.any (·.has (bytes.take n))) =
      some n) :
    map.next bytes = (bytes.take n, true) := by
  simp [CMap.next, h]

/-- spec 070 FR10, FR22: when no codespace range has a prefix of length 1 to 4, `next` reports an unknown code. -/
theorem CMap.next_snd_false_of_find_none (map : CMap) (bytes : List UInt8)
    (h : [1, 2, 3, 4].find? (fun n => n ≤ bytes.length && map.codespace.any (·.has (bytes.take n))) =
      none) :
    (map.next bytes).2 = false := by
  simp [CMap.next, h]

/-! ## `CMap.codes` -/

/-- spec 070 FR10, FR22: with no fuel, no codes are read. -/
theorem CMap.codes_zero (map : CMap) (bytes : List UInt8) : map.codes 0 bytes = [] := by
  cases bytes <;> rfl

/-- spec 070 FR10, FR22: no bytes give no codes. -/
theorem CMap.codes_nil (map : CMap) (fuel : Nat) : map.codes fuel [] = [] := by
  cases fuel <;> rfl

/-- spec 070 FR10, FR22: at most as many codes as the fuel. -/
theorem CMap.codes_length_le (map : CMap) : ∀ (fuel : Nat) (bytes : List UInt8),
    (map.codes fuel bytes).length ≤ fuel
  | 0, bytes => by simp [CMap.codes_zero]
  | fuel + 1, [] => by simp [CMap.codes_nil]
  | fuel + 1, c :: rest => by
    simp only [CMap.codes, List.length_cons]
    exact Nat.succ_le_succ (CMap.codes_length_le map fuel _)

/-- spec 070 FR10, FR22: with fuel at least the number of bytes, the codes joined are the bytes again. -/
theorem CMap.codes_flatMap_eq (map : CMap) : ∀ (fuel : Nat) (bytes : List UInt8),
    bytes.length ≤ fuel → (map.codes fuel bytes).flatMap Prod.fst = bytes
  | 0, [], _ => rfl
  | 0, _ :: _, h => nomatch h
  | fuel + 1, [], _ => rfl
  | fuel + 1, c :: rest, h => by
    have hdrop : ((c :: rest).drop (map.next (c :: rest)).1.length).length ≤ fuel := by
      have hlt := CMap.next_drop_length_lt map c rest
      have hlen : (c :: rest).length ≤ fuel + 1 := h
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)
    have ih := CMap.codes_flatMap_eq map fuel _ hdrop
    simp only [CMap.codes, List.flatMap_cons]
    rw [ih]
    exact CMap.next_append_drop map (c :: rest)

/-- spec 070 FR10, FR22: with enough fuel, each code that `codes` reads is nonempty. -/
theorem CMap.codes_codes_ne_nil (map : CMap) : ∀ (fuel : Nat) (bytes : List UInt8),
    bytes.length ≤ fuel → ∀ pair ∈ map.codes fuel bytes, pair.1 ≠ []
  | 0, [], _, pair, hp => by
    simp [CMap.codes_zero] at hp
  | 0, _ :: _, h, _, _ => nomatch h
  | fuel + 1, [], _, pair, hp => by
    simp [CMap.codes_nil] at hp
  | fuel + 1, c :: rest, h, pair, hp => by
    simp only [CMap.codes, List.mem_cons] at hp
    cases hp with
    | inl heq =>
      subst heq
      exact CMap.next_fst_ne_nil map c rest
    | inr hmem =>
      have hdrop : ((c :: rest).drop (map.next (c :: rest)).1.length).length ≤ fuel := by
        have hlt := CMap.next_drop_length_lt map c rest
        have hlen : (c :: rest).length ≤ fuel + 1 := h
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)
      exact CMap.codes_codes_ne_nil map fuel _ hdrop pair hmem

/-! ## `CMap.lookup`, `CMap.character` and `CMap.substitute` -/

/-- spec 070 FR10, FR22: no entries give no character. -/
theorem CMap.lookup_nil (code : List UInt8) : CMap.lookup [] code = none :=
  rfl

/-- spec 070 FR10, FR22: the first entry whose range has the code gives the character. -/
theorem CMap.lookup_cons_of_has (entry : CMapEntry) (rest : List CMapEntry) (code : List UInt8)
    (h : entry.range.contains code = true) :
    CMap.lookup (entry :: rest) code =
      some (if entry.isSame then entry.first
        else entry.first + (codeNumber code - codeNumber entry.range.low)) := by
  simp [CMap.lookup, h]

/-- spec 070 FR10, FR22: an entry whose range does not have the code is passed over. -/
theorem CMap.lookup_cons_of_not_has (entry : CMapEntry) (rest : List CMapEntry) (code : List UInt8)
    (h : entry.range.contains code = false) :
    CMap.lookup (entry :: rest) code = CMap.lookup rest code := by
  simp [CMap.lookup, h]

/-- spec 070 FR10, FR22: a range that maps every code to the same character ignores the place of the code. -/
theorem CMap.lookup_isSame (entries : List CMapEntry) (code : List UInt8) (entry : CMapEntry)
    (hfind : entries.find? (·.range.contains code) = some entry) (hsame : entry.isSame = true) :
    CMap.lookup entries code = some entry.first := by
  simp [CMap.lookup, hfind, hsame]

/-- spec 070 FR10, FR22: a range that counts up adds the place of the code to the first character. -/
theorem CMap.lookup_counts (entries : List CMapEntry) (code : List UInt8) (entry : CMapEntry)
    (hfind : entries.find? (·.range.contains code) = some entry) (hsame : entry.isSame = false) :
    CMap.lookup entries code =
      some (entry.first + (codeNumber code - codeNumber entry.range.low)) := by
  simp [CMap.lookup, hfind, hsame]

/-- spec 070 FR10, FR22: an unknown code takes its character from the undefined mappings, or 0. -/
theorem CMap.character_unknown (map : CMap) (code : List UInt8) :
    map.character code false = (CMap.lookup map.undefined code).getD 0 := by
  simp [CMap.character]

/-- spec 070 FR10, FR22: a known code takes the character of its mapping, then that of the tables of a predefined map, then of an undefined
mapping, or 0. -/
theorem CMap.character_known (map : CMap) (code : List UInt8) :
    map.character code true =
      (CMap.lookup map.characters code <|> CMap.lookupIn map.tables code <|> CMap.lookup map.undefined code).getD 0 := by
  simp [CMap.character]

/-- spec 070 FR10, FR22: a known code with a mapping takes that mapping. -/
theorem CMap.character_known_of_lookup (map : CMap) (code : List UInt8) {n : Nat}
    (h : CMap.lookup map.characters code = some n) : map.character code true = n := by
  simp [CMap.character, h]

/-- spec 070 FR10, FR22: a known code with no mapping and no undefined mapping is 0. -/
theorem CMap.character_known_of_none (map : CMap) (code : List UInt8)
    (h₁ : CMap.lookup map.characters code = none) (h₂ : CMap.lookup map.undefined code = none)
    (h₃ : CMap.lookupIn map.tables code = none) : map.character code true = 0 := by
  simp [CMap.character, h₁, h₂, h₃]

/-! ## Predefined maps -/

/-- spec 070 FR10: in a predefined map a code has the character of the run that it is in, among those for codes as long as it is, whichever
way these are searched: `CodeTable.find_iff` says it of each table, and here it is said of the first one for codes of that length. -/
theorem CMap.lookupIn_iff {length : Nat} {text : String} {rest : List (Nat × CodeTable)} {code : List UInt8} (value : Nat)
    (isLong : length = code.length) (others : ∀ one ∈ rest, one.1 ≠ code.length) :
    CMap.lookupIn ((length, .read text) :: rest) code = some value ↔
      ∃ run ∈ (CodeTable.read text).runs, run.has (codeNumber code) = true ∧ run.valueOf (codeNumber code) = value := by
  have none_else : CMap.lookupIn rest code = none := by
    simp only [CMap.lookupIn, List.findSome?_eq_none_iff]
    intro one there
    simp [others one there]
  rw [← CodeTable.find_iff (CodeTable.read_isOrdered text)]
  rw [CMap.lookupIn] at none_else
  simp only [CMap.lookupIn, List.findSome?_cons, isLong, ↓reduceIte]
  cases (CodeTable.read text).find? (codeNumber code) with
  | none => rw [none_else]
  | some own => simp

/-- spec 070 FR10: a map that goes on from another one has all of that but for what it says itself (table 118). -/
theorem CMap.lookupIn_append (own others : List (Nat × CodeTable)) (code : List UInt8) :
    CMap.lookupIn (own ++ others) code = (CMap.lookupIn own code <|> CMap.lookupIn others code) := by
  simp only [CMap.lookupIn, List.findSome?_append]
  cases List.findSome? _ own <;> rfl

/-- spec 070 FR10, FR22: with no undefined mapping, the substitute is 0. -/
theorem CMap.substitute_none (map : CMap) (code : List UInt8) (isThere : Nat → Bool)
    (h : CMap.lookup map.undefined code = none) : map.substitute code isThere = 0 := by
  simp [CMap.substitute, h]

/-- spec 070 FR10, FR22: an undefined character that the font has is the substitute. -/
theorem CMap.substitute_of_there (map : CMap) (code : List UInt8) (isThere : Nat → Bool) {n : Nat}
    (h : CMap.lookup map.undefined code = some n) (hthere : isThere n = true) :
    map.substitute code isThere = n := by
  simp [CMap.substitute, h, hthere]

/-- spec 070 FR10, FR22: an undefined character that the font does not have gives 0. -/
theorem CMap.substitute_of_missing (map : CMap) (code : List UInt8) (isThere : Nat → Bool) {n : Nat}
    (h : CMap.lookup map.undefined code = some n) (hthere : isThere n = false) :
    map.substitute code isThere = 0 := by
  simp [CMap.substitute, h, hthere]

/-! ## `CMap.identity` -/

private theorem uint8_zero_le (c : UInt8) : (0 : UInt8) ≤ c :=
  UInt8.le_iff_toNat_le.mpr (by simp)

private theorem uint8_le_255 (c : UInt8) : c ≤ 255 :=
  UInt8.le_iff_toNat_le.mpr (Nat.le_of_lt_succ (UInt8.toNat_lt c))

private theorem identity_has_two (a b : UInt8) :
    (⟨[0, 0], [255, 255]⟩ : CodeRange).has [a, b] = true := by
  simp [CodeRange.has, uint8_le_255]

/-- spec 070 FR10, FR22: `Identity` keeps the writing mode it is given. -/
theorem CMap.identity_isVertical (isVertical : Bool) : (CMap.identity isVertical).isVertical = isVertical :=
  rfl

/-- spec 070 FR10, FR22: `Identity` has one codespace range of two bytes, from 0 to 255 in each. -/
theorem CMap.identity_codespace (isVertical : Bool) :
    (CMap.identity isVertical).codespace = [⟨[0, 0], [255, 255]⟩] :=
  rfl

/-- spec 070 FR10, FR22: of two or more bytes, `Identity` takes the first two as a known code. -/
theorem CMap.identity_next_two (isVertical : Bool) (a b : UInt8) (rest : List UInt8) :
    (CMap.identity isVertical).next (a :: b :: rest) = ([a, b], true) := by
  have ha := uint8_le_255 a
  have hb := uint8_le_255 b
  have h₀ := uint8_zero_le
  simp [CMap.next, CMap.identity, CodeRange.has, List.find?, ha, hb, h₀]

/-- spec 070 FR10, FR22: of no bytes, `Identity` gives no code. -/
theorem CMap.identity_next_nil (isVertical : Bool) : (CMap.identity isVertical).next [] = ([], false) :=
  CMap.next_nil _

/-- spec 070 FR10, FR22: of one byte, `Identity` takes that byte as an unknown code. -/
theorem CMap.identity_next_one (isVertical : Bool) (a : UInt8) :
    (CMap.identity isVertical).next [a] = ([a], false) := by
  have ha := uint8_le_255 a
  have h₀ := uint8_zero_le a
  simp [CMap.next, CMap.identity, CodeRange.has, CodeRange.fitting, List.find?, ha, h₀]

/-- spec 070 FR10, FR22: `Identity` maps a code of two bytes to the number of those bytes. -/
theorem CMap.identity_lookup_two (isVertical : Bool) (a b : UInt8) :
    CMap.lookup (CMap.identity isVertical).characters [a, b] = some (256 * a.toNat + b.toNat) := by
  have hle : 256 * a.toNat + b.toNat ≤ 65535 := by have := a.toNat_lt; have := b.toNat_lt; omega
  simp [CMap.lookup, CMap.identity, CodeRange.contains, codeNumber, hle]

/-- spec 070 FR10, FR22: the character of a known two-byte code of `Identity` is that code as a number. -/
theorem CMap.identity_character_two (isVertical : Bool) (a b : UInt8) :
    (CMap.identity isVertical).character [a, b] true = 256 * a.toNat + b.toNat := by
  simp [CMap.character, CMap.identity_lookup_two]

/-- spec 070 FR10, FR22: `Identity` has no undefined mapping, so a missing glyph is shown as 0. -/
theorem CMap.identity_substitute (isVertical : Bool) (code : List UInt8) (isThere : Nat → Bool) :
    (CMap.identity isVertical).substitute code isThere = 0 := by
  simp [CMap.substitute, CMap.lookup, CMap.identity]

/-- spec 070 FR10, FR22: with enough fuel, `Identity` reads every byte of a string. -/
theorem CMap.identity_codes_flatMap (isVertical : Bool) (bytes : List UInt8) :
    ((CMap.identity isVertical).codes bytes.length bytes).flatMap Prod.fst = bytes :=
  CMap.codes_flatMap_eq _ _ _ (Nat.le_refl _)

end Pdf
