import Wasm.Operators.Bounds
import Wasm.Test.TextReading
import Wasm.Tactic.Compute
import Wasm.Gen.TextModules
import Wasm.Gen.BinaryModules
import Wasm.Text.Uses

/-!
# What the corrections of the source change

A derivation for each correction in `spec-data/wasm/20261211/corrections.txt` that the source as it is written does not have, and
what it has and should not. The pages in `docs/spec-issues/` say more.
-/

namespace Wasm.Test.Corrections

variable {I : IdCtxt}

/-! ## Comments -/

/-- spec 016 FR2 (`wasm-block-comments`): `(;;;)` is a comment. -/
theorem comments_can_end_with_semicolons : Spec.Tblockcomment "(;;;)".toList := .mk (bss := []) (k := 1) (by simp)

/-- spec 016 FR2 (`wasm-block-comments`): a comment in a comment can follow a semicolon: `(;;(;a;);)`. -/
theorem comments_nest_after_a_semicolon : Spec.Tblockcomment "(;;(;a;);)".toList :=
  .mk (bss := [";(;a;)".toList]) (k := 0) (by
    simp only [List.mem_singleton, forall_eq]
    exact .blockcomment (k := 1) (k_1 := 0) (.mk (bss := ["a".toList]) (k := 0) (by
      simp only [List.mem_singleton, forall_eq]
      exact .char (char_is_read 'a') (by decide) (by decide))))

theorem last_of_both {a b : List Char} (ha : a.getLast? ≠ some '(') (hb : b.getLast? ≠ some '(') :
    (a ++ b).getLast? ≠ some '(' := by
  rw [List.getLast?_append]
  cases h : b.getLast? with
  | none => simpa using ha
  | some c => simpa [h] using hb

theorem no_bracket_is_last {s : List Char} (h : Spec.Tblockchar s) : s.getLast? ≠ some '(' := by
  have last {c : Char} {s : List Char} (h : Spec.Tchar s c) (hc : c ≠ '(') (before : List Char) :
      (before ++ s).getLast? ≠ some '(' := by
    cases h <;> simpa using hc
  cases h with
  | char h _ hc => exact last h hc []
  | char_2 _ h _ _ hc => exact last h hc _
  | char_3 _ h _ hc => exact last h hc _
  | blockcomment h =>
    cases h with
    | mk _ =>
      have e (a b : List Char) : (a ++ (b ++ ";)".toList)).getLast? = some ')' := by
        rw [← List.append_assoc, List.getLast?_append]
        rfl
      rw [e]
      decide

theorem no_bracket_is_last_of_all : (bss : List (List Char)) → (∀ bs ∈ bss, Spec.Tblockchar bs) → bss.flatten.getLast? ≠ some '('
  | [], _ => by simp
  | bs :: bss, h => by
    rw [List.flatten_cons]
    exact last_of_both (no_bracket_is_last (h bs (by simp))) (no_bracket_is_last_of_all bss fun b hb => h b (by simp [hb]))

/-- spec 016 FR2 (`wasm-block-comments`): a comment in a comment has an end of its own: neither `(;(;)` nor `(;;(;)` is one. -/
theorem comments_are_closed (s : List Char) : ¬Spec.Tblockcomment (s ++ "(;)".toList) := by
  intro h
  generalize e : s ++ "(;)".toList = all at h
  cases h with
  | @mk bss k inside =>
    have e : (s ++ ['(']) ++ [';', ')'] = ("(;".toList ++ bss.flatten ++ (List.replicate k ";".toList).flatten) ++ [';', ')'] := by
      simpa using e
    have e := congrArg List.getLast? (List.append_cancel_right e)
    have semicolons : (List.replicate k ";".toList).flatten.getLast? ≠ some '(' := by
      cases k <;> simp [List.getLast?_replicate]
    refine last_of_both (last_of_both (a := "(;".toList) (by decide) (no_bracket_is_last_of_all bss inside)) semicolons ?_
    rw [← e]
    simp

/-! ## Annotations -/

/-- A character of an identifier is one letter, and no quotation mark or bracket. -/
theorem idchar_is_one_letter {s : List Char} {c : Char} (h : Spec.Tidchar s c) : ∃ x, s = [x] ∧ x ≠ '"' ∧ x ≠ '(' ∧ x ≠ ')' := by
  have above {v : Char} {n : Nat} (h : n ≤ v.toNat) (hn : 0x30 ≤ n) : v ≠ '"' ∧ v ≠ '(' ∧ v ≠ ')' := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd (Nat.le_trans hn h) (by decide)
  cases h with
  | mk h _ => exact ⟨_, rfl, above h (by decide)⟩
  | mk_2 h _ => exact ⟨_, rfl, above h (by decide)⟩
  | mk_3 h _ => exact ⟨_, rfl, above h (by decide)⟩
  | _ => exact ⟨_, rfl, by decide⟩

theorem element_has_characters {s : List Char} {bs : List Byte} (h : Spec.Tstringelem s bs) : s ≠ [] := by
  cases h with
  | stringchar h =>
    cases h with
    | char h _ _ _ _ => cases h <;> simp
    | _ => simp
  | _ => simp

theorem empty_string {bs : List Byte} (h : Spec.Tstring "\"\"".toList bs) : bs = [] := by
  generalize e : "\"\"".toList = s at h
  cases h with
  | @mk bss bs_1s long each _ =>
    have none : bs_1s.flatten = [] := by simpa using e
    cases bs_1s with
    | nil => rw [List.length_nil, List.length_eq_zero_iff] at long; subst long; rfl
    | cons s rest =>
      cases bss with
      | nil => simp at long
      | cons bs _ => exact absurd (List.append_eq_nil_iff.mp none).1 (element_has_characters (each bs s (by simp)))

/-- spec 016 FR2 (`wasm-annotation-ids`): the id of an annotation is not the empty string, so `(@"")` is no annotation. -/
theorem ids_are_not_empty : ¬Spec.Tannotid "\"\"".toList := by
  intro h
  generalize e : "\"\"".toList = s at h
  cases h with
  | @idchar bss chars some long each =>
    cases bss with
    | nil => exact some rfl
    | cons b rest =>
      cases chars with
      | nil => simp at long
      | cons c cs =>
        obtain ⟨x, rfl, hx⟩ := idchar_is_one_letter (each b c (by simp))
        simp at e
        exact hx.1 e.1.symm
  | @name cs _ h long =>
    subst e
    cases h with
    | mk h bytes =>
      rw [empty_string h] at bytes
      cases cs with
      | nil => simp at long
      | cons c cs =>
        have some : Spec.utf8single c ≠ [] := by
          unfold Spec.utf8single String.utf8EncodeChar
          simp only
          split <;> (try split) <;> (try split) <;> simp
        simp [Spec.utf8, Spec.concat_] at bytes
        exact some bytes.1

theorem x_is_an_id : Spec.Tannotid "x".toList :=
  .idchar (bss := [['x']]) (chars := ['x']) (by simp) rfl (by
    intro bs c h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .mk_3 (by decide) (by decide))

/-- spec 016 FR2 (`wasm-annotation-ids`): a string that is not empty is an id: `(@"a")`. -/
theorem ids_can_be_strings : Spec.Tannotid "\"a\"".toList :=
  .name (cs := ['a']) (.mk (.mk (bss := [[0x61]]) (bs_1s := ["a".toList]) rfl (by
    intro bs bs_1 h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .stringchar (.char (char_is_read 'a') (by decide) (by decide) (by decide) (by decide))) (by decide)) (by decide)) (by decide)

/-- spec 016 FR2 (`wasm-nested-annotations`): an annotation can have brackets with anything in them, also an annotation without an id, as
the core suite has it: `(@x (@) ())`. -/
theorem annotations_can_have_brackets : Spec.Tannot "(@x (@) ())".toList := by
  have space : Spec.Tannotitem " ".toList := .space (.mk (bss := [" ".toList]) (by
    simp only [List.mem_singleton, forall_eq]
    exact .case_1))
  have sign : Spec.Tannotitem "@".toList := .reserved (.mk (bss := ["@".toList]) (by simp) (by
    simp only [List.mem_singleton, forall_eq]
    exact .case_1 (char := '@') (.mk_20 (v := 64) rfl (by decide))))
  refine .mk (bs := "x".toList) (bs_1s := [" ".toList, "(@)".toList, " ".toList, "()".toList]) x_is_an_id ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨space, .annotitem (bss := ["@".toList]) (by simpa using sign), space, .annotitem (bss := []) (by simp)⟩

/-- As many brackets open as close. -/
def Balanced (s : List Char) : Prop := s.count '(' = s.count ')'
deriving Decidable

/-- A text without strings and comments, in which brackets are text. -/
def Plain (s : List Char) : Prop := '"' ∉ s ∧ ';' ∉ s
deriving Decidable

theorem Balanced.append {a b : List Char} (ha : Balanced a) (hb : Balanced b) : Balanced (a ++ b) := by
  unfold Balanced at *
  rw [List.count_append, List.count_append, ha, hb]

theorem all_balanced : (bss : List (List Char)) → (∀ bs ∈ bss, Balanced bs) → Balanced bss.flatten
  | [], _ => rfl
  | bs :: bss, h => .append (h bs (by simp)) (all_balanced bss fun b hb => h b (by simp [hb]))

theorem Plain.part {bss : List (List Char)} (h : Plain bss.flatten) {bs : List Char} (hb : bs ∈ bss) : Plain bs :=
  ⟨fun q => h.1 (List.mem_flatten.mpr ⟨bs, hb, q⟩), fun q => h.2 (List.mem_flatten.mpr ⟨bs, hb, q⟩)⟩

theorem idchar_is_balanced {s : List Char} {c : Char} (h : Spec.Tidchar s c) : Balanced s := by
  obtain ⟨x, rfl, -, a, b⟩ := idchar_is_one_letter h
  simp [Balanced, a, b]

theorem idchars_are_balanced {bss : List (List Char)} {chars : List Char} (long : bss.length = chars.length)
    (each : ∀ bs c, (bs, c) ∈ List.zip bss chars → Spec.Tidchar bs c) : Balanced bss.flatten :=
  all_balanced bss fun bs hb => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    refine idchar_is_balanced (each _ (chars[i]'(long ▸ hi)) ?_)
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip, ← long, Nat.min_self]; exact hi, by simp⟩

theorem string_has_quotes {s : List Char} {bs : List Byte} (h : Spec.Tstring s bs) : '"' ∈ s := by
  cases h; simp

theorem comment_has_semicolon {s : List Char} (h : Spec.Tcomment s) : ';' ∈ s := by
  cases h with
  | linecomment h => cases h; simp
  | blockcomment h => cases h; simp

theorem id_is_balanced {s : List Char} (h : Spec.Tannotid s) (p : Plain s) : Balanced s := by
  cases h with
  | idchar _ long each => exact idchars_are_balanced long each
  | name h _ => cases h with | mk h _ => exact absurd (string_has_quotes h) p.1

theorem reserved_is_balanced {s : List Char} (h : Spec.Treserved s) (p : Plain s) : Balanced s := by
  cases h with
  | mk _ each =>
    refine all_balanced _ fun bs hb => ?_
    cases each bs hb with
    | case_1 h => exact idchar_is_balanced h
    | case_2 h => exact absurd (string_has_quotes h) (p.part hb).1
    | _ => decide

mutual
/-- White space with what is in the annotations in it. -/
theorem space_is_balanced {s : List Char} : Spec.Tspace s → Plain s → Balanced s
  | .mk h, p => all_balanced _ fun bs hb => part_is_balanced (h bs hb) (p.part hb)

theorem part_is_balanced {s : List Char} : Spec.Tspace.or1 s → Plain s → Balanced s
  | .case_1, _ => by decide
  | .case_2 h, _ => by cases h with | newline h => cases h <;> decide | mk => decide
  | .case_3 h, p => absurd (comment_has_semicolon h) p.2
  | .case_4 h, p => annotation_is_balanced h p

/-- spec 016 FR2 (`wasm-nested-annotations`): in every annotation without quotation marks and semicolons, as many brackets open as close. -/
theorem annotation_is_balanced {s : List Char} : Spec.Tannot s → Plain s → Balanced s
  | .mk (bs := bs) (bs_1s := items) id each, p => by
    have pid : Plain bs := ⟨fun h => p.1 (by simp [h]), fun h => p.2 (by simp [h])⟩
    have pitems : Plain items.flatten := by
      constructor
      · exact fun h => p.1 (List.mem_append_left _ (List.mem_append_right _ h))
      · exact fun h => p.2 (List.mem_append_left _ (List.mem_append_right _ h))
    have a := id_is_balanced id pid
    have b := all_balanced _ fun b hb => item_is_balanced (each b hb) (pitems.part hb)
    unfold Balanced at *
    simp only [List.count_append, a, b]
    have : "(@".toList.count '(' = 1 ∧ "(@".toList.count ')' = 0 ∧ ")".toList.count '(' = 0 ∧ ")".toList.count ')' = 1 := by decide
    omega

theorem item_is_balanced {s : List Char} : Spec.Tannotitem s → Plain s → Balanced s
  | .space h, p => space_is_balanced h p
  | .keyword h, _ => by
    cases h with
    | @mk b _ _ low _ long each =>
      refine .append (a := [b]) ?_ (idchars_are_balanced long each)
      have hb : b ≠ '(' ∧ b ≠ ')' := by
        constructor <;> rintro rfl <;> exact absurd low (by decide)
      simp [Balanced, hb.1, hb.2]
  | .uNplain h, _ => by cases h; decide
  | .sNplain h, _ => by cases h; decide
  | .fNplain h, _ => by cases h; decide
  | .string h, p => absurd (string_has_quotes h) p.1
  | .id h, p => by
    cases h with
    | idchar _ long each => exact .append (a := "$".toList) (by decide) (idchars_are_balanced long.symm fun bs c h => each c bs (by
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
      simp only [List.getElem_zip, Prod.mk.injEq] at e
      exact List.mem_iff_getElem.mpr ⟨i, by simpa [Nat.min_comm] using hi, by simp [e.1, e.2]⟩))
    | name h _ => cases h with | mk h _ => exact absurd (by simp [string_has_quotes h]) p.1
  | .reserved h, p => reserved_is_balanced h p
  | .annotitem (bss := items) each, p => by
    have pitems : Plain items.flatten :=
      ⟨fun h => p.1 (List.mem_append_left _ (List.mem_append_right _ h)), fun h => p.2 (List.mem_append_left _ (List.mem_append_right _ h))⟩
    have b := all_balanced _ fun b hb => item_is_balanced (each b hb) (pitems.part hb)
    unfold Balanced at *
    simp only [List.count_append, b]
    have : "(".toList.count '(' = 1 ∧ "(".toList.count ')' = 0 ∧ ")".toList.count '(' = 0 ∧ ")".toList.count ')' = 1 := by decide
    omega
end

/-- spec 016 FR2 (`wasm-nested-annotations`): the brackets in an annotation are nested, so `(@x ()` and `(@x))` are none. Those in strings
and comments are text, and do not count. -/
theorem annotations_are_nested : ¬Spec.Tannot "(@x ()".toList ∧ ¬Spec.Tannot "(@x))".toList :=
  ⟨fun h => absurd (annotation_is_balanced h (by decide)) (by decide), fun h => absurd (annotation_is_balanced h (by decide)) (by decide)⟩

/-! ## Numbers -/

/-- spec 016 FR2 (`wasm-plus-signs`): a plus sign can stand in front of every number that is allowed without one: `+4294967295` is an `i32`. -/
theorem plus_signs_change_nothing {N : Nat} {s : List Char} {n : uN N} (h : Spec.TuN N s n) : Spec.TiN N s n ∧ Spec.TiN N ('+' :: s) n := ⟨.uN h, .uN_2 h⟩

/-- spec 016 FR2 (`wasm-fraction-digits`): the digits `25` after a point are a quarter. -/
theorem two_digits_are_hundredths : Spec.Tfrac "25".toList (1 / 4) := by
  have five : Spec.Tfrac "5".toList (((5 : Nat) : Rat) / 10) := .digit .mk_6
  have all := Spec.Tfrac.frac (k := 0) (bs := "2".toList) .mk_3 (by decide) five
  have e : (((2 : Nat) : Rat) + ((5 : Nat) : Rat) / 10) / 10 = 1 / 4 := by decide +kernel
  exact e ▸ all

/-- spec 016 FR2 (`wasm-fraction-digits`): so are the digits `18` in a hexadecimal number 24 parts of 256. -/
theorem two_hexadecimal_digits : Spec.Thexfrac "18".toList (24 / 256) := by
  have eight : Spec.Thexfrac "8".toList (((8 : Nat) : Rat) / 16) := .hexdigit (.digit .mk_9)
  have all := Spec.Thexfrac.hexfrac (k := 0) (bs := "1".toList) (.digit .mk_2) (by decide) eight
  have e : (((1 : Nat) : Rat) + ((8 : Nat) : Rat) / 16) / 16 = 24 / 256 := by decide +kernel
  exact e ▸ all

/-- spec 016 FR2 (`wasm-negative-exponents`): `1e-3` is a number that is no integer. -/
theorem exponents_can_be_negative : Spec.Tfloat "1e-3".toList (1 / 1000) := by
  have one : Spec.Tmant "1".toList ((1 : Nat) : Rat) := .num (k := 0) (.digit .mk_2) (by decide)
  have all := Spec.Tfloat.num_2 one .case_2 .mk_3 (.digit .mk_4) (by decide)
  have e : ((1 : Nat) : Rat) / ((10 ^ 3 : Nat) : Rat) = 1 / 1000 := by decide +kernel
  exact e ▸ all

/-- spec 016 FR2 (`wasm-negative-exponents`): so is `0x1p-1`, and with a positive exponent nothing changes: `1e2` and `0x1p+1`. -/
theorem exponents_have_signs :
    Spec.Thexfloat "0x1p-1".toList (1 / 2) ∧ Spec.Tfloat "1e2".toList 100 ∧ Spec.Thexfloat "0x1p+1".toList 2 := by
  have one : Spec.Tmant "1".toList ((1 : Nat) : Rat) := .num (k := 0) (.digit .mk_2) (by decide)
  have hexadecimal : Spec.Thexmant "1".toList ((1 : Nat) : Rat) := .hexnum (k := 0) (.hexdigit (.digit .mk_2)) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have all := Spec.Thexfloat.num_2 hexadecimal .case_2 .mk_3 (.digit .mk_2) (by decide)
    have e : ((1 : Nat) : Rat) / ((2 ^ 1 : Nat) : Rat) = 1 / 2 := by decide +kernel
    exact e ▸ all
  · have all := Spec.Tfloat.num one .case_2 .mk (.digit .mk_3)
    have e : ((1 : Nat) : Rat) * ((10 ^ 2 : Nat) : Rat) = 100 := by decide +kernel
    exact e ▸ all
  · have all := Spec.Thexfloat.num hexadecimal .case_2 .mk_2 (.digit .mk_2)
    have e : ((1 : Nat) : Rat) * ((2 ^ 1 : Nat) : Rat) = 2 := by decide +kernel
    exact e ▸ all

/-- spec 016 FR2 (`wasm-optional-exponent`): a number needs no exponent. -/
theorem exponents_can_be_left_out : Spec.Tfloat "1".toList 1 :=
  .mant (.num (k := 0) (.digit .mk_2) (by decide))

/-- spec 016 FR2 (`wasm-optional-exponent`): nor does a hexadecimal one: `0x1`. -/
theorem hexadecimal_exponents_can_be_left_out : Spec.Thexfloat "0x1".toList 1 :=
  .hexmant (.hexnum (k := 0) (.hexdigit (.digit .mk_2)) (by decide))

/-! ## Contexts -/

/-- A context where nothing is declared. -/
def nothing : IdCtxt := Spec.concat_idctxt []

/-- spec 016 FR2 (`wasm-identifiers-are-names`): the context of `(module)` is well-formed. -/
theorem empty_context_is_ok : Spec.Idctxt_ok nothing :=
  .mk (fieldss := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) rfl

/-- spec 016 FR2 (`wasm-identifiers-are-names`): two types can have fields of one name, and one type cannot. -/
theorem fields_are_unique_in_a_type (x : Name) :
    Spec.Idctxt_ok { nothing with FIELDS := [[some x, none], [some x]] } ∧
      ¬Spec.Idctxt_ok { nothing with FIELDS := [[some x, some x]] } := by
  constructor
  · exact .mk (fieldss := [[some x, none], [some x]]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp [Spec.concatopt_, Spec.concat_, Spec.disjoint_]) rfl
  · intro h
    cases h with
    | mk _ _ _ _ _ _ _ _ _ _ each e => subst e; simp [Spec.concatopt_, Spec.concat_, Spec.disjoint_] at each

/-- spec 016 FR2 (`wasm-identifiers-are-names`): what has no name has none, and not an empty one: `(memory 1)`. -/
theorem unnamed_memory : ∃ mt, Spec.Tmem_ I ["(", "memory", "1", ")"] (.MEMORY mt, { nothing with MEMS := [none] }) := by
  have one : Lexeme Spec.Tu64 ["1"] (1 : U64) := .token (by decide) (.mk (.num (.digit .mk_2) (by decide) rfl))
  exact ⟨_, .mk (id? := none) (bs? := none) (bs_1 := ["1"]) rfl (by simp [zip?]) (.PAGE (bs := []) (.abbrev .I32) (.u64 one))⟩

/-- The type of a function from two integers to nothing. -/
def ofTwo : CompType := .FUNC [.I32, .I32] []

/-- A context with that type alone, which has no name. -/
def oneType (final? : Option Final) : IdCtxt :=
  { nothing with TYPES := [none], TYPEDEFS := [some (.DEF (.REC [.SUB final? [] ofTwo]) 0)] }

theorem zero_is_read (ids : List (Option Name)) : Spec.Tidx_ ids ["0"] 0 :=
  .u32 (.token (by decide) (.mk (.num (.digit .mk) (by decide) rfl)))

/-- spec 016 FR2 (`wasm-unnamed-locals`): the parameters that a type use only counts have no names, so two of them are no names twice:
`(type 0)` for a function of two integers. -/
theorem counted_parameters_have_no_names :
    ∃ I', Spec.Ttypeuse_ (oneType (some .FINAL)) ["(", "type", "0", ")"] (0, I') ∧ I'.LOCALS = [none, none] ∧ Spec.Idctxt_ok I' :=
  ⟨_, .result (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil rfl rfl rfl, rfl,
    .mk (fieldss := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) rfl⟩

theorem param_first {us : List String} {ps : List (ValType × Option Name)} (g : Spec.Tparam_.many I us ps) : us = [] ∨ ∃ more, us = "(" :: "param" :: more := by
  induction g using Spec.Tparam_.many.rec (motive_1 := fun us _ _ => ∃ more, us = "(" :: "param" :: more) with
  | mk => exact ⟨_, rfl⟩
  | nil => exact .inl rfl
  | cons _ _ h _ => obtain ⟨more, rfl⟩ := h; exact .inr ⟨_, rfl⟩
  | abbrev_param => exact .inr ⟨_, rfl⟩

theorem result_first {us : List String} {ts : List ValType} (g : Spec.Tresult_.many I us ts) : us = [] ∨ ∃ more, us = "(" :: "result" :: more := by
  induction g using Spec.Tresult_.many.rec (motive_1 := fun us _ _ => ∃ more, us = "(" :: "result" :: more) with
  | mk => exact ⟨_, rfl⟩
  | nil => exact .inl rfl
  | cons _ _ h _ => obtain ⟨more, rfl⟩ := h; exact .inr ⟨_, rfl⟩
  | abbrev_result => exact .inr ⟨_, rfl⟩

theorem result_nothing {ts : List ValType} (g : Spec.Tresult_.many I [] ts) : ts = [] := by
  generalize e : ([] : List String) = us at g
  induction g using Spec.Tresult_.many.rec (motive_1 := fun us _ _ => us ≠ []) with
  | mk => simp
  | nil => rfl
  | cons _ _ h _ => exact absurd (List.append_eq_nil_iff.mp e.symm).1 h
  | abbrev_result => cases e

/-- What begins with an index is no block type of at most one result. -/
theorem index_is_no_result {us : List String} : ¬Spec.Tblocktype_.before_IDX I ("(" :: "type" :: us) := by
  intro h
  generalize e : "(" :: "type" :: us = vs at h
  cases h with
  | RESULT g g' =>
    rcases param_first g with rfl | ⟨_, rfl⟩
    · rcases result_first g' with rfl | ⟨_, rfl⟩ <;> simp at e
    · simp at e

/-- spec 016 FR2 (`wasm-unnamed-locals`): a block can have such a type, whose parameters have no names. -/
theorem blocks_can_have_parameters (final? : Option Final) :
    Spec.Tblocktype_ (oneType final?) ["(", "type", "0", ")"] (.IDX 0) :=
  .IDX (I := oneType final?) (id?s := [none, none]) (.result (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil rfl rfl rfl) rfl (by simp) index_is_no_result

/-- spec 016 FR2 (`wasm-unnamed-locals`): so can the function that a call finds in a table. -/
theorem calls_can_have_parameters (final? : Option Final) :
    Spec.Tplaininstr_ (oneType final?) ["call_indirect", "0", "(", "type", "0", ")"] (.CALL_INDIRECT 0 (.IDX 0)) ∧
      Spec.Tplaininstr_ (oneType final?) ["return_call_indirect", "0", "(", "type", "0", ")"] (.RETURN_CALL_INDIRECT 0 (.IDX 0)) :=
  ⟨.CALL_INDIRECT_IDX (id?s := [none, none]) (bs := ["0"]) (.mk (zero_is_read _))
      (.result (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil rfl rfl rfl) rfl (by simp),
    .RETURN_CALL_INDIRECT_IDX (id?s := [none, none]) (bs := ["0"]) (.mk (zero_is_read _))
      (.result (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil rfl rfl rfl) rfl (by simp)⟩

/-- spec 016 FR2 (`wasm-any-function-type`): a type use can name a type that is not final. -/
theorem open_types_can_be_used : ∃ I', Spec.Ttypeuse_ (oneType none) ["(", "type", "0", ")"] (0, I') :=
  ⟨_, .result (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil rfl rfl rfl⟩

theorem parameter_is_read : Spec.Tparam_.many I ["(", "param", "i32", ")"] [(.I32, none)] :=
  .cons (rest := []) (.mk (id? := none) (bs? := none) (bs_1 := ["i32"]) rfl (by simp [zip?]) (.numtype (nt := .I32) .I32)) .nil

/-- spec 016 FR2 (`wasm-any-function-type`): so it can with its parameters beside it. -/
theorem open_types_can_have_parameters :
    ∃ I', Spec.Ttypeuse_ (oneType none) ["(", "type", "0", ")", "(", "param", "i32", ")", "(", "param", "i32", ")"] (0, I') :=
  ⟨_, .result_2 (id?s := [none, none]) (t_1s := [.I32, .I32]) (t_2s := []) (bs := ["0"])
    (bs_1 := ["(", "param", "i32", ")"] ++ (["(", "param", "i32", ")"] ++ [])) (bs_2 := []) (.mk (zero_is_read _)) rfl
    (.cons (.mk (id? := none) (bs? := none) (bs_1 := ["i32"]) rfl (by simp [zip?]) (.numtype (nt := .I32) .I32)) parameter_is_read) .nil
    rfl rfl rfl⟩

/-- spec 016 FR2 (`wasm-repeated-parameters`): a type use can have two parameters of one name, and the context of a function with a body cannot. -/
theorem parameters_can_have_one_name {s : List String} {name : Name} (hs : Lexeme Spec.Tid s name) :
    Spec.Ttypeuse_ (oneType none) (["(", "type", "0", ")", "(", "param"] ++ s ++ ["i32", ")", "(", "param"] ++ s ++ ["i32", ")"]) (0, { nothing with LOCALS := [some name, some name] }) ∧
      ¬Spec.Idctxt_ok { nothing with LOCALS := [some name, some name] } := by
  have named : ∀ x y, (x, y) ∈ zip? (some name) (some s) → Lexeme Spec.Tid y x := by
    intro x y h
    simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hs
  have one : Spec.Tparam_ (oneType none) (["(", "param"] ++ s ++ ["i32"] ++ [")"]) (.I32, some name) := .mk (bs? := some s) rfl named (.numtype (nt := .I32) .I32)
  constructor
  · have := Spec.Ttypeuse_.result_2 (I := oneType none) (id?s := [some name, some name]) (t_1s := [.I32, .I32]) (t_2s := []) (bs := ["0"]) (.mk (zero_is_read _)) rfl (.cons one (.cons one .nil)) .nil rfl rfl rfl
    simpa [nothing, Spec.concat_idctxt] using this
  · intro h
    cases h with
    | mk _ _ _ _ _ _ _ _ h => simp [Spec.concatopt_, Spec.concat_, Spec.disjoint_] at h

/-! ## Labels -/

/-- spec 016 FR2 (`wasm-unnamed-labels`): a block without a name has an entry too, so that the labels around it are one further. -/
theorem unnamed_blocks_count (l : Name) (hI : I.LABELS = [some l]) :
    ∃ I', Spec.Tlabel_ I [] (none, I') ∧ I'.LABELS[1]? = some (some l) :=
  ⟨_, .mk rfl, by simp [hI]⟩

/-! ## Instructions -/

theorem no_instructions : Spec.Tinstrs_ I [] [] := .instr (ins := []) (bss := []) rfl (by simp)

theorem nop_folded : Spec.Tfoldedinstr_ I ["(", "nop", ")"] [.NOP] :=
  .abbrev_plaininstr (bs := ["nop"]) (bs_1 := []) .NOP no_instructions (.instrs_2 (bs := ["nop"]) (.plaininstr .NOP) no_instructions)

/-- spec 016 FR2 (`wasm-mixed-instructions`): folded instructions and others can follow each other: `(nop) nop (nop)`. -/
theorem instructions_can_be_mixed :
    Spec.Tinstrs_ I ["(", "nop", ")", "nop", "(", "nop", ")"] [.NOP, .NOP, .NOP] :=
  .instrs (bs := ["(", "nop", ")"]) nop_folded
    (.instrs_2 (bs := ["nop"]) (.plaininstr .NOP) (.instrs (bs := ["(", "nop", ")"]) (bs_1 := []) nop_folded no_instructions))

/-- A branch to the innermost label. -/
theorem br_to_the_innermost : Spec.Tinstrs_ I ["br", "0"] [.BR 0] :=
  .instrs_2 (bs := ["br", "0"]) (.plaininstr (.BR (bs := ["0"]) (.mk (zero_is_read _)))) no_instructions

/-- spec 016 FR2 (`wasm-label-of-an-if`): the body of an `if` without an `else` is read with the label of the `if`: `if $l br $l end`. -/
theorem if_has_its_label {l : List String} {name : Name} (hl : Lexeme Spec.Tid l name) (hI : ¬some name ∈ I.LABELS) :
    Spec.Tblockinstr_ I (["if"] ++ l ++ ["br"] ++ l ++ ["end"]) (.IF_ELSE (.RESULT none) [.BR 0] []) := by
  have label := Spec.Tlabel_.id hl hI
  have type : Spec.Tblocktype_ I [] (.RESULT none) := .RESULT (t? := none) (bs := []) (bs_1 := []) .nil .nil
  have body : Spec.Tinstrs_ { I with LABELS := [some name] ++ I.LABELS } (["br"] ++ l) [.BR 0] := by
    have br := Spec.Tinstrs_.instrs_2 (I := { I with LABELS := [some name] ++ I.LABELS }) (bs := ["br"] ++ l)
      (.plaininstr (.BR (l := 0) (.mk (.id hl rfl)))) no_instructions
    simpa using br
  have whole := Spec.Tblockinstr_.IF_ELSE (bs_3? := none) (bs_5? := none) (id_1? := none) (id_2? := none) label type body rfl
    (by simp [zip?]) no_instructions rfl (by simp [zip?]) (.inl rfl) (.inl rfl)
  have short := Spec.Tblockinstr_.abbrev_if (bs_3? := none) (name? := none) label type body rfl (by simp [zip?]) (by simpa using whole)
  simpa using short

/-! ## Unknown types -/

/-- spec 016 FR2 (`wasm-unknown-types`): a type use can name a type that is not there. The module is read, and is not valid. -/
theorem unknown_types_can_be_used : Spec.Ttypeuse_ nothing ["(", "type", "0", ")"] (0, nothing) :=
  .result_3 (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil (Nat.zero_le _)

/-- spec 016 FR2 (`wasm-unknown-types`): so it can name a type that is there and is no function type. -/
theorem other_types_can_be_used (ft : FieldType) (fts : List FieldType) (final? : Option Final) (yys : List TypeUse) :
    Spec.Ttypeuse_ { nothing with TYPES := [none], TYPEDEFS := [some (.DEF (.REC [.SUB final? yys (.STRUCT fts)]) 0)] }
        ["(", "type", "0", ")"] (0, nothing) ∧
      Spec.Ttypeuse_ { nothing with TYPES := [none], TYPEDEFS := [some (.DEF (.REC [.SUB final? yys (.ARRAY ft)]) 0)] }
        ["(", "type", "0", ")"] (0, nothing) :=
  ⟨.result_4 (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil rfl rfl, .result_5 (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil rfl rfl⟩

/-- spec 016 FR2 (`wasm-one-meaning`): `select` is the instruction without types and no other, and an empty block type is the one without a result and no other. -/
theorem one_meaning {i : Instr} {bt : BlockType} : (Spec.Tplaininstr_ I ["select"] i ↔ i = .SELECT none) ∧ (Spec.Tblocktype_ I [] bt ↔ bt = .RESULT none) := by
  constructor
  · constructor
    · intro g
      generalize e : ["select"] = us at g
      cases g <;> first | rfl | (simp at e; done) | skip
      rename_i no
      exact absurd (by rw [← e]; exact .SELECT) no
    · rintro rfl; exact .SELECT
  · constructor
    · intro g
      generalize e : ([] : List String) = us at g
      cases g with
      | @RESULT t? bs bs_1 g g' =>
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
        cases t? with
        | none => rfl
        | some t => exact absurd (result_nothing g') (by simp)
      | IDX _ _ _ no => exact absurd (by rw [← e]; exact .RESULT (t? := none) (bs := []) (bs_1 := []) .nil .nil) no
    · rintro rfl; exact .RESULT (t? := none) (bs := []) (bs_1 := []) .nil .nil

/-- spec 016 FR2 (`wasm-empty-groups`): `(param)` and `(result)` declare nothing, so they can stand beside the index of any type, and a block with them has no function type. -/
theorem empty_groups_declare_nothing (final? : Option Final) :
    Spec.Ttypeuse_ (oneType final?) ["(", "type", "0", ")", "(", "param", ")"] (0, { nothing with LOCALS := [none, none] }) ∧
      Spec.Ttypeuse_ nothing ["(", "type", "0", ")", "(", "result", ")"] (0, nothing) ∧ Spec.Tblocktype_ I ["(", "param", ")", "(", "result", ")"] (.RESULT none) := by
  have params {I : IdCtxt} : Spec.Tparam_.many I ["(", "param", ")"] [] := .abbrev_param (bss := []) (valtypes := []) (rest := []) rfl (by simp) .nil
  have results {I : IdCtxt} : Spec.Tresult_.many I ["(", "result", ")"] [] := .abbrev_result (bss := []) (valtypes := []) (rest := []) rfl (by simp) .nil
  exact ⟨.result (bs := ["0"]) (bs_1 := ["(", "param", ")"]) (bs_2 := []) (.mk (zero_is_read _)) params .nil rfl rfl rfl,
    .result_3 (bs := ["0"]) (bs_1 := []) (bs_2 := ["(", "result", ")"]) (.mk (zero_is_read _)) .nil results (Nat.zero_le _),
    .RESULT (t? := none) (bs := ["(", "param", ")"]) (bs_1 := ["(", "result", ")"]) params results⟩

/-- spec 016 FR2 (`wasm-unknown-types`): with a parameter beside it, a type use of a type that is not there is not read. -/
theorem unknown_types_have_no_parameters {v : TypeIdx × IdCtxt} :
    ¬Spec.Ttypeuse_ nothing ["(", "type", "0", ")", "(", "param", "i32", ")"] v := by
  intro h
  generalize e : ["(", "type", "0", ")", "(", "param", "i32", ")"] = s at h
  cases h with
  | result _ _ _ h _ _ => simp [nothing, Spec.concat_idctxt] at h
  | result_2 _ _ _ _ h _ _ => simp [nothing, Spec.concat_idctxt] at h
  | result_3 h p r _ =>
    cases h with
    | mk h =>
      -- `(param i32)` is a parameter, and no group that stands for nothing.
      obtain ⟨_, rfl, _⟩ := Reading.index_is_a_token h
      have once : Text.Once nothing.TYPES := fun i j x hi => by simp [nothing, Spec.concat_idctxt] at hi
      have e : ["(", "param", "i32", ")"] ++ [] = _ ++ _ := (by simpa using e : _ ∧ _).2
      obtain ⟨_, _, same, _⟩ := Text.signature_unique once parameter_is_read .nil p r e
      cases same
  | result_4 _ _ _ h _ => simp [nothing, Spec.concat_idctxt] at h
  | result_5 _ _ _ h _ => simp [nothing, Spec.concat_idctxt] at h
  | abbrev_param _ _ _ h _ _ _ => simp [nothing, Spec.concat_idctxt] at h

/-- What a plain instruction starts with: no bracket, and not the word of a declaration. -/
theorem plain_starts {s : List String} {instr : Instr} (h : Spec.Tplaininstr_ I s instr) :
    ∃ k rest, s = k :: rest ∧ k ≠ "(" ∧ k ≠ "local" ∧ k ≠ "type" := by
  cases h <;> exact ⟨_, _, rfl, by decide, by decide, by decide⟩

theorem instruction_starts {s : List String} {instr : Instr} (h : Spec.Tinstr_ I s instr) : ∃ k rest, s = k :: rest ∧ k ≠ "(" := by
  cases h with
  | plaininstr h =>
    obtain ⟨k, rest, e, h, _⟩ := plain_starts h
    exact ⟨k, rest, e, h⟩
  | blockinstr h => cases h <;> exact ⟨_, _, rfl, by decide⟩

/-- No instruction starts as a type use or the declaration of a local does. -/
theorem instructions_start {s : List String} {instrs : List Instr} (h : Spec.Tinstrs_ I s instrs) (rest : List String) :
    s ≠ "(" :: "local" :: rest ∧ s ≠ "(" :: "type" :: rest := by
  cases h with
  | @instr _ _ bss len each =>
    cases bss with
    | nil => simp
    | cons bs bss =>
      match instrs, len with
      | i :: _, _ =>
        obtain ⟨k, _, rfl, start⟩ := instruction_starts (each i bs (by simp))
        simp [start]
  | instrs h _ =>
    cases h with
    | abbrev_plaininstr h _ _ =>
      obtain ⟨k, _, rfl, _, start, start'⟩ := plain_starts h
      simp [start, start']
    | abbrev_block | abbrev_loop | abbrev_if | abbrev_try_table | abbrev_try | abbrev_try_2 | abbrev_try_3 => simp
  | instrs_2 h _ =>
    obtain ⟨k, _, rfl, start⟩ := instruction_starts h
    simp [start]

/-- The context of a local without a name. -/
def oneLocal (name? : Option Name) : IdCtxt := { nothing with LOCALS := [name?] }

theorem local_is_read : Spec.Tlocal_.many I ["(", "local", "i32", ")"] [([.LOCAL .I32], oneLocal none)] :=
  .cons (rest := []) (.mk (id? := none) (bs? := none) (bs_1 := ["i32"]) rfl (by simp [zip?]) (.numtype (nt := .I32) .I32)) .nil

/-- spec 016 FR2 (`wasm-unknown-types`): a function with a type that is not there can have locals without names. -/
theorem unknown_types_can_have_locals :
    Spec.Tfunc_ nothing ["(", "func", "(", "type", "0", ")", "(", "local", "i32", ")", ")"]
      (.FUNC 0 [.LOCAL .I32] [], { nothing with FUNCS := [none] }) :=
  .mk (id? := none) (bs? := none) (bs_1 := ["(", "type", "0", ")"]) (bs_2 := ["(", "local", "i32", ")"]) (bs_3 := [])
    (locss := [[.LOCAL .I32]]) (I_2s := [oneLocal none]) (b := false) rfl (by simp [zip?]) unknown_types_can_be_used rfl local_is_read
    (.mk (.instr (bss := []) rfl (by simp))) rfl (.mk (fieldss := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) rfl)
    (.clause_2 fun h => by cases h with | clause_1 h _ => simp [nothing, Spec.concat_idctxt] at h) (.inl rfl)

/-- A value type starts with a bracket or a word, and is not empty. -/
theorem valtype_starts {s : List String} {t : ValType} (h : Spec.Tvaltype_ I s t) : ∃ k rest, s = k :: rest ∧ k ≠ "$x" := by
  cases h with
  | numtype h => cases h <;> exact ⟨_, _, rfl, by decide⟩
  | vectype h => cases h <;> exact ⟨_, _, rfl, by decide⟩
  | reftype h => cases h <;> exact ⟨_, _, rfl, by decide⟩

theorem params_start {s : List String} {vs : List (ValType × Option Name)} (h : Spec.Tparam_.many I s vs) :
    s = [] ∨ ∃ rest, s = "(" :: "param" :: rest := by
  cases h with
  | nil => exact .inl rfl
  | cons h _ => cases h with | mk => exact .inr ⟨_, rfl⟩
  | abbrev_param => exact .inr ⟨_, rfl⟩

theorem results_start {s : List String} {vs : List ValType} (h : Spec.Tresult_.many I s vs) :
    s = [] ∨ ∃ rest, s = "(" :: "result" :: rest := by
  cases h with
  | nil => exact .inl rfl
  | cons h _ => cases h with | mk => exact .inr ⟨_, rfl⟩
  | abbrev_result => exact .inr ⟨_, rfl⟩

theorem locals_start {s : List String} {vs : List (List Local × IdCtxt)} (h : Spec.Tlocal_.many I s vs) :
    s = [] ∨ ∃ rest, s = "(" :: "local" :: rest := by
  cases h with
  | nil => exact .inl rfl
  | cons h _ => cases h with | mk => exact .inr ⟨_, rfl⟩
  | abbrev_local => exact .inr ⟨_, rfl⟩

/-- An identifier is a token that starts with a dollar sign. -/
theorem id_starts {s : List String} {name : Name} (h : Lexeme Spec.Tid s name) : ∃ t cs, s = [t] ∧ t.toList = '$' :: cs := by
  cases h with
  | nothing h => cases h
  | @token t _ _ h =>
    generalize e : t.toList = cs at h
    cases h with
    | idchar => exact ⟨t, _, rfl, e⟩
    | name => exact ⟨t, _, rfl, e⟩

/-- What a type use can be in front of a local: nothing, or the type 0 is a function type, or it is `(type 0)`. -/
theorem type_use_of_zero {s more rest : List String} {x : TypeIdx} {I' : IdCtxt} (h : Spec.Ttypeuse_ I s (x, I'))
    (e : s ++ more = "(" :: "type" :: "0" :: ")" :: "(" :: "local" :: rest) :
    s = [] ∨ Spec.has_functype I 0 true ∨ s = ["(", "type", "0", ")"] ∧ x = 0 := by
  have zero {bs tail rest : List String} {x : Idx} (h : Spec.Ttypeidx_ I bs x) (e : bs ++ tail = "0" :: ")" :: rest) : bs = ["0"] ∧ x = 0 := by
    cases h with
    | mk h =>
      obtain ⟨t, rfl, n⟩ := Reading.index_is_a_token h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, _⟩ := e
      exact ⟨rfl, BitVec.eq_of_toNat_eq (Reading.unsigned (n (by decide)) (by decide)).1⟩
  generalize ev : (x, I') = v at h
  cases h with
  | @result _ _ _ _ _ _ _ _ _ bs_1 bs_2 i _ _ d t _ =>
    cases ev
    obtain ⟨_, rfl⟩ := zero (tail := ")" :: (bs_1 ++ (bs_2 ++ more))) i (by simpa using e)
    exact .inr (.inl (.clause_1 d t))
  | @result_2 _ _ _ _ _ _ _ _ _ _ bs_1 bs_2 i _ _ _ d t _ =>
    cases ev
    obtain ⟨_, rfl⟩ := zero (tail := ")" :: (bs_1 ++ (bs_2 ++ more))) i (by simpa using e)
    exact .inr (.inl (.clause_1 d t))
  | @result_3 _ _ bs_1 bs_2 i p r _ | @result_4 _ _ _ _ _ _ _ bs_1 bs_2 i p r _ _ | @result_5 _ _ _ _ _ _ _ bs_1 bs_2 i p r _ _ =>
    cases ev
    obtain ⟨rfl, rfl⟩ := zero (tail := ")" :: (bs_1 ++ (bs_2 ++ more))) i (by simpa using e)
    have e : bs_1 ++ (bs_2 ++ more) = "(" :: "local" :: rest := by simpa using e
    rcases params_start p with rfl | ⟨_, rfl⟩
    · rcases results_start r with rfl | ⟨_, rfl⟩
      · exact .inr (.inr ⟨rfl, rfl⟩)
      · simp at e
    · simp at e
  | abbrev_param _ p r =>
    rcases params_start p with rfl | ⟨_, rfl⟩
    · rcases results_start r with rfl | ⟨_, rfl⟩
      · exact .inl rfl
      · simp at e
    · simp at e

/-- A local that is written with `$x` has a name. -/
theorem local_has_its_name {s more rest : List String} {vs : List (List Local × IdCtxt)} (h : Spec.Tlocal_.many I s vs)
    (e : s ++ more = "(" :: "local" :: "$x" :: rest) : s = [] ∨ ∃ locs name others, vs = (locs, oneLocal (some name)) :: others := by
  cases h with
  | nil => exact .inl rfl
  | cons h _ =>
    cases h with
    | @mk _ id? bs? _ same _ t =>
      match id?, bs?, same with
      | none, none, _ =>
        obtain ⟨_, _, rfl, no⟩ := valtype_starts t
        simp [no] at e
      | some name, some _, _ => exact .inr ⟨_, name, _, rfl⟩
  | @abbrev_local bss types _ _ len each _ =>
    match bss, types, len with
    | [], [], _ => simp at e
    | bs :: _, t :: _, _ =>
      obtain ⟨_, _, rfl, no⟩ := valtype_starts (each bs t (by simp))
      simp [no] at e

/-- spec 016 FR2 (`wasm-unknown-types`): which index a local has depends on how many parameters there are, so a local with a name needs a
function type. `(func (type 0) (local $x i32))` is no function where the type 0 is not there, or is a structure or an array. -/
theorem named_locals_need_a_function_type {v : Func × IdCtxt}
    (h : Spec.Tfunc_ I ["(", "func", "(", "type", "0", ")", "(", "local", "$x", "i32", ")", ")"] v) : Spec.has_functype I 0 true := by
  generalize e : ["(", "func", "(", "type", "0", ")", "(", "local", "$x", "i32", ")", ")"] = s at h
  cases h with
  | @mk x locss _ id? I_1 I_2s _ bs? bs_1 bs_2 bs_3 b same ids use len locals body _ _ is named =>
    have e : bs?.getD [] ++ (bs_1 ++ (bs_2 ++ (bs_3 ++ [")"]))) = ["(", "type", "0", ")", "(", "local", "$x", "i32", ")", ")"] := by
      simpa using e.symm
    match id?, bs?, same with
    | some name, some bs, _ =>
      obtain ⟨t, _, rfl, d⟩ := id_starts (ids name bs (by simp [zip?]))
      simp only [Option.getD_some, List.cons_append, List.cons.injEq] at e
      rw [e.1] at d
      simp at d
    | none, none, _ =>
      -- What the body starts with, when nothing is in front of it.
      have front {k a : String} {rest : List String} (e : bs_3 ++ [")"] = "(" :: k :: a :: rest) : ∃ more, bs_3 = "(" :: k :: more := by
        match bs_3, e with
        | [], e => simp at e
        | [_], e => simp at e
        | _ :: _ :: more, e =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl, _⟩ := e
          exact ⟨more, rfl⟩
      have starts {instrs : List Instr} {J : IdCtxt} (h : Spec.Tinstrs_ J bs_3 instrs) := instructions_start h
      cases body with
      | mk body =>
      rcases type_use_of_zero use e with rfl | h | ⟨rfl, rfl⟩
      · rcases locals_start locals with rfl | ⟨_, rfl⟩
        · obtain ⟨more, e⟩ := front e
          exact absurd e (starts body more).2
        · simp at e
      · exact h
      · have e : bs_2 ++ (bs_3 ++ [")"]) = "(" :: "local" :: "$x" :: ["i32", ")", ")"] := by simpa using e
        rcases local_has_its_name locals e with rfl | ⟨_, name, _, e⟩
        · obtain ⟨more, e⟩ := front e
          exact absurd e (starts body more).1
        · match I_2s, locss, len with
          | [], [], _ => simp at e
          | I_2 :: _, _ :: _, _ =>
            simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at e
            obtain ⟨⟨_, rfl⟩, _⟩ := e
            rcases named with no | rfl
            · cases no
            · exact is

/-- spec 016 FR2 (`wasm-unknown-types`): so can `struct.get` name a field of a type that is not there, by its index. -/
theorem fields_of_unknown_types : Spec.Tplaininstr_ nothing ["struct.get", "0", "0"] (.STRUCT_GET none 0 0) :=
  .STRUCT_GET (bs := ["0"]) (bs_1 := ["0"]) (.mk (zero_is_read _))
    (.u32 (.token (by decide) (.mk (.num (.digit .mk) (by decide) rfl))) (Nat.zero_le _))

/-! ## Declarations -/

/-- Whether no import follows a tag, a global, a memory, a table or a function, as the document says of `$ordered`. -/
def importsFirst : List Decl → Bool
  | [] => true
  | .TAG _ :: rest | .GLOBAL .. :: rest | .MEMORY _ :: rest | .TABLE .. :: rest | .FUNC .. :: rest => (Spec.importsd rest).isEmpty
  | _ :: rest => importsFirst rest

theorem first_without_imports : (decls : List Decl) → Spec.importsd decls = [] → importsFirst decls = true
  | [], _ => rfl
  | d :: rest, h => by
    cases d <;> simp_all [importsFirst, Spec.importsd] <;> exact first_without_imports rest h

/-- spec 016 FR2 (`wasm-imports-first`): whether the imports come first, for all declarations. -/
theorem imports_come_first : (decls : List Decl) → Spec.ordered decls = importsFirst decls
  | [] => rfl
  | .TYPE _ :: rest | .IMPORT .. :: rest | .DATA .. :: rest | .ELEM .. :: rest | .START _ :: rest | .EXPORT .. :: rest => by
    have none := first_without_imports rest
    simp_all [Spec.ordered, importsFirst, Spec.importsd, imports_come_first rest]
  | .TAG _ :: rest | .GLOBAL .. :: rest | .MEMORY _ :: rest | .TABLE .. :: rest | .FUNC .. :: rest => by
    cases h : Spec.importsd rest <;> simp [Spec.ordered, importsFirst, Spec.importsd, h]

theorem string_is_read : Spec.Tstring "\"a\"".toList [0x61] :=
  .mk (bss := [[0x61]]) (bs_1s := ["a".toList]) rfl (by
    intro bs bs_1 h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .stringchar (.char (char_is_read 'a') (by decide) (by decide) (by decide) (by decide))) (by decide)

theorem name_is_read : Lexeme Spec.Tname ["\"a\""] ['a'] := .token (by decide) (.mk string_is_read (by decide))

theorem one_is_read : Lexeme Spec.Tu64 ["1"] (1 : U64) := .token (by decide) (.mk (.num (.digit .mk_2) (by decide) rfl))

theorem index_is_read : Lexeme Spec.Tu32 ["0"] (0 : U32) := .token (by decide) (.mk (.num (.digit .mk) (by decide) rfl))

/-- The declarations and what each adds to the context, as the generated rules write them. -/
theorem in_pairs : (ds : List (Decl × IdCtxt)) → (List.zip (ds.map (·.2)) (ds.map (·.1))).map (fun (c, d) => (d, c)) = ds
  | [] => rfl
  | d :: ds => by simpa using in_pairs ds

theorem one_declaration {J : IdCtxt} {s rest : List String} {d : Decl × IdCtxt} {ds : List (Decl × IdCtxt)}
    (h : Spec.Tdecl_ I s d) (hs : Spec.Tdecldots_ I (J ++ d.2) rest ds) : Spec.Tdecldots_ I J (s ++ rest) (d :: ds) := by
  have all := Spec.Tdecldots_.decldots (J := J) (I_2s := ds.map (·.2)) (decl_2s := ds.map (·.1)) h (by simp)
    ((in_pairs ds).symm ▸ hs)
  rw [in_pairs] at all
  exact all

/-- A memory of one page at most, and what a declaration with it adds. -/
def memory (id? : Option Name) : Decl × IdCtxt := (.MEMORY (.PAGE .I32 (.mk 1 (some 1)) none), { nothing with MEMS := [id?] })

theorem limits_are_read : Spec.Tmemtype_ I ["1", "1"] (.PAGE .I32 (.mk 1 (some 1)) none) :=
  .PAGE (bs := []) (.abbrev .I32) (.u64_2 (bs := ["1"]) (bs_1 := ["1"]) one_is_read one_is_read)

theorem memory_is_read : Spec.Tdecl_ I ["(", "memory", "1", "1", ")"] (memory none) :=
  .mem (v := (.MEMORY _, _)) (.mk (id? := none) (bs? := none) (bs_1 := ["1", "1"]) rfl (by simp [zip?]) limits_are_read)

/-- The export of the memory with the index `x`. -/
def export_ (x : Idx) : Decl × IdCtxt := (.EXPORT ['a'] (.MEM x), nothing)

theorem export_is_read : Spec.Tdecl_ I ["(", "export", "\"a\"", "(", "memory", "0", ")", ")"] (export_ 0) :=
  .export_ (v := (.EXPORT _ _, _)) (.mk (bs := ["\"a\""]) (bs_1 := ["(", "memory", "0", ")"]) name_is_read
    (.MEM (bs := ["0"]) (.mk (zero_is_read _))))

/-- An optional identifier, and the name that it has. -/
def Named (id : Option (List String)) (name? : Option Name) : Prop :=
  id.isSome = name?.isSome ∧ ∀ s name, (s, name) ∈ zip? id name? → Lexeme Spec.Tid s name

theorem unnamed : Named none none := ⟨rfl, by simp [zip?]⟩

/-- A declaration that stands for several is a sequence of declarations. -/
theorem several {J : IdCtxt} {s : List String} {ds : List (Decl × IdCtxt)} {G : List String → List (Decl × IdCtxt) → Prop}
    (rule : ∀ {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl} {bs bs_1 : List String},
      I_1s.length = decl_1s.length → G bs ((List.zip I_1s decl_1s).map fun (c, d) => (d, c)) → I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (c, d) => (d, c)) →
      Spec.Tdecldots_ I J (bs ++ bs_1)
        (((List.zip I_1s decl_1s).map fun (c, d) => (d, c)) ++ ((List.zip I_2s decl_2s).map fun (c, d) => (d, c))))
    (h : G s ds) : Spec.Tdecldots_ I J s ds := by
  have all := rule (I_1s := ds.map (·.2)) (decl_1s := ds.map (·.1)) (I_2s := []) (decl_2s := []) (bs_1 := []) (by simp)
    ((in_pairs ds).symm ▸ h) rfl .mk
  simpa [in_pairs] using all

/-- An export, and what it exports after it. -/
theorem after_its_export {J : IdCtxt} {word : String} {x n id dots : List String} {xx : ExternIdx} {name : Name}
    {ds : List (Decl × IdCtxt)} (hx : Spec.Texternidx_ I (["(", word] ++ x ++ [")"]) xx) (hn : Lexeme Spec.Tname n name)
    (h : Spec.Tdecldots_ I J (["(", word] ++ id ++ dots ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "export"] ++ n ++ ["(", word] ++ x ++ [")", ")", "(", word] ++ id ++ dots ++ [")"])
      ((.EXPORT name xx, nothing) :: ds) := by
  have same : J ++ (Decl.EXPORT name xx, nothing).2 = J := by
    show ({ .. } : IdCtxt) = J
    simp [nothing, Spec.concat_idctxt]
  have all := one_declaration (J := J) (d := (.EXPORT name xx, nothing)) (.export_ (v := (.EXPORT _ _, _)) (.mk hn hx))
    (same.symm ▸ h)
  simpa using all

section
variable {J : IdCtxt} {id : Option (List String)} {name? : Option Name} {n x dots : List String} {name : Name} {i : Idx}
  {ds : List (Decl × IdCtxt)}

/-- spec 016 FR2 (`wasm-inline-declarations`): an export in a function stands for an export of the function by its index, which is how
many functions there are before it, and then the function without that export. It can have more of them. -/
theorem functions_can_be_exported (hid : Named id name?) (hn : Lexeme Spec.Tname n name) (hd : Spec.Texportfuncdots_ I dots)
    (hx : Lexeme Spec.Tu32 x i) (hi : i.toNat = J.FUNCS.length)
    (h : Spec.Tdecldots_ I J (["(", "func"] ++ id.getD [] ++ dots ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "func"] ++ id.getD [] ++ ["(", "export"] ++ n ++ [")"] ++ dots ++ [")"])
      ((.EXPORT name (.FUNC i), nothing) :: ds) :=
  several .decldots_6 (.abbrev_func hid.1 hid.2 hn hd hi hx (after_its_export (.FUNC (.mk (.u32 hx))) hn h))

/-- spec 016 FR2 (`wasm-inline-declarations`): the same for tables. -/
theorem tables_can_be_exported (hid : Named id name?) (hn : Lexeme Spec.Tname n name) (hd : Spec.Texporttabledots_ I dots)
    (hx : Lexeme Spec.Tu32 x i) (hi : i.toNat = J.TABLES.length)
    (h : Spec.Tdecldots_ I J (["(", "table"] ++ id.getD [] ++ dots ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "table"] ++ id.getD [] ++ ["(", "export"] ++ n ++ [")"] ++ dots ++ [")"])
      ((.EXPORT name (.TABLE i), nothing) :: ds) :=
  several .decldots_5 (.abbrev_table hid.1 hid.2 hn hd hi hx (after_its_export (.TABLE (.mk (.u32 hx))) hn h))

/-- spec 016 FR2 (`wasm-inline-declarations`): the same for memories. -/
theorem memories_can_be_exported (hid : Named id name?) (hn : Lexeme Spec.Tname n name) (hd : Spec.Texportmemdots_ I dots)
    (hx : Lexeme Spec.Tu32 x i) (hi : i.toNat = J.MEMS.length)
    (h : Spec.Tdecldots_ I J (["(", "memory"] ++ id.getD [] ++ dots ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "memory"] ++ id.getD [] ++ ["(", "export"] ++ n ++ [")"] ++ dots ++ [")"])
      ((.EXPORT name (.MEM i), nothing) :: ds) :=
  several .decldots_4 (.abbrev_memory hid.1 hid.2 hn hd hi hx (after_its_export (.MEM (.mk (.u32 hx))) hn h))

/-- spec 016 FR2 (`wasm-inline-declarations`): the same for globals. -/
theorem globals_can_be_exported (hid : Named id name?) (hn : Lexeme Spec.Tname n name) (hd : Spec.Texportglobaldots_ I dots)
    (hx : Lexeme Spec.Tu32 x i) (hi : i.toNat = J.GLOBALS.length)
    (h : Spec.Tdecldots_ I J (["(", "global"] ++ id.getD [] ++ dots ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "global"] ++ id.getD [] ++ ["(", "export"] ++ n ++ [")"] ++ dots ++ [")"])
      ((.EXPORT name (.GLOBAL i), nothing) :: ds) :=
  several .decldots_3 (.abbrev_global hid.1 hid.2 hn hd hi hx (after_its_export (.GLOBAL (.mk (.u32 hx))) hn h))

/-- spec 016 FR2 (`wasm-inline-declarations`): the same for tags. -/
theorem tags_can_be_exported (hid : Named id name?) (hn : Lexeme Spec.Tname n name) (hd : Spec.Texporttagdots_ I dots)
    (hx : Lexeme Spec.Tu32 x i) (hi : i.toNat = J.TAGS.length)
    (h : Spec.Tdecldots_ I J (["(", "tag"] ++ id.getD [] ++ dots ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "tag"] ++ id.getD [] ++ ["(", "export"] ++ n ++ [")"] ++ dots ++ [")"])
      ((.EXPORT name (.TAG i), nothing) :: ds) :=
  several .decldots_2 (.abbrev_tag hid.1 hid.2 hn hd hi hx (after_its_export (.TAG (.mk (.u32 hx))) hn h))

/-- The instruction for an offset in a memory or a table with addresses of this type. -/
def constant : AddrType → String
  | .I32 => "i32.const"
  | .I64 => "i64.const"

/-- spec 016 FR2 (`wasm-inline-declarations`): data in a memory stand for a memory of as many pages as they need, and then a segment for
it at the offset 0, by its index. -/
theorem memories_can_have_data {type size s : List String} {at_ : AddrType} {pages : U64} {bytes : List Byte} (hid : Named id name?)
    (ht : Spec.Taddrtype type at_) (hs : Spec.Tdatastring s bytes) (hx : Lexeme Spec.Tu32 x i) (hi : i.toNat = J.MEMS.length)
    (hsize : Lexeme Spec.Tu64 size pages) (hp : (pages.toNat : Int) = Spec.ceilz ((bytes.length : Rat) / 65536))
    (h : Spec.Tdecldots_ I J (["(", "memory"] ++ id.getD [] ++ type ++ size ++ size ++ [")", "(", "data", "(", "memory"] ++ x ++
      [")", "(", constant at_, "0", ")"] ++ s ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "memory"] ++ id.getD [] ++ type ++ ["(", "data"] ++ s ++ [")", ")"]) ds := by
  have hp : (pages.toNat : Int) = Spec.ceilz ((bytes.length : Rat) / ((64 * Spec.Ki : Nat) : Rat)) := by
    rw [hp]; rfl
  cases at_ with
  | I32 => exact several .decldots_7 (.abbrev_memory hid.1 hid.2 ht hs hi rfl (by decide) hp hsize hx h)
  | I64 => exact several .decldots_7 (.abbrev_memory_2 hid.1 hid.2 ht hs hi rfl (by decide) hp hsize hx h)

/-- spec 016 FR2 (`wasm-inline-declarations`): elements in a table stand for a table of as many, and then a segment for it at the offset 0,
by its index. These are expressions, of the type that the table has. -/
theorem tables_can_have_elements {type size r s : List String} {at_ : AddrType} {number : U64} {rt : RefType} {es : List Expr}
    (hid : Named id name?) (ht : Spec.Taddrtype type at_) (hr : Spec.Treftype_ I r rt) (hs : Spec.Tlist (Spec.Telemexpr_ I) s es)
    (hx : Lexeme Spec.Tu32 x i) (hi : i.toNat = J.TABLES.length) (hsize : Lexeme Spec.Tu64 size number)
    (hnumber : number.toNat = es.length)
    (h : Spec.Tdecldots_ I J (["(", "table"] ++ id.getD [] ++ type ++ size ++ size ++ r ++ [")", "(", "elem", "(", "table"] ++ x ++
      [")", "(", constant at_, "0", ")"] ++ r ++ s ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "table"] ++ id.getD [] ++ type ++ r ++ ["(", "elem"] ++ s ++ [")", ")"]) ds := by
  cases at_ with
  | I32 => exact several .decldots_8 (.abbrev_table hid.1 hid.2 ht hr hs hi rfl hnumber hsize hx h)
  | I64 => exact several .decldots_8 (.abbrev_table_2 hid.1 hid.2 ht hr hs hi rfl hnumber hsize hx h)

/-- spec 016 FR2 (`wasm-inline-declarations`): the elements can be functions too, at least one, and have the type of the table. -/
theorem tables_can_have_functions {type size r : List String} {at_ : AddrType} {number : U64} {rt : RefType} {ys : List Idx}
    {ss : List (List String)} (hid : Named id name?) (ht : Spec.Taddrtype type at_) (hr : Spec.Treftype_ I r rt) (some : ys ≠ [])
    (long : ys.length = ss.length) (hs : ∀ y s, (y, s) ∈ List.zip ys ss → Spec.Tfuncidx_ I s y) (hx : Lexeme Spec.Tu32 x i)
    (hi : i.toNat = J.TABLES.length) (hsize : Lexeme Spec.Tu64 size number) (hnumber : number.toNat = ys.length)
    (h : Spec.Tdecldots_ I J (["(", "table"] ++ id.getD [] ++ type ++ size ++ size ++ r ++ [")", "(", "elem", "(", "table"] ++ x ++
      [")", "(", constant at_, "0", ")"] ++ r ++ (ss.map fun s => ["(", "ref.func"] ++ s ++ [")"]).flatten ++ [")"]) ds) :
    Spec.Tdecldots_ I J (["(", "table"] ++ id.getD [] ++ type ++ r ++ ["(", "elem"] ++ ss.flatten ++ [")", ")"]) ds := by
  cases at_ with
  | I32 => exact several .decldots_8 (.abbrev_table_3 hid.1 hid.2 ht hr some long hs hi rfl hnumber hsize hx h)
  | I64 => exact several .decldots_8 (.abbrev_table_4 hid.1 hid.2 ht hr some long hs hi rfl hnumber hsize hx h)

end

/-- spec 016 FR2 (`wasm-inline-declarations`): `(memory (export "a") 1 1)` is an export and a memory. -/
theorem exports_can_be_inline :
    Spec.Tdecldots_ I nothing ["(", "memory", "(", "export", "\"a\"", ")", "1", "1", ")"] [export_ 0, memory none] :=
  memories_can_be_exported (id := none) (n := ["\"a\""]) (dots := ["1", "1"]) (x := ["0"]) unnamed name_is_read
    (.memtype (bss := []) (by simp) limits_are_read) index_is_read rfl (one_declaration (rest := []) memory_is_read .mk)

/-- The instruction for the offset 0. -/
def zero : Instr := .CONST .I32 (0 : BitVec 32)

/-- An instruction in brackets, and a sequence of it alone. -/
theorem folded {s : List String} {instr : Instr} (h : Spec.Tplaininstr_ I s instr) :
    Spec.Tfoldedinstr_ I (["("] ++ s ++ [")"]) [instr] := by
  have alone : Spec.Tinstrs_ I s [instr] := by simpa using Spec.Tinstrs_.instrs_2 (.plaininstr h) no_instructions
  simpa using Spec.Tfoldedinstr_.abbrev_plaininstr (bs_1 := []) h no_instructions (by simpa using alone)

theorem folded_alone {s : List String} {instrs : List Instr} (h : Spec.Tfoldedinstr_ I s instrs) : Spec.Tinstrs_ I s instrs := by
  simpa using Spec.Tinstrs_.instrs h no_instructions

theorem offset_is_read : Spec.Toffsetexpr_ I ["(", "i32.const", "0", ")"] [zero] := by
  have h : Spec.Tfoldedinstr_ I ["(", "i32.const", "0", ")"] [zero] :=
    folded (s := ["i32.const", "0"]) (.CONST_I32 (bs := ["0"]) (.token (by decide) (.mk (.uN (.num (.digit .mk) (by decide) rfl)))))
  exact .abbrev_foldedinstr h (.mk (bs := ["(", "i32.const", "0", ")"]) (.mk (folded_alone h)))

/-- The segment with the byte of `a` for the memory with the index 0, at the offset 0. -/
def segment : Decl × IdCtxt := (.DATA [0x61] (.ACTIVE 0 [zero]), { nothing with DATAS := [none] })

theorem bytes_are_read : Spec.Tdatastring ["\"a\""] [0x61] :=
  .mk (bss := [[0x61]]) (bss_1 := [["\"a\""]]) rfl (by
    intro bytes bs h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .token (by decide) string_is_read)

theorem segment_is_read :
    Spec.Tdecl_ I ["(", "data", "(", "memory", "0", ")", "(", "i32.const", "0", ")", "\"a\"", ")"] segment :=
  .data (v := (.DATA _ _, _)) (.DATA_ACTIVE (id? := none) (bs_1? := none) (bs_2 := ["(", "memory", "0", ")"])
    (bs_3 := ["(", "i32.const", "0", ")"]) (bs_4 := ["\"a\""]) rfl (by simp [zip?]) (.mk (bs := ["0"]) (.mk (zero_is_read _)))
    offset_is_read bytes_are_read)

/-- spec 016 FR2 (`wasm-inline-declarations`): `(memory (data "a"))` is a memory of one page and a segment for it. That one byte needs
one page is what the document says of rounding up, which is not defined here yet. -/
theorem data_can_be_inline (h : Spec.ceilz (1 / 65536) = 1) :
    Spec.Tdecldots_ I nothing ["(", "memory", "(", "data", "\"a\"", ")", ")"] [memory none, segment] := by
  have both : Spec.Tdecldots_ I nothing (["(", "memory", "1", "1", ")"] ++
      (["(", "data", "(", "memory", "0", ")", "(", "i32.const", "0", ")", "\"a\"", ")"] ++ [])) [memory none, segment] :=
    one_declaration memory_is_read (one_declaration segment_is_read .mk)
  have pages : ((1 : U64).toNat : Int) = Spec.ceilz ((([0x61] : List Byte).length : Rat) / ((64 * Spec.Ki : Nat) : Rat)) := by
    have e : (([0x61] : List Byte).length : Rat) / ((64 * Spec.Ki : Nat) : Rat) = 1 / 65536 := by decide +kernel
    rw [e, h]
    rfl
  have inline : Spec.Tdatamem_ I nothing ["(", "memory", "(", "data", "\"a\"", ")", ")"] [memory none, segment] :=
    .abbrev_memory (x := 0) (bs_1? := none) (name? := none) (bs_2 := []) (bs_3 := ["\"a\""]) (bs_5 := ["1"]) (bs_6 := ["0"]) rfl
      (by simp [zip?]) (.abbrev .I32) bytes_are_read rfl rfl (by decide) pages one_is_read index_is_read both
  exact Spec.Tdecldots_.decldots_7 (I_1s := [(memory none).2, segment.2]) (decl_1s := [(memory none).1, segment.1]) (I_2s := [])
    (decl_2s := []) (bs_1 := []) rfl inline rfl .mk

/-- The type of a table for any function. -/
def anyFunction : RefType := .REF (some .NULL) .FUNC

theorem funcref_is_read : Spec.Treftype_ I ["funcref"] anyFunction :=
  .abbrev_funcref (.mk (null? := some .NULL) (bs? := some ["null"]) (bs_1 := ["func"]) rfl (by
    intro _ _ h
    simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .mk) (.absheaptype .FUNC))

/-- A table of one element, and the segment for it with the function 0. -/
def table : Decl × IdCtxt :=
  (.TABLE (.mk .I32 (.mk 1 (some 1)) anyFunction) [.REF_NULL .FUNC], { nothing with TABLES := [none] })

def elements (id? : Option Name) : Decl × IdCtxt :=
  (.ELEM anyFunction [[.REF_FUNC 0]] (.ACTIVE 0 [zero]), { nothing with ELEMS := [id?] })

theorem table_is_read : Spec.Tdecl_ I ["(", "table", "1", "1", "funcref", ")"] table := by
  have type : Spec.Ttabletype_ I ["1", "1", "funcref"] (.mk .I32 (.mk 1 (some 1)) anyFunction) :=
    .mk (bs := []) (bs_1 := ["1", "1"]) (.abbrev .I32) (.u64_2 (bs := ["1"]) (bs_1 := ["1"]) one_is_read one_is_read) funcref_is_read
  have null : Spec.Texpr_ I ["(", "ref.null", "func", ")"] [.REF_NULL .FUNC] :=
    .mk (folded_alone (folded (s := ["ref.null", "func"]) (.REF_NULL (bs := ["func"]) (.absheaptype .FUNC))))
  exact .table (v := (.TABLE _ _, _)) (.abbrev_table (bs? := none) (name? := none) (bs_1 := ["1", "1", "funcref"]) (bs_3 := ["func"])
    rfl (by simp [zip?]) type rfl (.absheaptype .FUNC)
    (.mk (id? := none) (bs? := none) (bs_1 := ["1", "1", "funcref"]) rfl (by simp [zip?]) type null (by simp)))

/-- spec 016 FR2 (`wasm-omitted-initializer`): every table that the grammar derives has an initializer with an instruction in it, also where the text leaves it out. -/
theorem every_table_has_an_initializer {us : List String} {v : Table × IdCtxt} (g : Spec.Ttable_ I us v) : v.1.expr ≠ [] := by
  induction g with
  | mk _ _ _ _ some_ => exact some_
  | abbrev_table _ _ _ _ _ _ ih => exact ih

/-- A list with one element, a reference to the function 0. -/
theorem one_function : Spec.Tlist (Spec.Telemexpr_ I) ["(", "ref.func", "0", ")"] [[.REF_FUNC 0]] := by
  have item : Spec.Telemexpr_ I ["(", "ref.func", "0", ")"] [.REF_FUNC 0] := by
    have h : Spec.Tfoldedinstr_ I ["(", "ref.func", "0", ")"] [.REF_FUNC 0] :=
      folded (s := ["ref.func", "0"]) (.REF_FUNC (bs := ["0"]) (.mk (zero_is_read _)))
    exact .abbrev_foldedinstr h (.mk (bs := ["(", "ref.func", "0", ")"]) (.mk (folded_alone h)))
  exact Spec.Tlist.mk (el := Expr) (els := [[.REF_FUNC 0]]) (bss := [["(", "ref.func", "0", ")"]]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro _ _ ⟨rfl, rfl⟩
    exact item) (by decide)

theorem function_is_read : Spec.Telemlist_ I ["func", "0"] (.REF none .FUNC, [[.REF_FUNC 0]]) := by
  have type : Spec.Treftype_ I ["(", "ref", "func", ")"] (.REF none .FUNC) :=
    .mk (null? := none) (bs? := none) (bs_1 := ["func"]) rfl (by simp [zip?]) (.absheaptype .FUNC)
  refine .abbrev_func (xs := [0]) (bss := [["0"]]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro _ _ ⟨rfl, rfl⟩
    exact .mk (zero_is_read _)) (.mk (bs := ["(", "ref", "func", ")"]) type ?_)
  exact one_function

/-- spec 016 FR2 (`wasm-inline-declarations`): `(table funcref (elem 0))` is a table of one element and a segment of `funcref` for it. -/
theorem elements_can_be_inline :
    Spec.Tdecldots_ I nothing ["(", "table", "funcref", "(", "elem", "0", ")", ")"] [table, elements none] := by
  have segment : Spec.Tdecl_ I ["(", "elem", "(", "table", "0", ")", "(", "i32.const", "0", ")", "funcref", "(", "ref.func", "0", ")", ")"] (elements none) :=
    .elem (v := (.ELEM _ _ _, _)) (.ELEM_ACTIVE (id? := none) (bs? := none) (bs_1 := ["(", "table", "0", ")"])
      (bs_2 := ["(", "i32.const", "0", ")"]) (bs_3 := ["funcref", "(", "ref.func", "0", ")"]) rfl (by simp [zip?]) (.mk (bs := ["0"]) (.mk (zero_is_read _)))
      offset_is_read (.mk (bs := ["funcref"]) funcref_is_read one_function))
  have both : Spec.Tdecldots_ I nothing (["(", "table", "1", "1", "funcref", ")"] ++
      (["(", "elem", "(", "table", "0", ")", "(", "i32.const", "0", ")", "funcref", "(", "ref.func", "0", ")", ")"] ++ [])) [table, elements none] :=
    one_declaration table_is_read (one_declaration segment .mk)
  have inline : Spec.Telemtable_ I nothing ["(", "table", "funcref", "(", "elem", "0", ")", ")"] [table, elements none] :=
    .abbrev_table_3 (x := 0) (n := 1) (ys := [0]) (bs? := none) (name? := none) (bs_1 := []) (bs_2 := ["funcref"]) (bs_3s := [["0"]])
      (bs_5 := ["1"]) (bs_6 := ["0"]) rfl (by simp [zip?]) (.abbrev .I32) funcref_is_read (by simp) rfl (by
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        rintro _ _ ⟨rfl, rfl⟩
        exact .mk (zero_is_read _)) rfl rfl rfl one_is_read index_is_read both
  exact Spec.Tdecldots_.decldots_8 (I_1s := [table.2, (elements none).2]) (decl_1s := [table.1, (elements none).1]) (I_2s := [])
    (decl_2s := []) (bs_1 := []) rfl inline rfl .mk

/-- The export of the table with the index `x`. -/
def exportOfTable (x : Idx) : Decl × IdCtxt := (.EXPORT ['a'] (.TABLE x), nothing)

/-- spec 016 FR2 (`wasm-inline-declarations`): a table can have an export and elements: `(table (export "a") funcref (elem 0))`. -/
theorem exports_and_elements :
    Spec.Tdecldots_ I nothing ["(", "table", "(", "export", "\"a\"", ")", "funcref", "(", "elem", "0", ")", ")"]
      [exportOfTable 0, table, elements none] :=
  tables_can_be_exported (id := none) (n := ["\"a\""]) (dots := ["funcref", "(", "elem", "0", ")"]) (x := ["0"]) unnamed name_is_read
    (.funcidx (bss := []) (bs_1? := none) (addrtype? := none) (bs_2 := ["funcref"]) (bs_3s := [["0"]]) (funcidxs := [0]) (by simp) rfl
      (by simp [zip?]) funcref_is_read (by simp) rfl (by
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        rintro _ _ ⟨rfl, rfl⟩
        exact .mk (zero_is_read _))) index_is_read rfl elements_can_be_inline

/-- The name `x`, as `$x`. -/
theorem x_is_read : Lexeme Spec.Tid ["$x"] ['x'] :=
  .token (by decide) (.idchar (cs := ['x']) (bss := [['x']]) (by simp) rfl (by
    intro c bs h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .mk_3 (by decide) (by decide)))

/-- spec 016 FR2 (`wasm-inline-declarations`): what follows the export in a function is read with the names of its parameters:
`(param $x i32) local.get $x`. -/
theorem bodies_know_their_parameters (type : I.TYPEDEFS[0]? = some (some (.DEF (.REC [.SUB (some .FINAL) [] (.FUNC [.I32] [])]) 0))) :
    Spec.Texportfuncdots_ I ["(", "param", "$x", "i32", ")", "local.get", "$x"] := by
  have one {α β : Type} {a : α} {b : β} {P : α → β → Prop} (h : P a b) : ∀ x y, (x, y) ∈ zip? (some a) (some b) → P x y := by
    intro x y h'
    simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact h
  have param : Spec.Tparam_.many I ["(", "param", "$x", "i32", ")"] [(.I32, some ['x'])] :=
    .cons (rest := []) (.mk (id? := some ['x']) (bs? := some ["$x"]) (bs_1 := ["i32"]) rfl
      (one (P := fun name bs => Lexeme Spec.Tid bs name) x_is_read) (.numtype (nt := .I32) .I32)) .nil
  have use : Spec.Ttypeuse_ I ["(", "param", "$x", "i32", ")"] (0, { nothing with LOCALS := [some ['x']] }) :=
    .abbrev_param (id?s := [some ['x']]) (t_1s := [.I32]) (t_2s := []) (x := 0) (bs := ["(", "param", "$x", "i32", ")"]) (bs_1 := [])
      (bs_2 := ["0"]) rfl param .nil type (by intro i hi; exact absurd hi (by simp)) (.mk (zero_is_read _))
      (.result_2 (id?s := [some ['x']]) (t_1s := [.I32]) (t_2s := []) (bs := ["0"]) (bs_1 := ["(", "param", "$x", "i32", ")"]) (bs_2 := [])
        (.mk (zero_is_read _)) rfl param .nil type rfl rfl)
  have body : Spec.Texpr_ { I with LOCALS := [some ['x']] } ["local.get", "$x"] [.LOCAL_GET 0] :=
    .mk (.instrs_2 (bs := ["local.get", "$x"]) (.plaininstr (.LOCAL_GET (bs := ["$x"]) (.mk (.id x_is_read rfl)))) no_instructions)
  exact .expr (bss := []) (bs_1 := ["(", "param", "$x", "i32", ")"]) (bs_2 := []) (by simp) use .nil body

/-- The module that `(memory (export "a") 1 1)` is alone. -/
def oneMemory : Module :=
  .MODULE [] [] [] [] [.MEMORY (.PAGE .I32 (.mk 1 (some 1)) none)] [] [] [] [] none [.EXPORT ['a'] (.MEM 0)]

/-- spec 016 FR2 (`wasm-inline-declarations`): a module can have declarations that stand for several, with brackets around it or without. -/
theorem modules_can_have_inline_declarations :
    Spec.Tmodule ["(", "module", "(", "memory", "(", "export", "\"a\"", ")", "1", "1", ")", ")"] oneMemory ∧
      Spec.Tmodule ["(", "memory", "(", "export", "\"a\"", ")", "1", "1", ")"] oneMemory := by
  have ordered : Spec.ordered [(export_ 0).1, (memory none).1] = true := (imports_come_first _).trans rfl
  have whole : Spec.Tmodule (["(", "module"] ++ [] ++ ["(", "memory", "(", "export", "\"a\"", ")", "1", "1", ")"] ++ [")"]) oneMemory :=
    .mk (bs? := none) (name? := none) (start? := none) (Is := [nothing, (memory none).2]) (decls := [(export_ 0).1, (memory none).1]) rfl
      (by simp [zip?]) rfl exports_can_be_inline rfl
      (.mk (fieldss := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ordered
  exact ⟨whole, .abbrev_decldots (I := nothing) exports_can_be_inline whole⟩

/-- spec 016 FR2 (`wasm-named-elements`): a segment without the word `func` can have a name too: `(elem $e (i32.const 0) 0)`. -/
theorem short_segments_can_have_names {s : List String} {name : Name} (hs : Lexeme Spec.Tid s name) :
    Spec.Telem_ I (["(", "elem"] ++ s ++ ["(", "i32.const", "0", ")"] ++ ["0"] ++ [")"])
      (.ELEM (.REF none .FUNC) [[.REF_FUNC 0]] (.ACTIVE 0 [zero]), { nothing with ELEMS := [some name] }) := by
  have named {α β : Type} {a : α} {b : β} {P : α → β → Prop} (h : P a b) : ∀ x y, (x, y) ∈ zip? (some a) (some b) → P x y := by
    intro x y h'
    simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact h
  have long := Spec.Telem_.ELEM_ACTIVE (I := I) (id? := some name) (bs? := some s) (bs_1 := []) (bs_3 := ["func", "0"]) rfl
    (named (P := fun name bs => Lexeme Spec.Tid bs name) hs) (.abbrev (.mk (bs := ["0"]) (.mk (zero_is_read _)))) offset_is_read
    function_is_read
  refine .abbrev_elem (bs? := some s) (name? := some name) (bs_2 := ["0"]) (funcidxs := [0]) rfl
    (named (P := fun bs name => Lexeme Spec.Tid bs name) hs) offset_is_read (.mk (els := [0]) (bss := [["0"]]) rfl (by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rintro _ _ ⟨rfl, rfl⟩
      exact .mk (zero_is_read _)) (by decide)) ?_
  simpa [nothing, Spec.concat_idctxt] using long

/-! ## Atomic instructions without a memory -/

/-- "As an abbreviation, the memory index can be omitted in all memory instructions, defaulting to `0`" (`text/instructions.rst`), and the atomic ones of the proposal for threads are such instructions: its tests have `(i32.atomic.load (local.get $addr))`.
So each of these words alone is the instruction on memory 0, aligned to its width. -/
def AtomicsWithoutAMemory (I : IdCtxt) : Prop :=
  Spec.Tplaininstr_ I ["i32.atomic.load"] (.ATOMIC_LOAD .I32 none 0 ⟨2, 0⟩) ∧ Spec.Tplaininstr_ I ["memory.atomic.notify"] (.MEMORY_NOTIFY 0 ⟨2, 0⟩) ∧ Spec.Tplaininstr_ I ["i64.atomic.rmw.cmpxchg", "offset=8"] (.ATOMIC_CMPXCHG .I64 none 0 ⟨3, 8⟩)

theorem eight_is_read : Lexeme Spec.Toffset ["offset=8"] (8 : U64) := .token (by decide) (by
  have := Spec.Toffset.u64 (m := (8 : U64)) (bs := ['8']) (.mk (.num (.digit .mk_9) (by decide) rfl))
  simpa using this)

/-- Without an offset and an alignment: the alignment is the width of the access, which is `2 ^ n` bytes. -/
theorem nothing_is_read {n : Nat} (small : n < 2 ^ 32) {m : U64} {us : List String} (offset : Lexeme Spec.Toffset us m) : Spec.Tmemarg_ (2 ^ n) us ⟨BitVec.ofNat 32 n, m⟩ := by
  have := Spec.Tmemarg_.mk offset (.nothing (.mk (N := 2 ^ n) (c := BitVec.ofNat 32 n) rfl (by simp [uN.mk?, small])))
  simpa using this

/-- spec 016 FR2: the grammar derives the three. -/
theorem atomics_without_a_memory (I : IdCtxt) : AtomicsWithoutAMemory I := by
  have zero : Spec.Tmemidx_ I ["0"] 0 := .mk (zero_is_read _)
  have four := nothing_is_read (n := 2) (by decide) (.nothing .mk)
  have eight := nothing_is_read (n := 3) (by decide) eight_is_read
  exact ⟨.abbrev_i32_atomic_load (bs := []) four (.ATOMIC_LOAD_I32 (bs := ["0"]) (bs_1 := []) zero four), .abbrev_memory_atomic_notify (bs := []) four (.MEMORY_NOTIFY (bs := ["0"]) (bs_1 := []) zero four),
    .abbrev_i64_atomic_rmw_cmpxchg eight (.ATOMIC_CMPXCHG_I64 (bs := ["0"]) zero eight)⟩

/-! ## Imports of several things -/

/-- An imported global of the type `i32`, without a name. -/
def global32 (module_ name : Name) : Decl × IdCtxt := (.IMPORT module_ name (.GLOBAL (.mk none .I32)), { nothing with GLOBALS := [none] })

/-- What the proposal for compact imports says of `(import "m" (item "a" (global i32)) (item "b" (global i32)))`: "Multiple imports with the same name `nm_1` may be declared together", so these are the two imports `"m" "a"` and `"m" "b"`, in
this order (`document/core/text/modules.rst`, Imports, `Timports_/abbrev-compact1`). -/
def TwoItemsAreTwoImports (I J : IdCtxt) : Prop :=
  Spec.Tdecldots_ I J ["(", "import", "\"m\"", "(", "item", "\"a\"", "(", "global", "i32", ")", ")", "(", "item", "\"b\"", "(", "global", "i32", ")", ")", ")"] [global32 ['m'] ['a'], global32 ['m'] ['b']]

/-- And of `(import "m" (item "a") (item "b") (global i32))`: "Multiple imports with the same name `nm_1` and external type may also be declared together", so these are the same two (`Timports_/abbrev-compact2`). -/
def TwoNamesAreTwoImports (I J : IdCtxt) : Prop :=
  Spec.Tdecldots_ I J ["(", "import", "\"m\"", "(", "item", "\"a\"", ")", "(", "item", "\"b\"", ")", "(", "global", "i32", ")", ")"] [global32 ['m'] ['a'], global32 ['m'] ['b']]

theorem module_is_read : Lexeme Spec.Tname ["\"m\""] ['m'] := .token (by decide) (.mk (.mk (bss := [[0x6d]]) (bs_1s := ["m".toList]) rfl (by
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  rintro _ _ ⟨rfl, rfl⟩
  exact .stringchar (.char (char_is_read 'm') (by decide) (by decide) (by decide) (by decide))) (by decide)) (by decide))

theorem other_is_read : Lexeme Spec.Tname ["\"b\""] ['b'] := .token (by decide) (.mk (.mk (bss := [[0x62]]) (bs_1s := ["b".toList]) rfl (by
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  rintro _ _ ⟨rfl, rfl⟩
  exact .stringchar (.char (char_is_read 'b') (by decide) (by decide) (by decide) (by decide))) (by decide)) (by decide))

theorem global_is_read : Spec.Texterntype_ I ["(", "global", "i32", ")"] (.GLOBAL (.mk none .I32), { nothing with GLOBALS := [none] }) :=
  .GLOBAL (id? := none) (bs? := none) (bs_1 := ["i32"]) rfl (by simp [zip?]) (.valtype (.numtype (nt := .I32) .I32))

/-- The two imports, written one behind the other. -/
theorem two_imports {J : IdCtxt} : Spec.Tdecldots_ I J ["(", "import", "\"m\"", "\"a\"", "(", "global", "i32", ")", ")", "(", "import", "\"m\"", "\"b\"", "(", "global", "i32", ")", ")"] [global32 ['m'] ['a'], global32 ['m'] ['b']] :=
  one_declaration (s := ["(", "import", "\"m\"", "\"a\"", "(", "global", "i32", ")", ")"]) (.import_ (v := (.IMPORT ['m'] ['a'] _, _)) (.mk (bs := ["\"m\""]) (bs_1 := ["\"a\""]) module_is_read name_is_read global_is_read))
    (one_declaration (s := ["(", "import", "\"m\"", "\"b\"", "(", "global", "i32", ")", ")"]) (rest := []) (.import_ (v := (.IMPORT ['m'] ['b'] _, _)) (.mk (bs := ["\"m\""]) (bs_1 := ["\"b\""]) module_is_read other_is_read global_is_read)) .mk)

/-- spec 016 FR2: the grammar derives both, in every context. -/
theorem two_imports_as_one (I J : IdCtxt) : TwoItemsAreTwoImports I J ∧ TwoNamesAreTwoImports I J := by
  have names : ∀ nm_2 bs_1, (nm_2, bs_1) ∈ List.zip [['a'], ['b']] [["\"a\""], ["\"b\""]] → Lexeme Spec.Tname bs_1 nm_2 := by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact name_is_read
    · exact other_is_read
  constructor
  · refine several .decldots_9 ?_
    exact .abbrev_import (bs := ["\"m\""]) (bs_1s := [["\"a\""], ["\"b\""]]) (bs_2s := [["(", "global", "i32", ")"], ["(", "global", "i32", ")"]]) (vs := [_, _]) module_is_read rfl rfl rfl names (by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact global_is_read) two_imports
  · refine several .decldots_9 ?_
    exact .abbrev_import_2 (bs := ["\"m\""]) (bs_1s := [["\"a\""], ["\"b\""]]) (bs_2 := ["(", "global", "i32", ")"]) module_is_read rfl names global_is_read rfl two_imports

/-! ## The chapter on numerics -/

section
open Numbers
variable {P : Choices}

/-- spec 016 FR1 (`wasm-bit-reversal`): the bits of `$irev_` are those of the number from the last to the first. -/
theorem bits_are_reversed {N : Nat} (i c : iN N) : Spec.irev_ N i = some c ↔ Spec.ibits_ N c = (Spec.ibits_ N i).reverse := by
  have length : (Spec.ibits_ N i).length = N := highbits_length N _
  have all : (List.range N).mapM (fun (j : Nat) => (Int.toNat? (((N : Int) - (1 : Int)) - (j : Int))).bind fun n => (Spec.ibits_ N i)[n]?) =
      some (Spec.ibits_ N i).reverse := by
    rw [Document.lifted]
    refine ⟨by simp [length], fun j h h' => ?_⟩
    have small : j < N := by simpa using h
    simp only [List.getElem_range]
    rw [show ((N : Int) - 1) - (j : Int) = ((N - 1 - j : Nat) : Int) by omega]
    simp only [Int.toNat?, Option.bind_some, List.getElem_reverse, length]
    exact List.getElem?_eq_getElem _
  unfold Spec.irev_
  simp only [length, ite_true, Option.bind_eq_bind, all, Option.bind_some]
  exact inv_ibits_iff

/-- spec 016 FR1 (`wasm-q15-product`): -0.5 times -0.5 is 0.25 in these numbers of 16 bits, and the largest product does not fit. -/
theorem products_have_a_sign : Spec.iq15mulr_sat_ 16 .S 0xC000 0xC000 = some 0x2000 ∧ Spec.iq15mulr_sat_ 16 .S 0xC000 0x4000 = some 0xE000 ∧
    Spec.iq15mulr_sat_ 16 .S 0x8000 0x8000 = some 0x7FFF := by refine ⟨?_, ?_, ?_⟩ <;> compute

/-- spec 016 FR1 (`wasm-nan-order`): outside of the deterministic profile a NaN can have either sign, and more payloads than one after an operand
that is no canonical one. -/
theorem nans_are_several (h : P.ND = true) : ∃ out, Spec.nans_ P 32 [] = some out ∧ (∀ ok, .NEG (.NAN 4194304 ok) ∈ out) ∧
    ∃ out, Spec.nans_ P 32 [.POS (.NAN 1 (by decide +kernel))] = some out ∧ ∀ ok, .NEG (.NAN 4194305 ok) ∈ out := by
  obtain ⟨out, e, all⟩ := Nans.mem_nans (P := P) width_32 h []
  obtain ⟨out', e', all'⟩ := Nans.mem_nans (P := P) width_32 h [.POS (.NAN 1 (by decide +kernel))]
  exact ⟨out, e, fun ok => (all _).mpr ⟨_, ok, .inr rfl, .inl rfl⟩, out', e', fun ok => (all' _).mpr
    ⟨_, ok, .inr rfl, .inr ⟨by decide, _, List.mem_singleton.mpr rfl, by decide +kernel⟩⟩⟩

/-- The zeroes of a width, and 2 in 32 bits. -/
abbrev plus : fN 32 := .POS (.SUBNORM 0 (by decide +kernel))
abbrev minus : fN 32 := .NEG (.SUBNORM 0 (by decide +kernel))
abbrev two : fN 32 := .POS (.NORM 0 1 (by decide +kernel))

/-- spec 016 FR1 (`wasm-fma-cases`): zero times an infinity is a NaN in either order, whatever is added. -/
theorem zero_times_infinity (z : fN 32) (number : ¬Nans.IsNan z) : Spec.fma_ P 32 plus (.POS .INF) z = Spec.nans_ P 32 [] ∧
    Spec.fma_ P 32 (.POS .INF) plus z = Spec.nans_ P 32 [] := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | exact absurd trivial number | exact ⟨rfl, rfl⟩

/-- spec 016 FR1 (`wasm-fma-cases`): an infinite product stays infinite when a number is added, and so does a number to which an infinity is. -/
theorem products_can_be_infinite : Spec.fma_ P 32 two (.POS .INF) two = some [.POS .INF] ∧ Spec.fma_ P 32 (.NEG .INF) two two = some [.NEG .INF] ∧
    Spec.fma_ P 32 (.POS .INF) (.NEG .INF) two = some [.NEG .INF] ∧ Spec.fma_ P 32 two two (.NEG .INF) = some [.NEG .INF] := ⟨rfl, rfl, rfl, rfl⟩

/-- spec 016 FR1 (`wasm-fma-cases`): a product that is -0 stays so when -0 is added. -/
theorem zeroes_keep_their_sign : Spec.fma_ P 32 minus two minus = some [minus] ∧ Spec.fma_ P 32 two minus minus = some [minus] ∧
    Spec.fma_ P 32 plus two minus = some [plus] := by refine ⟨rfl, rfl, ?_⟩; compute

/-- spec 016 FR1 (`wasm-signed-truncation`): -2 is the number 2^32 - 2, and minus infinity is cut off at 2^31. -/
theorem truncated_numbers_have_a_sign : Spec.trunc__ 32 32 .S (.NEG (.NORM 0 1 (by decide +kernel))) = some (some 0xFFFFFFFE) ∧
    Spec.trunc_sat__ 32 32 .S (.NEG .INF : fN 32) = some (some 0x80000000) := by constructor <;> compute

/-- spec 016 FR1 (`wasm-nan-width`): a canonical NaN stays one when the width changes, and another one can become any. -/
theorem nans_keep_being_canonical : Spec.promote__ P 32 64 (.POS (.NAN 4194304 (by decide +kernel))) = Spec.nans_ P 64 [] ∧
    Spec.demote__ P 64 32 (.POS (.NAN 2251799813685248 (by decide +kernel))) = Spec.nans_ P 32 [] ∧
    Spec.promote__ P 32 64 (.POS (.NAN 2097152 (by decide +kernel))) = Spec.nans_ P 64 [.POS (.NAN 1 (by decide +kernel))] := by
  have canon : Spec.canon_ 32 = some 4194304 ∧ Spec.canon_ 64 = some 2251799813685248 := by constructor <;> compute
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Spec.promote__, Spec.demote__, canon.1, canon.2, Option.mem_some_iff, exists_eq_left']
  · rfl
  · rfl
  · rw [ite_eq_right (by decide), dite_eq_left]

/-- spec 016 FR1 (`wasm-relaxed-nan-sign`): the relaxed minimum can give the NaN that it got, with its sign. -/
theorem relaxed_nans_have_a_sign (h : P.ND = true) (R : P.R_fmin.i = 1) (n : Nat) (ok : FNMag.NAN_ok 32 n) :
    Spec.frelaxed_min_ P 32 (.NEG (.NAN n ok)) two = some [.NEG (.NAN n ok)] := by
  obtain ⟨out, e⟩ := nans_defined (P := P) width_32 [.NEG (.NAN n ok), two]
  have : Spec.fmin_ P 32 (.NEG (.NAN n ok)) two = some out := e
  simp only [Spec.frelaxed_min_, this, Option.bind_eq_bind, Option.bind_some, Spec.relaxed4, h, ite_true, R]
  rfl

/-- spec 016 FR1 (`wasm-relaxed-truncation`): of a NaN every number is a result where the choice is the second one, and the one of `trunc_sat` is
where it is the first one, as in the deterministic profile. -/
theorem relaxed_truncation (sx : Sx) (n : Nat) (ok : FNMag.NAN_ok 32 n) :
    (P.ND = true → P.R_trunc_s.i = 1 → P.R_trunc_u.i = 1 → ∃ out, Spec.relaxed_trunc__ P 32 32 sx (.POS (.NAN n ok)) = some out ∧ ∀ i : iN 32, i ∈ out) ∧
      (P.ND ≠ true ∨ P.R_trunc_s.i = 0 ∧ P.R_trunc_u.i = 0 → Spec.relaxed_trunc__ P 32 32 sx (.POS (.NAN n ok)) = some [0]) := by
  obtain ⟨us, hus, all⟩ := Nans.mapM_all (f := fun i => uN.mk? 32 i) (xs := List.range (2 ^ 32)) fun i hi =>
    ⟨BitVec.ofNat 32 i, uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt (List.mem_range.mp hi))⟩
  have whole (R : Relaxed2) (e : Spec.relaxed_trunc__ P 32 32 sx (.POS (.NAN n ok)) = Spec.relaxed2 P R [0] us) :
      (P.ND = true → R.i = 1 → ∃ out, Spec.relaxed_trunc__ P 32 32 sx (.POS (.NAN n ok)) = some out ∧ ∀ i : iN 32, i ∈ out) ∧
        (P.ND ≠ true ∨ R.i = 0 → Spec.relaxed_trunc__ P 32 32 sx (.POS (.NAN n ok)) = some [0]) := by
    rw [e]
    refine ⟨fun h one => ⟨us, by simp [Spec.relaxed2, h, one], fun i => (all i).mpr ⟨i.toNat, List.mem_range.mpr i.isLt, uN.mk?_eq_some.mpr rfl⟩⟩, ?_⟩
    rintro (h | zero)
    · simp [Spec.relaxed2, h]
    · by_cases h : P.ND = true <;> simp [Spec.relaxed2, h, zero]
  have no : ¬(Spec.rational 32 (.NAN n ok) = true) := by simp [Spec.rational]
  cases sx with
  | U =>
    have := whole P.R_trunc_u (by simp only [Spec.relaxed_trunc__, no, Option.bind_eq_bind, hus, Option.bind_some]; rfl)
    exact ⟨fun h _ u => this.1 h u, fun h => this.2 (h.imp id And.right)⟩
  | S =>
    have := whole P.R_trunc_s (by simp only [Spec.relaxed_trunc__, no, Option.bind_eq_bind, hus, Option.bind_some]; rfl)
    exact ⟨fun h s _ => this.1 h s, fun h => this.2 (h.imp id And.left)⟩

/-- spec 016 FR1 (`wasm-bitmask-order`): the first lane is the lowest bit. -/
theorem first_lane_is_lowest : Spec.vbitmaskop_ ⟨.X .I8 ⟨16, by decide⟩ (by decide), by decide⟩ (BitVec.ofNat 128 0xFF) = some 1 ∧
    Spec.vbitmaskop_ ⟨.X .I64 ⟨2, by decide⟩ (by decide), by decide⟩ (BitVec.ofNat 128 (2 ^ 127)) = some 2 := by constructor <;> compute

/-- spec 016 FR1 (`wasm-narrow-second-vector`): the lanes of both vectors are there: eight times 1, and eight times 2. -/
theorem both_vectors_are_narrowed : Spec.vnarrowop__ (.X .I16 ⟨8, by decide⟩ (by decide)) (.X .I8 ⟨16, by decide⟩ (by decide)) .S
    (BitVec.ofNat 128 0x00010001000100010001000100010001) (BitVec.ofNat 128 0x00020002000200020002000200020002) =
    some (BitVec.ofNat 128 0x02020202020202020101010101010101) := by compute
end

/-! ## The binary format -/

/-- spec 016 FR2 (`wasm-functions-in-elements`): each function of a segment is an element of its own, in all four forms that have the indices of functions, whatever their number. As it was
written, the instructions for all of them were one expression, also where there are none. -/
theorem each_function_is_an_element {ys : List FuncIdx} {bs bs_1 bs_2 bs_3 : List Byte} {x : TableIdx} {e : Expr} (hy : Spec.Blist Spec.Bfuncidx bs ys)
    (hx : Spec.Btableidx bs_1 x) (he : Spec.Bexpr bs_2 e) (kind : bs_3 = [0x00]) :
    let functions := ys.map fun y => [Instr.REF_FUNC y]
    Spec.Belem ([0x00] ++ bs_2 ++ bs) (.ELEM (.REF none .FUNC) functions (.ACTIVE 0 e)) ∧ Spec.Belem ([0x01] ++ bs_3 ++ bs) (.ELEM (.REF none .FUNC) functions .PASSIVE) ∧
      Spec.Belem ([0x02] ++ bs_1 ++ bs_2 ++ bs_3 ++ bs) (.ELEM (.REF none .FUNC) functions (.ACTIVE x e)) ∧
      Spec.Belem ([0x03] ++ bs_3 ++ bs) (.ELEM (.REF none .FUNC) functions .DECLARE) := by
  subst kind
  have number : ∀ k : U32, k.toNat < 4 → Spec.Bu32 [UInt8.ofNat k.toNat] k := by
    intro k h
    have e : (UInt8.ofNat k.toNat).toNat = k.toNat := by simp; omega
    exact .mk (.byte .mk (by omega) (by omega) (by rw [e]; exact uN.mk?_eq_some.mpr rfl))
  have same : (ys.map fun y => [Instr.REF_FUNC y]).length = ys.length := by simp
  have each : ∀ e y, (e, y) ∈ List.zip (ys.map fun y => [Instr.REF_FUNC y]) ys → e = [Instr.REF_FUNC y] := by
    clear hy same
    intro e y h
    induction ys with
    | nil => cases h
    | cons y' ys ih =>
      rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · exact ih h
  exact ⟨.ELEM_REF_FUNC_ACTIVE_0 (number 0 (by decide)) he hy same each, .ELEM_PASSIVE (number 1 (by decide)) .mk hy same each,
    .ELEM_ACTIVE (number 2 (by decide)) hx he .mk hy same each, .ELEM_DECLARE (number 3 (by decide)) .mk hy same each⟩

end Wasm.Test.Corrections
