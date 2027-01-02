import Rust.Grammar.Laws
import Rust.Lexer.Tokens
import Unicode.Normalization.QuickCheckData

/-!
# Laws of the lexer (spec 073 FR6, FR20)
-/

namespace Rust.Lexer

open Grammar Grammar.Reference

theorem behind_eq {signs input rest : List Char} (h : behind signs input = some rest) : signs ++ rest = input := by
  induction signs generalizing input with
  | nil => simpa [behind] using h.symm
  | cons sign signs ih =>
    cases input with
    | nil => simp [behind] at h
    | cons c input =>
      simp only [behind] at h
      split at h
      · rename_i he
        simp [ih h, eq_of_beq he]
      · simp at h

theorem characters_keeps (edition : Edition) (unicode : Unicode.Database) : (characters edition unicode).Keeps := by
  refine ⟨?_, ?_⟩
  · intro signs input items rest h
    simp only [characters] at h
    split at h
    case isFalse => simp at h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨left, h1, rfl, rfl⟩ := h
    exact behind_eq h1
  · intro _ _ _ _ _ h
    simp [characters] at h

theorem pieces_keep {reads : Reads Char} (hr : reads.Keeps) (rule : Name → Expr Name) (may : Name → List Char → Bool) (bound : Nat) :
    ∀ (most : Nat) (done : List (List (Tree Name Char))) (input : List Char),
      (pieces reads rule may bound most done input).all.flatMap leaves ++ (pieces reads rule may bound most done input).left = done.reverse.flatMap leaves ++ input
  | 0, done, [] => by simp [pieces]
  | most + 1, done, [] => by simp [pieces]
  | 0, done, c :: input => by simp [pieces]
  | most + 1, done, c :: input => by
    have hk := run_keeps (bound := bound) hr (parse_keeps hr bound rule may bound) piece [] (c :: input)
    unfold pieces
    split
    · rename_i trees rest he
      rw [he] at hk
      rw [pieces_keep hr rule may bound]
      simp only [Match.Keeps] at hk
      simp [List.flatMap_append, hk]
    all_goals simp

/-- spec 073 FR6, FR20: **the tokens of a file are the file.** What its pieces were made from, whitespace and comments among them, and what is left where no token begins, are the characters that were
read: none is lost, and none is moved. -/
theorem tokens_are_the_file (edition : Edition) (isLibrary : Bool) (unicode : Unicode.Database) (may : Name → List Char → Bool) (bound most : Nat) (input : List Char) :
    (pieces (characters edition unicode) (fun n => ruleOf edition n isLibrary) may bound most [] input).all.flatMap leaves
      ++ (pieces (characters edition unicode) (fun n => ruleOf edition n isLibrary) may bound most [] input).left = input := by
  rw [pieces_keep (characters_keeps edition unicode)]
  rfl

/-- The numbers of the characters that the production for whitespace has. -/
def whitespace : List Nat := match rule .WHITESPACE with
  | .choice ways => ways.filterMap fun
    | .range first last => if first == last then some first.toNat else none
    | _ => none
  | _ => []

theorem whitespace_set : identifiers.classesTable.within (Unicode.Gen.isPatternWhiteSpaceOfClass.bits (Nat.beq · 1)) =
    whitespace.foldl (fun set c => set ||| 1 <<< c) 0 := by decide +kernel

theorem shapes_of_whitespace : identifiers.classesTable.isShaped = true ∧ identifiers.classesTable.half = 0x100000 ∧ identifiers.classesTable.size = 8192 ∧
    Unicode.Gen.isPatternWhiteSpaceOfClass.isShaped = true ∧ Unicode.Gen.isPatternWhiteSpaceOfClass.half = 4096 := by decide +kernel

theorem testBit_foldl (c : Nat) : ∀ (all : List Nat) (set : Nat), (all.foldl (fun set c => set ||| 1 <<< c) set).testBit c = (set.testBit c || all.contains c)
  | [], set => by simp
  | one :: rest, set => by
    rw [List.foldl_cons, testBit_foldl c rest, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, List.contains_cons]
    cases set.testBit c <;> simp [eq_comm, Bool.beq_eq_decide_eq]

/-- spec 073 FR6: "Whitespace is any non-empty string containing only characters that have the `Pattern_White_Space` Unicode property" (lex.whitespace.intro). The production has eleven characters, and of all
that Unicode has these are the ones with the property. -/
theorem whitespace_is_the_property (c : Nat) (hc : c < 0x200000) : whitespace.contains c = identifiers.isPatternWhiteSpace c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := shapes_of_whitespace
  have h := Unicode.Database.testBit_points h1 h2 h3 ⟨h4, h5⟩ (Nat.beq · 1) c
  rw [whitespace_set, testBit_foldl] at h
  simp only [Nat.zero_testBit, Bool.false_or, hc, decide_true, Bool.true_and] at h
  exact h

end Rust.Lexer
