import Unicode.Sets

/-!
# The core properties that are derived from others

`DerivedCoreProperties.txt` says in the header of each property what it is generated from. Here that is said of the tables, for
every code point of every version, by the short names of the values. `cargo xtask gen --check` holds the files to it, and all the
other derived properties as well. -/

namespace Unicode

/-- What a character has of the properties that are derived from its own other ones, and of those that they are derived from. -/
structure CoreProperties where
  generalCategory : GeneralCategory
  wordBreak : WordBreak
  isOtherMath : Bool
  isMath : Bool
  isOtherLowercase : Bool
  isLowercase : Bool
  isOtherUppercase : Bool
  isUppercase : Bool
  isCased : Bool
  isCaseIgnorable : Bool
  isOtherAlphabetic : Bool
  isAlphabetic : Bool
  isPatternSyntax : Bool
  isPatternWhiteSpace : Bool
  isOtherIdStart : Bool
  isIdStart : Bool
  isOtherIdContinue : Bool
  isIdContinue : Bool
  isOtherGraphemeExtend : Bool
  isGraphemeExtend : Bool
  isGraphemeBase : Bool

/-- What the headers say. -/
def CoreProperties.AreDerived (p : CoreProperties) : Prop :=
  let gc (values : List GeneralCategory) := values.contains p.generalCategory
  let letters := gc [.Lu, .Ll, .Lt, .Lm, .Lo, .Nl]
  let pattern := p.isPatternSyntax || p.isPatternWhiteSpace
  p.isMath = (gc [.Sm] || p.isOtherMath) ∧
  p.isLowercase = (gc [.Ll] || p.isOtherLowercase) ∧ p.isUppercase = (gc [.Lu] || p.isOtherUppercase) ∧
  -- D135 of the Unicode Standard, chapter 3.
  p.isCased = (p.isLowercase || p.isUppercase || gc [.Lt]) ∧
  -- D136.
  p.isCaseIgnorable = (gc [.Mn, .Me, .Cf, .Lm, .Sk] || [.MidLetter, .MidNumLet, .Single_Quote].contains p.wordBreak) ∧
  p.isAlphabetic = (p.isUppercase || p.isLowercase || gc [.Lt, .Lm, .Lo, .Nl] || p.isOtherAlphabetic) ∧
  p.isIdStart = ((letters || p.isOtherIdStart) && !pattern) ∧
  p.isIdContinue = ((p.isIdStart || gc [.Mn, .Mc, .Nd, .Pc] || p.isOtherIdContinue) && !pattern) ∧
  p.isGraphemeExtend = (gc [.Me, .Mn] || p.isOtherGraphemeExtend) ∧
  p.isGraphemeBase = !(gc [.Cc, .Cf, .Cs, .Co, .Cn, .Zl, .Zp] || p.isGraphemeExtend)

/-- What the characters of a class have. -/
def Class.core (k : Nat) : CoreProperties where
  generalCategory := generalCategory k
  wordBreak := wordBreak k
  isOtherMath := isOtherMath k
  isMath := isMath k
  isOtherLowercase := isOtherLowercase k
  isLowercase := isLowercase k
  isOtherUppercase := isOtherUppercase k
  isUppercase := isUppercase k
  isCased := isCased k
  isCaseIgnorable := isCaseIgnorable k
  isOtherAlphabetic := isOtherAlphabetic k
  isAlphabetic := isAlphabetic k
  isPatternSyntax := isPatternSyntax k
  isPatternWhiteSpace := isPatternWhiteSpace k
  isOtherIdStart := isOtherIdStart k
  isIdStart := isIdStart k
  isOtherIdContinue := isOtherIdContinue k
  isIdContinue := isIdContinue k
  isOtherGraphemeExtend := isOtherGraphemeExtend k
  isGraphemeExtend := isGraphemeExtend k
  isGraphemeBase := isGraphemeBase k

/-- What a code point has. -/
def Database.core (db : Database) (c : Nat) : CoreProperties := Class.core (db.classOf c)

instance (p : CoreProperties) : Decidable p.AreDerived := by unfold CoreProperties.AreDerived; infer_instance

/-- What is in a set and not in the other one. -/
def without (a b : Nat) : Nat := Nat.xor a (Nat.land a b)

theorem testBit_without (a b i : Nat) : (without a b).testBit i = (a.testBit i && !b.testBit i) := by
  show (a ^^^ (a &&& b)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

section Sets
open Gen

/-- The classes with a binary property. -/
def withOne (t : Table) : Nat := t.bits (Nat.beq · 1)
/-- The classes with one of these categories. -/
def withCategory (values : List GeneralCategory) : Nat := generalCategoryOfClass.bits fun v => values.contains (.ofNat v)
def withWordBreak (values : List WordBreak) : Nat := wordBreakOfClass.bits fun v => values.contains (.ofNat v)

theorem tables_are_shaped : ∀ t ∈ [generalCategoryOfClass, wordBreakOfClass, isOtherMathOfClass, isMathOfClass, isOtherLowercaseOfClass,
    isLowercaseOfClass, isOtherUppercaseOfClass, isUppercaseOfClass, isCasedOfClass, isCaseIgnorableOfClass, isOtherAlphabeticOfClass,
    isAlphabeticOfClass, isPatternSyntaxOfClass, isPatternWhiteSpaceOfClass, isOtherIdStartOfClass, isIdStartOfClass,
    isOtherIdContinueOfClass, isIdContinueOfClass, isOtherGraphemeExtendOfClass, isGraphemeExtendOfClass, isGraphemeBaseOfClass],
    t.isShaped = true ∧ t.half = 4096 := by
  decide +kernel

/-- `CoreProperties.AreDerived`, said of the sets. -/
theorem sets_are_derived :
    let letters := withCategory [.Lu, .Ll, .Lt, .Lm, .Lo, .Nl]
    let pattern := withOne isPatternSyntaxOfClass ||| withOne isPatternWhiteSpaceOfClass
    withOne isMathOfClass = withCategory [.Sm] ||| withOne isOtherMathOfClass ∧
    withOne isLowercaseOfClass = withCategory [.Ll] ||| withOne isOtherLowercaseOfClass ∧
    withOne isUppercaseOfClass = withCategory [.Lu] ||| withOne isOtherUppercaseOfClass ∧
    withOne isCasedOfClass = withOne isLowercaseOfClass ||| withOne isUppercaseOfClass ||| withCategory [.Lt] ∧
    withOne isCaseIgnorableOfClass =
      withCategory [.Mn, .Me, .Cf, .Lm, .Sk] ||| withWordBreak [.MidLetter, .MidNumLet, .Single_Quote] ∧
    withOne isAlphabeticOfClass = withOne isUppercaseOfClass ||| withOne isLowercaseOfClass ||| withCategory [.Lt, .Lm, .Lo, .Nl] |||
      withOne isOtherAlphabeticOfClass ∧
    withOne isIdStartOfClass = without (letters ||| withOne isOtherIdStartOfClass) pattern ∧
    withOne isIdContinueOfClass = without (withOne isIdStartOfClass ||| withCategory [.Mn, .Mc, .Nd, .Pc] |||
      withOne isOtherIdContinueOfClass) pattern ∧
    withOne isGraphemeExtendOfClass = withCategory [.Me, .Mn] ||| withOne isOtherGraphemeExtendOfClass ∧
    withOne isGraphemeBaseOfClass = without (2 ^ 8192 - 1) (withCategory [.Cc, .Cf, .Cs, .Co, .Cn, .Zl, .Zp] |||
      withOne isGraphemeExtendOfClass) := by
  decide +kernel

end Sets

theorem Class.core_isDerived {k : Nat} (hk : k < classes) : (Class.core k).AreDerived := by
  have bit {t : Table} (h : t.isShaped = true ∧ t.half = 4096) (p : Nat → Bool) : (t.bits p).testBit k = p (t.get k) := by
    have hk : k < 2 * t.half := by rw [h.2]; exact hk
    rw [Table.testBit_bits h.1]
    simp only [hk, decide_true, Bool.true_and]
  have hs := tables_are_shaped
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21⟩ := hs
  have same {a b : Nat} (h : a = b) : a.testBit k = b.testBit k := by rw [h]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := sets_are_derived
  replace h1 := same h1; replace h2 := same h2; replace h3 := same h3; replace h4 := same h4; replace h5 := same h5
  replace h6 := same h6; replace h7 := same h7; replace h8 := same h8; replace h9 := same h9; replace h10 := same h10
  simp only [withOne, withCategory, withWordBreak, testBit_without, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    show k < 8192 from hk, decide_true, Bool.true_and, bit s1, bit s2, bit s3, bit s4, bit s5, bit s6, bit s7, bit s8, bit s9, bit s10,
    bit s11, bit s12, bit s13, bit s14, bit s15, bit s16, bit s17, bit s18, bit s19, bit s20, bit s21]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- spec 061 FR1: in every version every code point has the derived properties that its other ones make. [UAX #44: 2.1.2/requirement-1/2, 3; 5.3/table-1; 5.5/table-1; Unicode Standard: 3.5.8/prose-2, requirement-1/1, 3, 4; explains: 3.5.8/requirement-1/2] -/
theorem derived_properties_follow_from_the_others (db : Database) (c : Nat) : (db.core c).AreDerived :=
  Class.core_isDerived (Nat.mod_lt _ (by decide))

end Unicode
