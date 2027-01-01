import EcmaEngine.Profile
import Intl.Answers.Collators
import Intl.Laws
import Unicode.Collation.TailoredLaws

/-!
# What `Intl.Collator` compares by is an order

ECMA-402 §10.3.3.2 asks of the comparison, whatever the locale and the settings are, that it is a consistent comparator, and that canonically equivalent strings are equal. Both hold of the collator for every locale, type and setting, but for numbers by
their value in SpiderMonkey, which are no order at all when they have more than 254 digits (`docs/disagreements.md`, `long-numbers`).
-/

namespace Intl.Answers

open EcmaEngine (LocaleChoices)
open Unicode (editions)
open Unicode.Collation

variable {choices : LocaleChoices} {c : TailoredCollator}

/-- Where numbers don't count by their value, or are not looked at from the first digit that differs, two Strings are compared by their code points. -/
theorem compareUnits_eq (h : c.options.isNumeric = false ∨ choices.longNumbers ≠ .cutBehindEqualDigits) (x y : List Nat) :
    compareUnits choices c x y = c.compare (pointsToCompare choices x) (pointsToCompare choices y) := by
  have : (c.options.isNumeric && choices.longNumbers == .cutBehindEqualDigits) = false := by
    cases h with
    | inl h => rw [h, Bool.false_and]
    | inr h => cases e : choices.longNumbers <;> first | exact Bool.and_false _ | exact absurd e h
  simp [compareUnits, this]

/-- spec 017 FR4, FR11 (§10.3.3.2; ECMA-262 §23.1.3.30.1): a String is equal to itself, and what comes after in one order comes before in the other. -/
theorem compareUnits_self (h : c.options.isNumeric = false ∨ choices.longNumbers ≠ .cutBehindEqualDigits) (x : List Nat) : compareUnits choices c x x = .eq := by
  rw [compareUnits_eq h, c.compare_self]

theorem compareUnits_swap (h : c.options.isNumeric = false ∨ choices.longNumbers ≠ .cutBehindEqualDigits) (x y : List Nat) : (compareUnits choices c x y).swap = compareUnits choices c y x := by
  rw [compareUnits_eq h, compareUnits_eq h, c.compare_swap]

/-- spec 017 FR4, FR11 (§10.3.3.2; ECMA-262 §23.1.3.30.1): the order is transitive, so a list can be sorted by it. -/
theorem compareUnits_trans (h : c.options.isNumeric = false ∨ choices.longNumbers ≠ .cutBehindEqualDigits) {x y z : List Nat} (hxy : (compareUnits choices c x y).isLE) (hyz : (compareUnits choices c y z).isLE) :
    (compareUnits choices c x z).isLE := by
  rw [compareUnits_eq h] at *
  exact c.compare_trans hxy hyz

/-- spec 017 FR4, FR11 (§10.3.3.2): canonically equivalent Strings are equal. -/
theorem compareUnits_of_areEquivalent (h : c.options.isNumeric = false ∨ choices.longNumbers ≠ .cutBehindEqualDigits) (hc : c.table.db ∈ editions) {x y : List Nat}
    (he : c.table.db.areEquivalent false (pointsToCompare choices x) (pointsToCompare choices y) = true) : compareUnits choices c x y = .eq := by
  rw [compareUnits_eq h]
  exact c.compare_of_areEquivalent hc he

/-- Numbers count by their value exactly where a program asks for it, whatever the rules of a locale say. -/
theorem isNumeric_of_collatorFor {I : Implementation} {asked : CollatorSlots} (h : collatorFor I asked = some c) : c.options.isNumeric = asked.isNumeric := by
  simp only [collatorFor, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- spec 017 FR5: of all profiles, that of SpiderMonkey alone looks at two numbers from the first digit that differs, so in every other one the comparison is an order with all settings. -/
theorem numbers_are_ordered_but_in_spidermonkey : ∀ p ∈ EcmaEngine.Profile.all, p.1 ≠ "spidermonkey" → p.2.locales.longNumbers ≠ .cutBehindEqualDigits := by decide

end Intl.Answers
