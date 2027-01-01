import Unicode.Collation.Laws
import Unicode.Collation.Tailored

/-!
# Laws of collation with a tailoring

Of every table that rules made, whole or not, and all settings: the comparison of texts is a total preorder, and canonically equivalent texts are equal. ECMA-402 asks for both of `Intl.Collator` (§10.3.3.2).
-/

namespace Unicode.Collation.TailoredCollator

open Unicode (Database editions)

/-- spec 061 FR5, FR20: every text is equal to itself. -/
theorem compare_self (c : TailoredCollator) (a : List Nat) : c.compare a a = .eq :=
  Std.ReflCmp.compare_self (cmp := (Ord.compare : List Nat → List Nat → Ordering))

/-- spec 061 FR5, FR20: what comes after in one order comes before in the other. -/
theorem compare_swap (c : TailoredCollator) (a b : List Nat) : (c.compare a b).swap = c.compare b a :=
  (Std.OrientedCmp.eq_swap (cmp := (Ord.compare : List Nat → List Nat → Ordering))).symm

/-- spec 061 FR5, FR20: texts can be sorted: what comes before what comes before a text comes before it. -/
theorem compare_trans (c : TailoredCollator) {a b d : List Nat} (h : (c.compare a b).isLE) (h' : (c.compare b d).isLE) : (c.compare a d).isLE :=
  Std.TransCmp.isLE_trans (cmp := (Ord.compare : List Nat → List Nat → Ordering)) h h'

/-- The levels of a text are those of its canonical decomposition. -/
theorem keyLevels_of_normalize (c : TailoredCollator) {a b : List Nat} (h : c.table.db.normalize .nfd a = c.table.db.normalize .nfd b) : c.keyLevels a = c.keyLevels b := by
  have elements (numbers : Option TailoredElement) : ({ c.table with numbers } : TailoredTable).elements a = ({ c.table with numbers } : TailoredTable).elements b := by
    unfold TailoredTable.elements
    simp only [h]
  have whole : c.table.elements a = c.table.elements b := elements c.table.numbers
  have same : (if c.options.isNumeric then c.table else { c.table with numbers := none }).elements a = (if c.options.isNumeric then c.table else { c.table with numbers := none }).elements b := by
    split
    · exact whole
    · exact elements none
  unfold keyLevels
  simp only [same, h]

/-- spec 061 FR5, FR20: UTS10-C1 asks for it, and UTS #35 takes nothing back: canonically equivalent texts are equal, by every tailoring and with all settings. -/
theorem compare_of_areEquivalent {c : TailoredCollator} (h : c.table.db ∈ editions) {a b : List Nat} (he : c.table.db.areEquivalent false a b = true) : c.compare a b = .eq := by
  unfold TailoredCollator.compare
  rw [c.keyLevels_of_normalize ((Database.areEquivalent_iff h .nfd a b).1 he)]
  exact Std.ReflCmp.compare_self (cmp := (Ord.compare : List Nat → List Nat → Ordering))

end Unicode.Collation.TailoredCollator
