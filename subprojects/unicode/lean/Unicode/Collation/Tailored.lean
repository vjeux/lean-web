import Unicode.Collation.Keys
import Unicode.Collation.Tailoring

/-!
# Comparing with a tailoring

UTS #35 Part 5, `#Setting_Options` and `#Case_Parameters`: what the settings of a tailoring make of the levels of UTS #10.
-/

namespace Unicode.Collation

/-- A finished tailoring with its settings. -/
structure TailoredCollator where
  table : TailoredTable
  options : Options := {}

namespace TailoredCollator

/-- More than every weight that a table has: the fourth weight of what is not shifted. -/
def unshifted : Nat := 2 ^ 64

/-- The weights of elements, each with its case. As in `weightsFrom`, but that an element can have a fourth weight of its
own. -/
def weights (isShifted : Bool) : (isAfterVariable : Bool) → List TailoredElement → List (Weights × Nat)
  | _, [] => []
  | isAfterVariable, e :: rest =>
    let fourth (usual : Nat) : Nat := if e.tertiary = 0 then 0 else usual + e.quaternary
    match isShifted, e.primary, e.isVariable, isAfterVariable with
    | false, _, _, _ => (⟨e.primary, e.secondary, e.tertiary, fourth 1⟩, e.letterCase) :: weights isShifted false rest
    | _, 0, _, true => (⟨0, 0, 0, 0⟩, 0) :: weights isShifted true rest
    | _, primary + 1, true, _ => (⟨0, 0, 0, primary + 1⟩, 0) :: weights isShifted true rest
    | _, _, _, _ => (⟨e.primary, e.secondary, e.tertiary, fourth unshifted⟩, e.letterCase) :: weights isShifted false rest

/-- `#Case_Weights`: what a case counts. -/
def caseWeight (first : CaseFirst) (letterCase : Nat) : Nat := match first with
  | .upper => 3 - letterCase
  | _ => letterCase + 1

/-- The levels of the key of a text. -/
def keyLevels (c : TailoredCollator) (text : List Nat) : List (List Nat) :=
  let o := c.options
  let table := if o.isNumeric then c.table else { c.table with numbers := none }
  let all := weights o.isShifted false (table.elements text)
  let plain := all.map (·.1)
  let strength := Tailored.rank o.strength
  let counted (f : Weights × Nat → Nat) : List Nat := (all.map f).filter (· != 0)
  let second := match o.isBackwards with
    | true => backwardWeights 2 c.table.separator [] plain
    | false => forwardWeights 2 plain
  -- With a level for case, the elements that this level ignores have none; at the first strength those are all without a
  -- first weight.
  let cases := counted fun (w, letterCase) =>
    if w.primary = 0 ∧ (strength = 1 ∨ w.secondary = 0) then 0 else caseWeight o.caseFirst letterCase
  -- Without one, the case stands in front of the third weight, and what has only a third weight counts like a capital.
  let third := counted fun (w, letterCase) => match w.tertiary, o.hasCaseLevel || o.caseFirst == .off with
    | 0, _ => 0
    | tertiary, true => tertiary
    | tertiary, false => (if w.primary = 0 ∧ w.secondary = 0 then 3 else caseWeight o.caseFirst letterCase) * unshifted + tertiary
  let is (level : Nat) (own : List Nat) : List (List Nat) := if level ≤ strength then [own] else []
  is 1 (forwardWeights 1 plain) ++ is 2 second ++ (if o.hasCaseLevel then [cases] else []) ++ is 3 third ++ is 4 (forwardWeights 4 plain) ++
    is 5 ((c.table.db.normalize .nfd text).map (identicalWeight c.table.separator))

def compare (c : TailoredCollator) (a b : List Nat) : Ordering :=
  Ord.compare ([0].intercalate (c.keyLevels a)) ([0].intercalate (c.keyLevels b))

end TailoredCollator

end Unicode.Collation
