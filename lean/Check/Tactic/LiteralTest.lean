import Check.Tactic.Literal

/-!
# What a configuration looks like as a term

A store is written as a term and evaluated again: it is the same. A List of more than 32 elements keeps the first ones in blocks (`EcmaEngine.Blocks`), so there are Lists on both sides of that here.
-/

namespace Check.Tactic.LiteralTest

open Lean Meta Elab Ecma EcmaEngine

/-- A store with a List of `n` elements, and one with a name besides. -/
def storeOf (n : Nat) : Store :=
  let M := model .v8
  let (r, σ) := M.alloc M.empty n%"List" []
  let σ := M.setElems σ r ((List.range n).map fun i => .math (.int (Int.ofNat i)))
  (M.alloc σ n%"Record" [(n%"List", .list r)]).2

/-- What is in the cells of two stores is the same. -/
def same (σ τ : Store) : Bool := σ.size == τ.size && (List.range σ.size).all fun r => decide (σ.cell? r = τ.cell? r)

/-- The store with a List of `n` elements as a term, `store_<n>`. The kernel checks its type, and refuses one that hasn't got it. -/
def write (n : Nat) : MetaM Unit := do
  let name := `Check.Tactic.LiteralTest ++ .mkSimple s!"store_{n}"
  let (e, _) ← ((Literal.store (storeOf n)).run (name ++ `cells)).run {}
  addDecl <| .defnDecl { name, levelParams := [], type := mkConst ``Store, value := e, hints := .abbrev, safety := .safe }

-- no element, one, one less than a block has, a block, one more, and several blocks
run_meta for n in [0, 1, 31, 32, 33, 64, 65, 100] do write n

/-- spec 050 FR10: whatever a List has, the term has it as well. -/
theorem stores_as_terms : ([(0, store_0), (1, store_1), (31, store_31), (32, store_32), (33, store_33), (64, store_64), (65, store_65), (100, store_100)].all fun (n, σ) => same (storeOf n) σ) = true := by
  decide +kernel

end Check.Tactic.LiteralTest
