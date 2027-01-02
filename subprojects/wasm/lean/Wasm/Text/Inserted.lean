import Wasm.Text.Nodes

/-!
# Function types that a text uses without naming them

"A type use may also be replaced entirely by inline parameter and result declarations. In that case, a type index is automatically inserted: … where `x` is the smallest existing type index whose recursive type definition parses into a singular,
final function type with the same parameters and results. If no such index exists, then a new recursive type of the same form is inserted at the end of the module. Abbreviations are expanded in the order they appear, such that
previously inserted type definitions are reused by consecutive expansions." (`text/types.rst`)

So the type uses without an index are found before anything but the types is read, in the order in which they stand once all abbreviations are expanded (spec 016 FR2).
-/

namespace Wasm.Text

/-- A type use without an index: the nodes from it on, and whether it is of a block. -/
abbrev Use := Bool × List Node

/-- What stands behind an identifier, if one is there. -/
def behindId (nodes : List Node) : List Node := (id? nodes).2

/-- The type use of an instruction with this keyword, which these nodes stand behind, if it has one without an index. -/
def useBehind (word : String) (nodes : List Node) : Option Use :=
  let there (isBlock : Bool) (nodes : List Node) : Option Use := if (group? "type" nodes).isSome then none else some (isBlock, nodes)
  if word = "call_indirect" ∨ word = "return_call_indirect" then there false (if isIndex nodes then nodes.drop 1 else nodes)
  else if word = "block" ∨ word = "loop" ∨ word = "if" ∨ word = "try_table" ∨ word = "try" then there true (behindId nodes)
  else none

/-- Whether a node is no `(then …)`. -/
def isNoThen (n : Node) : Bool := (group? "then" [n]).isNone

theorem takeWhile_size (p : Node → Bool) (ns : List Node) : sizeOf (ns.takeWhile p) ≤ sizeOf ns := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih => rw [List.takeWhile_cons]; split <;> simp <;> omega

theorem dropWhile_size (p : Node → Bool) (ns : List Node) : sizeOf (ns.dropWhile p) ≤ sizeOf ns := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih => rw [List.dropWhile_cons]; split <;> simp; omega

mutual
/-- The type uses in brackets among instructions, in front of those in `acc`, the last one first. Abbreviations are expanded "recursively and in order of appearance" (`text/conventions.rst`), and a folded instruction stands for its operands and
then itself, so theirs come first, as does what an `if` asks in front of `(then …)`. A block stands in front of what is in it. -/
def Node.uses (acc : List Use) : Node → List Use
  | .atom _ => acc
  | .list _ [] => acc
  | .list _ (.list source ns :: rest) => usesAll ((Node.list source ns).uses acc) rest
  | .list _ (.atom t :: rest) =>
    if t.text = "call_indirect" ∨ t.text = "return_call_indirect" then (useBehind t.text rest).toList ++ usesAll acc rest
    else if t.text = "if" then usesAll ((useBehind t.text rest).toList ++ usesAll acc (rest.takeWhile isNoThen)) (rest.dropWhile isNoThen)
    else usesAll ((useBehind t.text rest).toList ++ acc) rest
termination_by n => sizeOf n
decreasing_by
  all_goals simp_wf
  all_goals have h₁ := takeWhile_size isNoThen rest
  all_goals have h₂ := dropWhile_size isNoThen rest
  all_goals omega
/-- Those in instructions one behind the other. -/
def usesAll (acc : List Use) : List Node → List Use
  | [] => acc
  | .atom t :: ns => usesAll ((useBehind t.text ns).toList ++ acc) ns
  | .list source inside :: ns => usesAll ((Node.list source inside).uses acc) ns
termination_by ns => sizeOf ns
end

/-- The types of a module with those that these uses insert, each at the end if none before is the same. "The special case of a type use that is syntactically empty or consists of only a single result is not regarded as an abbreviation for an inline
function type" (`text/instructions.rst`), where it is of a block. What is wrong in a use is said where it is read. -/
def insertTypes (s : Scope) (defs : Array (Option DefType)) : List Use → Array (Option DefType)
  | [] => defs
  | (isBlock, nodes) :: uses => match signature s nodes with
    | .ok (params, results, _) =>
      let d := some (alone (params.map (·.1)) results)
      insertTypes s (if isBlock ∧ params.isEmpty ∧ results.length ≤ 1 ∨ defs.contains d then defs else defs.push d) uses
    | .error _ => insertTypes s defs uses

end Wasm.Text
