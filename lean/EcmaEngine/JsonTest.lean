import EcmaEngine.ShortcutCorrect

/-!
# The value in a part of a JSON text, both ways

The kernel looks for the literal in the trees of `1`, `-2`, `"x"`, `[1]` and `{"a":1}`: with the function that knows the answer, and with the steps of ES2026 alone. Then come functions that would be
simpler and that the steps refute (spec 005 FR13): one that takes the first literal of the text, one that takes the |UnaryExpression| right above a number, and one that looks into a function.
-/

namespace EcmaEngine.JsonTest

open Ecma Ecma.Machine KernelTest EcmaEngine.ShortcutCorrect

abbrev M : Model := model .v8

/-! ## Trees

Each node has a number of its own, by which the tree says what is around it. Nodes that only pass on are left out but for a few. -/

def n (i alt x y : Nat) (kids : List ParseNode) : ParseNode := .node i alt 0 false x y kids []

/-- A number, a String, `[1]` and `{"a":1}` where the text is from `x` on. Their nodes have the numbers from `i` on. -/
def number (i x : Nat) : ParseNode := n i n%"UpdateExpression.1" x (x + 1) [n (i + 1) n%"PrimaryExpression.3" x (x + 1) [n (i + 2) n%"Literal.3" x (x + 1) [n (i + 3) n%"NumericLiteral.1" x (x + 1) [.term x (x + 1)]]]]
def string (i x : Nat) : ParseNode := n i n%"UpdateExpression.1" x (x + 3) [n (i + 1) n%"PrimaryExpression.3" x (x + 3) [n (i + 2) n%"Literal.4" x (x + 3) [n (i + 3) n%"StringLiteral.1" x (x + 3) [.term x (x + 3)]]]]
def unary (i x y : Nat) (kid : ParseNode) : ParseNode := n i n%"UnaryExpression.1" x y [kid]

def one : ParseNode := n 1 n%"AssignmentExpression.1" 0 1 [unary 2 0 1 (number 3 0)]
def minusTwo : ParseNode := n 1 n%"AssignmentExpression.1" 0 2 [n 2 n%"UnaryExpression.6" 0 2 [.term 0 1, unary 3 1 2 (number 4 1)]]
def text : ParseNode := n 1 n%"AssignmentExpression.1" 0 3 [unary 2 0 3 (string 3 0)]
def list : ParseNode := n 1 n%"AssignmentExpression.1" 0 3 [unary 2 0 3 (n 3 n%"ArrayLiteral.2" 0 3 [.term 0 1, n 4 n%"ElementList.1" 1 2 [.absent, unary 5 1 2 (number 6 1)], .term 2 3])]
def object : ParseNode :=
  n 1 n%"AssignmentExpression.1" 0 7 [unary 2 0 7 (n 3 n%"ObjectLiteral.2" 0 7 [.term 0 1, n 4 n%"PropertyDefinitionList.1" 1 6 [n 5 n%"PropertyDefinition.3" 1 6
    [n 6 n%"LiteralPropertyName.2" 1 4 [n 7 n%"StringLiteral.1" 1 4 [.term 1 4]], .term 4 5, unary 8 5 6 (number 9 5)]], .term 6 7])]
/-- Nothing that is asked for: `;`. -/
def nothing : ParseNode := n 1 n%"EmptyStatement.1" 0 1 [.term 0 1]
/-- `1, "x"`, where the String is closer to the top than the number, which comes first. No JSON text has that. -/
def deepFirst : ParseNode := n 1 n%"Expression.2" 0 6 [n 2 n%"Expression.1" 0 1 [unary 3 0 1 (number 4 0)], .term 1 2, n 8 n%"StringLiteral.1" 3 6 [.term 3 6]]
/-- `(function () { 1 })`. No JSON text has that, either. -/
def inFunction : ParseNode := n 1 n%"Expression.1" 0 18 [n 2 n%"FunctionExpression.1" 0 18 [.absent, .absent, n 3 n%"FunctionBody.1" 14 15 [unary 4 14 15 (number 5 14)]]]

/-! ## Asking -/

/-- Which node ShallowestContainedJSONValue returns for a tree, 0 for ~empty~, and in how many steps, from the call on. -/
def found (P : Machine.Program) (root : ParseNode) (steps : Nat := 20000) : Option (Nat × Nat) :=
  let (tree, σ) := M.alloc M.empty n%"Record" []
  let σ := M.setField σ tree n%"Root" (.node tree root)
  let (f, σ) := M.alloc σ n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true)]
  let (context, σ) := M.alloc σ n%"execution context" [(n%"Function", .obj f)]
  let caller : Proc := { id := 1, size := 2, code := ⟨[⟨1, .call 1 (.alg n%"ShallowestContainedJSONValue") [.var 0]⟩, ⟨1, .ret (.var 1)⟩]⟩ }
  let start : Machine.Config M KernelTest.host := ⟨[.alg 1 0 (initialLocals [.node tree root] 2) 0], [context], 0, σ, (), 0⟩
  let defs : Notation.NameMap (List (AlgId × Def)) := .node 1 [(1, .proc caller)] .leaf P.defs
  match run steps { P with defs, index := noIndex defs } KernelTest.host start [] with
  | .done (.node _ n) c _ => some (n.id, c.steps)
  | .done (.enum n%"empty") c _ => some (0, c.steps)
  | _ => none

set_option maxRecDepth 100000

/-- spec 011 FR4, FR14 (§25.5.1.1.2): the value of `1`, `-2`, `"x"`, `[1]`, `{"a":1}` and of `;`, which has none, is found in two steps and in many: a number with the sign in front of it, and everything else as it is. -/
theorem found_both_ways : [one, minusTwo, text, list, object, nothing, deepFirst].map (found Es2026) = [2, 2, 6, 3, 3, 0, 8].map (fun i => some (i, 2)) ∧
    [one, minusTwo, text, list, object, nothing, deepFirst].map (fun t => (found Es2026.plain t).map (·.1)) = [2, 2, 6, 3, 3, 0, 8].map some ∧
    ((found Es2026.plain one).all fun p => Nat.blt 200 p.2) = true := by decide +kernel

/-! ## Functions that would be wrong -/

mutual
/-- The first literal of the text: no level comes before another one. -/
def first : ParseNode → Option ParseNode
  | .node i a p s x y ks cs => match isJsonType (.node i a p s x y ks cs) && !(ParseNode.node i a p s x y ks cs).isInstance n%"UnaryExpression" with
    | true => some (.node i a p s x y ks cs)
    | false => firstIn ks
  | _ => none
def firstIn : List ParseNode → Option ParseNode
  | [] => none
  | k :: ks => match first k with
    | some n => some n
    | none => firstIn ks
end

/-- spec 011 FR4, spec 005 FR13: the steps go level by level, so the first literal of the text can be another one. -/
theorem not_the_first_of_the_text : (found Es2026.plain deepFirst).map (·.1) = some 8 ∧ (first deepFirst).map (·.id) = some 7 := by decide +kernel

/-- The |UnaryExpression| right above a node with this number. -/
def rightAbove (root n : ParseNode) : Option Nat := (root.enclosing? n).bind fun ns => (ns.find? (·.isInstance n%"UnaryExpression")).map (·.id)

/-- spec 011 FR4, spec 005 FR13: of `-2` the steps return the |UnaryExpression| with the sign, and not the one right above the number. -/
theorem not_the_number_alone : (found Es2026.plain minusTwo).map (·.1) = some 2 ∧ (first minusTwo).bind (rightAbove minusTwo) = some 3 := by decide +kernel

/-- spec 011 FR4, spec 005 FR13 (§8.5.1): Contains has a rule of its own for a function, and sees nothing in it. Nobody knows an answer there but the steps. -/
theorem not_into_functions : (found Es2026 inFunction).all (fun p => Nat.blt 50 p.2) = true ∧ (found Es2026 inFunction).map (·.1) = some 0 ∧ ParseNode.anyNode isJsonType inFunction = true := by decide +kernel

end EcmaEngine.JsonTest
