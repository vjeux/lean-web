import Ecma.Machine.Syntax
import Ecma.Machine.Eval

/-!
# Tests of what the machine asks a parse tree

Small trees written by hand, with only the nodes a question is about. Real ones come from the parser, and test262
runs on those.
-/

namespace Ecma.Machine.TreeTest

open ParseNode Notation

/-- A node with these children, whose text goes from the start of the first to the end of the last. -/
def tree (id : Nat) (alt : Name) (kids : List ParseNode) (covers : List ParseNode := []) (strict : Bool := true) :
    ParseNode :=
  .node id alt 0 strict ((kids.head?.map start).getD 0) ((kids.getLast?.map stop).getD 0) kids covers

/-- `x`, at a position. -/
def identifier (id pos : Nat) (strict : Bool := true) : ParseNode :=
  tree id n%"PrimaryExpression.2" [tree (id + 1) n%"IdentifierReference.1" [.term pos (pos + 1)] [] strict] [] strict

/-- `(e)`: a cover grammar's node, which covers a |ParenthesizedExpression|. -/
def parenthesized (id : Nat) (e : ParseNode) (strict : Bool := true) : ParseNode :=
  let parts := [.term (e.start - 1) e.start, e, .term e.stop (e.stop + 1)]
  tree id n%"PrimaryExpression.13"
    [tree (id + 1) n%"CoverParenthesizedExpressionAndArrowParameterList.1" parts
      [tree (id + 2) n%"ParenthesizedExpression.1" parts [] strict] strict] [] strict

/-- `x.#p`: |MemberExpression|, a dot and a |PrivateIdentifier|. -/
def privateMember (id : Nat) : ParseNode :=
  tree id n%"MemberExpression.8" [identifier (id + 1) 0, .term 1 2, tree (id + 3) n%"PrivateIdentifier.1" [.term 2 4]]

/-- `x?.#p`: an |OptionalExpression| whose |OptionalChain| ends with a |PrivateIdentifier|. -/
def optionalPrivate (id : Nat) : ParseNode :=
  tree id n%"OptionalExpression.1" [identifier (id + 1) 0,
    tree (id + 3) n%"OptionalChain.5" [.term 1 3, tree (id + 4) n%"PrivateIdentifier.1" [.term 3 5]]]

/-- The node with a production of one symbol above it. -/
def above (id : Nat) (alt : Name) (n : ParseNode) : ParseNode := tree id alt [n]

/-- spec 011 FR2: whether a |LeftHandSideExpression| "is either an |ObjectLiteral| or an |ArrayLiteral|" is about the node that productions with a single symbol
passed on (§13.15.1); between parentheses it is something else. -/
example :
    let literal := tree 9 n%"ObjectLiteral.1" [.term 1 2, .term 2 3]
    let chain := fun n => above 0 n%"LeftHandSideExpression.1" (above 1 n%"MemberExpression.1" n)
    ((chain literal).as? n%"ObjectLiteral").isSome = true ∧
    ((chain (parenthesized 2 literal)).as? n%"ObjectLiteral").isSome = false := by decide

/-- spec 011 FR2: "the |LabelledItem| of _stmt_" (§14.13.2), when _stmt_ is a |Statement| with a |LabelledStatement| in
it. -/
example :
    let item := tree 5 n%"LabelledItem.1" [.term 2 3]
    let labelled := tree 1 n%"LabelledStatement.1" [tree 2 n%"LabelIdentifier.1" [.term 0 1], .term 1 2, item]
    ((above 0 n%"Statement.11" labelled).child? n%"LabelledItem") = some item := by decide

/-- spec 011 FR2: whether "the derived |UnaryExpression| is" an alternative, such as `?.` with a |PrivateIdentifier| (§13.5.1.1). -/
example : derives [{ alt := n%"OptionalChain.5" }] (above 0 n%"UpdateExpression.1" (optionalPrivate 1)) = true ∧
    derives [{ alt := n%"PrimaryExpression.2" }] (above 0 n%"UpdateExpression.1" (identifier 1 0)) = true ∧
    derives [{ alt := n%"PrimaryExpression.2" }] (above 0 n%"UpdateExpression.1" (parenthesized 1 (identifier 4 1))) =
      false := by decide

/-- spec 011 FR2: `delete` of a reference, of a private member, and of those between parentheses, "recursively applied"
(§13.5.1.1); in code that is not strict, a reference is allowed. -/
theorem delete_errors :
    (above 0 n%"UpdateExpression.1" (identifier 1 0)).isDeleteError = true ∧
    (above 0 n%"UpdateExpression.1" (parenthesized 1 (parenthesized 4 (identifier 7 2)))).isDeleteError = true ∧
    (privateMember 0).isDeleteError = true ∧ (optionalPrivate 0).isDeleteError = true ∧
    (parenthesized 0 (identifier 3 1 false) false).isDeleteError = false ∧
    (tree 0 n%"MemberExpression.3" [identifier 1 0, .term 1 2, tree 3 n%"IdentifierName.1" [.term 2 3]]).isDeleteError =
      false := by decide

/-- `while (…) { … function () { break } … }`: the statement 4 is in the function's body, the statement 5 is not. -/
def loop : ParseNode :=
  tree 0 n%"Script.1" [tree 1 n%"IterationStatement.2" [
    tree 2 n%"FunctionExpression.1" [tree 3 n%"FunctionBody.1" [tree 4 n%"BreakStatement.1" [.term 10 15]]],
    tree 5 n%"BreakStatement.1" [.term 20 25]]]

/-- spec 011 FR2: "nested, directly or indirectly (but not crossing function … boundaries), within an
|IterationStatement|" (§14.9.1), and "contained within" (§15.10.1), which crosses them. -/
theorem nesting :
    let around := fun id lo hi => (loop.enclosing? (.node id n%"BreakStatement.1" 0 true lo hi [] [])).getD []
    nestedWithin [n%"IterationStatement"] (around 5 20 25) = true ∧
    nestedWithin [n%"IterationStatement"] (around 4 10 15) = false ∧
    (around 4 10 15).any (·.isInstanceOfAny [n%"IterationStatement"]) = true ∧
    (around 4 10 15).map ParseNode.id = [3, 2, 1, 0] ∧ loop.enclosing? (.node 9 0 0 true 10 15 [] []) = none := by decide

/-- spec 011 FR2 (Annex B.3.2): a function in a block is one of them, one at the top or in another function is not. A label in
front of it changes nothing. -/
example :
    let function := fun id pos => tree id n%"FunctionDeclaration.1" [.term pos (pos + 1)]
    let labelled := fun id pos => tree id n%"LabelledStatement.1" [.term pos (pos + 1), tree (id + 1) n%"LabelledItem.2" [function (id + 2) (pos + 1)]]
    let list := fun id n => tree id n%"StatementList.1" [tree (id + 1) n%"StatementListItem.2" [n]]
    (legacyFunctions false (tree 0 n%"Script.1" [list 1 (function 3 0), list 20 (labelled 22 1),
      tree 4 n%"Block.1" [.term 3 4, list 5 (function 7 4), .term 5 6],
      tree 30 n%"Block.1" [.term 6 7, list 31 (labelled 33 7), .term 9 10],
      tree 8 n%"FunctionExpression.1" [tree 9 n%"Block.1" [list 10 (function 12 11)]]]) []).map ParseNode.id = [7, 35] := by decide

/-! ## Directive Prologues (§11.2.1) -/

/-- `'ab';` as a |StatementListItem|, from the position `pos`; `between` can put something around the literal. -/
def directive (id pos : Nat) (between : ParseNode → ParseNode := fun e => e) : ParseNode :=
  let literal := tree (id + 4) n%"Literal.4" [tree (id + 5) n%"StringLiteral.2" [.term pos (pos + 4)]]
  above id n%"StatementListItem.1" (above (id + 1) n%"Statement.4"
    (tree (id + 2) n%"ExpressionStatement.1"
      [above (id + 3) n%"Expression.1" (between literal), .term (pos + 4) (pos + 5)]))

/-- `{ … }` as a |StatementListItem|. -/
def block (id : Nat) (items : List ParseNode) : ParseNode :=
  above id n%"StatementListItem.1" (above (id + 1) n%"Statement.1"
    (tree (id + 2) n%"Block.1" ([.term 0 1] ++ items ++ [.term 98 99])))

/-- A |StatementList| of these items, as the grammar builds it: one at a time, from the left. -/
def statements (id : Nat) : List ParseNode → ParseNode
  | [] => .absent
  | n :: ns => ns.foldl (fun l n => tree id n%"StatementList.2" [l, n]) (above id n%"StatementList.1" n)

/-- The |FunctionBody| of these items. -/
def body (ns : List ParseNode) : ParseNode :=
  above 90 n%"FunctionBody.1" (above 91 n%"FunctionStatementList.1" (statements 92 ns))

/-- spec 011 FR2, spec 015 FR13 (§11.2.1): the Directive Prologue is "the longest sequence of |ExpressionStatement|s occurring as
the initial |StatementListItem|s" of a body "where each |ExpressionStatement| in the sequence consists entirely of a
|StringLiteral| token followed by a semicolon". So it ends at the first item that is anything else: another statement, or a string
with something around it. -/
theorem directive_prologues :
    let of := fun ns => prologue (bodyItems (body ns))
    let called := fun e : ParseNode => tree 80 n%"CallExpression.1" [e, .term e.stop (e.stop + 2)]
    of [] = [] ∧ of [directive 1 0, directive 11 5] = [(0, 4), (5, 9)] ∧
    of [directive 1 0, directive 11 5 called, directive 21 12] = [(0, 4)] ∧
    of [block 1 [directive 11 1], directive 21 6] = [] ∧
    of [directive 1 0, block 11 [directive 21 5], directive 31 12] = [(0, 4)] ∧
    of [above 1 n%"StatementListItem.1" (above 2 n%"Statement.11" (tree 3 n%"LabelledStatement.1"
      [.term 0 1, .term 1 2, above 4 n%"LabelledItem.1" (directive 5 2)])), directive 21 8] = [] := by decide

/-- spec 011 FR2 (§11.2.1): the items of a |ModuleBody| are its |ModuleItem|s, so a directive between two that are no
|ExpressionStatement| is not in the prologue. -/
theorem directive_prologues_of_modules :
    let item := fun id n => above id n%"ModuleItem.3" n
    let module := fun ns : List ParseNode => tree 90 n%"ModuleBody.1" [match ns with
      | [] => .absent
      | n :: ns => ns.foldl (fun l n => tree 91 n%"ModuleItemList.2" [l, n]) (above 91 n%"ModuleItemList.1" n)]
    let exported := above 40 n%"ModuleItem.2" (tree 41 n%"ExportDeclaration.4" [.term 0 6, directive 42 7])
    prologue (bodyItems (module [item 1 (directive 2 0), item 11 (directive 12 5)])) = [(0, 4), (5, 9)] ∧
    prologue (bodyItems (module [exported, item 1 (directive 2 20)])) = [] ∧
    prologue (bodyItems (module [item 1 (directive 2 0), exported, item 11 (directive 12 20)])) = [(0, 4)] := by decide

/-! ## Whether two trees are equal, in compiled code

It looks first whether they are one object in memory (`docs/compiled-overrides.md`). -/

/-- A tree of 2 ^ (`n` + 1) - 1 nodes, in which both children of each node are one object in memory. -/
def doubled : (n : Nat) → ParseNode
  | 0 => .term 0 1
  | n + 1 => let t := doubled n; .node n n%"ArrayLiteral.1" 0 false 0 1 [t, t] []

/-- The same tree for 0, and another one for any other number. Nothing knows that before it runs, so what two calls give are two objects. -/
def small (n : Nat) : ParseNode := tree 1 n%"ArrayLiteral.1" [.term 0 1, identifier 2 1, .term 2 (3 + n)]

/-- spec 005 FR5: a tree of 2 ^ 61 nodes is equal to itself, which nobody finds by going through it. Two trees are equal when they are the same data, wherever they are in memory, and a
difference in the last node is one. -/
def trees_are_compared : Bool :=
  let t := doubled 60
  decide (t = t) && decide (small 0 = small (t.start * 7)) && !decide (small 0 = small (t.stop * 7)) && !decide (t = doubled 3)
#guard trees_are_compared

end Ecma.Machine.TreeTest
