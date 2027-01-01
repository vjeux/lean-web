import Ecma.Notation.Name

/-!
# Parse Nodes

The parse trees the parser (spec 015) returns and the machine (spec 011) reads (§5.1.4). Both sides
need this type, and it is plain data: a tree of numbers.
-/

namespace Ecma

/-- A Parse Node (§5.1.4), or what stands in its place among a node's children. Positions count UTF-16
code units of the source text: a node covers `start ≤ i < stop`. -/
inductive ParseNode where
  /-- An optional symbol of the right-hand side that is not there. -/
  | absent
  /-- A terminal. A semicolon inserted by §12.10 has `start = stop`. -/
  | term (start stop : Nat)
  /-- An instance of a nonterminal.
  * `id`: its number, different for every node of the tree; the root is 0.
  * `alt`: the alternative of the grammar it matches, as written (before `[opt]` is expanded).
  * `args`: the grammatical parameters it has (§5.1.5); bit `k` is the `k`-th parameter.
  * `strict`: whether it is contained in strict mode code (§11.2.2).
  * `kids`: one child per terminal or nonterminal of the right-hand side, in order.
  * `covers`: the nodes it covers, for a cover grammar ("the |N| that is covered by"). -/
  | node (id alt args : Nat) (strict : Bool) (start stop : Nat) (kids covers : List ParseNode)
deriving Inhabited

namespace ParseNode

mutual
/-- Whether two trees are the same data. -/
def beq : ParseNode → ParseNode → Bool
  | absent, absent => true
  | term a b, term a' b' => Nat.beq a a' && Nat.beq b b'
  | node i a p s x y ks cs, node i' a' p' s' x' y' ks' cs' =>
    Nat.beq i i' && Nat.beq a a' && Nat.beq p p' && s == s' && Nat.beq x x' && Nat.beq y y' &&
      beqList ks ks' && beqList cs cs'
  | _, _ => false
/-- `beq` for lists of trees. -/
def beqList : List ParseNode → List ParseNode → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqList as bs
  | _, _ => false
end

mutual
theorem beq_iff : ∀ a b : ParseNode, beq a b = true ↔ a = b
  | absent, b => by cases b <;> simp [beq]
  | term .., b => by cases b <;> simp [beq]
  | node _ _ _ _ _ _ ks cs, b => by
    cases b <;> simp [beq, beqList_iff ks, beqList_iff cs, and_assoc]
theorem beqList_iff : ∀ as bs : List ParseNode, beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [beqList]
  | a :: as, bs => by cases bs <;> simp [beqList, beq_iff a, beqList_iff as]
end

/-- Whether two trees are equal. Two stores of one program share the code of its functions, which can be a tree of a million nodes: it is one object in memory, and compiled code sees that
(`withPtrEq`, docs/compiled-overrides.md). -/
instance : DecidableEq ParseNode := fun a b => decidable_of_iff (withPtrEq a b (fun _ => beq a b) (beq_iff a b).2 = true) (beq_iff a b)

/-- The number of a node in its tree. -/
def id : ParseNode → Nat
  | node i .. => i
  | _ => 0

/-- The alternative of the grammar a node matches. -/
def alt : ParseNode → Nat
  | node _ a .. => a
  | _ => 0

/-- The children of a node. -/
def kids : ParseNode → List ParseNode
  | node _ _ _ _ _ _ ks _ => ks
  | _ => []

/-- The nodes a node covers. -/
def covers : ParseNode → List ParseNode
  | node _ _ _ _ _ _ _ cs => cs
  | _ => []

/-- Whether the source text a node matches is strict mode code (§11.2.2). -/
def strict : ParseNode → Bool
  | node _ _ _ s .. => s
  | _ => false

/-- Where the text of a node starts. -/
def start : ParseNode → Nat
  | absent => 0
  | term a _ => a
  | node _ _ _ _ a .. => a

/-- Where the text of a node stops. -/
def stop : ParseNode → Nat
  | absent => 0
  | term _ b => b
  | node _ _ _ _ _ b .. => b

/-- Whether an optional symbol is there. -/
def present : ParseNode → Bool
  | absent => false
  | _ => true

/-- The left-hand side of an alternative's name: `IfStatement` for `IfStatement.1`. `fuel` bounds the
digits of the position. -/
def lhs : (fuel : Nat) → (alt : Name) → Name
  | 0, _ => 0
  | fuel + 1, a => match Nat.beq (Nat.mod a 256) 0x2E with
    | true => Nat.div a 256
    | false => lhs fuel (Nat.div a 256)

/-- The nonterminal a node is an instance of; 0 for a terminal. -/
def nonterminal : ParseNode → Name
  | node _ a .. => lhs 8 a
  | _ => 0

/-- Whether a node is an instance of the nonterminal `nt`. -/
def isInstance (nt : Name) (n : ParseNode) : Bool := Nat.beq n.nonterminal nt

mutual
/-- The outermost instances of `nt` in a tree, in source text order, in front of `rest`: "the |CaseClause|
items in |CaseClauses|". -/
def items (nt : Name) : ParseNode → (rest : List ParseNode) → List ParseNode
  | node i a p s x y ks cs, rest =>
    match Nat.beq (lhs 8 a) nt with
    | true => node i a p s x y ks cs :: rest
    | false => itemsList nt ks rest
  | _, rest => rest
/-- `items` for a list of trees. -/
def itemsList (nt : Name) : List ParseNode → (rest : List ParseNode) → List ParseNode
  | [], rest => rest
  | k :: ks, rest => items nt k (itemsList nt ks rest)
end

mutual
/-- Every instance of `nt` in a tree, the tree itself included, in the order they start, in front of `rest`: "the number of
… Parse Nodes contained within _node_" (§22.2.1.2). -/
def instances (nt : Name) : ParseNode → (rest : List ParseNode) → List ParseNode
  | node i a p s x y ks cs, rest =>
    match Nat.beq (lhs 8 a) nt with
    | true => node i a p s x y ks cs :: instancesIn nt ks rest
    | false => instancesIn nt ks rest
  | _, rest => rest
/-- `instances` for a list of trees. -/
def instancesIn (nt : Name) : List ParseNode → (rest : List ParseNode) → List ParseNode
  | [], rest => rest
  | k :: ks, rest => instances nt k (instancesIn nt ks rest)
end

/-! ## What the text calls a node

The text speaks of a node and of the one it was only passed on from as the same: "If |LeftHandSideExpression|
is an |ObjectLiteral|" is about a node with a dozen nodes between it and the |ObjectLiteral|, each the instance
of a production with one symbol on its right-hand side. A node that is one of two symbols, or between
parentheses, is something else. -/

mutual
/-- The first answer of `f` for a node, its child if it has a single one, the single child of that, and so
on. -/
def through {α : Type} (f : ParseNode → Option α) : ParseNode → Option α
  | node i a p s x y ks cs => match f (node i a p s x y ks cs) with
    | some r => some r
    | none => throughOnly f ks
  | _ => none
/-- `through` for the only element of a list. -/
def throughOnly {α : Type} (f : ParseNode → Option α) : List ParseNode → Option α
  | [] => none
  | k :: ks => match ks with
    | [] => through f k
    | _ :: _ => none
end

/-- The node itself, or the one it stands for, that is an instance of `nt`. -/
def as? (nt : Name) (n : ParseNode) : Option ParseNode :=
  n.through fun m => match m.isInstance nt with
    | true => some m
    | false => none

/-- "the |`nt`| of" a node: its first child that is an instance of `nt`, or that of the node it stands
for. -/
def child? (nt : Name) (n : ParseNode) : Option ParseNode :=
  n.through fun m => m.kids.find? (·.isInstance nt)

/-- "the |`nt`| that is covered by" a node, or by the node it stands for. -/
def covered? (nt : Name) (n : ParseNode) : Option ParseNode :=
  n.through fun m => m.covers.find? (·.isInstance nt)

/-! ## What is around a node -/

mutual
/-- The nodes around node number `target`, which matches the text from `lo` to `hi`: the closest first, in
front of `above`. `none` when it is not in the tree. Only a node with that text in it can have it below. -/
def around? (target lo hi : Nat) : (above : List ParseNode) → ParseNode → Option (List ParseNode)
  | above, node i a p s x y ks cs => match Nat.beq i target with
    | true => some above
    | false => match Nat.ble x lo && Nat.ble hi y with
      | false => none
      | true => match aroundIn? target lo hi (node i a p s x y ks cs :: above) ks with
        | some r => some r
        | none => aroundIn? target lo hi (node i a p s x y ks cs :: above) cs
  | _, _ => none
/-- `around?` for a list of trees. -/
def aroundIn? (target lo hi : Nat) : (above : List ParseNode) → List ParseNode → Option (List ParseNode)
  | _, [] => none
  | above, k :: ks => match around? target lo hi above k with
    | some r => some r
    | none => aroundIn? target lo hi above ks
end

/-- The nodes of the tree `root` that `n` is in, the closest first. -/
def enclosing? (root n : ParseNode) : Option (List ParseNode) := around? n.id n.start n.stop [] root

/-- Whether a node is in another one, or is that one. -/
def isWithin (n outer : ParseNode) : Bool := (outer.enclosing? n).isSome

/-- Whether a node is an instance of one of the nonterminals. -/
def isInstanceOfAny (nts : List Name) (n : ParseNode) : Bool := nts.any fun nt => n.isInstance nt

/-- "nested, directly or indirectly (but not crossing function or `static` initialization block boundaries),
within" one of the nonterminals (§14.8.1, §14.9.1), from the nodes around a statement. A statement that is in a
function is in its |FunctionBody|. -/
def nestedWithin (nts : List Name) : (around : List ParseNode) → Bool
  | [] => false
  | n :: ns => match n.isInstanceOfAny nts with
    | true => true
    | false => match n.isInstanceOfAny [n%"FunctionBody", n%"ClassStaticBlockBody"] with
      | true => false
      | false => nestedWithin nts ns

/-! ## The operand of `delete` (§13.5.1.1) -/

/-- Whether the last symbol is a |PrivateIdentifier|. -/
def endsPrivate : List ParseNode → Bool
  | [] => false
  | k :: ks => match ks with
    | [] => k.isInstance n%"PrivateIdentifier"
    | _ :: _ => endsPrivate ks

mutual
/-- "a phrase that, if used in place of" the operand of `delete`, "would produce a Syntax Error": in strict mode
code an |IdentifierReference| or a member with a private name, and one of those between parentheses. "This rule
is recursively applied." An |OptionalExpression| is spoken of as its |OptionalChain|. -/
def isDeleteError : ParseNode → Bool
  | node _ a _ s _ _ ks cs => match cs with
    | c :: _ => isDeleteError c
    | [] => match lhs 8 a with
      | n%"IdentifierReference" => s
      | n%"ParenthesizedExpression" => isDeleteErrorAt 1 ks
      | n%"OptionalExpression" => isDeleteErrorAt 1 ks
      | n%"MemberExpression" => (s && endsPrivate ks) || isDeleteErrorOnly ks
      | n%"CallExpression" => (s && endsPrivate ks) || isDeleteErrorOnly ks
      | n%"OptionalChain" => s && endsPrivate ks
      | _ => isDeleteErrorOnly ks
  | _ => false
/-- `isDeleteError` for the only element of a list. -/
def isDeleteErrorOnly : List ParseNode → Bool
  | [] => false
  | k :: ks => match ks with
    | [] => isDeleteError k
    | _ :: _ => false
/-- `isDeleteError` for the element at a position. -/
def isDeleteErrorAt : Nat → List ParseNode → Bool
  | _, [] => false
  | 0, k :: _ => isDeleteError k
  | i + 1, _ :: ks => isDeleteErrorAt i ks
end

/-- Whether the children of two nodes are the same nodes. A node has the children of the one that it covers when their productions have the same
right-hand side: `( Expression )` is that of a |CoverParenthesizedExpressionAndArrowParameterList| and of a |ParenthesizedExpression|. -/
def sameNodes : List ParseNode → List ParseNode → Bool
  | [], [] => true
  | a :: as, b :: bs => match Nat.beq a.id b.id with
    | true => sameNodes as bs
    | false => false
  | _, _ => false

/-- The alternatives whose early error rules "are *not* applied" to what a text was first parsed as (§13.2.5.1): an |ObjectLiteral| with `a = 1` in
it, or with two entries for *"__proto__"*, can still be a pattern. -/
def exceptAtFirst (alt : Name) : Bool :=
  Nat.beq alt n%"PropertyDefinition.2" || Nat.beq alt n%"ObjectLiteral.2" || Nat.beq alt n%"ObjectLiteral.3"

mutual
/-- The nodes whose early error rules have to be asked when a tree is the result of a parse: "all of the early error rules of the productions
used to parse" the text (§5.2.4). A node of a cover grammar was parsed twice, and "All Early Error rules for _N_ and its derived productions also
apply to the _N_ that is covered by _P_" (§5.1.4), beside those of what _P_ was first parsed as. `first` says that the tree is inside of such a
first parse; what is an |ObjectLiteral| in the last parse too has all of its rules there. A node that both parses have is there once. -/
def earlyErrorNodes (first : Bool) : ParseNode → (rest : List ParseNode) → List ParseNode
  | node i a p s x y ks cs, rest =>
    let below := match cs with
      | [] => earlyErrorNodesList first ks rest
      | c :: cs => match sameNodes ks c.kids with
        | true => earlyErrorNodes first c (earlyErrorNodesList first cs rest)
        | false => earlyErrorNodesList true ks (earlyErrorNodes first c (earlyErrorNodesList first cs rest))
    match first && exceptAtFirst a with
    | true => below
    | false => node i a p s x y ks cs :: below
  | _, rest => rest
/-- `earlyErrorNodes` for a list of trees. -/
def earlyErrorNodesList (first : Bool) : List ParseNode → (rest : List ParseNode) → List ParseNode
  | [], rest => rest
  | k :: ks, rest => earlyErrorNodes first k (earlyErrorNodesList first ks rest)
end

end ParseNode

/-- Why a source text has no Parse Node. -/
inductive ParseFailure where
  /-- The text does not match the grammar; `at` is the first code unit that cannot be parsed. -/
  | syntaxError («at» : Nat)
  /-- The text uses a construct the parser does not implement yet (spec 004 FR17). -/
  | unsupported (what : Name)
  /-- The parser reached its bound on work. -/
  | limit
deriving DecidableEq, Repr

/-- What the machine needs from a parser (spec 015). The parser is a parameter because `Ecma` imports
nothing. -/
structure ParserOps where
  /-- Parses `src`, given as UTF-16 code units, as an instance of the nonterminal `goal` with the
  grammatical parameters `args`, inside strict mode code or not. Early errors are not checked here:
  their rules are algorithms, which the machine runs. -/
  parse : (goal args : Nat) → (strict : Bool) → (src : List Nat) → Except ParseFailure ParseNode

end Ecma
