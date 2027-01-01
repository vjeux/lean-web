import Ecma.Machine.Bind
import Ecma.Machine.Prim.Nodes

/-!
# The value in a part of a JSON text

`JSON.parse` with a reviver goes along the Parse Nodes of its text while it goes over the values (CreateJSONParseRecord, §25.5.1.1). In each of them ShallowestContainedJSONValue looks for the node
of the literal: level by level from the top, and at each node it asks for seven nonterminals, one after the other, whether the node contains one (§8.5.1). Between an element of a list and its
number are 22 nodes, and a list nests as deep as it is long, so each of these questions at the top of a list goes over all of it.

Contains says of a node whether one of those below is an instance of the nonterminal, unless one has a rule of its own, as functions and classes have. So where there is none, one look at the tree
answers all seven (`EcmaEngine.JsonCorrect`).
-/

namespace Ecma.ParseNode

mutual
/-- Whether `p` is so of a node in a tree, the tree itself included. -/
def anyNode (p : ParseNode → Bool) : ParseNode → Bool
  | node i a ps s x y ks cs => p (node i a ps s x y ks cs) || anyNodeIn p ks
  | _ => false
/-- `anyNode` for a list of trees. -/
def anyNodeIn (p : ParseNode → Bool) : List ParseNode → Bool
  | [] => false
  | k :: ks => anyNode p k || anyNodeIn p ks
end

/-! ### In a loop

A list in a JSON text nests as deep as it is long. -/

/-- How much is left. -/
noncomputable def weightOf : List (List ParseNode) → Nat
  | [] => 0
  | ks :: more => 2 * sizeOf ks + weightOf more

/-- `anyNodeIn` for the trees `ks` and for those of the lists in `more`. -/
def anyLoop (p : ParseNode → Bool) (ks : List ParseNode) (more : List (List ParseNode)) : Bool :=
  match ks with
  | [] => match more with
    | [] => false
    | ks :: more => anyLoop p ks more
  | node i a ps s x y ks' cs :: ks => match p (node i a ps s x y ks' cs) with
    | true => true
    | false => anyLoop p ks' (ks :: more)
  | .absent :: ks => anyLoop p ks more
  | .term _ _ :: ks => anyLoop p ks more
termination_by 2 * sizeOf ks + weightOf more
decreasing_by all_goals simp only [weightOf, List.cons.sizeOf_spec, List.nil.sizeOf_spec, node.sizeOf_spec]; omega

theorem anyLoop_eq (p : ParseNode → Bool) (ks : List ParseNode) (more : List (List ParseNode)) : anyLoop p ks more = (anyNodeIn p ks || more.any (anyNodeIn p)) := by
  fun_induction anyLoop p ks more with
  | case1 => rfl
  | case2 ks more ih => rw [ih, anyNodeIn, List.any_cons, Bool.false_or]
  | case3 more i a ps s x y ks' cs ks hp => rw [anyNodeIn, anyNode, hp]; rfl
  | case4 more i a ps s x y ks' cs ks hp ih => rw [ih, anyNodeIn, anyNode, hp, List.any_cons, Bool.false_or, Bool.or_assoc]
  | case5 more ks ih => rw [ih, anyNodeIn, anyNode, Bool.false_or]; exact nofun
  | case6 more _ _ ks ih => rw [ih, anyNodeIn, anyNode, Bool.false_or]; exact nofun

/-- `anyNodeIn`, in a loop. -/
def anyNodeInByLoop (p : ParseNode → Bool) (ks : List ParseNode) : Bool := anyLoop p ks []

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem anyNodeIn_eq : @anyNodeIn = @anyNodeInByLoop := by
  funext p ks; rw [anyNodeInByLoop, anyLoop_eq]; exact (Bool.or_false _).symm

/-- `anyNode`, in a loop. -/
def anyNodeByLoop (p : ParseNode → Bool) (n : ParseNode) : Bool := anyLoop p [n] []

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem anyNode_eq : @anyNode = @anyNodeByLoop := by
  funext p n; rw [anyNodeByLoop, anyLoop_eq, anyNodeIn, anyNodeIn]; exact ((Bool.or_false _).trans (Bool.or_false _)).symm

/-! ### One question for several -/

mutual
theorem anyNode_or (p q : ParseNode → Bool) : ∀ n, anyNode (fun n => p n || q n) n = (anyNode p n || anyNode q n)
  | node i a ps s x y ks cs => by
    rw [anyNode, anyNode, anyNode, anyNodeIn_or p q ks]
    cases p (node i a ps s x y ks cs) <;> cases q (node i a ps s x y ks cs) <;> cases anyNodeIn p ks <;> rfl
  | absent => by rw [anyNode, anyNode, anyNode] <;> first | rfl | exact nofun
  | term _ _ => by rw [anyNode, anyNode, anyNode] <;> first | rfl | exact nofun
theorem anyNodeIn_or (p q : ParseNode → Bool) : ∀ ks, anyNodeIn (fun n => p n || q n) ks = (anyNodeIn p ks || anyNodeIn q ks)
  | [] => rfl
  | k :: ks => by
    rw [anyNodeIn, anyNodeIn, anyNodeIn, anyNode_or p q k, anyNodeIn_or p q ks]
    cases anyNode p k <;> cases anyNode q k <;> cases anyNodeIn p ks <;> rfl
end

mutual
theorem anyNode_no : ∀ n, anyNode (fun _ => false) n = false
  | node _ _ _ _ _ _ ks _ => by rw [anyNode, anyNodeIn_no ks]; rfl
  | absent => by rw [anyNode]; exact nofun
  | term _ _ => by rw [anyNode]; exact nofun
theorem anyNodeIn_no : ∀ ks, anyNodeIn (fun _ => false) ks = false
  | [] => rfl
  | k :: ks => by rw [anyNodeIn, anyNode_no k, anyNodeIn_no ks]; rfl
end

/-- Whether one of several nonterminals is there is one question. -/
theorem anyNodeIn_any (ks : List ParseNode) : ∀ types : List Name, anyNodeIn (fun n => types.any fun type => Nat.beq n.nonterminal type) ks = types.any fun type => anyNodeIn (·.isInstance type) ks
  | [] => anyNodeIn_no ks
  | type :: types => by
    have := anyNodeIn_or (·.isInstance type) (fun n => types.any fun type => Nat.beq n.nonterminal type) ks
    rw [List.any_cons, ← anyNodeIn_any ks types]
    exact this

end Ecma.ParseNode

namespace Ecma.Machine

open ParseNode (anyNode anyNodeIn)

variable {M : Model}

/-- The nonterminals that ShallowestContainedJSONValue asks for, in the order in which it does (step 2). -/
def jsonTypes : List Name :=
  [n%"NullLiteral", n%"BooleanLiteral", n%"NumericLiteral", n%"StringLiteral", n%"ArrayLiteral", n%"ObjectLiteral", n%"UnaryExpression"]

/-- Whether a node is an instance of one of them. -/
def isJsonType (n : ParseNode) : Bool := match n.nonterminal with
  | nt => jsonTypes.any fun type => Nat.beq nt type

/-- Whether an operation has a rule of its own for a node. -/
def hasRule (table : SdoTable) : ParseNode → Bool
  | .node _ a _ _ _ _ ks _ => (ruleOf table a ks).isSome
  | _ => false

/-- Whether the definition of Contains for a node without a rule is that of the text (§8.5.1), which this is about. -/
def hasDefault (table : SdoTable) : Bool := match table.otherwise with
  | some r => Nat.beq r.proc n%"Contains@otherwise" && r.kids.isEmpty
  | none => false

/-- _unaryExpression_ after a look at the node `c`: it is that one "if the parent of _candidate_ is not an instance of |UnaryExpression|". Nothing when the tree doesn't say what is around `c`. -/
def unaryAfter (σ : M.Store) (t : Ref) (c : ParseNode) (unary : Option ParseNode) : Option (Option ParseNode) :=
  match c.isInstance n%"UnaryExpression" with
  | false => some unary
  | true => match Prim.around σ t c with
    | none => none
    | some (p :: _) => match p.isInstance n%"UnaryExpression" with
      | true => some unary
      | false => some (some c)
    | some [] => some (some c)

/-- Look at the nodes in the queue, one after the other: the first literal is the one that is asked for, and for a number that is the |UnaryExpression| around it, which has its sign. The children of a node
come last into the queue, when something that is asked for is below it. In the tree of a JSON text a value is some 25 nodes away, and `fuel` bounds how many are looked at. -/
def shallowestFrom (σ : M.Store) (t : Ref) : (fuel : Nat) → (unary : Option ParseNode) → (queue : List ParseNode) → Option (Option ParseNode)
  | 0, _, _ => none
  | fuel + 1, unary, queue => match queue with
    | [] => some none
    | c :: queue => match c.nonterminal with
      | nt => match [n%"NullLiteral", n%"BooleanLiteral", n%"StringLiteral", n%"ArrayLiteral", n%"ObjectLiteral"].any fun type => Nat.beq nt type with
        | true => some (some c)
        | false => match Nat.beq nt n%"NumericLiteral" with
          | true => some unary
          | false => match unaryAfter σ t c unary with
            | none => none
            | some unary => match anyNodeIn isJsonType c.kids with
              | true => shallowestFrom σ t fuel unary (queue ++ c.kids.filter (·.present))
              | false => shallowestFrom σ t fuel unary queue

/-- _unaryExpression_, as a value: it is ~empty~ at first. -/
def unaryValue (t : Ref) : Option ParseNode → Value M
  | some n => .node t n
  | none => Prim.empty

/-- What ShallowestContainedJSONValue returns for a node, when that is known. The running execution context `c` has to have a function, for the steps ask for it. -/
def shallowestValue (P : Program) (σ : M.Store) (c t : Ref) (root : ParseNode) : Option (Value M) :=
  match P.sdos.find? n%"Contains" with
  | some table => match isThere (M.field σ c n%"Function") && hasDefault table && !anyNode (hasRule table) root with
    | true => match shallowestFrom σ t 1000 none [root] with
      | some found => some (unaryValue t found)
      | none => none
    | false => none
  | none => none

end Ecma.Machine
