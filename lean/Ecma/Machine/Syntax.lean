import Ecma.Gather

/-!
# What the text asks of a source text in prose

Two questions about a Parse Node that ECMA-262 states without steps: whether a body starts with a Use Strict
Directive (§11.2.1), and which functions Annex B.3.2 also declares as `var`s.
-/

namespace Ecma.Machine

/-- The Parse Nodes a node reaches through only children, as long as the text is the same: the node itself,
then the chain below it. `true` when one is an instance of `nt`. -/
def isJust (nt : Name) (start stop : Nat) : ParseNode → Bool
  | .node _ a _ _ x y ks _ => match Nat.beq x start && Nat.beq y stop with
    | false => false
    | true => match Nat.beq (ParseNode.lhs 8 a) nt with
      | true => true
      | false => match ks with
        | [k] => isJust nt start stop k
        | _ => false
  | _ => false

/-- An |ExpressionStatement| that "consists entirely of a |StringLiteral| token followed by a semicolon" (§11.2.1): where the
token is. The item is the statement, or the node it stands for by a chain of productions with one symbol each. -/
def directive? (n : ParseNode) : Option (Nat × Nat) :=
  match n.as? n%"ExpressionStatement" with
  | some s => match s.kids with
    | e :: _ => match isJust n%"StringLiteral" e.start e.stop e with
      | true => some (e.start, e.stop)
      | false => none
    | [] => none
  | none => none

/-- Where the tokens of the Directive Prologue are: "the longest sequence of |ExpressionStatement|s occurring
as the initial |StatementListItem|s or |ModuleItem|s" that are directives (§11.2.1). The parser finds it as well, in its own trees
(`EcmaParse.Finish.prologue`), to know which code is strict. Nothing proves that the two find the same. -/
def prologue : List ParseNode → List (Nat × Nat)
  | [] => []
  | n :: ns => match directive? n with
    | some d => d :: prologue ns
    | none => []

/-- `prologue` in a loop. -/
def prologueLoop : (done : List (Nat × Nat)) → List ParseNode → List (Nat × Nat)
  | done, [] => done.reverse
  | done, n :: ns => match directive? n with
    | some d => prologueLoop (d :: done) ns
    | none => done.reverse

theorem prologueLoop_eq : ∀ (ns : List ParseNode) (done : List (Nat × Nat)), prologueLoop done ns = done.reverse ++ prologue ns
  | [], done => by simp [prologueLoop, prologue]
  | n :: ns, done => by
    rw [prologueLoop, prologue]
    split
    · rw [prologueLoop_eq ns]; simp
    · simp

def prologueByLoop (ns : List ParseNode) : List (Nat × Nat) := prologueLoop [] ns

@[csimp] theorem prologue_eq : @prologue = @prologueByLoop := by
  funext ns; rw [prologueByLoop, prologueLoop_eq]; rfl

/-- The items of a body: the |ModuleItem|s of a |ModuleBody|, and otherwise the |StatementListItem|s of a |ScriptBody| or a
|FunctionBody|. A |ModuleBody| has only |ModuleItem|s, and the others have no |ModuleItem| at all, so one walk is enough. -/
def bodyItems (n : ParseNode) : List ParseNode :=
  match n.isInstance n%"ModuleBody" with
  | true => n.items n%"ModuleItem" []
  | false => n.items n%"StatementListItem" []

/-- Whether a nonterminal is the code of a function or class of its own: "Contains" does not look into it
(§8.5.1), except for what a statement cannot be in. -/
def isOwnCode (nt : Name) : Bool :=
  [n%"FunctionExpression", n%"GeneratorDeclaration", n%"GeneratorExpression",
    n%"AsyncFunctionDeclaration", n%"AsyncFunctionExpression", n%"AsyncGeneratorDeclaration",
    n%"AsyncGeneratorExpression", n%"ArrowFunction", n%"AsyncArrowFunction", n%"MethodDefinition",
    n%"ClassBody"].any (Nat.beq nt)

/-- Whether the |StatementList| of an instance of this nonterminal can hold functions that Annex B.3.2 speaks
of. A function that is the body of an |IfStatement| is "as if it was wrapped in a |BlockStatement|"
(Annex B.3.3). -/
def isBlockLike (nt : Name) : Bool :=
  [n%"Block", n%"CaseClause", n%"DefaultClause", n%"IfStatement"].any (Nat.beq nt)

/-- Whether a node of this nonterminal stands between a |StatementList| and the declarations directly in
it, or those with only labels in front of them. -/
def isListPart (nt : Name) : Bool :=
  [n%"StatementList", n%"StatementListItem", n%"Declaration", n%"HoistableDeclaration", n%"Statement", n%"LabelledStatement",
    n%"LabelledItem"].any (Nat.beq nt)

mutual
/-- "each |FunctionDeclaration| _f_ that is directly contained in the |StatementList| of any |Block|,
|CaseClause|, or |DefaultClause| _x_ such that _code_ Contains _x_ is *true*" (Annex B.3.2.1), and those with a label
(`labelled-function-in-a-block` in DIFFERENCES.md), in front of `rest`. `direct` when the closest node around that is not part of a list is one of those. -/
def legacyFunctions (direct : Bool) : ParseNode → (rest : List ParseNode) → List ParseNode
  | .node i a p s x y ks cs, rest =>
    match Nat.beq (ParseNode.lhs 8 a) n%"FunctionDeclaration" with
    | true => match direct with
      | true => .node i a p s x y ks cs :: rest
      | false => rest
    | false => match isOwnCode (ParseNode.lhs 8 a) with
      | true => rest
      | false => match isListPart (ParseNode.lhs 8 a) with
        | true => legacyFunctionsIn direct ks rest
        | false => legacyFunctionsIn (isBlockLike (ParseNode.lhs 8 a)) ks rest
  | _, rest => rest
/-- `legacyFunctions` for a list of trees. -/
def legacyFunctionsIn (direct : Bool) : List ParseNode → (rest : List ParseNode) → List ParseNode
  | [], rest => rest
  | k :: ks, rest => legacyFunctions direct k (legacyFunctionsIn direct ks rest)
end

/-! ### In a loop

A tree can be as deep as its text is long (`Ecma.ParseNode.gather`). -/

def legacyTakes (direct : Bool) : ParseNode → Bool
  | .node _ a .. => direct && Nat.beq (ParseNode.lhs 8 a) n%"FunctionDeclaration"
  | _ => false

/-- What `legacyFunctions` looks at next after a node. -/
def legacyPush (direct : Bool) (n : ParseNode) (left : ParseNode.Left Bool) : ParseNode.Left Bool := match n with
  | .node _ a _ _ _ _ ks _ => match Nat.beq (ParseNode.lhs 8 a) n%"FunctionDeclaration" || isOwnCode (ParseNode.lhs 8 a) with
    | true => left
    | false => match isListPart (ParseNode.lhs 8 a) with
      | true => ParseNode.pushAll direct ks left
      | false => ParseNode.pushAll (isBlockLike (ParseNode.lhs 8 a)) ks left
  | _ => left

theorem legacyPush_down (direct : Bool) (n : ParseNode) (left : ParseNode.Left Bool) :
    ParseNode.weight (legacyPush direct n left) < ParseNode.weight ((direct, n) :: left) := by
  cases n with
  | node i a p s x y ks cs =>
    have h₁ := ParseNode.weight_pushAll direct ks left
    have h₂ := ParseNode.weight_pushAll (isBlockLike (ParseNode.lhs 8 a)) ks left
    simp only [legacyPush, ParseNode.weight, ParseNode.node.sizeOf_spec]
    split
    · omega
    · split <;> omega
  | _ => simp only [legacyPush, ParseNode.weight]; omega

/-- `legacyFunctions`, in a loop. -/
def legacyFunctionsByLoop (direct : Bool) (n : ParseNode) (rest : List ParseNode) : List ParseNode :=
  ParseNode.gather legacyTakes legacyPush legacyPush_down rest [] [(direct, n)]

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem legacyFunctions_eq : @legacyFunctions = @legacyFunctionsByLoop := by
  funext direct n rest
  have absent (d : Bool) (r : List ParseNode) : legacyFunctions d .absent r = r := by rw [legacyFunctions]; exact nofun
  have term (d : Bool) (u v : Nat) (r : List ParseNode) : legacyFunctions d (.term u v) r = r := by rw [legacyFunctions]; exact nofun
  refine .trans rfl (ParseNode.gather_eq (F := legacyFunctions) (fun direct n left => ?_) [] [(direct, n)]).symm
  have below := ParseNode.all_pushAll (F := legacyFunctions) (G := legacyFunctionsIn) rest (fun _ _ => by rw [legacyFunctionsIn]) (fun _ _ _ _ => by rw [legacyFunctionsIn])
    absent term
  cases n with
  | absent => exact absent ..
  | term => exact term ..
  | node i a p s x y ks cs =>
    conv => lhs; unfold legacyFunctions
    simp only [legacyTakes, legacyPush]
    cases Nat.beq (ParseNode.lhs 8 a) n%"FunctionDeclaration" with
    | true => cases direct <;> rfl
    | false =>
      simp only [Bool.and_false, Bool.false_or]
      cases isOwnCode (ParseNode.lhs 8 a) with
      | true => rfl
      | false => cases isListPart (ParseNode.lhs 8 a) <;> exact (below ..).symm

end Ecma.Machine
