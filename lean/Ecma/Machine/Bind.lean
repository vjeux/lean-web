import Ecma.Machine.Eval

/-!
# Parameters

How an algorithm's locals start: its arguments bound to its parameters, and no value for the others.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- The values of the parameters (§5.2): an optional one that is not given is not present, and a rest
parameter "captures all of the arguments provided following the required and optional parameters into a
List". One that others follow, as in Function ( ..._parameterArgs_, _bodyArg_ ), leaves the last arguments to
them: "The last argument (if any) specifies the body …; any preceding arguments specify formal parameters"
(§20.2.1.1). -/
def bindArgs (lenient : Bool) : List ParamMode → List (Value M) → M.Store → Res M (List (Value M))
  | [], [], σ => .ok [] σ
  | [], _ :: _, σ => match lenient with
    | true => .ok [] σ
    | false => .fail (.stuck n%"too many arguments") σ
  | .rest :: ps, args, σ => match Prim.newList (args.take (args.length - ps.length)) σ with
    | .ok v σ => prependTo v (bindArgs lenient ps (args.drop (args.length - ps.length)) σ)
    | .fail why σ => .fail why σ
  | .required :: ps, [], σ => match lenient with
    | true => prependTo .undefined (bindArgs lenient ps [] σ)
    | false => .fail (.stuck n%"missing argument") σ
  | .optional :: ps, [], σ => prependTo .absent (bindArgs lenient ps [] σ)
  | _ :: ps, v :: args, σ => prependTo v (bindArgs lenient ps args σ)

/-- The field of a text's record that has the steps to perform when the node `n` is evaluated, if they are not those
of the standard's rule (Annex B.3.2). No other field has such a name: a name has the bytes of its text, and the last one here is zero. -/
def evaluationOf (n : ParseNode) : Name := (n%"Evaluation" * 2 ^ 64 + n.id) * 256

/-- The locals of an algorithm when it starts: its parameters, then locals without a value. -/
def initialLocals (vs : List (Value M)) (size : Nat) : Locals M :=
  ⟨pad vs size⟩
where
  /-- The values, then as many `absent` as it takes to have `n` in all. -/
  pad : List (Value M) → Nat → List (Value M)
    | [], n => List.replicate n .absent
    | v :: vs, n => v :: pad vs (n - 1)

/-! ## The rule for a Parse Node -/

/-- The first rule that is for a node with these children. -/
def ruleFor (kids : List ParseNode) : List Rule → Option Rule
  | [] => none
  | r :: rs => match presentAs kids r.optionals with
    | true => some r
    | false => ruleFor kids rs

/-- How many of the children are instances of nonterminals. -/
def countNodes : List ParseNode → Nat
  | [] => 0
  | .node .. :: ks => countNodes ks + 1
  | _ :: ks => countNodes ks

/-- The rule for an alternative and these children, if the operation has one. -/
def ruleOf (op : SdoTable) (alt : Name) (kids : List ParseNode) : Option Rule :=
  match op.rules.find? alt with
  | some rs => ruleFor kids rs
  | none => none

mutual
/-- The rule a syntax-directed operation applies to a Parse Node, and the node it is applied to. Without
a rule for the node's alternative that is the default definition of the operation if it has one, and
otherwise the rule for the only instance of a nonterminal among the children: "all chain productions have
an implicit definition for every operation … The implicit definition simply reapplies the same operation
with the same parameters, if any, to the chain production's sole right-hand side nonterminal and then
returns the result" (§5.2.3). -/
def findRule (op : SdoTable) : ParseNode → Option (Rule × ParseNode)
  | .node i a p s x y ks cs =>
    match ruleOf op a ks with
    | some r => some (r, .node i a p s x y ks cs)
    | none => match op.otherwise with
      | some r => some (r, .node i a p s x y ks cs)
      | none => match Nat.beq (countNodes ks) 1 with
        | true => findOnly op ks
        | false => none
  | _ => none
/-- `findRule` for the only instance of a nonterminal in the list. -/
def findOnly (op : SdoTable) : List ParseNode → Option (Rule × ParseNode)
  | [] => none
  | k :: ks => match findRule op k with
    | some r => some r
    | none => findOnly op ks
end

end Ecma.Machine
