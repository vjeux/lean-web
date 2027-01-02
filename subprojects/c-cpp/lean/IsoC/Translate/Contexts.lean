import IsoC.Core

/-!
# Where `setjmp` can be called

C23 7.13.2.1p4 and 7.13.2.1p5: as a whole expression of a statement, or as a whole controlling expression, or what `!` or a comparison with a constant there makes of it. Anywhere else a call has no meaning as soon as one comes to it.
-/

namespace IsoC

namespace Contexts

/-- An expression without the conversions around it. -/
def bare : Expr → Expr
  | .node (.convert ..) [own] => bare own
  | .node .forget [own] => bare own
  | own => own

/-- Whether an expression is a call of the function with this number. -/
def isCallOf (number : Nat) (own : Expr) : Bool :=
  match bare own with
  | .node (.call ..) (.node (.address _) [.node (.function function _) _] :: _) => function = number
  | _ => false

/-- Whether an expression is an integer constant. -/
def isConstant (own : Expr) : Bool :=
  match bare own with
  | .done (.value (.integer _)) _ => true
  | _ => false

/-- C23 7.13.2.1p4/1 to 7.13.2.1p4/3, 7.13.2.1p4/5 -/
def isAllowed (number : Nat) (isControlling : Bool) (own : Expr) : Bool :=
  isCallOf number own || (isControlling && match bare own with
    -- C23 7.13.2.1p4/4
    | .node (.truth true) [operand] => isCallOf number operand
    | .node (.binary operator ..) [a, b] => operator.isComparison && ((isCallOf number a && isConstant b) || (isConstant a && isCallOf number b))
    | _ => false)

mutual

/-- The expression with something without a meaning at each call of the function (C23 7.13.2.1p5). -/
def stopped (number : Nat) : Expr → Expr
  | .node operator operands => if isCallOf number (.node operator operands) then .node (.stop (.undefined ⟨"7.13.2.1", 5⟩)) [] else .node operator (stoppedAll number operands)
  | .branch condition a b => .branch (stopped number condition) (stopped number a) (stopped number b)
  | .comma first second => .comma (stopped number first) (stopped number second)
  | .after evaluations rest => .after evaluations (stopped number rest)
  | own => own

/-- The same for some expressions. -/
def stoppedAll (number : Nat) : List Expr → List Expr
  | [] => []
  | first :: rest => stopped number first :: stoppedAll number rest

end

/-- The same only where `setjmp` stands in another context than these (C23 7.13.2.1p4). -/
def checked (number : Nat) (isControlling : Bool) (own : Expr) : Expr := if isAllowed number isControlling own then own else stopped number own

mutual

/-- A statement with its expressions seen to. -/
def ofStatement (number : Nat) : Statement → Statement
  | .expression own => .expression (checked number false own)
  | .atLeast parameter element count => .atLeast parameter element (stopped number count)
  | .block own objects body => .block own objects (ofAll number body)
  | .if_ condition a b => .if_ (checked number true condition) (ofStatement number a) (ofStatement number b)
  | .loop isAfter condition step body mayEnd => .loop isAfter (condition.map (checked number true)) (step.map (stopped number)) (ofStatement number body) mayEnd
  | .switch value cases default body => .switch (checked number true value) cases default (ofStatement number body)
  | .label own body => .label own (ofStatement number body)
  | .return_ value => .return_ (value.map (stopped number))
  | own => own

/-- The same for some statements. -/
def ofAll (number : Nat) : List Statement → List Statement
  | [] => []
  | first :: rest => ofStatement number first :: ofAll number rest

end

end Contexts

/-- The functions of a program with each call of `setjmp` seen to. -/
def checkedJumps (functions : Array Function) : Array Function :=
  match functions.findIdx? fun own => own.name = "__iso_setjmp" && own.body.isNone with
  | none => functions
  | some number => functions.map fun own => { own with body := own.body.map (Contexts.ofStatement number) }

end IsoC
