import IsoC.Stop

/-!
# In which order an expression is evaluated

C23 6.5.1 and 5.2.2.4. An expression is a tree of operators, and the text says of few of them in which order their operands are evaluated. So an expression that is being evaluated is a tree in which some parts are done, and all that
could come next is a list, from which something outside of the program chooses. Every evaluation of a full expression has a number, and each part knows which ones are sequenced before its value: two that touch the same object, one
of which changes it, and neither of which comes before the other, leave the program without a meaning (C23 6.5.1p2), in whichever order they are done.

Nothing here knows what the operators are, so that C and C++ both use it.
-/

namespace IsoC

/-- The evaluations that a part of an expression has had, by their numbers. -/
structure Trace where
  /-- Those that are sequenced before the value of the part is computed (C23 6.5.1p1/2). -/
  settled : List Nat := []
  /-- The side effects that aren't: they are over at the next sequence point, and not before. -/
  loose : List Nat := []
  /-- What its value comes from, by numbers that whoever evaluates it gives: an operand of an operator counts, and what only chooses or comes before doesn't (C23 5.2.2.5p14/1, 5.2.2.5p14/2). -/
  sources : List Nat := []
deriving DecidableEq, Repr, Inhabited

namespace Trace

/-- Every evaluation of it. -/
def all (trace : Trace) : List Nat := trace.settled ++ trace.loose

/-- What two parts have had. -/
def join (a b : Trace) : Trace := ⟨a.settled ++ b.settled, a.loose ++ b.loose, if b.sources.isEmpty then a.sources else (a.sources ++ b.sources).eraseDups⟩

end Trace

/-- An expression, or what is left of one while it is evaluated. -/
inductive Expression (Op Operand : Type) where
  /-- It has been evaluated, or it was known from the beginning. -/
  | done (own : Operand) (trace : Trace := {})
  | node (operator : Op) (operands : List (Expression Op Operand))
  /-- First the condition, then a sequence point, and then one of the other two (C23 6.5.14p4, 6.5.15p4, 6.5.16p5/1). -/
  | branch (condition whenTrue whenFalse : Expression Op Operand)
  /-- First the one and then the other, with a sequence point between them (C23 6.5.18p2/1). -/
  | comma (first second : Expression Op Operand)
  /-- What is left of a `branch` or a `comma`: these evaluations are sequenced before every one of it. -/
  | after (evaluations : List Nat) (rest : Expression Op Operand)
  /-- A function runs that was called here. Nothing else of the expression happens until it returns (C23 6.5.3.3p8/2). -/
  | waiting (evaluations : List Nat)
deriving Repr, Inhabited

/-- How the operands of an operator are sequenced. -/
inductive Order where
  /-- Not at all (C23 6.5.1p3/2). -/
  | free
  /-- Each one before the next. -/
  | inTurn
  /-- One after the other, and nobody knows in which order: indeterminately (C23 5.2.2.4p3/4, 6.7.11p24). -/
  | oneByOne
deriving DecidableEq, Repr, Inhabited

/-- What the operators of a language are. -/
structure Operators (Op Operand : Type) where
  order : Op → Order
  /-- Whether the value of a condition is another one than 0. -/
  holds : Operand → Bool
  /-- Whether all side effects of the operands are over before the operator does anything: whether there is a sequence point, as in front of a call (C23 6.5.3.3p8/1, 5.2.2.4p3/5). -/
  isSequencePoint : Op → Bool
  /-- Whether an operator touches something that isn't among its operands, so that one could see when it is done. -/
  isAction : Op → Bool
  /-- Whether its result doesn't come from its operands (C23 5.2.2.5p14/3). -/
  isApart : Op → Bool := fun _ => false

/-- Something that can be done next. -/
structure Ready (Op Operand : Type) where
  operator : Op
  operands : List Operand
  /-- What its operands have had. -/
  trace : Trace
  /-- What each operand comes from. -/
  sources : List (List Nat) := []
  /-- What is sequenced before it (C23 5.2.2.4p3/1, 5.2.2.4p3/2). -/
  before : List Nat
  /-- Where it is in the expression: which operand, and so on. -/
  path : List Nat
  /-- The last evaluation of each operand: the load of an object, where its value is that of one. -/
  last : List (Option Nat) := []

namespace Expression

variable {Op Operand : Type}

/-- All evaluations that a part has had (C23 5.2.2.4p2). -/
def evaluations : Expression Op Operand → List Nat
  | .done _ trace => trace.all
  | .node _ operands => ofAll operands
  | .branch condition _ _ => condition.evaluations
  | .comma first _ => first.evaluations
  | .after before rest => before ++ rest.evaluations
  | .waiting before => before
where
  ofAll : List (Expression Op Operand) → List Nat
    | [] => []
    | first :: rest => first.evaluations ++ ofAll rest

/-- The operands and what they have had, when all of them are done. -/
def finished : List (Expression Op Operand) → Option (List Operand × Trace)
  | [] => some ([], {})
  | .done own trace :: rest => (finished rest).map fun (operands, all) => (own :: operands, trace.join all)
  | _ :: _ => none

/-- What the value of a part comes from that is done. -/
def sourcesOf : Expression Op Operand → List Nat
  | .done _ trace => trace.sources
  | _ => []

/-- The last evaluation that is sequenced before the value of a part. -/
def lastOf : Expression Op Operand → Option Nat
  | .done _ trace => trace.settled.getLast?
  | _ => none

/-- Whether a part is done with all of its side effects. `pending` are the evaluations that are still to come. -/
def isOver (pending : List Nat) : Expression Op Operand → Bool
  | .done _ trace => !trace.loose.any pending.contains
  | _ => false

/-- Whether anything of a part has happened. What is done from the beginning has had no evaluation. -/
def isStarted (own : Expression Op Operand) : Bool :=
  !own.evaluations.isEmpty

mutual

/-- What can be done next in a part of an expression. `before` is what is sequenced before all of it, and `path` is where it is, the last step first (C23 5.2.2.4p3). -/
def ready (language : Operators Op Operand) (pending : List Nat) (own : Expression Op Operand) (before path : List Nat) : List (Ready Op Operand) :=
  match own with
  | .done .. | .waiting _ => []
  | .branch condition _ _ => condition.ready language pending before (0 :: path)
  | .comma first _ => first.ready language pending before (0 :: path)
  | .after evaluations rest => rest.ready language pending (evaluations ++ before) (0 :: path)
  | .node operator operands =>
    match finished operands with
    | some (values, trace) =>
      if language.isSequencePoint operator && trace.loose.any pending.contains then []
      else [⟨operator, values, trace, operands.map sourcesOf, trace.settled ++ (if language.isSequencePoint operator then trace.loose else []) ++ before, path.reverse, operands.map lastOf⟩]
    | none =>
      match language.order operator with
      | .free => readyAll language pending operands before path 0
      | .inTurn => readyFirst language pending operands before path 0
      | .oneByOne =>
        -- What has begun is finished first. Nothing of one operand is unsequenced with anything of another one.
        let hasBegun := operands.any fun own => own.isStarted && !own.isOver pending
        readyEach language pending (operands.map evaluations) operands before path 0 hasBegun

/-- What can be done next in any of some operands. -/
def readyAll (language : Operators Op Operand) (pending : List Nat) (operands : List (Expression Op Operand)) (before path : List Nat) (at_ : Nat) : List (Ready Op Operand) :=
  match operands with
  | [] => []
  | first :: rest => first.ready language pending before (at_ :: path) ++ readyAll language pending rest before path (at_ + 1)

/-- The first operand that isn't over, behind all those in front of it (C23 5.2.2.4p3/2). -/
def readyFirst (language : Operators Op Operand) (pending : List Nat) (operands : List (Expression Op Operand)) (before path : List Nat) (at_ : Nat) : List (Ready Op Operand) :=
  match operands with
  | [] => []
  | first :: rest =>
    if first.isOver pending then readyFirst language pending rest (first.evaluations ++ before) path (at_ + 1)
    else first.ready language pending before (at_ :: path)

/-- What can be done next in each operand, or in the one that has begun. `all` are the evaluations of all operands, and for one of them those of the others are sequenced before what comes. -/
def readyEach (language : Operators Op Operand) (pending : List Nat) (all : List (List Nat)) (operands : List (Expression Op Operand)) (before path : List Nat) (at_ : Nat) (hasBegun : Bool) : List (Ready Op Operand) :=
  match operands with
  | [] => []
  | first :: rest =>
    let rest := readyEach language pending all rest before path (at_ + 1) hasBegun
    if hasBegun && !(first.isStarted && !first.isOver pending) then rest
    else first.ready language pending ((all.eraseIdx at_).flatten ++ before) (at_ :: path) ++ rest
end

/-- The expression with something else at a place. -/
def put (own new : Expression Op Operand) : (path : List Nat) → Expression Op Operand
  | [] => new
  | step :: path =>
    match own with
    | .node operator operands => .node operator (putIn operands step path)
    | .branch condition a b => .branch (condition.put new path) a b
    | .comma first second => .comma (first.put new path) second
    | .after evaluations rest => .after evaluations (rest.put new path)
    | own => own
where
  putIn : List (Expression Op Operand) → Nat → List Nat → List (Expression Op Operand)
    | [], _, _ => []
    | first :: rest, 0, path => first.put new path :: rest
    | first :: rest, at_ + 1, path => first :: putIn rest at_ path

/-- What a function has returned, at the place where it was called. All evaluations of its arguments, and the call itself, are sequenced before the value (C23 6.5.3.3p8). -/
def resume (result : Operand) (sources : List Nat) : Expression Op Operand → Expression Op Operand
  | .waiting evaluations => .done result ⟨evaluations, [], sources⟩
  | .node operator operands => .node operator (resumeAll operands)
  | .branch condition a b => .branch (condition.resume result sources) a b
  | .comma first second => .comma (first.resume result sources) second
  | .after evaluations rest => .after evaluations (rest.resume result sources)
  | own => own
where
  resumeAll : List (Expression Op Operand) → List (Expression Op Operand)
    | [] => []
    | first :: rest => first.resume result sources :: resumeAll rest

mutual

/-- An expression as far as it goes by itself: an operator that touches nothing computes its result as soon as its operands are there, since nobody could see when it did; a condition chooses, and a comma goes on. What can't be computed
stops (C23 5.2.2.5p14/4 to 5.2.2.5p14/6). -/
def reduce {m : Type → Type} [Monad m] (language : Operators Op Operand) (compute : Op → List Operand → m Operand) (pending : List Nat) (own : Expression Op Operand) : m (Expression Op Operand) := do
  match own with
  | .done .. | .waiting _ => return own
  | .node operator operands =>
    let operands ← reduceAll language compute pending operands
    match finished operands with
    | some (values, trace) => if language.isAction operator then return .node operator operands else return .done (← compute operator values) (if language.isApart operator then { trace with sources := [] } else trace)
    | none => return .node operator operands
  | .branch condition a b =>
    match ← condition.reduce language compute pending with
    | .done value trace =>
      if trace.loose.any pending.contains then return .branch (.done value trace) a b
      if language.holds value then return over trace (← a.reduce language compute pending) else return over trace (← b.reduce language compute pending)
    | condition => return .branch condition a b
  | .comma first second =>
    match ← first.reduce language compute pending with
    | .done value trace => if trace.loose.any pending.contains then return .comma (.done value trace) second else return over trace (← second.reduce language compute pending)
    | first => return .comma first second
  | .after evaluations rest => return over { settled := evaluations } (← rest.reduce language compute pending)
where
  /-- What is left behind a sequence point. -/
  over (trace : Trace) : Expression Op Operand → Expression Op Operand
    | .done value own => .done value ⟨trace.all ++ own.settled, own.loose, own.sources⟩
    | rest => if trace.all.isEmpty then rest else .after trace.all rest

/-- The same for some operands. -/
def reduceAll {m : Type → Type} [Monad m] (language : Operators Op Operand) (compute : Op → List Operand → m Operand) (pending : List Nat) (operands : List (Expression Op Operand)) : m (List (Expression Op Operand)) := do
  match operands with
  | [] => return []
  | first :: rest =>
    let first ← first.reduce language compute pending
    return first :: (← reduceAll language compute pending rest)

end

end Expression

/-- An evaluation that has touched an object: which bits, and whether it was a side effect (C23 5.2.2.4p2). -/
structure Touched where
  number : Nat
  /-- The first bit, counted from that of the address 0, and how many there are. -/
  start : Nat
  size : Nat
  /-- C23 5.2.2.4p2/2 -/
  isSideEffect : Bool
deriving DecidableEq, Repr, Inhabited

/-- Whether two evaluations touch the same object, and one of them changes it. -/
def Touched.conflicts (a b : Touched) : Bool :=
  (a.isSideEffect || b.isSideEffect) && a.start < b.start + b.size && b.start < a.start + a.size

/-- C23 6.5.1p2/1: whether an evaluation is unsequenced with one that has been, and touches what that has touched (C23 5.2.2.4p3/3). -/
def isUnsequenced (events : List Touched) (before : List Nat) (own : Touched) : Bool :=
  events.any fun other => other.conflicts own && !before.contains other.number

end IsoC
