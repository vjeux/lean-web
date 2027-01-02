import Shaders.Glsl.Compile
import Shaders.Wgsl.Run.Memory

/-!
# Running a shader

What expressions, statements and calls do for one vertex or one fragment (GLSL ES 3.00 §5, §6). What a shader cannot know by itself, a texel or what its neighbors have, it asks for. The units are those of
GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-- What an invocation cannot do alone: a texture function (§8.8) with the variable of its sampler, or a derivative (§8.9). -/
inductive Request where
  | texture (name : String) (sampler : String) (type : Ty) (arguments : List Value) (types : List Ty) (result : Ty)
  | derivative (name : String) (type : Ty) (precision : Precision) (value : Value)
deriving Inhabited

/-- Where an invocation is: its statement in the outermost list and in each list inside of it, with the rounds of loops and the ways of branches, and how much of an expression is done. The innermost one
comes first. Invocations of one shader are at the same point where they have taken the same path to it [3.10.2/1, 2, 7], or have come together again behind other ones [3.10.2/3, 6]. -/
abbrev Point := List Nat

/-- Whether a point comes before another one. -/
def Point.before (a b : Point) : Bool := go a.reverse b.reverse
where
  go : List Nat → List Nat → Bool
    | _, [] => false
    | [], _ => true
    | m :: a, n :: b => m < n || m = n && go a b

/-- An invocation, or a part of it: what it does next depends on the answers. -/
inductive Task (α : Type) where
  | done (is : α)
  /-- It was left: by `discard`, or because something is not there, with why. `isUnsure`: it need not have been. -/
  | left (why : Option String) (isUnsure : Bool)
  | ask (request : Request) (point : Point) (next : Value → Task α)
  /-- Both ways are right, and the first one is taken. -/
  | either (next : Bool → Task α)

namespace Task

def bind {α β : Type} : Task α → (α → Task β) → Task β
  | done a, f => f a
  | left why isUnsure, _ => left why isUnsure
  | ask r point next, f => ask r point fun v => (next v).bind f
  | either next, f => either fun isFirst => (next isFirst).bind f

instance : Monad Task where
  pure := done
  bind := bind

end Task

/-- The memory of an invocation: the variables of the functions that run, by their numbers, and those of the outermost scope. Both are its own [4.3.1/2, 3]. -/
structure Memory where
  locals : Std.HashMap Nat Value := {}
  globals : Std.HashMap Variable Value := {}
  /-- Something that the text leaves open has decided what ran, so that everything here can be otherwise. -/
  isUnsure : Bool := false
  point : Point := [0]
deriving Inhabited

abbrev Run := StateT Memory Task

/-- The point behind something. -/
private def Point.next : Point → Point
  | n :: rest => (n + 1) :: rest
  | [] => [1]

def Run.ask (r : Request) : Run Value := fun s => .ask r s.point fun v => .done (v, { s with point := s.point.next })

/-- Run a part that not every invocation has to come by: `which` of some ways it is. Behind it all of them are at the same point. -/
def Run.within {α : Type} (which : Nat) (run : Run α) : Run α := do
  let before := (← get).point
  modify fun s => { s with point := 0 :: which :: before }
  let a ← run
  modify fun s => { s with point := before.next }
  return a

/-- Run the statement with this number in a list. -/
def Run.statement {α : Type} (n : Nat) (run : Run α) : Run α := do
  let before := (← get).point.drop 1
  modify fun s => { s with point := 0 :: n :: before }
  let a ← run
  modify fun s => { s with point := (n + 1) :: before }
  return a
def Run.leave {α : Type} (why : Option String) : Run α := fun s => .left why s.isUnsure
def Run.unsure : Run Unit := modify fun s => { s with isUnsure := true }
/-- Whether the way that is taken goes on here, or the other one. -/
def Run.isFirst : Run Bool := fun s => .either fun isFirst => .done (isFirst, s)

/-- What does not change while a shader runs. -/
structure World where
  structures : Structures
  routines : List Routine

/-- An operand that was worked out: a value, or a place that is read when all operands are there. -/
inductive Operand (Place : Type) where
  | value (is : Value)
  | place (is : Place) (type : Ty)

/-- A place in memory: a variable, the way into it, and for a swizzle its components [5.8/3, 8]. `isSure`: no index on the way is out of bounds or one that the text leaves open. -/
structure Pointer where
  base : Variable
  path : List Wgsl.Step := []
  components : Option (List Nat) := none
  isSure : Bool := true
deriving Inhabited

/-- What a variable has. -/
def variableValue (v : Variable) : Run Value := do
  let s ← get
  let found := match v with
    | .local n => s.locals[n]?
    | v => s.globals[v]?
  match found with
  | some v => return v
  | none => .leave (some "limit: a variable without memory")

/-- Read a place. What is out of bounds is undefined [4.1.9/7; 5.5/35; 5.6/7], and so is everything once something was written there. -/
def Pointer.read (w : World) (t : Ty) (p : Pointer) : Run Value := do
  let v ← variableValue p.base
  let v := match Wgsl.Value.follow p.path v, p.components with
    | some v, none => v
    | some v, some components => t.ofScalars (components.map fun i => (scalarsOf v).getD i (.ofInt 0))
    | none, _ => w.structures.undefined t
  return if p.isSure then v else v.unsure

/-- Write to a place [5.8/4]; with a swizzle only its components change [5.5/24 to 26]. -/
def Pointer.write (p : Pointer) (new : Value) : Run Unit := do
  if !p.isSure then Run.unsure
  let old ← variableValue p.base
  let new := match p.components with
    | none => new
    | some components => match Wgsl.Value.follow p.path old with
      | some (.vec s all) => .vec s ((components.zip (scalarsOf new)).foldl (fun all (i, x) => all.set i x) all)
      | _ => new
  let new := (Wgsl.Value.replace p.path new old).getD old
  modify fun s => match p.base with
    | .local n => { s with locals := s.locals.insert n new }
    | v => { s with globals := s.globals.insert v new }

/-- Write what a call gives back to its places. In which order is undefined [6.1.1/14]: where two of them are in one variable, what any of them writes can be the last. -/
def copyBack (all : List (Pointer × Value)) : Run Unit := do
  let bases := all.map (·.1.base)
  if bases.eraseDups.length = bases.length then for (q, v) in all do q.write v
  else
    let before ← get
    let after ← (List.range all.length).reverse.mapM fun last => do
      set before
      for (q, v) in all.eraseIdx last ++ (all[last]?).toList do q.write v
      bases.eraseDups.mapM fun base => do pure (base, ← variableValue base)
    for base in bases.eraseDups do
      match after.filterMap (·.lookup base) with
      | first :: others => ({ base : Pointer }).write (others.foldl (·.join ·) first)
      | [] => pure ()

/-- The integer that an index or the selector of a `switch` is, and whether it is the only one. -/
private def integerOf : Value → Int × Bool
  | .scalar _ (.int n low high) => (n, low = high)
  | _ => (0, false)

/-- The element that an index is for, of so many, and whether that is sure. For one that is out of bounds it is the nearer end, as in all browsers; the text leaves it open. -/
private def indexIn (count : Nat) (at_ : Value) : Nat × Bool :=
  let (n, isSure) := integerOf at_
  (min n.toNat (count - 1), isSure && 0 ≤ n && n < count)

/-- The element of a place with a number, of so many. A component of a swizzle is one of those that it has. [5.5/30, 33; 5.6/3; 5.7/16] -/
def Pointer.element (p : Pointer) (count : Nat) (at_ : Value) : Pointer :=
  let (n, isSure) := indexIn count at_
  let step := match p.components with
    | some components => components.getD n 0
    | none => n
  { base := p.base, path := p.path ++ [.at step], isSure := p.isSure && isSure }

/-- How many elements, columns or components a type has. -/
def Ty.count : Ty → Nat
  | .array _ n | .vec _ n => n
  | .mat c _ => c
  | _ => 0

/-- Whether an expression is a place, and not only a value. -/
def Term.isStored : Term → Bool
  | .variable .. => true
  | .index a _ _ _ | .member a _ _ _ | .swizzle a _ _ _ => a.isStored
  | _ => false

/-- The truth value of a condition, and whether it is the only one. -/
private def truthOf : Value → Bool × Bool
  | .scalar _ (.bool b isSure) => (b, isSure)
  | _ => (false, true)

/-- Go one way by a condition. Where the text leaves it open, the other way is right as well. -/
private def decide (condition : Value) : Run Bool := do
  let (b, isSure) := truthOf condition
  if isSure then return b else return (← Run.isFirst) = b

/-- Whether a value is one that nobody has given, and not only one that is not known exactly [4.6.4/4, 5; 12.23/39]. What is beyond the numbers of a precision counts as one too. -/
private def isUndefined (v : Value) : Bool := (scalarsOf v).any fun
  | .bool _ isSure => !isSure
  | .int _ low high => low + 2 ^ 31 ≤ high
  | .float _ range _ => range.isNone

private def boolean (b : Bool) : Value := .scalar .bool (.ofBool b)

/-- The name by which a sampler is found: its variable, with the way into it. A parameter has the name of the sampler that was passed. -/
def Pointer.sampler (p : Pointer) : Run String := do
  let name ← match p.base with
    | .global name => pure name
    | .member block name => pure (block ++ "." ++ name)
    | v => match ← variableValue v with
      | .struct [(name, _)] => pure name
      | _ => .leave (some "limit: no sampler")
  return p.path.foldl (fun name step => match step with | .at i => name ++ s!"[{i}]" | .member field => name ++ "." ++ field) name

/-- The value of an operand now. -/
def Operand.read (w : World) : Operand Pointer → Run Value
  | .value v => return v
  | .place p t => p.read w t

/-- What a parameter is given: a value, or for a sampler its place. -/
abbrev CallFunction := Signature → List Value → Run (Value × List (Nat × Value))

/-- The precision of an operation that nothing says: the highest one [4.5.3/16, 22]. -/
private def or_ (p : Option Precision) : Precision := p.getD .highp

/-- What an operator gives. Where the text has two integers for a quotient, either one is right [4.1.3/8; 12.33/10]. -/
private def operate (p : Option Precision) (name : String) (a b t : Ty) (x y : Value) : Run Value := do
  let v := binaryValue (or_ p) name a b t x y
  if name ≠ "/" ∨ !t.isIntegral then return v
  let isLeast (c : Approx) : Bool := match c with | .int n low high => n = -2 ^ 31 && low = n && high = 2 ^ 31 - 1 | _ => false
  let isKnown (c : Approx) : Bool := match c with | .int _ low high => low = high | _ => false
  let isDefined := (scalarsOf x).all isKnown && (scalarsOf y).all isKnown
  return t.ofScalars (← (scalarsOf v).mapM fun
    | .int n low high => do
      if high = low + 1 ∨ isDefined ∧ isLeast (.int n low high) then return .ofInt (if ← Run.isFirst then n else low + high - n) else return .int n low high
    | c => return c)

mutual
/-- The place that an expression is [5.8/3]. What is on the left is worked out before what is on the right [5.8/12]. -/
def place (w : World) (call : CallFunction) : Term → Run Pointer
  | .variable v _ _ => return { base := v }
  | .index a i _ _ => do
    let p ← place w call a
    return p.element a.type.count (← eval w call i)
  | .member a name _ _ => do let p ← place w call a; return { p with path := p.path ++ [.member name] }
  | .swizzle a components _ _ => do
    let p ← place w call a
    return { p with components := some (match p.components with
      | some own => components.map fun i => own.getD i 0
      | none => components) }
  | _ => .leave (some "limit: no place")

/-- An operand: what it has in it is done now, from left to right [5.9/67; 6.1.1/10]. What is a place is read when all operands of the operation are there, as in all browsers: so `a + (a += 2)` is 8 for
an `a` of 2. The text says of the arguments of a function that each is evaluated in its turn, and nothing of other operands (`DIFFERENCES.md`). -/
def operand (w : World) (call : CallFunction) : Term → Run (Operand Pointer)
  | .index a i t p => do
    if a.isStored ∧ !t.isOpaque then
      let q ← place w call a
      return .place (q.element a.type.count (← eval w call i)) t
    else return .value (← eval w call (.index a i t p))
  | .constant _ v _ => return .value v
  | t => do if t.isStored ∧ !t.type.isOpaque then return .place (← place w call t) t.type else return .value (← eval w call t)

/-- The value of an expression, and of the second and the third operand of `?:` only the one that is taken [5.9/72, 73]. It is a function of the operations and of what they get, so two programs in which
all that an output rests on is the same give it the same value [4.6.1/14 to 23]. -/
def eval (w : World) (call : CallFunction) : Term → Run Value
  | .constant _ v _ => return v
  | .variable v t _ => if t.isOpaque then return .array [] else variableValue v
  | .index a i t _ => do
    if t.isOpaque then return .array []
    -- Of a place it is read there, and of any other value it is taken from it.
    if a.isStored then
      let p ← place w call a
      (p.element a.type.count (← eval w call i)).read w t
    else
      let v ← eval w call a
      let (n, isSure) := indexIn a.type.count (← eval w call i)
      let own := (v.elements[n]?).getD (w.structures.undefined t)
      return if isSure then own else own.unsure
  | .member a name t _ => do match ← eval w call a with
    | .struct members => return (members.lookup name).getD (w.structures.undefined t)
    | _ => return w.structures.undefined t
  | .swizzle a components t _ => do let v := scalarsOf (← eval w call a); return t.ofScalars (components.map fun i => v.getD i (.ofInt 0))
  | .unary operator a t p => do return unaryValue (or_ p) operator t (← eval w call a)
  | .step isAfter isUp a t p => do
    let q ← place w call a
    let old ← q.read w t
    let one : Value := construct w.structures t [.scalar .int] [.scalar .i32 (.ofInt 1)]
    -- Every component of a matrix goes up by one, not only those of its diagonal [5.9/45, 48].
    let one := match t with | .mat .. => t.ofScalars (List.replicate t.size (.ofFloat 1)) | _ => one
    let new := storedValue p t (each t (binaryScalar (t.basic?.getD .int) (or_ p) (if isUp then "+" else "-")) old one)
    q.write new
    return if isAfter then old else new
  | .binary operator a b t p => do
    if operator = "&&" ∨ operator = "||" then
      -- The second operand only where the first one leaves it open [5.9/60, 61].
      let x ← eval w call a
      if !(truthOf x).2 ∧ !b.hasEffects then return binaryValue (or_ p) operator a.type b.type t x (← Run.within 0 (eval w call b))
      else if (← decide x) = (operator = "&&") then Run.within 0 (eval w call b) else Run.within 1 (return x)
    else
      let x ← operand w call a
      let y ← operand w call b
      operate p operator a.type b.type t (← x.read w) (← y.read w)
  | .assign operator a b t p => do
    let q ← place w call a
    let y ← eval w call b
    let new ← match operator with
      | some operator => do operate p operator t b.type t (← q.read w t) y
      | none => pure y
    let new := storedValue p t new
    q.write new
    -- The value is what was stored [5.8/4].
    return new
  | .choose c a b _ _ => do
    let x ← eval w call c
    -- Where the condition is open, both values are right.
    if !(truthOf x).2 ∧ !a.hasEffects ∧ !b.hasEffects then
      let (yes, no) := (← Run.within 0 (eval w call a), ← Run.within 1 (eval w call b))
      return if (truthOf x).1 then yes.join no else no.join yes
    else
      let isFirst ← decide x
      let v ← if isFirst then Run.within 0 (eval w call a) else Run.within 0 (Run.within 1 (eval w call b))
      -- The two ways are two points also where both values are worked out.
      modify fun s => { s with point := s.point.next }
      return v
  | .comma a b _ _ => do let _ ← eval w call a; eval w call b
  | .construct t all _ => do return construct w.structures t (all.map (·.type)) (← evalAll w call all)
  | .builtin name all t p => do
    let values ← evalAll w call all
    let types := all.map (·.type)
    match builtinValue (or_ p) name t types (if name = "modf" then values.take 1 else values) with
    | some (v, none) => return v
    | some (v, some out) => match all with
      | [_, target] => do let q ← place w call target; q.write (storedValue target.precision target.type out); return v
      | _ => return v
    | none => match all with
      | first :: _ =>
        if first.type.isOpaque then do
          let sampler ← (← place w call first).sampler
          Run.ask (.texture name sampler first.type (values.drop 1) (types.drop 1) t)
        else Run.ask (.derivative name t (or_ p) (values.headD (.array [])))
      | [] => .leave (some s!"limit: {name}")
  | .call f all _ _ => do
    -- The arguments are worked out at the call, each once and from left to right [6.1.1/10], those that are written to as places [6.1.1/12, 13].
    let some routine := w.routines.find? (·.signature = f) | .leave (some s!"{f.1} has no body")
    let given ← arguments w call routine.parameters all
    let values ← (routine.parameters.zip given).mapM fun ((_, passing, t, p), (q, v)) => match passing, q with
      | .out, _ => pure (w.structures.undefined t)
      | .inout, some q => do pure (storedValue p t (← q.read w t))
      | _, _ => do pure (storedValue p t (← v.read w))
    let (v, outs) ← Run.within 0 (call f values)
    copyBack (outs.filterMap fun (i, out) => match given[i]?, all[i]? with
      | some (some q, _), some target => some (q, storedValue target.precision target.type out)
      | _, _ => none)
    return v

def evalAll (w : World) (call : CallFunction) (all : List Term) : Run (List Value) := do (← operands w call all).mapM (·.read w)

def operands (w : World) (call : CallFunction) : List Term → Run (List (Operand Pointer))
  | [] => return []
  | t :: rest => do return (← operand w call t) :: (← operands w call rest)

/-- What a call gives to its parameters. One that is only written to begins with any value [4.4/5; 6.1.1/6]. [4.5.3/29] -/
def arguments (w : World) (call : CallFunction) : List (Nat × Passing × Ty × Option Precision) → List Term → Run (List (Option Pointer × Operand Pointer))
  | (_, passing, t, _) :: parameters, a :: rest => do
    let isSampler : Bool := match t with | .array of _ => of.isOpaque | t => t.isOpaque
    let one : Option Pointer × Operand Pointer ← match passing with
      | .in =>
        if isSampler then
          let q ← place w call a
          pure (none, .value (.struct [(← q.sampler, .array [])]))
        else pure (none, ← operand w call a)
      | _ => do pure (some (← place w call a), .value (.array []))
    return one :: (← arguments w call parameters rest)
  | _, _ => return []
end

/-! ## Statements (§6) -/

/-- How a statement ends [6.4/1 to 5]. -/
inductive Outcome where
  | next
  | broken
  | continued
  | returned (value : Option Value)
deriving Inhabited

/-- Do something again and again, until it says how it ends. What comes of a loop that has no end or a far one, the text leaves open [6.3/24, 25]; here it is a limit. -/
def again (one : Run (Option Outcome)) : (fuel : Nat) → Run Outcome
  | 0 => .leave (some "limit: iterations of a loop")
  | fuel + 1 => do match ← Run.within 0 one with
    | some outcome => return outcome
    | none => again one fuel

def mostIterations : Nat := 10000000

/-- Whether a condition that is open is so because something in it has no value. What changes something is not worked out again. -/
private def restsOnUndefined (w : World) (call : CallFunction) : Term → Run Bool
  -- A constant expression has one value wherever it is [4.6.3/2].
  | .constant .. => return false
  | .unary _ a _ _ => restsOnUndefined w call a
  | .binary operator a b _ _ => do
    if a.hasEffects ∨ b.hasEffects then return true
    if operator ∈ ["&&", "||", "^^"] then return (← restsOnUndefined w call a) || (← restsOnUndefined w call b)
    return isUndefined (← eval w call a) || isUndefined (← eval w call b)
  | t => do if t.hasEffects then return true else return isUndefined (← eval w call t)

mutual
def exec (w : World) (call : CallFunction) : Command → Run Outcome
  | .declare n t p value => do
    -- Each time that it is come by, a variable without an initializer has any value [5.8/28].
    let v ← match value with
      | some e => do pure (storedValue p t (← eval w call e))
      | none => pure (w.structures.undefined t)
    modify fun s => { s with locals := s.locals.insert n v }
    return .next
  | .expression e => do let _ ← eval w call e; return .next
  | .block body => execFrom w call 0 0 body
  -- [6.2/2 to 4, 9, 10]
  | .if c yes no => do
    let condition ← eval w call c
    let way (is : Bool) : Run Outcome := if is then Run.within 0 (execFrom w call 0 0 yes) else Run.within 0 (Run.within 1 (execFrom w call 0 0 no))
    let (b, isSure) := truthOf condition
    if isSure then way b
    else if !(← restsOnUndefined w call c) then way (← decide condition)
    -- Where the condition has no value, each of the two can run, both of them, and none [1.3/23; 4.6.4/2, 3].
    else if ← Run.isFirst then way b
    else if ← Run.isFirst then way !b
    else if ← Run.isFirst then
      match ← way true with
      | .next => way false
      | outcome => return outcome
    else return .next
  | .switch selector body => do
    let (n, isSure) := integerOf (← eval w call selector)
    if !isSure then Run.unsure
    -- The label with this value, or else `default`, or none [6.2/15 to 17]; on from there through all that follow, until a `break` [6.2/19; 6.4/10 to 12].
    let labels := body.zipIdx.filterMap fun | (.case v, i) => some (v, i) | _ => none
    match (labels.lookup (some n)).or (labels.lookup none) with
    | none => return .next
    | some i => match ← Run.within 0 (execFrom w call 0 i body) with
      | .broken => return .next
      | outcome => return outcome
  | .case _ => return .next
  | .loop isLate (before, condition) after body =>
    -- The condition is asked for before the body, and in a `do` behind it [6.3/2 to 10, 12 to 14, 18, 19]. `continue` goes on with what comes behind the body [6.4/7 to 9], and `break` ends the loop [6.4/11, 12].
    let goesOn : Run Bool := Run.within 0 do
      let _ ← execFrom w call 0 0 before
      decide (← eval w call condition)
    let rest : Run (Option Outcome) := do
      match ← Run.within 0 (execFrom w call 0 0 body) with
      | .broken => return some .next
      | .returned v => return some (.returned v)
      | .next | .continued =>
        if let some e := after then let _ ← Run.within 0 (eval w call e)
        if isLate then return if ← goesOn then none else some .next else return none
    again (if isLate then rest else do if ← goesOn then rest else return some .next) mostIterations
  | .continue => return .continued
  | .break => return .broken
  -- It ends the function at once, and `main` as if its end was there [6.4/21 to 26].
  | .return none => return .returned none
  | .return (some e) => do return .returned (some (← eval w call e))
  -- It ends the fragment, and nothing is written for it [6.4/14, 15; 7.2/10].
  | .discard => .leave none

/-- The statements behind the first ones, which are counted from `number` on. -/
def execFrom (w : World) (call : CallFunction) (number skipped : Nat) : List Command → Run Outcome
  | [] => return .next
  | c :: rest => match skipped with
    | n + 1 => execFrom w call (number + 1) n rest
    | 0 => do match ← Run.statement number (exec w call c) with
      | .next => execFrom w call (number + 1) 0 rest
      | outcome => return outcome
end

/-- Call a function: its parameters get the values [6.1.1/2, 11], it runs, and what it has written to those that are copied back comes with what it returns [6.1.1/3, 12]. None calls itself, so there
are never more calls inside of each other than there are functions. [6.1/42; 6.1.1/1] -/
def callFunction (w : World) : (fuel : Nat) → CallFunction
  | 0, _, _ => .leave (some "limit: calls")
  | fuel + 1, f, values => do
    let some routine := w.routines.find? fun r => r.signature = f && r.body.isSome | .leave (some s!"{f.1} has no body")
    modify fun s => { s with locals := (routine.parameters.zip values).foldl (fun all ((n, _), v) => all.insert n v) s.locals }
    let outcome ← execFrom w (callFunction w fuel) 0 0 (routine.body.getD [])
    let written := routine.parameters.zipIdx.filter fun ((_, passing, _), _) => passing ≠ .in
    let outs ← written.mapM fun ((n, _), i) => do pure (i, ← variableValue (.local n))
    return match outcome with
      | .returned (some v) => (storedValue routine.precision routine.returns v, outs)
      -- Where a function ends without `return`, nothing says what its value is [12.34/19].
      | _ => (if routine.returns = .void then .array [] else w.structures.undefined routine.returns, outs)

/-- Run a shader: `outside` is what the variables have that come from outside. What comes back is the memory behind `main` [6.1/38; 2.1/3; 12.16/8]. Uniforms without a value are 0 [4.3.5/3], and all others without
one have any value [4.3/24]. [4.3.4/4; 4.3.6/5] -/
def Shader.run (s : Shader) (outside : List (Variable × Value)) : Task Memory :=
  let w : World := { structures := s.structures, routines := s.routines }
  let call := callFunction w (s.routines.length + 1)
  let own : List (Variable × Value) := s.variables.map fun v => (.global v.name, if v.storage = .uniform then s.structures.zero v.type else s.structures.undefined v.type)
  let blocks : List (Variable × Value) := s.blocks.flatMap fun b =>
    let names := match b.count with
      | some n => (List.range n).map fun i => s!"{b.name}[{i}]"
      | none => [b.name]
    names.flatMap fun name => b.members.map fun (f, _) => (.member name f.name, s.structures.zero f.type)
  let run : Run Unit := do
    for g in s.variables do
      if let some e := g.initializer then
        let x ← eval w call e
        modify fun m => { m with globals := m.globals.insert (.global g.name) (storedValue g.precision g.type x) }
    let _ ← call ("main", []) []
  (run { globals := Std.HashMap.ofList (own ++ blocks ++ outside) }).bind fun (_, memory) => .done memory

/-! ## Ways -/

/-- How a shader ends. -/
inductive Ending where
  | memory (is : Memory)
  /-- `isUnsure`: that it was discarded rests on something that the text leaves open. -/
  | discarded (isUnsure : Bool)
  | stopped (why : String)
  | asks (request : Request)

/-- How many forks are followed. -/
def mostForks : Nat := 64

/-- The ends of the ways that a task can go, the one that is taken first. The state is how many forks can still be followed, and whether none was passed over. -/
private def Task.ends : Task Memory → StateM (Nat × Bool) (List Ending)
  | .done m => return [.memory m]
  | .left none isUnsure => return [.discarded isUnsure]
  | .left (some why) _ => return [.stopped why]
  | .ask r _ _ => return [.asks r]
  | .either next => do
    match ← get with
    | (0, _) => set (0, false); (next true).ends
    | (n + 1, isAll) => do
      set (n, isAll)
      let first ← (next true).ends
      return first ++ (← (next false).ends)

/-- What comes of a shader: of the way that is taken, where only what all ways have in common is sure. -/
def Task.ending (task : Task Memory) : Ending :=
  let (ends, _, isAll) := task.ends (mostForks, true)
  match ends with
  | .memory m :: others => .memory (others.foldl (fun m other => match other with
      | .memory m' => { m with globals := m.globals.map fun v x => ((m'.globals[v]?).map x.join).getD x, isUnsure := m.isUnsure || m'.isUnsure }
      | _ => { m with isUnsure := true }) { m with isUnsure := m.isUnsure || !isAll })
  | .discarded isUnsure :: others => .discarded (isUnsure || !isAll || others.any fun | .discarded isUnsure => isUnsure | _ => true)
  | e :: _ => e
  | [] => .stopped "limit: no end"

end Shaders.Glsl
