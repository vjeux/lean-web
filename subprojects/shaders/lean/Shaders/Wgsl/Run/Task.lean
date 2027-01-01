import Shaders.Wgsl.Run.Memory

/-!
# What an invocation asks of the others

An invocation runs alone until it needs memory that others can see, or an operation that it does together with others (WGSL §15.6). It is a tree of such
requests: what it does next depends on the answer.
-/

namespace Shaders.Wgsl

/-- What an expression is while a shader runs. -/
inductive Item where
  | value (is : Value)
  /-- A reference, a pointer or a swizzle view. -/
  | reference (is : Reference)
  /-- A texture or a sampler, by the variable that holds it (§6.6). -/
  | handle (name : String)
deriving Repr, Inhabited

/-- An item outside of the expression that made it. -/
def Item.settled : Item → Item
  | .value v => .value v.settled
  | item => item

/-- What an invocation cannot do alone. -/
inductive Request where
  | load (from_ : Reference) (type : Ty)
  | store (to : Reference) (type : Ty) (value : Value)
  /-- An atomic function (§17.8) with the type of the atomic object, and its arguments behind the pointer. -/
  | atomic (name : String) (at_ : Reference) (type : Ty) (arguments : List Value)
  /-- A synchronization function (§17.11). -/
  | barrier (name : String)
  | uniformLoad (from_ : Reference) (type : Ty)
  /-- A derivative (§17.6). -/
  | derivative (name : String) (value : Value)
  /-- A function of a subgroup (§17.12) or of a quad (§17.13). -/
  | collective (name : String) (arguments : List Value)
  /-- A function of a texture (§17.7), with the types of its arguments. -/
  | texture (name : String) (types : List (Option Ty)) (arguments : List Item)
deriving Repr, Inhabited

/-- §2.2: “A dynamic error is an error occurring during shader execution. These errors may or may not be detectable.” “If a dynamic error occurs: Memory accesses
will be restricted to: […] Otherwise, the program may not behave as described in the rest of this specification.” -/
inductive DynamicError where
  /-- §6.5.7: “Executing an out-of-bounds access generates a dynamic error.” -/
  | outOfBounds
  /-- §9.4.3: “A dynamic error occurs if the loop would execute an unbounded number of iterations.” Here it is one that is more than a given number. -/
  | tooManyIterations
  /-- §14.5: two accesses to the same memory, one of which writes, and nothing that orders them. -/
  | dataRace (variable_ : String)
  /-- §17.12.6: “It is a dynamic error if id does not select an active invocation.” -/
  | noInvocation
  /-- §7.3: “Two resource variables may have overlapping memory locations, but it is a dynamic error if either of those variables is mutable.” -/
  | overlap (first second : String)
  /-- §13.3.1.1.10, of the output `position`: “A dynamic error occurs if the w coordinate is zero.” -/
  | noPosition
  /-- Invocations that wait for others which will never be there: §15.6.1, “control barriers must only be executed in uniform control flow”. -/
  | notUniform
deriving DecidableEq, Repr

/-- An invocation, or a part of it. -/
inductive Task (α : Type) where
  | done (is : α)
  /-- What nobody has written yet. -/
  | stopped (what : String)
  | ask (request : Request) (next : Item → Task α)

namespace Task

def bind {α β : Type} : Task α → (α → Task β) → Task β
  | done a, f => f a
  | stopped what, _ => stopped what
  | ask r next, f => ask r fun answer => (next answer).bind f

instance : Monad Task where
  pure := done
  bind := bind

end Task

/-! ## The state of an invocation -/

/-- What an invocation has for itself. -/
structure Private where
  /-- The variables of its functions, by their instances. -/
  locals : Std.HashMap Nat Value := {}
  /-- “There is an independent version of a variable in the private and function address spaces for each invocation.” -/
  privates : Std.HashMap String Value := {}
  /-- What the parameters and the let-declarations of the function that runs are, and the instances of its variables. -/
  names : Std.HashMap Nat Item := {}
  instances : Std.HashMap Nat Nat := {}
  next : Nat := 0
  /-- A helper invocation (§15.4), which a `discard` makes of any other. -/
  isHelper : Bool := false
  /-- An invocation that another rasterizer can have and this one has not (`Input.isElsewhere`): what others see of it is nothing. -/
  isElsewhere : Bool := false
  errors : List DynamicError := []
  /-- Whether control flow went a way where another one was allowed, for a condition or an index could have had another value. -/
  isUnsure : Bool := false

/-- “No write accesses (see also § 14.5.1 Memory Operation) will be performed on the storage or handle address spaces.”, of a helper invocation. -/
def Private.writesNothing (s : Private) : Bool := s.isHelper || s.isElsewhere

/-- Running a part of an invocation. -/
abbrev Run := StateT Private Task

namespace Run

def ask (r : Request) : Run Item := fun s => .ask r fun answer => .done (answer, s)

def stop {α : Type} (what : String) : Run α := fun _ => .stopped what

def error (e : DynamicError) : Run Unit := modify fun s => { s with errors := e :: s.errors }

/-- A value that was worked out while the shader runs, where nothing is an error. -/
def ofEvaluated {α : Type} : Evaluated α → Run α
  | .ok a => pure a
  | .error f => stop f.said

/-- What a part of an invocation does if it asks for nothing. -/
def alone {α : Type} (r : Run α) (s : Private) : Option (α × Private) := match r s with
  | .done a => some a
  | _ => none

/-- The state after one of two ways, where the first one is taken. Variables that one of them does not have are gone behind it. -/
def _root_.Shaders.Wgsl.Private.join (a b : Private) : Private :=
  { a with
    locals := a.locals.fold (fun all n v => all.insert n (match b.locals[n]? with | some other => v.join other | none => v)) {}
    privates := a.privates.fold (fun all n v => all.insert n (match b.privates[n]? with | some other => v.join other | none => v)) {}
    next := max a.next b.next
    errors := a.errors ++ b.errors.filter (!a.errors.contains ·)
    isUnsure := a.isUnsure || b.isUnsure || a.isHelper != b.isHelper }

/-- Go one of two ways. If the condition could have been otherwise, and neither way asks for anything that others see, what is behind them is what either gives (`joined`). If they
cannot be joined, control flow is not sure from here on. -/
def either {α : Type} (isFirst isSure : Bool) (first second : Run α) (joined : α → α → Option α) : Run α :=
  let (taken, other) := if isFirst then (first, second) else (second, first)
  if isSure then taken
  else fun s => match alone taken s, alone other s with
    | some (a, s1), some (b, s2) => match joined a b with
      | some c => .done (c, s1.join s2)
      | none => taken { s with isUnsure := true }
    | _, _ => taken { s with isUnsure := true }

end Run

end Shaders.Wgsl
