import Ecma.HostOps
import Ecma.Memo
import Ecma.Notation.Program

/-!
# The machine's code

What `Ecma.lower` makes of the notation (spec 011 FR4). An algorithm is a list of instructions over
numbered locals. Expressions and conditions are the notation's without their calls: evaluating one is
part of a single step. Calls, changes of Records and objects, and control flow are instructions.

Every instruction carries the step of the specification it comes from, for assertions and traces
(spec 011 FR9, FR10).
-/

namespace Ecma.Machine

open Notation

/-- An operation of §7.2 that compares two values and does nothing else, so an expression can have it without a call. -/
inductive Sameness where
  /-- SameType (§7.2.7) -/
  | type
  /-- SameValue (§7.2.8) -/
  | value
  /-- SameValueZero (§7.2.9) -/
  | valueZero
  /-- IsStrictlyEqual (§7.2.13) -/
  | strict
deriving DecidableEq, Repr, Inhabited

/-- An expression without calls. "Such that" conditions are loops, so they are not here either. -/
inductive Exp where
  /-- The value of a local. -/
  | var (slot : Nat)
  | lit (v : Lit)
  /-- « `items` », a new List (§6.2.2). -/
  | list (items : List Exp)
  /-- A new Record of a schema, with fields and their values in the same order (§6.2.2). -/
  | record (schema : Name) (fields : List Name) (values : List Exp)
  /-- `e.[[f]]` (§6.2.2, §6.1.7.2) -/
  | field (e : Exp) (f : Name)
  /-- `e[i]` (§6.2.2) -/
  | index (e i : Exp)
  | prim (p : Prim) (args : List Exp)
  /-- An Abstract Closure (§6.2.8): its algorithm, and the locals it captures. -/
  | closure (proc : AlgId) (captures : List Nat)
  /-- The elements of a List, for a "For each" step to go over. -/
  | elements (e : Exp)
  /-- "each child node of" a Parse Node (§8.5.1), for a "For each" step to go over: `args` is that node. Nothing else can refer to the List
  of them, so there is none in the store. -/
  | childNodes (args : List Exp)
  /-- "the Completion Record that is the result of evaluating" something (§10.3.3): a value that is not one
  is the [[Value]] of a normal completion. -/
  | asCompletion (e : Exp)
  /-- The Parse Node of a source text for a goal symbol, or ~syntax-error~ (§11.1.5, ParseText). -/
  | parse (text goal : Exp)
  /-- The early error rules of a parsed text, as Abstract Closures: for every Parse Node the rules apply to,
  in document order, the ones for its alternative (§17). -/
  | earlyErrors (root : Exp)
  /-- SameValue(`a`, `b`) and the like: what the steps of that operation return (`EcmaEngine.ComparisonCorrect.gives_compared`). -/
  | same (how : Sameness) (a b : Exp)
  /-- A primitive of a text that has Numbers and mathematical values together (`Notation.Alg.quantities`). -/
  | byValue (p : Prim) (args : List Exp)
deriving Inhabited

/-- A condition without calls. -/
inductive Test where
  | is (a b : Exp)
  | isOneOf (a : Exp) (bs : List Exp)
  | isA (a : Exp) (t : Ty)
  | compare (op : Compare) (a b : Exp)
  | not (c : Test)
  | and (cs : List Test)
  | or (cs : List Test)
  | isPresent (e : Exp)
  | hasField (e : Exp) (f : Name)
  | hasSlot (e : Exp) (f : Name)
  | hasInternalMethod (e : Exp) (m : Name)
  | contains (xs x : Exp)
  | isInstanceOf (node : Exp) (alts : List AltPattern)
  | pred (p : Pred) (args : List Exp)
  /-- "`a` is `b`" and "`a` is one of" the others, in a text that has Numbers and mathematical values together (`Notation.Alg.quantities`). -/
  | isByValue (a : Exp) (bs : List Exp)
  /-- "`a` is a `t`", in such a text: a Number is an integer, 0 or in an interval when its value is. -/
  | isAByValue (a : Exp) (t : Ty)
  /-- "`a` < `b`" and the like, in such a text. -/
  | compareByValue (op : Compare) (a b : Exp)
  /-- "`xs` contains `x`", in such a text. -/
  | containsByValue (xs x : Exp)
deriving Inhabited

/-- A question about the element in a local that compares its key with another value: "_p_.[[Key]] is _P_", "SameValue(_e_, _value_) is *true*". A
model can know where a List has a key without asking this of one element after the other (`Ops.locate`). -/
structure ByKey where
  /-- The field of the element that is the key; `none` when the element itself is. -/
  field : Option Name
  /-- What it is compared with, which is the same for all elements. -/
  key : Exp
  /-- Whether SameValue compares them. It says no about anything that is no value of the language. -/
  isSameValue : Bool

/-- What an expression reads when it is the key of the element in `x`. -/
def Exp.keyField? (x : Nat) : Exp → Option (Option Name)
  | .var y => match Nat.beq y x with
    | true => some none
    | false => none
  | .field (.var y) f => match Nat.beq y x with
    | true => some (some f)
    | false => none
  | _ => none

/-- Whether an expression is what another local than `x` has, or a field of that. -/
def Exp.isApart (x : Nat) : Exp → Bool
  | .var y | .field (.var y) _ => !Nat.beq y x
  | _ => false

/-- Whether two fields are the same. -/
def isSameField : Option Name → Option Name → Bool
  | none, none => true
  | some f, some g => Nat.beq f g
  | _, _ => false

/-- "the key of `x` is …", or what SameValue says of the two. -/
def Test.comparesKey? (x : Nat) : Test → Option ByKey
  | .is (.same .value a b) (.lit (.bool true)) => match a.keyField? x, b.isApart x with
    | some field, true => some { field, key := b, isSameValue := true }
    | _, _ => none
  | .is a b => match a.keyField? x, b.isApart x with
    | some field, true => some { field, key := b, isSameValue := false }
    | _, _ => none
  | _ => none

/-- The same, also for "_p_.[[Key]] is not ~empty~ and" it, which passes over the entries that were deleted. -/
def Test.byKey? (x : Nat) : Test → Option ByKey
  | .and [.not (.is a (.lit (.enum _))), t] => match a.keyField? x, t.comparesKey? x with
    | some field, some q => match isSameField field q.field with
      | true => some q
      | false => none
    | _, _ => none
  | t => t.comparesKey? x

/-- The operators that mathematical values and Numbers can stand in together: those of arithmetic (§5.2.6). -/
def isArithmetic : Prim → Bool
  | .add | .sub | .mul | .div | .pow | .modulo | .min | .max | .clamp => true
  | _ => false

/-- The functions that are there for mathematical values only (§5.2.6, §21.3.2), so in a text that has both kinds of numbers together a Number in them is
its value: "abs(_x_)", "min(_x1_, _x2_)", "_x_ modulo _y_", "the square root of _x_". -/
def isOfMathematicalValues : Prim → Bool
  | .modulo | .min | .max | .clamp | .abs | .floor | .truncate | .realFunction | .closestInteger => true
  | _ => false

/-- What a call instruction calls. A receiver, a Parse Node or a function value is the first argument. -/
inductive Callee where
  /-- An algorithm, by name. -/
  | alg (id : AlgId)
  /-- A method of the receiver's schema (§5.2.2). -/
  | method (m : Name)
  /-- An internal method of an object (§6.1.7.2). -/
  | internalMethod (m : Name)
  /-- An Abstract Closure or an algorithm held by an alias (§6.2.8). -/
  | value
  /-- A syntax-directed operation (§5.2.3). -/
  | sdo (op : Name)
  /-- The behaviour of a built-in function object: "the result of evaluating _F_ in a manner that
  conforms to the specification of _F_" (§10.3.3). The arguments are _F_, _thisArgument_,
  _argumentsList_ and _newTarget_. -/
  | builtin
deriving DecidableEq, Repr, Inhabited

/-- Operations that rely on what their callers have looked up, or that leave something for their callers to do: each step of the text that performs one names it. So no value, no slot of an object
and no closure stands for one. -/
def isOnlyNamed (a : AlgId) : Bool := Nat.beq a n%"ValidateAndApplyPropertyDescriptor" || Nat.beq a n%"MakeBasicObject" || Nat.beq a n%"CompletePropertyDescriptor" ||
  Nat.beq a n%"OrdinaryDefineOwnProperty" || Nat.beq a n%"ArraySetLength" || Nat.beq a n%"OrdinaryPreventExtensions" || Nat.beq a n%"AllocateTypedArrayBuffer" ||
  Nat.beq a n%"InitializeTypedArrayFromArrayBuffer" || Nat.beq a n%"InitializeTypedArrayFromTypedArray" || Nat.beq a n%"InitializeTypedArrayFromList" ||
  Nat.beq a n%"InitializeTypedArrayFromArrayLike"

/-- The internal methods that change an object without a look at what kind of object it is (§10.1.4, §10.1.6, §10.4.2.1, §10.4.3.2, §10.4.4.2, §10.4.6.6). They are found as the [[DefineOwnProperty]]
or [[PreventExtensions]] of an object, and in no other way. A TypedArray has others (§10.4.5), for it has no property of its own for a numeric key, and can't always be one that can't be extended. -/
def isOfItsObject (a : AlgId) : Bool := Nat.beq a n%"ordinary object.[[DefineOwnProperty]]" || Nat.beq a n%"ordinary object.[[PreventExtensions]]" || Nat.beq a n%"Array exotic object.[[DefineOwnProperty]]" ||
  Nat.beq a n%"String exotic object.[[DefineOwnProperty]]" || Nat.beq a n%"arguments exotic object.[[DefineOwnProperty]]" || Nat.beq a n%"module namespace exotic object.[[DefineOwnProperty]]"

/-- What a search through a List asks. -/
inductive Search where
  /-- "`xs` contains an element `x` such that `c`": whether it does. -/
  | any
  /-- "every element `x` of `xs` is such that `c`": whether it is. -/
  | all
  /-- "Exactly one element `x` of `xs` is such that `c`": whether it is so. -/
  | one
  /-- "the element `x` of `xs` such that `c`": that element. The text says that there is one. -/
  | the
deriving DecidableEq, Repr, Inhabited

/-- One instruction. Jumps are relative, so a piece of code means the same wherever it stands: `skip` counts
the instructions between a jump and its target, `back` those from the target to the jump. -/
inductive Instr where
  /-- Evaluate `e` and put its value in the local `dst`. -/
  | eval (dst : Nat) (e : Exp)
  /-- "Set _r_.[[f]] to _e_" -/
  | setField (r : Exp) (f : Name) (e : Exp)
  /-- "Set _l_[_i_] to _e_" -/
  | setElem (l i e : Exp)
  | act (a : Action) (args : List Exp)
  /-- Call, and put the result in the local `dst`. -/
  | call (dst : Nat) (f : Callee) (args : List Exp)
  /-- Return the value of `e`. -/
  | ret (e : Exp)
  /-- `?` (§5.2.4.3): "Assert: _record_ is a Completion Record. If _record_ is an abrupt completion,
  return _record_. Let _result_ be _record_.[[Value]]." -/
  | returnIfAbrupt (dst : Nat) (e : Exp)
  /-- `!` (§5.2.4.3): "Assert: _record_ is a normal completion. Let _result_ be _record_.[[Value]]." -/
  | mustBeNormal (dst : Nat) (e : Exp)
  | jump (skip : Nat)
  /-- Go back to the start of a loop. -/
  | loop (back : Nat)
  /-- Go on when `c` holds, and otherwise skip. -/
  | branch (c : Test) (skip : Nat)
  /-- Take the next element out of the local `rest` and put it in `x`; skip when there is none. -/
  | next (x rest : Nat) (skip : Nat)
  /-- Take elements out of the local `rest`, each into `x`, up to the first for which `c` holds; skip when there is none. One step looks at
  `mostInAStep` of them at most, and is taken again when more are left. -/
  | nextSuch (x rest : Nat) (c : Test) (skip : Nat)
  /-- Put the first element of the List `xs` for which `c` holds in `x`; skip when there is none, and then `x` has the last one. This is a loop that
  does something in one round only, since that returns. After it the local `rest` has no elements left, as after a loop. -/
  | first (x rest : Nat) (xs : Exp) (c : Test) (skip : Nat)
  /-- Look for an element of the List `xs`, in the local `x`, and put the answer in the local `dst`; `x` has the element that was
  found. A condition with calls in it is not here: a search for that is a loop. -/
  | search (what : Search) (dst x : Nat) (xs : Exp) (c : Test)
  /-- "Assert: _c_." -/
  | assert (c : Test)
  /-- "Resume the suspended evaluation of _context_ using _value_ as the result of the operation that
  suspended it": `dst` gets "the value returned by the resumed computation" (§27.5.3.3). -/
  | resume (dst : Nat) (context value : Exp)
  /-- "Resume _callerContext_ passing _value_. If _context_ is ever resumed again, let" `dst` "be the
  Completion Record with which it is resumed" (§27.5.3.6). -/
  | suspend (dst : Nat) (callerContext value context : Exp)
  /-- A part of the standard that is not transcribed or not implemented yet: the run stops
  (spec 004 FR17). -/
  | unsupported (what : Name)
deriving Inhabited

/-- An instruction and the step it comes from. -/
structure Line where
  /-- The step's place in the algorithm. -/
  «at» : StepPath
  instr : Instr
deriving Inhabited

/-- Where the values of an algorithm's first locals come from when it is called. -/
inductive ProcKind where
  /-- An operation: the arguments, in order. A receiver, a Parse Node and its children, and captured
  values are arguments. -/
  | operation
  /-- The behaviour of a built-in function (§10.3): the *this* value, NewTarget, then its parameters. -/
  | builtin
deriving DecidableEq, Repr, Inhabited

/-- What becomes of an activation when the run reaches a limit that the implementation reports as an error (spec 011 FR8). -/
inductive OnLimit where
  /-- It returns the error in a throw completion: the algorithm is declared to return a Completion Record. -/
  | throws
  /-- It ends without a result, and what called it is asked in its place. -/
  | passes
  /-- The run stops: the algorithm changes the execution context stack, or enters a critical section, and would leave it as it is. -/
  | stops
deriving DecidableEq, Repr, Inhabited

/-- What has the result of an algorithm without its steps, for the arguments that it knows of (`Ecma.Machine.Shortcut.answer`). It says what the
steps return, so a run with it goes where a run of the steps goes. -/
inductive Shortcut where
  /-- StringValue of an |IdentifierName| (§13.1.2) -/
  | identifierName
  /-- IsInTailPosition (§15.10.1) -/
  | tailPosition
  /-- CalendarDateUntil of Temporal, for dates of the ISO 8601 calendar -/
  | dateUntil
  /-- Evaluation of an |IdentifierReference| (§13.1.3), where a Declarative Environment Record has the name -/
  | evaluateIdentifier
  /-- GetIdentifierReference (§9.1.2.1) there -/
  | identifierReference
  /-- GetValue (§6.2.5.5) of a value and of a variable -/
  | getValue
  /-- PutValue (§6.2.5.6) to a variable, and to a property of an object with the ordinary internal methods, or of an array -/
  | putValue
  /-- [[Set]] of these objects (§10.1.9) -/
  | setProperty
  /-- IsLessThan (§7.2.12) of two Numbers -/
  | less
  /-- ToNumeric (§7.1.3) and ToNumber (§7.1.4) of a Number -/
  | numeric
  /-- Number::add (§6.1.6.1.7) -/
  | addNumbers
  /-- CreatePerIterationEnvironment (§14.7.4.4) -/
  | copyVariables
  /-- ToUint32 (§7.1.7) of the text of an array index -/
  | indexNumber
  /-- StringToCodePoints (§11.1.5) -/
  | codePoints
  /-- GetStringIndex (§22.2.7.5) -/
  | stringIndex
  /-- CreateMappedArgumentsObject (§10.4.4.7), for parameters that are names alone -/
  | mappedArguments
  /-- MV of |HexDigits| that are more than one (§12.9.3.1) -/
  | hexDigits
  /-- ShallowestContainedJSONValue (§25.5.1.1.2) -/
  | jsonValue
deriving DecidableEq, Repr, Inhabited

/-- An algorithm as the machine runs it. -/
structure Proc where
  id : AlgId
  kind : ProcKind := .operation
  /-- Whether it is the behaviour of a constructor (§10.3). -/
  isConstructor : Bool := false
  /-- How each parameter takes its argument (§5.2). -/
  params : List ParamMode := []
  /-- How many locals it has, parameters included. -/
  size : Nat
  /-- The local that holds the Parse Node a syntax-directed operation is applied to. -/
  node : Option Nat := none
  code : Array Line
  /-- What becomes of an activation of it at a limit. -/
  onLimit : OnLimit := .passes
  /-- What has its result without its steps, if something does. -/
  shortcut : Option Shortcut := none
  /-- The names of the locals, for traces; a temporary has none. -/
  names : List Name := []
deriving Inhabited

/-- Whether an instruction changes what another one of the same algorithm has to put back: the execution context stack, or whether the
agent is in a critical section, which it enters and leaves by operations (§25.4.3.6, §25.4.3.7). -/
def Instr.isHalfOfAChange : Instr → Bool
  | .act .pushContext _ | .act .removeContext _ | .act .restoreContext _ | .act .enterCriticalSection _ | .act .leaveCriticalSection _ => true
  | .call _ (.alg a) _ => Nat.beq a n%"EnterCriticalSection" || Nat.beq a n%"LeaveCriticalSection"
  | _ => false

/-- What an algorithm does at a limit, by its code and by whether it returns Completion Records. -/
def onLimitOf (code : List Line) (returnsCompletions : Bool) : OnLimit :=
  match code.any fun l => l.instr.isHalfOfAChange, returnsCompletions with
  | true, _ => .stops
  | false, true => .throws
  | false, false => .passes

/-- A definition of a syntax-directed operation for one alternative. -/
structure Rule where
  /-- The optional symbols that must be there (true) or not (false), by position. -/
  optionals : List (Nat × Bool)
  proc : AlgId
  /-- The children the steps refer to, by position in the right-hand side: arguments after the Parse
  Node (§5.2.3: nonterminals are referenced "as if they were parameters of the algorithm"). -/
  kids : List Nat
deriving DecidableEq, Repr, Inhabited

/-- A syntax-directed operation. -/
structure SdoTable where
  rules : NameMap (List Rule)
  /-- The definition for alternatives without a rule, if the operation has one. -/
  otherwise : Option Rule := none
deriving Inhabited

/-- What an id stands for. -/
inductive Def where
  | proc (p : Proc)
  /-- Declared without steps: the host does it (spec 011 FR12). -/
  | host
deriving Inhabited

/-- The id of closure number `n` in the steps of an algorithm: `Foo#01`. -/
def closureId (owner : AlgId) (n : Nat) : AlgId :=
  ((owner * 256 + 0x23) * 256 + (0x30 + n / 10)) * 256 + (0x30 + n % 10)

/-- The algorithm whose steps have a closure in them, directly or in another closure: `Foo` for `Foo#01#02`, and
for `Foo` itself. `fuel` bounds how deep closures are nested. -/
def ownerOf : (fuel : Nat) → AlgId → AlgId
  | 0, id => id
  | fuel + 1, id => match Nat.beq (Nat.land id 0xFF0000) 0x230000 with
    | true => ownerOf fuel (Nat.shiftRight id 24)
    | false => id

example : ownerOf 8 (closureId (closureId n%"Foo" 1) 12) = n%"Foo" ∧ ownerOf 8 n%"Foo" = n%"Foo" ∧
    ownerOf 8 n%"#hasDuplicateProto" = n%"#hasDuplicateProto" := by decide

/-- What an id stands for, among the definitions of a program. -/
def defIn (defs : NameMap (List (AlgId × Def))) (id : AlgId) : Option Def :=
  match defs.find? (ownerOf 8 id) with
  | some ds => find? id ds
  | none => none

/-- An index without anything in it. -/
abbrev noIndex (defs : NameMap (List (AlgId × Def))) : Squash (Memo (defIn defs)) := .mk .empty

/-- A program as the machine runs it. `Ecma.lower` makes it from the notation. -/
structure Program where
  /-- The definitions of each algorithm: its own and those of the closures in its steps, by their ids. Which algorithms
  there are is known without lowering any, so the kernel lowers those that a run calls (spec 011 FR14). -/
  defs : NameMap (List (AlgId × Def)) := .leaf
  /-- The syntax-directed operations, by name. -/
  sdos : NameMap SdoTable := .leaf
  /-- The early error rules, by alternative (§17). -/
  earlyErrors : NameMap (List Rule) := .leaf
  /-- The schemas of Records, by name. -/
  schemas : NameMap Schema := .leaf
  /-- The internal methods of each kind of object, each with its algorithm (§6.1.7.2, §10). -/
  objects : NameMap (List (Name × AlgId)) := .leaf
  /-- The internal slots a kind of object is created with (§10.2, §10.3). -/
  slots : NameMap (List Name) := .leaf
  /-- The tables that algorithms look something up in: what is looked up, and the value beside it. -/
  tables : NameMap (List (Lit × Lit)) := .leaf
  /-- The well-known symbols (§6.1.5.1). -/
  symbols : List Name := []
  /-- The well-known intrinsic objects (§6.1.7.4), as the realm creates them (§9.3.2). -/
  intrinsics : List Intrinsic := []
  /-- The properties of the global object (§19). -/
  globals : List PropertyDef := []
  /-- The parser (spec 015). -/
  parser : ParserOps
  /-- Where compiled code finds the definitions. Programs that differ only here are equal. -/
  index : Squash (Memo (defIn defs)) := noIndex defs

/-- What an id stands for in a program. -/
def Program.def? (P : Program) (id : AlgId) : Option Def := defIn P.defs id

/-- `Program.def?` with the index. -/
@[inline] def Program.indexed? (P : Program) (id : AlgId) : Option Def := Memo.apply P.index id

/-- spec 001 FR1, spec 002 FR3: compiled code looks definitions up in the index, and they are the program's. -/
@[csimp] theorem Program.def?_eq : @Program.def? = @Program.indexed? := by
  funext P id
  exact (Memo.apply_eq P.index id).symm

/-- The ids of all definitions. -/
def idsOf (defs : NameMap (List (AlgId × Def))) : List AlgId := defs.toList.flatMap fun (_, ds) => ds.map (·.1)

end Ecma.Machine
