import Ecma.Meta.Stack
import Run.Later

/-!
# Where the runner's stack grows

spec 011 FR17: no function that the runner reaches takes a stack frame for each element of a program's List, String or set of characters. These are
all that take one for each time they go on, by what they go through. How deep a source text can go is in spec 015 FR17, and the stack that this needs
in spec 004 FR18.
-/

namespace Run.StackTest

stack_grows_only_in
  -- one step of an algorithm: its expressions and conditions, the arguments of a call, the locals
  Ecma.Machine.eval Ecma.Machine.evalAll Ecma.Machine.evalArgs Ecma.Machine.test Ecma.Machine.testAll Ecma.Machine.testAny Ecma.Machine.isAIn
  Ecma.Machine.isAnyOfIn Ecma.Machine.fieldsAreIn Ecma.Machine.capture Ecma.Machine.kidArgs Ecma.Machine.closuresFor Ecma.Machine.bindArgs
  Ecma.Machine.initialLocals Ecma.Machine.setNth Ecma.Machine.Exp.reads Ecma.Machine.Exp.anyReads Ecma.Machine.Test.reads Ecma.Machine.Test.anyReads
  -- the fields and slots that the standard gives to one kind of record or object
  Ecma.present Ecma.withField Ecma.without Ecma.Machine.Prim.names Ecma.Machine.Prim.slots
  -- the standard: its algorithms, its tables, the intrinsic objects of a realm
  Ecma.Lower Ecma.Notation Ecma.Machine.Prim.numbersInTable Ecma.Machine.Realm
  -- the tree of a source text
  Ecma.ParseNode Ecma.Machine.findRule Ecma.Machine.findOnly Ecma.Machine.countNodes Ecma.Machine.Prim.presentKids Ecma.Machine.kidsOf Ecma.Machine.Walk
  Ecma.Machine.legacyFunctions Ecma.Machine.legacyFunctionsIn Ecma.Machine.saysOf Ecma.Machine.bothOfList
  Ecma.Machine.parameterNames
  -- the digits of an array index, at most ten, and the variables of a loop that are copied in one step, at most 16
  Ecma.Machine.decimalOf Ecma.Machine.valuesIn
  -- the arguments of a call for which their object is made in one step, at most 1,024, and the parameters that got one
  Ecma.Machine.argumentProps Ecma.Machine.lastOnes Ecma.Machine.keysOfMapped Ecma.Machine.Mapped.makeAccessors
  -- a tree whose depth is the number of digits of an address, or of a character
  EcmaEngine.Cells EcmaEngine.Trie EcmaEngine.Unicode Ecma.Unicode.decompose
  -- a fixed number of units, bits or parts: 256, 8 and 20
  Ecma.Utf16.unpackOnto Ecma.Utf16.unpack Ecma.Utf16.packOnto Ecma.Utf16.packBits Ecma.Machine.Prim.onesFrom EcmaEngine.V8.Fdlibm
  -- the months of a year, at most 14, and the years of a table, at most 301
  EcmaEngine.Calendars
  -- the agents of a cluster, and the causes of one event
  Ecma.Machine.Memory Host.Waiting Host.Causes
  -- values in one another: completions, and what a closure captured, when two closures are compared
  Ecma.Machine.isSameDeep Ecma.Machine.areSameDeep Ecma.instDecidableEqRealTerm
  -- the parser: a tree of a source text, by its depth, and the children of a node (spec 015 FR17)
  EcmaParse.Raw.count EcmaParse.Raw.countAll EcmaParse.Raw.tokens EcmaParse.Raw.tokensAll EcmaParse.Raw.cps EcmaParse.Raw.cpsAll EcmaParse.Kid.full
  EcmaParse.Kid.fullAll EcmaParse.Kid.fullFrames EcmaParse.Finish.node EcmaParse.Finish.nodes EcmaParse.Finish.nodeTo EcmaParse.Finish.lexNode
  EcmaParse.Finish.lexNodes EcmaParse.Finish.wrap EcmaParse.Finish.inBlocks EcmaParse.Finish.prologue EcmaParse.Finish.beginsStrict
  EcmaParse.Finish.beginsStrictAny
  -- the places where what ends at one place begins, which are as many as it is deep there
  EcmaParse.Engine.mark
  -- the grammar: parameters, restrictions, classes of characters, terminals, goals, and the digits of a number of it
  EcmaParse.argMask EcmaParse.Finish.coverMask.maskOf EcmaParse.Parser.holding EcmaParse.Lexer.classIds EcmaParse.Engine.shift EcmaParse.St.goals
  EcmaParse.Tab.store
  -- a value in another one, in what the runner is asked and answers, and the items and fields of a request
  Protocol.Json.printOnto Protocol.Json.printItemsOnto Protocol.Json.printFieldsOnto Protocol.Json.readValue Protocol.Json.readItems
  Protocol.Json.readFields
  -- the runner's command line
  Run.Test262
  from main within Ecma EcmaEngine EcmaParse Host Run Protocol Init Std

/-! ## What the command says -/

/-- Not at the end: the sum comes after the call. -/
def sum : List Nat → Nat
  | [] => 0
  | n :: ns => n + sum ns

/-- At the end. -/
def sumFrom (done : Nat) : List Nat → Nat
  | [] => done
  | n :: ns => sumFrom (done + n) ns

mutual
/-- Through another one, which is not at the end there. -/
def evens : List Nat → List Nat
  | [] => []
  | n :: ns => n :: odds ns
def odds : List Nat → List Nat
  | [] => []
  | _ :: ns => evens ns
end

def all (ns : List Nat) : Nat × Nat × List Nat := (sum ns, sumFrom 0 ns, evens ns)

stack_grows_only_in Run.StackTest.sum Run.StackTest.evens Run.StackTest.odds from Run.StackTest.all within Run

/-- A loop that calls another one, and not at its end: neither has more than one frame there. -/
def sumsFrom (done : Nat) : List (List Nat) → Nat
  | [] => done
  | ns :: more => sumsFrom (done + sumFrom 0 ns) more

mutual
/-- Three that go on in one another, with one call that is not at the end: the stack grows in all of them. -/
def first : List Nat → Nat
  | [] => 0
  | _ :: ns => second ns
def second : List Nat → Nat
  | [] => 0
  | _ :: ns => third ns
def third : List Nat → Nat
  | [] => 0
  | n :: ns => n + first ns
end

def more (ns : List Nat) : Nat × Nat := (sumsFrom 0 [ns], first ns)

stack_grows_only_in Run.StackTest.first Run.StackTest.second Run.StackTest.third from Run.StackTest.more within Run

/--
error: the stack grows with what these go through (a loop with a `@[csimp]` theorem doesn't have that, or they are named here): [Run.StackTest.evens,
 Run.StackTest.odds]
---
error: these are named, and the stack does not grow in them: [Run.StackTest.sumFrom]
-/
#guard_msgs in
stack_grows_only_in Run.StackTest.sum Run.StackTest.sumFrom from Run.StackTest.all within Run

/-- error: there is no compiled function `Run.StackTest.none` -/
#guard_msgs in
stack_grows_only_in Run.StackTest.sum from Run.StackTest.none within Run

end Run.StackTest
