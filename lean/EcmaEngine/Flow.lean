import EcmaEngine.Actions
import EcmaEngine.Lines

/-!
# Which algorithms change objects

`flows` looks at the code of an algorithm: whether it writes [[Extensible]], [[Prototype]] and internal methods only to an object that it has made itself, and performs the operations on properties only
through OrdinaryDefineOwnProperty and OrdinaryDelete. `EntriesOf` says for the few algorithms that write such slots which local has the new object, from which line to which.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Notation

/-- What is known of a local. -/
inductive Known where
  /-- An object that this activation has made since it got control, or no object. -/
  | new
  /-- A Record that is there, and no object. -/
  | record
  /-- A Completion Record with such a Record in it, or an abrupt one. -/
  | completion
deriving DecidableEq, Repr

/-- From the line `first` to the line `last` the local has what is known. -/
structure Entry where
  first : Nat
  last : Nat
  var : Nat
  known : Known
deriving Repr

def Entry.covers (e : Entry) (pc : Nat) : Bool := Nat.ble e.first pc && Nat.ble pc e.last

/-- Whether an entry says this of a local at a line. -/
def knows (es : List Entry) (pc x : Nat) (k : Known) : Bool := es.any fun e => e.covers pc && Nat.beq e.var x && decide (e.known = k)

/-- Whether a local has a Record, or an object that is the activation's own. -/
def isOwned (es : List Entry) (pc x : Nat) : Bool := knows es pc x .new || knows es pc x .record

/-- The operations that leave such a value, with what it is. -/
def leaves (f : AlgId) : Option Known :=
  match Nat.beq f n%"MakeBasicObject", Nat.beq f n%"ToPropertyDescriptor" with
  | true, _ => some .new
  | _, true => some .completion
  | _, _ => none

/-- Whether an instruction keeps what the invariants speak of, or does so because of whose the object is. -/
def okAt (es : List Entry) (pc : Nat) : Instr → Bool
  -- "Set _O_.[[Extensible]] to *false*."
  | .setField _ f (.lit (.bool false)) => !isGuarded f || Nat.beq f n%"Extensible"
  | .setField r f _ => !isGuarded f || match r with | .var x => isOwned es pc x | _ => false
  | .act .setInternalMethod [r, .lit (.field m), _] => !isGuarded m || match r with | .var x => knows es pc x .new | _ => false
  | .act .setMethodsOf (.var x :: _) => knows es pc x .new
  | .act .createDataProperty [_, .var x, _] => knows es pc x .new
  | .act .setComponent [_, .lit (.enum m), _] | .act .removeField [_, .lit (.enum m)] => !isGuarded m
  | .act .setFieldNamed _ | .act .setComponent _ | .act .removeField _ => false
  | .act a _ => !isGuardedAction a
  | .call _ (.alg f) args => match Nat.beq f n%"ValidateAndApplyPropertyDescriptor", Nat.beq f n%"CompletePropertyDescriptor", args with
    | true, _, .lit .undefined :: _ => true
    | true, _, _ => false
    | _, true, [.var x] => knows es pc x .record
    | _, true, _ => false
    | _, _, _ => true
  | _ => true

/-- What an instruction leaves in the local that it writes, when it goes on at the next line. -/
def puts (es : List Entry) (pc x : Nat) (k : Known) : Instr → Bool
  | .eval d (.prim .newRecord [.lit (.enum s)]) => Nat.beq d x && decide (k = .record) && !Nat.beq s n%"Object"
  | .eval d (.prim .newObject _) | .eval d (.prim .newBuiltinFunction _) => Nat.beq d x && decide (k = .new)
  | .call d (.alg f) _ => Nat.beq d x && decide (leaves f = some k)
  | .returnIfAbrupt d (.var y) => Nat.beq d x && decide (k = .record) && knows es pc y .completion
  | _ => false

/-- Whether a local has what it had after an instruction, as far as it is known. After a call, what this activation had made is there for all. -/
def leavesAlone (x : Nat) (k : Known) : Instr → Bool
  | .eval d _ | .returnIfAbrupt d _ | .mustBeNormal d _ => !Nat.beq d x
  | .call d _ _ => !Nat.beq d x && !decide (k = .new)
  | .resume .. | .suspend .. => false
  | .next y r _ => !Nat.beq y x && !Nat.beq r x
  | .nextSuch .. | .first .. | .search .. => false
  | _ => true

/-- The lines that can come after an instruction. -/
def nexts (pc : Nat) : Instr → List Nat
  | .jump skip => [pc + 1 + skip]
  | .loop back => [pc - back]
  | .branch _ skip | .next _ _ skip | .first _ _ _ _ skip => [pc + 1, pc + 1 + skip]
  | .nextSuch _ _ _ skip => [pc + 1, pc + 1 + skip, pc]
  | .ret _ | .unsupported _ => []
  | _ => [pc + 1]

/-- Whether an entry still holds after an instruction, at each line that comes next. -/
def keepsEntry (es : List Entry) (pc : Nat) (i : Instr) (e : Entry) : Bool := (nexts pc i).all fun pc' => !e.covers pc' || puts es pc e.var e.known i || e.covers pc && leavesAlone e.var e.known i

def flowsFrom (es : List Entry) (pc : Nat) : List Line → Bool
  | [] => true
  | l :: ls => okAt es pc l.instr && es.all (keepsEntry es pc l.instr) && flowsFrom es (pc + 1) ls

/-- What is known of a local from the beginning: CompletePropertyDescriptor gets a Record. -/
def isGiven (a : AlgId) (e : Entry) : Bool := Nat.beq a n%"CompletePropertyDescriptor" && Nat.beq e.var 0 && decide (e.known = .record)

/-- Whether the code of an algorithm keeps what the invariants speak of, with what these entries say of its locals. -/
def flows (q : Proc) (es : List Entry) : Bool := es.all (fun e => !e.covers 0 || isGiven q.id e) && flowsFrom es 0 q.code.toList

/-- The locals that have a new object or a Record, for the algorithms that write one of the guarded fields. -/
def entriesOf (a : AlgId) : List Entry := (find? a [
  (n%"MakeBasicObject", [⟨2, 6, 1, .new⟩]), (n%"OrdinaryObjectCreate", [⟨4, 4, 3, .new⟩]), (n%"ArrayCreate", [⟨5, 6, 2, .new⟩]), (n%"ProxyCreate", [⟨5, 5, 2, .new⟩]),
  (n%"StringCreate", [⟨1, 5, 2, .new⟩]), (n%"TypedArrayCreate", [⟨2, 10, 2, .new⟩]), (n%"BoundFunctionCreate", [⟨6, 6, 5, .new⟩]), (n%"CreateBuiltinFunction", [⟨9, 11, 9, .new⟩]),
  (n%"ModuleNamespaceCreate", [⟨3, 7, 3, .new⟩]), (n%"CreateMappedArgumentsObject", [⟨2, 7, 5, .new⟩]), (n%"ToPropertyDescriptor", [⟨3, 51, 1, .record⟩]),
  (n%"OrdinaryGetOwnProperty", [⟨3, 13, 2, .record⟩]), (n%"CompletePropertyDescriptor", [⟨0, 24, 0, .record⟩]),
  (n%"Proxy exotic object.[[GetOwnProperty]]", [⟨30, 30, 10, .completion⟩, ⟨31, 31, 8, .record⟩])]).getD []

/-- The algorithms whose steps are looked at one by one. -/
def byHand : List AlgId := [n%"OrdinarySetPrototypeOf", n%"OrdinaryDefineOwnProperty", n%"OrdinaryDelete", n%"ValidateAndApplyPropertyDescriptor", n%"CreateIntrinsics"]

/-- What is asked of each definition of a program. -/
def isChecked (a : AlgId) (q : Proc) : Bool := Nat.beq q.id a && (byHand.any (Nat.beq a) || flows q (entriesOf a))

end EcmaEngine.Invariants
