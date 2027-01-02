import EcmaEngine.Actions
import EcmaEngine.Lines

/-!
# Which algorithms change objects

`flows` looks at the code of an algorithm: whether it writes [[Extensible]], [[Prototype]] and internal methods only to an object that it has made itself, and performs the operations on properties
only through OrdinaryDefineOwnProperty and OrdinaryDelete. The first of these it may ask only for an object that is no TypedArray, for that has no property in the store for a Number (§10.4.5.4). The
slots that say which bytes of a buffer a TypedArray has are written only to one that hasn't got its buffer. `entriesOf` says for the few algorithms that write such slots which local has the object,
from which line to which.

`minds` looks at what only one activation writes: the fields of a Property Descriptor that it has made itself, and the buffer of an object that nobody else has yet (`claimants`).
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
  /-- An object that had no buffer when this activation got control. -/
  | seatless
  /-- An object that is there, and no TypedArray: it never gets the internal methods of one. -/
  | foreign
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

/-! ## Descriptions and objects that one activation has alone (§6.2.6, §10.1.12) -/

/-- The fields of a Property Descriptor but for [[Value]] (§6.2.6). -/
def isDescribing (f : Name) : Bool := Nat.beq f n%"Writable" || Nat.beq f n%"Enumerable" || Nat.beq f n%"Configurable" || Nat.beq f n%"Get" || Nat.beq f n%"Set"

/-- The slot with the buffer of a TypedArray or a DataView: an object that has got one is complete for everybody (§23.2.5, §25.3.2). -/
def isSeat (f : Name) : Bool := Nat.beq f n%"ViewedArrayBuffer"

/-- The fields that only an activation writes that has the Record or the object alone. -/
def isProtected (f : Name) : Bool := isDescribing f || isSeat f

/-- From the line `first` to the line `last` an algorithm has the Record or the object in the local `var` alone. -/
structure Claim where
  alg : AlgId
  first : Nat
  last : Nat
  var : Nat

/-- The constructors of TypedArrays (§23.2.5), which have the same steps. -/
def makers : List AlgId := [n%"%Int8Array%", n%"%Uint8Array%", n%"%Uint8ClampedArray%", n%"%Int16Array%", n%"%Uint16Array%", n%"%Int32Array%", n%"%Uint32Array%", n%"%BigInt64Array%", n%"%BigUint64Array%",
  n%"%Float16Array%", n%"%Float32Array%", n%"%Float64Array%"]

/-- The algorithms that write to a description which they have made themselves, and those that have a new object before it can have got a buffer: one makes it, and hands it on to the next (§10.1.12,
§10.1.13, §23.2.5.1, §25.3.2.1). -/
def claimants : List Claim := [⟨n%"ArraySetLength", 5, 1000000, 2⟩, ⟨n%"OrdinaryGetOwnProperty", 3, 1000000, 2⟩, ⟨n%"ToPropertyDescriptor", 3, 1000000, 1⟩,
  ⟨n%"MakeBasicObject", 2, 6, 1⟩, ⟨n%"OrdinaryObjectCreate", 4, 5, 3⟩, ⟨n%"OrdinaryCreateFromConstructor", 8, 8, 5⟩, ⟨n%"%DataView%", 24, 24, 10⟩, ⟨n%"%DataView%", 25, 34, 9⟩,
  ⟨n%"TypedArrayCreate", 2, 11, 2⟩, ⟨n%"AllocateTypedArray", 3, 16, 5⟩, ⟨n%"AllocateTypedArrayBuffer", 0, 5, 0⟩, ⟨n%"InitializeTypedArrayFromArrayBuffer", 0, 31, 0⟩,
  ⟨n%"InitializeTypedArrayFromTypedArray", 0, 30, 0⟩, ⟨n%"InitializeTypedArrayFromList", 0, 1, 0⟩, ⟨n%"InitializeTypedArrayFromArrayLike", 0, 2, 0⟩] ++
  makers.flatMap fun a => [⟨a, 12, 12, 13⟩, ⟨a, 13, 14, 7⟩, ⟨a, 17, 26, 7⟩, ⟨a, 29, 37, 7⟩, ⟨a, 40, 40, 7⟩]

/-- The local with what an activation has alone at a line, if it has anything. -/
def claimVar (a : AlgId) (pc : Nat) : Option Nat := (claimants.find? fun c => Nat.beq c.alg a && Nat.ble c.first pc && Nat.ble pc c.last).map (·.var)

/-- AllocateTypedArray hands the TypedArray on at the line 14 when it got a length, in its fourth argument, and has it alone to the end when it got none. -/
def splits (a : AlgId) : Bool := Nat.beq a n%"AllocateTypedArray"

/-- Those that have a description alone, and no object. -/
def describes (a : AlgId) : Bool := Nat.beq a n%"ArraySetLength" || Nat.beq a n%"OrdinaryGetOwnProperty" || Nat.beq a n%"ToPropertyDescriptor"

/-- Those that return what they have alone. -/
def givesItsOwn (a : AlgId) : Bool := Nat.beq a n%"MakeBasicObject" || Nat.beq a n%"OrdinaryObjectCreate" || Nat.beq a n%"OrdinaryCreateFromConstructor" || Nat.beq a n%"TypedArrayCreate" || splits a

/-! ## What an instruction keeps -/

/-- Whether a local has an object without a buffer at a line, because the activation has it alone there, or has had it since it got control. -/
def isSeatless (a : AlgId) (es : List Entry) (pc x : Nat) : Bool := knows es pc x .seatless || Nat.blt pc 15 && hasAlone a pc x || !splits a && hasAlone a pc x
where hasAlone (a : AlgId) (pc x : Nat) : Bool := !describes a && match claimVar a pc with | some y => Nat.beq x y | none => false

/-- The internal methods that change an object without a look at what it is, and ArraySetLength, which one of them calls: the object is no TypedArray. Two of them are the ones of ordinary objects,
which an object has as well that is not there. -/
def asksForeign (f : AlgId) : Bool := isOfItsObject f || Nat.beq f n%"ArraySetLength"

/-- These, and the two operations that they call. -/
def wantsForeign (f : AlgId) : Bool := asksForeign f || Nat.beq f n%"OrdinaryDefineOwnProperty" || Nat.beq f n%"OrdinaryPreventExtensions"

/-- Those of them that get an object that is there. -/
def getsForeign (f : AlgId) : Bool := asksForeign f && !Nat.beq f n%"ordinary object.[[DefineOwnProperty]]" && !Nat.beq f n%"ordinary object.[[PreventExtensions]]"

/-- Whether an instruction keeps what the invariants speak of, or does so because of whose the object is. -/
def okAt (a : AlgId) (es : List Entry) (pc : Nat) : Instr → Bool
  | .setField r f _ => !isGuarded f || match r with | .var x => isOwned es pc x || isSeating f && isSeatless a es pc x | _ => false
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
    | _, _, args => match wantsForeign f, args with
      | true, .var x :: _ => knows es pc x .foreign
      | true, _ => false
      | false, _ => true
  | _ => true

/-- What an instruction leaves in the local that it writes, when it goes on at the next line. -/
def puts (a : AlgId) (es : List Entry) (pc x : Nat) (k : Known) : Instr → Bool
  -- what is known of an object that the activation has had alone stays known of the store in which it got control
  | .setField _ _ _ => decide (k = .seatless) && isSeatless a es pc x
  | .act .setInternalMethod [.var y, .lit (.field m), .lit (.algorithm g)] => Nat.beq y x && decide (k = .foreign) && knows es pc y .new && Nat.beq m n%"DefineOwnProperty" && !Nat.beq g n%"TypedArray.[[DefineOwnProperty]]"
  | .eval d (.prim .newRecord [.lit (.enum s)]) => Nat.beq d x && decide (k = .record) && !Nat.beq s n%"Object"
  | .eval d (.prim .newObject _) | .eval d (.prim .newBuiltinFunction _) => Nat.beq d x && decide (k = .new)
  | .call d (.alg f) _ => Nat.beq d x && decide (leaves f = some k)
  | .returnIfAbrupt d (.var y) => Nat.beq d x && decide (k = .record) && knows es pc y .completion
  | _ => false

/-- Whether a local has what it had after an instruction, as far as it is known. After a call, what this activation had made is there for all. -/
def leavesAlone (x : Nat) (k : Known) : Instr → Bool
  | .eval d _ | .returnIfAbrupt d _ | .mustBeNormal d _ => !Nat.beq d x
  | .call d _ _ => !Nat.beq d x && !decide (k = .new) && !decide (k = .seatless)
  | .resume .. | .suspend .. => false
  | .act _ _ => !decide (k = .foreign)
  | .setField _ f _ => !decide (k = .foreign) || !isFirm f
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
def keepsEntry (a : AlgId) (es : List Entry) (pc : Nat) (i : Instr) (e : Entry) : Bool := (nexts pc i).all fun pc' => !e.covers pc' || puts a es pc e.var e.known i || e.covers pc && leavesAlone e.var e.known i

def flowsFrom (a : AlgId) (es : List Entry) (pc : Nat) : List Line → Bool
  | [] => true
  | l :: ls => okAt a es pc l.instr && es.all (keepsEntry a es pc l.instr) && flowsFrom a es (pc + 1) ls

/-- What is known of a local from the beginning: CompletePropertyDescriptor gets a Record, and these internal methods get an object that is no TypedArray. -/
def isGiven (a : AlgId) (e : Entry) : Bool := Nat.beq e.var 0 && match e.known with
  | .record => Nat.beq a n%"CompletePropertyDescriptor"
  | .foreign => getsForeign a
  | _ => false

/-- Whether the code of an algorithm keeps what the invariants speak of, with what these entries say of its locals. -/
def flows (q : Proc) (es : List Entry) : Bool := es.all (fun e => !e.covers 0 || isGiven q.id e) && flowsFrom q.id es 0 q.code.toList

/-- The locals that have a new object or a Record, for the algorithms that write one of the guarded fields. -/
def entriesOf (a : AlgId) : List Entry := (find? a [
  (n%"MakeBasicObject", [⟨2, 6, 1, .new⟩]), (n%"OrdinaryObjectCreate", [⟨4, 4, 3, .new⟩]), (n%"ArrayCreate", [⟨5, 6, 2, .new⟩, ⟨7, 7, 2, .foreign⟩]), (n%"ProxyCreate", [⟨5, 5, 2, .new⟩]),
  (n%"StringCreate", [⟨1, 5, 2, .new⟩]), (n%"TypedArrayCreate", [⟨2, 10, 2, .new⟩]), (n%"BoundFunctionCreate", [⟨6, 6, 5, .new⟩]), (n%"CreateBuiltinFunction", [⟨9, 11, 9, .new⟩]),
  (n%"ModuleNamespaceCreate", [⟨3, 7, 3, .new⟩]), (n%"CreateMappedArgumentsObject", [⟨2, 7, 5, .new⟩]), (n%"ToPropertyDescriptor", [⟨3, 51, 1, .record⟩]),
  (n%"OrdinaryGetOwnProperty", [⟨3, 13, 2, .record⟩]), (n%"CompletePropertyDescriptor", [⟨0, 24, 0, .record⟩]),
  (n%"Proxy exotic object.[[GetOwnProperty]]", [⟨30, 30, 10, .completion⟩, ⟨31, 31, 8, .record⟩]), (n%"%DataView%", [⟨35, 36, 9, .seatless⟩]), (n%"AllocateTypedArrayBuffer", [⟨6, 8, 0, .seatless⟩]),
  (n%"InitializeTypedArrayFromTypedArray", [⟨31, 33, 0, .seatless⟩]), (n%"InitializeTypedArrayFromArrayBuffer", [⟨32, 32, 0, .seatless⟩]),
  (n%"ArraySetLength", [⟨0, 52, 0, .foreign⟩]),
  (n%"Array exotic object.[[DefineOwnProperty]]", [⟨0, 26, 0, .foreign⟩]), (n%"String exotic object.[[DefineOwnProperty]]", [⟨0, 5, 0, .foreign⟩]),
  (n%"arguments exotic object.[[DefineOwnProperty]]", [⟨0, 18, 0, .foreign⟩]), (n%"module namespace exotic object.[[DefineOwnProperty]]", [⟨0, 1, 0, .foreign⟩])]).getD []

/-- The algorithms whose steps are looked at one by one. -/
def byHand : List AlgId := [n%"OrdinarySetPrototypeOf", n%"OrdinaryDefineOwnProperty", n%"OrdinaryDelete", n%"ValidateAndApplyPropertyDescriptor", n%"CreateIntrinsics", n%"OrdinaryPreventExtensions", n%"ordinary object.[[DefineOwnProperty]]", n%"ordinary object.[[PreventExtensions]]",
  n%"TypedArray.[[DefineOwnProperty]]", n%"TypedArray.[[PreventExtensions]]", n%"AllocateArrayBuffer", n%"AllocateSharedArrayBuffer", n%"DetachArrayBuffer", n%"%ArrayBuffer.prototype.resize%"]

/-! ## What only one activation writes -/

/-- Whether an instruction writes to none of these fields, or does so where the activation has the Record alone, or to one that is not there yet. Who writes the buffer has the object alone no longer.
An Evaluation has other names. -/
def sparesAt (a : AlgId) (pc : Nat) : Instr → Bool
  | .setField r f _ => !isProtected f || isDescribing f && Nat.beq a n%"CompletePropertyDescriptor" || !splits a && match r, claimVar a pc with
    | .var x, some y => Nat.beq x y && (!isSeat f || (claimVar a (pc + 1)).isNone)
    | _, _ => false
  | .act .setComponent [_, .lit (.enum f), _] | .act .removeField [_, .lit (.enum f)] => !isProtected f
  | .act .setFieldNamed _ | .act .setComponent _ | .act .removeField _ => false
  | .act .setInternalMethod [_, .lit (.field m), _] => !isProtected m || Nat.beq m n%"Get" || Nat.beq m n%"Set"
  | .act .setInternalMethod _ => false
  | _ => true

/-- Whether a call hands on what its callee has alone from the beginning: that is its first argument, and the caller has it alone before and not any more behind it. -/
def handsOn (a : AlgId) (pc : Nat) : Instr → Bool
  | .call _ (.alg g) args => match claimVar g 0 with
    | none => true
    | some y => Nat.beq y 0 && match args, claimVar a pc with
      | .var x :: _, some z => Nat.beq x z && !describes a && (!splits a && (claimVar a (pc + 1)).isNone || splits a && Nat.beq pc 14)
      | _, _ => false
  | _ => true

/-- Whether an algorithm that returns what it has alone returns that, or throws. -/
def returnsItsOwn (a : AlgId) (pc : Nat) : Instr → Bool
  | .ret (.var x) | .ret (.asCompletion (.var x)) => match claimVar a pc with | some y => Nat.beq x y | none => false
  | .ret (.record schema (f :: _) (.lit (.enum t) :: _)) => Nat.beq schema n%"Completion Record" && Nat.beq f n%"Type" && !Nat.beq t n%"normal"
  | .ret _ => false
  | _ => true

/-- Whether AllocateTypedArray leaves its fourth argument alone, comes to the line 14 only when it has one, and never goes back from behind it. -/
def splitsAt (pc : Nat) (i : Instr) : Bool := leavesAlone 3 .record i && (nexts pc i).all fun pc' => (!Nat.ble 15 pc || Nat.ble 15 pc') && (!Nat.beq pc' 14 || match i with
  | .branch (.not (.isPresent (.var x))) skip => Nat.beq x 3 && !Nat.beq skip 0 && Nat.beq pc' (pc + 1 + skip)
  | _ => false)

/-- Whether the local with what is the activation's own keeps it at each line that comes next, and where it gets something, whether that is new, or has been another one's own. -/
def claimsAt (a : AlgId) (pc : Nat) (i : Instr) : Bool := handsOn a pc i && (!givesItsOwn a || returnsItsOwn a pc i) && (!splits a || splitsAt pc i) && (nexts pc i).all fun pc' => match claimVar a pc' with
  | none => true
  | some x => (match claimVar a pc with | some y => Nat.beq x y && leavesAlone x .record i | none => false) || match i with
    | .eval d (.prim .newRecord _) | .eval d (.prim .newObject _) => Nat.beq d x
    | .eval d (.prim .copy _) => Nat.beq d x && describes a
    | .call d (.alg g) args => Nat.beq d x && givesItsOwn g && (!splits g || Nat.beq args.length 3)
    | .returnIfAbrupt d (.var y) => Nat.beq d x && match claimVar a pc with | some z => Nat.beq y z | none => false
    | _ => false

/-- "If _Desc_ does not have a [[Writable]] field, set _Desc_.[[Writable]] to …": CompletePropertyDescriptor comes to a write only from a condition that says that there is no such field. -/
def completesAt (ls : List Line) (pc : Nat) (i : Instr) : Bool := (nexts pc i).all fun pc' => match ls[pc']? with
  | some ⟨_, .setField r f _⟩ => !isDescribing f || match r, i with
    | .var x, .branch (.not (.hasField (.var y) g)) (_ + 1) => Nat.beq x y && Nat.beq f g && Nat.beq pc' (pc + 1)
    | _, _ => false
  | _ => true

/-- A question about each line of an algorithm, and where it stands. -/
def everyLine (t : Nat → Instr → Bool) : Nat → List Line → Bool
  | _, [] => true
  | n, l :: ls => t n l.instr && everyLine t (n + 1) ls

theorem everyLine_at {t : Nat → Instr → Bool} {p : Notation.StepPath} {i : Instr} : ∀ {ls : List Line} {n k : Nat}, everyLine t n ls = true → ls[k]? = some ⟨p, i⟩ → t (n + k) i = true
  | [], _, _, _, h => by cases h
  | l :: ls, n, 0, hl, h => by cases h; unfold everyLine at hl; rw [Bool.and_eq_true] at hl; exact hl.1
  | l :: ls, n, k + 1, hl, h => by
    unfold everyLine at hl
    rw [Bool.and_eq_true] at hl
    have := everyLine_at (n := n + 1) (k := k) hl.2 h
    rwa [show n + 1 + k = n + (k + 1) by omega] at this

theorem fetch_line {P : Machine.Program} {a : AlgId} {pc : Nat} {q : Proc} {p : Notation.StepPath} {i : Instr} (hq : P.def? a = some (.proc q)) (h : Machine.fetch P a pc = some ⟨p, i⟩) : q.code.toList[pc]? = some ⟨p, i⟩ := by
  unfold Machine.fetch at h
  rw [hq] at h
  have h : item? q.code pc = some ⟨p, i⟩ := h
  rw [item?_eq] at h
  rw [Array.getElem?_toList]; exact h

/-- Whether an algorithm does not begin with a write. -/
def beginsWell (q : Proc) : Bool := match q.code.toList with
  | ⟨_, .setField _ f _⟩ :: _ => !isDescribing f
  | _ => true

/-- Whether an algorithm that has its first argument alone from the beginning gets it as it is, and whether the fourth one of AllocateTypedArray can be missing. -/
def takesOwn (q : Proc) : Bool := ((claimVar q.id 0).isNone || match q.params with | .required :: _ => true | _ => false) &&
  (!splits q.id || match q.params with | [.required, .required, .required, .optional] => true | _ => false)

/-- What is asked of each definition of a program, for what an activation has alone. -/
def minds (q : Proc) : Bool := everyLine (sparesAt q.id) 0 q.code.toList && everyLine (claimsAt q.id) 0 q.code.toList && takesOwn q &&
  (!Nat.beq q.id n%"CompletePropertyDescriptor" || beginsWell q && everyLine (completesAt q.code.toList) 0 q.code.toList)

/-- What is asked of each definition of a program. One that wants an object which is no TypedArray takes its arguments as they are. -/
def isChecked (a : AlgId) (q : Proc) : Bool := Nat.beq q.id a && minds q && (!wantsForeign a || q.params.all (· == .required)) && (byHand.any (Nat.beq a) || flows q (entriesOf a))

end EcmaEngine.Invariants
