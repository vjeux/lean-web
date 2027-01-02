import Ecma.Machine.Bind
import Ecma.Machine.Memory
import Ecma.Machine.Realm

/-!
# Primitives that are steps

The meaning of each `Ecma.Notation.Action` (spec 011 FR2): what it does to the store and to the
execution context stack. A constructor quotes the sentence of the specification it stands for, with its
clause; the function here is named after it.
-/

namespace Ecma.Machine

open Notation

/-- What a step gives: the store and the execution context stack after it, or a fault. -/
inductive Acted (M : Model) where
  | ok (σ : M.Store) (context : List Ref)
  | fail (why : Fault) (σ : M.Store)

namespace Act

variable {M : Model}

/-- The arguments are not what the sentence speaks of. -/
def badArgs (σ : M.Store) : Acted M := .fail (.stuck n%"argument types") σ

/-! ## Lists (§6.2.2) -/

def append (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r] => .ok (M.push σ r v) cx
  | _ => badArgs σ

def appendAll (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.list s, .list r] => .ok (M.setElems σ r (M.elems σ r ++ M.elems σ s)) cx
  | _ => badArgs σ

def prepend (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r] => .ok (M.setElems σ r (v :: M.elems σ r)) cx
  | _ => badArgs σ

/-- The elements without the first one that `is` says yes to. -/
@[specialize] def without (is : Value M → Bool) : List (Value M) → List (Value M)
  | [] => []
  | w :: ws => match is w with
    | true => ws
    | false => w :: without is ws

/-- `without` in a loop. -/
@[specialize] def withoutLoop (is : Value M → Bool) : (done ws : List (Value M)) → List (Value M)
  | done, [] => done.reverse
  | done, w :: ws => match is w with
    | true => done.reverseAux ws
    | false => withoutLoop is (w :: done) ws

theorem withoutLoop_eq (is : Value M → Bool) : ∀ ws done : List (Value M), withoutLoop is done ws = done.reverse ++ without is ws
  | [], done => by simp [withoutLoop, without]
  | w :: ws, done => by
    rw [withoutLoop, without]
    split
    · simp [List.reverseAux_eq]
    · rw [withoutLoop_eq is ws]; simp

@[specialize] def withoutByLoop (is : Value M → Bool) (ws : List (Value M)) : List (Value M) := withoutLoop is [] ws

@[csimp] theorem without_eq : @without = @withoutByLoop := by
  funext M is ws; rw [withoutByLoop, withoutLoop_eq]; rfl

def remove (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | v :: .list r :: more => .ok (M.setElems σ r (without (sameIn (!more.isEmpty) v) (M.elems σ r))) cx
  | _ => badArgs σ

def removeFirst (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.list r] => match M.elem σ r 0 with
    | some _ => .ok (M.removeFirst σ r) cx
    | none => .fail (.stuck n%"empty List") σ
  | _ => badArgs σ

def removeLast (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.list r] => match M.elems σ r with
    | [] => .fail (.stuck n%"empty List") σ
    | vs => .ok (M.setElems σ r vs.dropLast) cx
  | _ => badArgs σ

/-- The first element that is `v` becomes `w`: when none is, nothing changes. -/
def replace (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | v :: .list r :: w :: more => match (match more with
      | [] => positionOf v r 0 σ
      | _ :: _ => (positionIn (isSameByValue v) 0 (M.elems σ r), σ)) with
    | (some i, σ) => .ok (M.setElem σ r i w) cx
    | (none, σ) => .ok σ cx
  | _ => badArgs σ

/-- The elements with `v` before position `i`; `none` when there are fewer than `i`. -/
def inserted (v : Value M) : (i : Nat) → List (Value M) → Option (List (Value M))
  | 0, ws => some (v :: ws)
  | _ + 1, [] => none
  | i + 1, w :: ws => match inserted v i ws with
    | some ws => some (w :: ws)
    | none => none

/-- `inserted` in a loop. -/
def insertedLoop (v : Value M) : (done : List (Value M)) → (i : Nat) → List (Value M) → Option (List (Value M))
  | done, 0, ws => some (done.reverseAux (v :: ws))
  | _, _ + 1, [] => none
  | done, i + 1, w :: ws => insertedLoop v (w :: done) i ws

theorem insertedLoop_eq (v : Value M) : ∀ (i : Nat) (ws done : List (Value M)), insertedLoop v done i ws = (inserted v i ws).map (done.reverse ++ ·)
  | 0, ws, done => by simp [insertedLoop, inserted, List.reverseAux_eq]
  | _ + 1, [], _ => rfl
  | i + 1, w :: ws, done => by rw [insertedLoop, inserted, insertedLoop_eq v i ws]; cases inserted v i ws <;> simp

def insertedByLoop (v : Value M) (i : Nat) (ws : List (Value M)) : Option (List (Value M)) := insertedLoop v [] i ws

@[csimp] theorem inserted_eq : @inserted = @insertedByLoop := by
  funext M v i ws; rw [insertedByLoop, insertedLoop_eq]; cases inserted v i ws <;> rfl

def insertAt (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r, .math (.int (.ofNat i))] => match inserted v i (M.elems σ r) with
    | some vs => .ok (M.setElems σ r vs) cx
    | none => .fail (.stuck n%"List index") σ
  | _ => badArgs σ

/-- The code units of the [[Key]] of a Record, "treating the value of each such field as a sequence of UTF-16
code unit values". -/
def keyUnits (σ : M.Store) : Value M → Option (List Nat)
  | .record r => match M.field σ r n%"Key" with
    | .str s => some (M.strUnits s)
    | _ => none
  | _ => none

/-- The Records in the order of their keys. -/
def sortedByKey (σ : M.Store) : List (Value M) → (sorted : List (List Nat × Value M)) →
    Option (List (Value M))
  | [], sorted => some (sorted.map (·.2))
  | v :: vs, sorted => match keyUnits σ v with
    | some k => sortedByKey σ vs (Prim.insertByKey k v sorted)
    | none => none

def sortByKey (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.list r] => match sortedByKey σ (M.elems σ r) [] with
    | some vs => .ok (M.setElems σ r vs) cx
    | none => badArgs σ
  | _ => badArgs σ

/-! ## Objects (§10.1) -/

/-- An object without internal methods of its own has the ordinary ones (`internalMethodOf`), so there is
nothing to write. -/
def setOrdinaryMethods (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.obj _] => .ok σ cx
  | _ => badArgs σ

/-- The fields set, one after the other. -/
def setFields (o : Ref) : List (Name × AlgId) → M.Store → M.Store
  | [], σ => σ
  | (m, a) :: ms, σ => setFields o ms (M.setField σ o m (.alg a))

/-- The internal methods that every object has, "essential" ones (§6.1.7.2, Table 4): all but those of functions. -/
def isEssential (m : Name) : Bool := !(Nat.beq m n%"Call" || Nat.beq m n%"Construct")

def setMethodsOf (E : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.obj o, .enum kind] => match E.prog.objects.find? kind with
    | some ms => .ok (setFields o (ms.filter fun (m, _) => isEssential m) σ) cx
    | none => .fail (.unsupported kind) σ
  | _ => badArgs σ

def setInternalMethod (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.obj o, .enum m, .alg a] => .ok (M.setField σ o m (.alg a)) cx
  | _ => badArgs σ

/-- The field of a Property Descriptor if it has it, and otherwise the attribute's default value (§6.1.7.1, Table 3); `none` when it has something
that no property can have (§6.2). -/
def fieldOr (σ : M.Store) (desc : Ref) (f : Name) (dflt : LanguageValue M.toSorts) : Option (LanguageValue M.toSorts) :=
  match M.field σ desc f with
  | .absent => some dflt
  | v => v.language?

/-- A step gives a property or a variable something that is no value of the language: "such values cannot be stored as properties of objects or
values of ECMAScript language variables" (§6.2). -/
def notOfTheLanguage (σ : M.Store) : Acted M := .fail (.stuck n%"no language value") σ

/-- `fieldOr` for an attribute that is a Boolean; the default is *false*. -/
def flag (σ : M.Store) (desc : Ref) (f : Name) : Bool :=
  match M.field σ desc f with
  | .bool b => b
  | _ => false

def createDataProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key?, fieldOr σ d n%"Value" .undefined with
    | some k, some v => .ok (M.setProp σ o k (.data v (flag σ d n%"Writable") (flag σ d n%"Enumerable") (flag σ d n%"Configurable"))) cx
    | some _, none => notOfTheLanguage σ
    | none, _ => badArgs σ
  | _ => badArgs σ

def createAccessorProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key?, fieldOr σ d n%"Get" .undefined, fieldOr σ d n%"Set" .undefined with
    | some k, some g, some s => .ok (M.setProp σ o k (.accessor g s (flag σ d n%"Enumerable") (flag σ d n%"Configurable"))) cx
    | some _, _, _ => notOfTheLanguage σ
    | none, _, _ => badArgs σ
  | _ => badArgs σ

/-- Whether a Property Descriptor has none of two fields. "A Property Descriptor value may not be both a data Property Descriptor and an accessor Property Descriptor" (§6.2.6), so nothing is replaced
by what one says that is both. -/
def hasNeither (σ : M.Store) (d : Ref) (f g : Name) : Bool :=
  match M.field σ d f, M.field σ d g with
  | .absent, .absent => true
  | _, _ => false

def replaceWithAccessor (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .bool configurable, .bool enumerable, .record d] =>
    match k.key?, fieldOr σ d n%"Get" .undefined, fieldOr σ d n%"Set" .undefined, hasNeither σ d n%"Value" n%"Writable" with
    | some k, some g, some s, true => .ok (M.setProp σ o k (.accessor g s enumerable configurable)) cx
    | some _, _, _, _ => notOfTheLanguage σ
    | none, _, _, _ => badArgs σ
  | _ => badArgs σ

def replaceWithData (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .bool configurable, .bool enumerable, .record d] => match k.key?, fieldOr σ d n%"Value" .undefined, hasNeither σ d n%"Get" n%"Set" with
    | some k, some v, true => .ok (M.setProp σ o k (.data v (flag σ d n%"Writable") enumerable configurable)) cx
    | some _, _, _ => notOfTheLanguage σ
    | none, _, _ => badArgs σ
  | _ => badArgs σ

/-- A property with the fields of a Property Descriptor written over its attributes; `none` when the
descriptor has a field the property has no attribute for, or a value that no property can have. -/
def written (σ : M.Store) (d : Ref) : Property M.toSorts → Option (Property M.toSorts)
  | .data v w e c => match M.field σ d n%"Get", M.field σ d n%"Set", fieldOr σ d n%"Value" v with
    | .absent, .absent, some v => some (.data v
        (match M.field σ d n%"Writable" with | .bool b => b | _ => w)
        (match M.field σ d n%"Enumerable" with | .bool b => b | _ => e)
        (match M.field σ d n%"Configurable" with | .bool b => b | _ => c))
    | _, _, _ => none
  | .accessor g s e c => match M.field σ d n%"Value", M.field σ d n%"Writable", fieldOr σ d n%"Get" g, fieldOr σ d n%"Set" s with
    | .absent, .absent, some g, some s => some (.accessor g s
        (match M.field σ d n%"Enumerable" with | .bool b => b | _ => e)
        (match M.field σ d n%"Configurable" with | .bool b => b | _ => c))
    | _, _, _, _ => none

def setAttributes (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key? with
    | some k => match M.prop σ o k with
      | some p => match written σ d p with
        | some p => .ok (M.setProp σ o k p) cx
        | none => .fail (.stuck n%"no such attribute or value") σ
      | none => .fail (.stuck n%"no such property") σ
    | none => badArgs σ
  | _ => badArgs σ

def removeOwnProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o] => match k.key? with
    | some k => .ok (M.removeProp σ o k) cx
    | none => badArgs σ
  | _ => badArgs σ

def setFieldNamed (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [o, n, v] => match o, Prim.fieldName n with
    | .record r, some f => .ok (M.setField σ r f v) cx
    -- “Internal slots … may not be dynamically added” (§6.1.7.2).
    | .obj r, some f => match isThere (M.field σ r f) with
      | true => .ok (M.setField σ r f v) cx
      | false => .fail (.stuck f) σ
    | _, _ => badArgs σ
  | _ => badArgs σ

/-- A field without a value is none. -/
def removeField (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record r, .enum f] => .ok (M.setField σ r f .absent) cx
  | _ => badArgs σ

/-! ## Environments (§9.1.1) -/

def createMutable (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, .bool deletable] =>
    .ok (M.setBinding σ env n (.uninitialized true false deletable)) cx
  | _ => badArgs σ

def createImmutable (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, .bool strict] =>
    .ok (M.setBinding σ env n (.uninitialized false strict false)) cx
  | _ => badArgs σ

def setBoundValue (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, v] => match v.language?, M.binding σ env n with
    | some v, some (.direct _ m s d) | some v, some (.uninitialized m s d) => .ok (M.setBinding σ env n (.direct v m s d)) cx
    | none, _ => notOfTheLanguage σ
    | _, _ => .fail (.stuck n%"no such binding") σ
  | _ => badArgs σ

/-- A binding with a value is initialized: there is nothing more to record. -/
def recordInitialized (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n] => match M.binding σ env n with
    | some (.uninitialized ..) => .fail (.stuck n%"uninitialized binding") σ
    | some _ => .ok σ cx
    | none => .fail (.stuck n%"no such binding") σ
  | _ => badArgs σ

def removeBinding (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n] => .ok (M.removeBinding σ env n) cx
  | _ => badArgs σ

def createIndirect (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, m, .str n2] => .ok (M.setBinding σ env n (.indirect m n2)) cx
  | _ => badArgs σ

/-! ## Execution contexts (§9.4) -/

/-- The count of an execution context, where a call in tail position made it differ from the context's place on the
stack. -/
def depth? (σ : M.Store) (cx : List Ref) : Option Nat :=
  match cx with
  | [] => none
  | c :: _ => match M.field σ c n%"depth" with
    | .math (.int (.ofNat n)) => some n
    | _ => none

/-- How many execution contexts on the stack count for the limit on nested calls (spec 011 FR8). -/
def contextDepth (σ : M.Store) (cx : List Ref) : Nat :=
  match depth? σ cx with
  | some n => n
  | none => cx.length

/-- A context counts one more than the one below it. -/
def pushContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record c] => match depth? σ cx with
    | some n => .ok (M.setField σ c n%"depth" (.math (.int (.ofNat (n + 1))))) (c :: cx)
    | none => .ok σ (c :: cx)
  | _ => badArgs σ

/-- The store without the count of the context on the top, which is about its place on the stack. -/
def forgetDepth (σ : M.Store) (cx : List Ref) : M.Store :=
  match cx, depth? σ cx with
  | c :: _, some _ => M.setField σ c n%"depth" .absent
  | _, _ => σ

def restoreContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, cx with
  | [.record a, .record b], c :: d :: cx => match Nat.beq a c && Nat.beq b d with
    | true => .ok (forgetDepth σ (c :: d :: cx)) (d :: cx)
    | false => .fail (.stuck n%"execution context stack") σ
  | _, _ => badArgs σ

def removeContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, cx with
  | [.record a], c :: cx => match Nat.beq a c with
    | true => .ok (forgetDepth σ (c :: cx)) cx
    | false => .fail (.stuck n%"execution context stack") σ
  | _, _ => badArgs σ

/-- The machine only evaluates the running execution context, so the others are suspended already. -/
def suspend (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record _] => .ok σ cx
  | _ => badArgs σ

def setComponent (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record c, .enum f, v] => .ok (M.setField σ c f v) cx
  | _ => badArgs σ

/-- There is none: no profile has more state in an execution context than the standard gives it. -/
def initializeContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record _] => .ok σ cx
  | _ => badArgs σ

/-- The code evaluation state of a context that starts with a closure: one activation, at its first
instruction. -/
def startOf (q : Proc) (c : Ref) (cx : List Ref) : Res M (List (Value M)) → Acted M
  | .ok vs σ => .ok (M.setSuspended σ c [.alg q.id 0 (initialLocals vs q.size) 0]) cx
  | .fail why σ => .fail why σ

def setResumption (E : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record c, .closure a captured] => match isOnlyNamed a || isOfItsObject a, E.prog.def? a with
    | false, some (.proc q) => startOf q c cx (bindArgs false q.params captured σ)
    | _, _ => .fail (.stuck a) σ
  | _ => badArgs σ

/-- "When the |FunctionDeclaration| _f_ is evaluated, perform the following steps in place of the
|FunctionDeclaration| Evaluation algorithm" (Annex B.3.2): the steps are kept with the text _f_ is part of, and
`resolve` finds them. -/
def replaceEvaluation (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.node t f, .closure a captured] => .ok (M.setField σ t (evaluationOf f) (.closure a captured)) cx
  | _ => badArgs σ

/-- The running execution context is the one on the top of the stack, so there is nothing to change. -/
def resumeTopContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, cx with
  | [], _ :: _ => .ok σ cx
  | _, _ => .fail (.stuck n%"execution context stack") σ

/-- "Discard all resources associated with the current execution context" (§15.10.3): it does not count for the limit
on nested calls any more, where the profile has proper tail calls. It keeps its place on the stack until the call returns,
which no program can see: the *"caller"* of a function passes over it (`Prim.keptContexts`). -/
def discardResources (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, cx, M.limits.tailCalls with
  | [], c :: _, true => .ok (M.setField (M.setField σ c n%"depth" (.math (.int (.ofNat (contextDepth σ cx - 1))))) c n%"discarded" (.bool true)) cx
  | [], _, _ => .ok σ cx
  | _, _, _ => badArgs σ

/-! ## Data Blocks (§6.2.9, §25.1.3) -/

def zeroBytes (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record r] => .ok (M.setElems σ r (List.replicate (M.length σ r) (Prim.nat 0))) cx
  | _ => badArgs σ

def storeBytes (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.list bytes, .record r, .math (.int (.ofNat i))] =>
    match natsOf (M.elems σ bytes), Nat.ble (i + M.length σ bytes) (M.length σ r) with
    | some _, true => .ok (Memory.storeElems r i (M.elems σ bytes) σ) cx
    | _, _ => .fail (.stuck n%"block index") σ
  | _ => badArgs σ

/-! ## Memory events (§29.1, §29.2) -/

def addEvent (E : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, M.field σ E.agent n%"EventsRecord" with
  | [.record e, .list events], .record record => match Memory.add record events e σ with
    | .ok σ => .ok σ cx
    | .error why => .fail why σ
  | _, _ => badArgs σ

def addSynchronization (E : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, M.field σ E.agent n%"EventsRecord" with
  | [.list pair, .list pairs], .record record => match M.elem σ pair 0 with
    | some (.record s) => .ok (M.push (Memory.follow record (Memory.accessOf σ s).past σ) pairs (.list pair)) cx
    | _ => badArgs σ
  | _, _ => badArgs σ

/-! ## Realms (§9.3) -/

def createIntrinsics (E : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record realm] => match M.field σ realm n%"Intrinsics" with
    | .record is => match Realm.createIntrinsics E realm is σ with
      | .ok _ σ => .ok σ cx
      | .fail why σ => .fail why σ
    | _ => badArgs σ
  | _ => badArgs σ

/-! ## Garbage (§9.9.3) -/

def takeGarbage (E : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, M.field σ E.agent n%"Signifier" with
  | [.list chosen, .list held, .list registries], .enum home =>
    match Garbage.collect home σ (Garbage.roots E.callers cx E.agent ++ Val.refsOfList (M.elems σ held)) (M.elems σ chosen) with
    | some (fgs, σ) => .ok (M.setElems σ registries (M.elems σ registries ++ fgs.map .obj)) cx
    | none => .fail (.limit n%"garbage") σ
  | _, _ => badArgs σ

/-- spec 013 FR5: “When `WeakRef.prototype.deref` is called, the referent (if *undefined* is not returned) is kept alive so that
subsequent, synchronous accesses also return the same value. This list is reset when synchronous work is done” (§9.9.1). Whatever is
chosen, what is in the [[KeptAlive]] List of the agent stays the target of each WeakRef and of each cell of a FinalizationRegistry,
and the key of each entry of a WeakMap. -/
theorem gc_choices_respect_kept_alive {E : Env M} {chosen held registries : Ref} {σ σ' : M.Store} {cx cx' : List Ref} {home : Name}
    (h : takeGarbage E [.list chosen, .list held, .list registries] σ cx = .ok σ' cx') (hr : M.kind σ registries ≠ none)
    (hh : M.field σ E.agent n%"Signifier" = .enum home) (ha : Garbage.isForeign home σ E.agent = false)
    {l : Ref} (hl : M.field σ E.agent n%"KeptAlive" = .list l) (hl' : Garbage.isForeign home σ l = false)
    {v : Value M} (hv : v ∈ M.elems σ l) {r o : Ref} {f : Name} (hf : f = n%"WeakRefTarget" ∨ f = n%"Key")
    (ho : M.field σ r f = v) (hv' : v.refs = [o]) : M.field σ' r f = v := by
  unfold takeGarbage at h
  rw [hh] at h
  simp only at h
  split at h
  · next fgs σ₁ hc =>
    cases h
    have ha := Garbage.alive_of_keptAlive (callers := E.callers) (context := cx) (more := Val.refsOfList (M.elems σ held)) ha hl hl' hv
      (by rw [hv']; exact .head _ : o ∈ v.refs)
    have hs := Garbage.field_of_alive hc (r := r) (o := o) (f := f) (by rcases hf with rfl | rfl <;> decide)
      (by rw [ho, hv']; exact .head _) ha
    obtain ⟨_, _, he, _⟩ := Garbage.collect_spec hc
    have hk : M.kind σ₁ registries ≠ none := by
      rw [show M.kind σ₁ registries = M.kind σ registries from congrArg Contents.kind (he.same registries)]; exact hr
    have hc := M.laws.setElems_eq σ₁ registries (M.elems σ₁ registries ++ fgs.map .obj) hk r
    rw [← ho, ← hs, M.laws.fields_eq, M.laws.fields_eq]
    refine congrArg (fun fs => (find? f fs).getD .absent) ((congrArg Contents.fields hc).trans ?_)
    split
    · next hr => rw [hr]; rfl
    · rfl
  · cases h

/-- Lowering turns these into calls. -/
def lowered (_ : Env M) (_ : List (Value M)) (σ : M.Store) (_ : List Ref) : Acted M :=
  .fail (.stuck n%"not an action") σ

/-- The meaning of a step primitive. -/
def run : Action → Env M → List (Value M) → M.Store → List Ref → Acted M
  | .append => append
  | .appendAll => appendAll
  | .prepend => prepend
  | .remove => remove
  | .removeFirst => removeFirst
  | .removeLast => removeLast
  | .replace => replace
  | .insertAt => insertAt
  | .setOrdinaryMethods => setOrdinaryMethods
  | .setInternalMethod => setInternalMethod
  | .createDataProperty => createDataProperty
  | .createAccessorProperty => createAccessorProperty
  | .replaceWithAccessor => replaceWithAccessor
  | .replaceWithData => replaceWithData
  | .setAttributes => setAttributes
  | .removeOwnProperty => removeOwnProperty
  | .setFieldNamed => setFieldNamed
  | .removeField => removeField
  | .createMutable => createMutable
  | .createImmutable => createImmutable
  | .setBoundValue => setBoundValue
  | .recordInitialized => recordInitialized
  | .removeBinding => removeBinding
  | .createIndirect => createIndirect
  | .pushContext => pushContext
  | .restoreContext => restoreContext
  | .removeContext => removeContext
  | .suspend => suspend
  | .setComponent => setComponent
  | .initializeContext => initializeContext
  | .setResumption => setResumption
  | .replaceEvaluation => replaceEvaluation
  | .takeGarbage => takeGarbage
  | .createIntrinsics => createIntrinsics
  | .setMethodsOf => setMethodsOf
  | .zeroBytes => zeroBytes
  | .storeBytes => storeBytes
  | .addEvent => addEvent
  | .addSynchronization => addSynchronization
  | .enterCriticalSection => lowered
  | .leaveCriticalSection => lowered
  | .suspendAgent => lowered
  | .wakeAgent => lowered
  | .sortByKey => sortByKey
  | .resumeTopContext => resumeTopContext
  | .discardResources => discardResources

end Act

end Ecma.Machine
