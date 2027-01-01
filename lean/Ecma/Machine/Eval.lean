import Ecma.Machine.Locals
import Ecma.Machine.Prim.Run

/-!
# Evaluating expressions and conditions

The meaning of the notation's expressions and conditions, without their calls (spec 011 FR2). Both are
functions by structural recursion that thread the store, since an expression can create Lists and
Records. Arguments are evaluated from left to right (§5.2, Evaluation Order).
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- Whether a value is among some values. -/
def isAmong (v : Value M) : List (Value M) → Bool
  | [] => false
  | w :: ws => match isSame v w with
    | true => true
    | false => isAmong v ws

/-- Whether a value is among some values, by value (`isSameByValue`). -/
def isAmongByValue (v : Value M) : List (Value M) → Bool
  | [] => false
  | w :: ws => match isSameByValue v w with
    | true => true
    | false => isAmongByValue v ws

/-- Whether two of the values are the same. -/
@[specialize] def hasDuplicates (same : Value M → Value M → Bool) : List (Value M) → Bool
  | [] => false
  | v :: vs => match vs.any (same v) with
    | true => true
    | false => hasDuplicates same vs

/-! ## What a value is -/

/-- Whether the schema `k` is `schema` or a subclass of it (§9.1). `fuel` bounds the depth of the
hierarchy. -/
def isSubschema (E : Env M) (schema : Name) : (fuel : Nat) → (k : Name) → Bool
  | 0, _ => false
  | fuel + 1, k => match Nat.beq k schema with
    | true => true
    | false => match E.prog.schemas.find? k with
      | some { parent := some p, .. } => isSubschema E schema fuel p
      | _ => false

/-- Whether a value is a Record of a schema. -/
def isRecordOf (E : Env M) (σ : M.Store) (schema : Name) : Value M → Bool
  | .record r => match M.kind σ r with
    | some k => match Nat.beq schema n%"Record" with
      | true => true
      | false => isSubschema E schema 8 k
    | none => false
  | .completion .. => match Nat.beq schema n%"Record" with
    | true => true
    | false => Nat.beq schema n%"Completion Record"
  | _ => false

/-- Whether a field, internal slot or internal method is there. -/
def isThere : Value M → Bool
  | .absent => false
  | _ => true

/-- Whether an object has an internal slot. -/
def hasSlot (σ : M.Store) (f : Name) : Value M → Bool
  | .obj r => isThere (M.field σ r f)
  | _ => false

/-- The definition of an internal method of an object: its own, or that of ordinary objects
(§6.1.7.2). -/
def internalMethodOf (E : Env M) (σ : M.Store) (r : Ref) (m : Name) : Value M :=
  match M.field σ r m with
  | .absent => Prim.methodOf E n%"ordinary object" m
  | v => v

/-- Whether an object has an internal method. -/
def hasInternalMethod (E : Env M) (σ : M.Store) (m : Name) : Value M → Bool
  | .obj r => isThere (internalMethodOf E σ r m)
  | _ => false

/-- Whether an internal method of an object is the one that a kind of object has. -/
def hasMethodOf (E : Env M) (σ : M.Store) (kind m : Name) (r : Ref) : Bool :=
  match internalMethodOf E σ r m, Prim.methodOf E kind m with
  | .alg a, .alg b => Nat.beq a b
  | _, _ => false

/-- The internal methods that only some objects have: "[[Call]] and (if applicable) [[Construct]]" (§10.4.1, §10.5). -/
def functionMethods : List Name := [n%"Call", n%"Construct"]

/-- Whether an object is of a kind of exotic object: its essential internal methods are those of the kind, "and its other essential internal
methods use the definitions found in" §10.1 (§10.4, §10.5). One that is only there for functions is that of the kind, or is not there. -/
def isExotic (E : Env M) (σ : M.Store) (kind : Name) : Value M → Bool
  | .obj r => match E.prog.objects.find? kind, E.prog.objects.find? n%"ordinary object" with
    | some own, some ms =>
      (ms.all fun (m, _) => match Ecma.find? m own with
        | some _ => hasMethodOf E σ kind m r
        | none => hasMethodOf E σ n%"ordinary object" m r) &&
      functionMethods.all fun m => !isThere (internalMethodOf E σ r m) || hasMethodOf E σ kind m r
    | _, _ => false
  | _ => false

/-- Whether an object is an ordinary one: its essential internal methods are those of §10.1, and [[Call]] and [[Construct]], if it has them,
those of an ECMAScript or a built-in function object (§6.1.7.2). -/
def isOrdinary (E : Env M) (σ : M.Store) (r : Ref) : Bool :=
  match E.prog.objects.find? n%"ordinary object" with
  | some ms => (ms.all fun (m, _) => hasMethodOf E σ n%"ordinary object" m r) &&
      functionMethods.all fun m => !isThere (internalMethodOf E σ r m) ||
        hasMethodOf E σ n%"ECMAScript function object" m r || hasMethodOf E σ n%"built-in function object" m r
  | none => false

/-- Whether an object's [[Extensible]] internal slot is *true*. -/
def isExtensible (σ : M.Store) : Value M → Bool
  | .obj r => match M.field σ r n%"Extensible" with
    | .bool true => true
    | _ => false
  | _ => false

/-- Whether an integer is between two others. -/
def between (lo hi : Nat) : Value M → Bool
  | .math (.int (.ofNat n)) => Nat.ble lo n && Nat.ble n hi
  | _ => false

/-- Whether a value is of a kind. -/
def isKind (E : Env M) (σ : M.Store) (v : Value M) : Kind → Bool
  | .languageValue => v.isLanguageValue
  | .propertyKey => match v with
    | .str _ | .sym _ => true
    | _ => false
  | .arrayIndex => match v with
    | .str s => (Prim.arrayIndex? s).isSome
    | _ => false
  | .privateName => isRecordOf E σ n%"Private Name" v
  | .mathematicalValue => match v with
    | .math (.int _) | .math (.frac ..) | .real _ => true
    | _ => false
  | .integer => match v with
    | .math (.int _) => true
    | _ => false
  | .nonNegativeInteger => match v with
    | .math (.int (.ofNat _)) => true
    | _ => false
  | .positiveInteger => match v with
    | .math (.int (.ofNat (_ + 1))) => true
    | _ => false
  | .integralNumber => match v with
    | .num x => (Prim.intOfNum x).isSome
    | _ => false
  | .nonNegativeIntegralNumber => match v with
    | .num x => match Prim.intOfNum x with
      | some (.ofNat _) => true
      | _ => false
    | _ => false
  | .nonNegativeFiniteNumber => match v with
    | .num x => match M.numMath x with
      | some x => !x.lt (.int 0)
      | none => false
    | _ => false
  | .closure | .jobClosure => match v with
    | .closure .. => true
    | _ => false
  | .executionContext => isRecordOf E σ n%"execution context" v
  | .dataBlock => isRecordOf E σ n%"Data Block" v
  | .sharedDataBlock => isRecordOf E σ n%"Shared Data Block" v
  | .charSet => match v with
    | .charSet _ => true
    | _ => false
  | .byte => between 0 255 v
  | .list => match v with
    | .list _ | .interval .. => true
    | _ => false
  | .record => match v with
    | .record _ | .completion .. => true
    | _ => false
  | .parseNode => match v with
    | .node .. => true
    | _ => false
  | .nonterminalInstance => match v with
    | .node _ (.node ..) => true
    | _ => false
  | .grammarSymbol => match v with
    | .enum _ | .text _ => true
    | _ => false
  | .nonterminal | .fieldName => match v with
    | .enum _ => true
    | _ => false
  | .codeUnit => between 0 0xFFFF v
  | .leadingSurrogate => between 0xD800 0xDBFF v
  | .trailingSurrogate => between 0xDC00 0xDFFF v
  | .codePoint => between 0 0x10FFFF v
  | .sourceText => match v with
    | .text _ | .list _ => true
    | _ => false
  | .algorithmSteps => match v with
    | .alg _ => true
    | _ => false
  | .agentSignifier => match v with
    | .enum _ | .record _ => true
    | _ => false
  | .functionObject => hasInternalMethod E σ n%"Call" v
  | .constructor => hasInternalMethod E σ n%"Construct" v
  | .ecmaScriptFunction => hasSlot σ n%"ECMAScriptCode" v
  | .builtinFunction => hasSlot σ n%"Behaviour" v
  | .boundFunction => isExotic E σ n%"bound function exotic object" v && hasInternalMethod E σ n%"Call" v
  | .ordinaryObject => match v with
    | .obj r => isOrdinary E σ r
    | _ => false
  | .extensibleObject => isExtensible σ v
  | .ordinaryExtensibleObject => match v with
    | .obj r => isOrdinary E σ r && isExtensible σ v
    | _ => false
  | .immutablePrototype => match v with
    | .obj r => hasMethodOf E σ n%"immutable prototype exotic object" n%"SetPrototypeOf" r
    | _ => false
  | .array => isExotic E σ n%"Array exotic object" v
  | .stringExotic => isExotic E σ n%"String exotic object" v
  | .argumentsExotic => isExotic E σ n%"arguments exotic object" v
  | .typedArray => isExotic E σ n%"TypedArray" v
  | .moduleNamespace => isExotic E σ n%"module namespace exotic object" v
  | .proxy => isExotic E σ n%"Proxy exotic object" v
  | .promise => hasSlot σ n%"PromiseState" v
  | .generator => hasSlot σ n%"GeneratorState" v
  | .asyncGenerator => hasSlot σ n%"AsyncGeneratorState" v
  | .iteratorResult => match v with
    | .obj _ => true
    | _ => false
  | .finalizationRegistry => hasSlot σ n%"CleanupCallback" v

/-- Whether a Completion Record's [[Type]] is of a kind (§6.2.4). -/
def isCompletionKind (type : Name) : CompletionKind → Bool
  | .normal => Nat.beq type n%"normal"
  | .break_ => Nat.beq type n%"break"
  | .continue_ => Nat.beq type n%"continue"
  | .return_ => Nat.beq type n%"return"
  | .throw_ => Nat.beq type n%"throw"
  | .abrupt => !Nat.beq type n%"normal"

/-- `a` ≤ `b` for numeric values of one type, where *-0*𝔽 comes before *+0*𝔽: "For the purpose of
defining intervals, *-0*𝔽 < *+0*𝔽" (§5.2.6). -/
def intervalLe : Value M → Value M → Bool
  | .math a, .math b => a.le b
  | .num a, .num b => match M.numLt a b with
    | true => true
    | false => match M.numIs a b with
      | true => !M.numIs a M.numNaN
      | false => M.numIs a M.numNegZero && M.numIs b (M.numOf (.int 0))
  | .big a, .big b => decide (M.bigInt a ≤ M.bigInt b)
  | _, _ => false

/-- The kinds of values that say how much something is, and not what it is. -/
def isOfQuantity : Kind → Bool
  | .integer | .nonNegativeInteger | .positiveInteger => true
  | _ => false

mutual
/-- "`v` is a T". In a text that has Numbers and mathematical values together (`byValue`), a Number is an integer, 0 or in an interval when its value
is. -/
def isAIn (byValue : Bool) (E : Env M) (σ : M.Store) : Ty → Value M → Bool
  | .any, _ => true
  | .undefined, v => match v with | .undefined => true | _ => false
  | .null, v => match v with | .null => true | _ => false
  | .boolean, v => match v with | .bool _ => true | _ => false
  | .string, v => match v with | .str _ => true | _ => false
  | .symbol, v => match v with | .sym _ => true | _ => false
  | .number, v => match v with | .num _ => true | _ => false
  | .bigint, v => match v with | .big _ => true | _ => false
  | .object, v => match v with | .obj _ => true | _ => false
  | .kind k, v => match byValue && isOfQuantity k with
    | true => isKind E σ v k || isKind E σ (asQuantity v) k
    | false => isKind E σ v k
  | .lit l, v => match Prim.literal E σ l with
    | .ok w => sameIn byValue v w
    | .error _ => false
  | .record schema, v => isRecordOf E σ schema v
  | .recordWith fields types, v => match v with
    | .record r => fieldsAreIn byValue E σ r fields types
    | _ => false
  | .listOf t, v => match v with
    | .list r => (M.elems σ r).all fun w => isAIn byValue E σ t w
    | _ => false
  | .nonEmptyListOf t, v => match v with
    | .list r => match M.elems σ r with
      | [] => false
      | ws => ws.all fun w => isAIn byValue E σ t w
    | _ => false
  | .completion k t, v => match v with
    | .completion type w _ => isCompletionKind type k && isAIn byValue E σ t w
    | _ => false
  | .either ts, v => isAnyOfIn byValue E σ ts v
  | .butNot t u, v => isAIn byValue E σ t v && !isAIn byValue E σ u v
  | .node nt, v => match v with
    | .node _ n => (n.as? nt).isSome
    | _ => false
  | .interval t lo hi, v => isAIn byValue E σ t v && match Prim.literal E σ lo, Prim.literal E σ hi with
    | .ok a, .ok b => match byValue && isMathematical a with
      | true => intervalLe a (asQuantity v) && intervalLe (asQuantity v) b
      | false => intervalLe a v && intervalLe v b
    | _, _ => false
  | .errorObject _, v => hasSlot σ n%"ErrorData" v
  | .withSlot f, v => hasSlot σ f v
/-- Whether a value is of one of the types. -/
def isAnyOfIn (byValue : Bool) (E : Env M) (σ : M.Store) : List Ty → Value M → Bool
  | [], _ => false
  | t :: ts, v => match isAIn byValue E σ t v with
    | true => true
    | false => isAnyOfIn byValue E σ ts v
/-- Whether a Record has the fields, with values of the types. -/
def fieldsAreIn (byValue : Bool) (E : Env M) (σ : M.Store) (r : Ref) : List Name → List Ty → Bool
  | f :: fs, t :: ts => match M.field σ r f with
    | .absent => false
    | v => match isAIn byValue E σ t v with
      | true => fieldsAreIn byValue E σ r fs ts
      | false => false
  | [], [] => true
  | _, _ => false
end

/-- "`v` is a T". -/
abbrev isA (E : Env M) (σ : M.Store) (t : Ty) (v : Value M) : Bool := isAIn false E σ t v

/-! ## Predicates -/

/-- The arguments are not what the sentence speaks of. -/
def badTest {α : Type} : Except Fault α := .error (.stuck n%"argument types")

/-- What a binding is, for the sentences "the binding for _N_ in _envRec_ is …" (§9.1.1.1). -/
def bindingIs (f : Binding M.toSorts → Bool) (args : List (Value M)) (σ : M.Store) :
    Except Fault Bool :=
  match args with
  | [.str n, .record env] | [.record env, .str n] => match M.binding σ env n with
    | some b => .ok (f b)
    | none => .error (.stuck n%"no such binding")
  | _ => badTest

/-- What a property is, for the sentences "_X_ is a data property". -/
def propertyIs (f : Property M.toSorts → Bool) (args : List (Value M)) (σ : M.Store) :
    Except Fault Bool :=
  match args with
  | [.prop o k] => match Prim.propertyOf σ o k with
    | some p => .ok (f p)
    | none => .error (.stuck n%"no such property")
  | _ => badTest

/-- "`child` is an instance of `symbol`" (§5.1.4): a nonterminal, or a terminal given by its text. -/
def isInstanceOfSymbol (σ : M.Store) (tree : Ref) (n : ParseNode) : Value M → Except Fault Bool
  | .enum nt => .ok (n.isInstance nt)
  | .text s => match n with
    | .term .. => match Prim.textOf σ tree n with
      | some t => .ok (M.strIs t s)
      | none => badTest
    | _ => .ok false
  | _ => badTest

/-- "a fully populated Property Descriptor": "either an accessor descriptor or a data descriptor" that "has
all of the corresponding fields" (§6.2.6). -/
def isFullyPopulated (σ : M.Store) (d : Ref) : Bool :=
  let has := fun f => isThere (M.field σ d f)
  has n%"Enumerable" && has n%"Configurable" &&
    ((has n%"Get" && has n%"Set") || (has n%"Value" && has n%"Writable"))

/-- Whether an own property is configurable. -/
def isConfigurable : Property M.toSorts → Bool
  | .data _ _ _ c | .accessor _ _ _ c => c

/-- Whether each of the own properties with these keys is configurable. -/
def allConfigurable (σ : M.Store) (o : Ref) : List (Key M.toSorts) → Bool
  | [] => true
  | k :: ks => match M.prop σ o k with
    | some p => isConfigurable p && allConfigurable σ o ks
    | none => false

/-- Whether a source text is `use strict` between quotation marks: "either of the exact code point sequences
`"use strict"` or `'use strict'`" (§11.2.1). -/
def isUseStrict (s : M.Str) : Bool :=
  M.strIs s (M.strLit u%"\"use strict\"") || M.strIs s (M.strLit u%"'use strict'")

/-- Whether "the Directive Prologue of" a body "contains a Use Strict Directive" (§11.2.1, §15.2.2). -/
def hasUseStrict (σ : M.Store) (tree : Ref) (n : ParseNode) : Except Fault Bool :=
  match M.field σ tree n%"Text" with
  | .text s => .ok ((prologue (bodyItems n)).any fun (a, b) => isUseStrict (M.strSub s a b))
  | _ => badTest

/-- Whether a text of these code points is matched by a production: it is when the parser accepts it for the nonterminal. The
parser takes UTF-16, in which two code points that are surrogates can look like one. -/
def isMatchedBy (E : Env M) (cps : List Nat) (nt : Nat) : Except Fault Bool :=
  match Prim.codePointsOf (Prim.encode cps) == cps with
  | true => match E.prog.parser.parse nt 0 false (Prim.encode cps) with
    | .ok _ => .ok true
    | .error (.syntaxError _) => .ok false
    | .error (.unsupported what) => .error (.unsupported what)
    | .error .limit => .error (.limit n%"parser")
  | false => .error (.unsupported n%"surrogate code points")

/-- Whether a code point is there twice. -/
def hasRepeated : List Nat → Bool
  | [] => false
  | cp :: cps => cps.any (Nat.beq cp) || hasRepeated cps

/-- What the texts or the Strings in a List consist of: "`d`, `g`, …" -/
def codePointsIn (σ : M.Store) : List (Value M) → Option (List Nat)
  | [] => some []
  | v :: vs => match Prim.characterNumbers σ v, codePointsIn σ vs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- `codePointsIn` in a loop. -/
def codePointsInLoop (σ : M.Store) : (done : List Nat) → List (Value M) → Option (List Nat)
  | done, [] => some done.reverse
  | done, v :: vs => match Prim.characterNumbers σ v with
    | some a => codePointsInLoop σ (a.reverseAux done) vs
    | none => none

theorem codePointsInLoop_eq (σ : M.Store) : ∀ (vs : List (Value M)) (done : List Nat),
    codePointsInLoop σ done vs = (codePointsIn σ vs).map (done.reverse ++ ·)
  | [], done => by simp [codePointsInLoop, codePointsIn]
  | v :: vs, done => by
    rw [codePointsInLoop, codePointsIn]
    cases Prim.characterNumbers σ v with
    | none => rfl
    | some a => simp only [codePointsInLoop_eq σ vs]; cases codePointsIn σ vs <;> simp [List.reverseAux_eq]

def codePointsInByLoop (σ : M.Store) (vs : List (Value M)) : Option (List Nat) := codePointsInLoop σ [] vs

@[csimp] theorem codePointsIn_eq : @codePointsIn = @codePointsInByLoop := by
  funext M σ vs; rw [codePointsInByLoop, codePointsInLoop_eq]; cases codePointsIn σ vs <;> rfl

/-- What is true of the nodes around a Parse Node, the closest first. -/
def aroundIs (σ : M.Store) (t : Ref) (n : ParseNode) (f : List ParseNode → Bool) : Except Fault Bool :=
  match Prim.around σ t n with
  | some ns => .ok (f ns)
  | none => badTest

/-- What is true of the nodes around a Parse Node, for the nonterminals in a List. -/
def aroundIsAny (σ : M.Store) (t : Ref) (n : ParseNode) (r : Ref) (f : List Name → List ParseNode → Bool) :
    Except Fault Bool :=
  match Prim.names (M.elems σ r) with
  | some nts => aroundIs σ t n (f nts)
  | none => badTest

/-- Whether the activation is of the algorithm `alg` and its parameter `x` is *true*, or the enum `name` that a later edition has in its place. -/
def says (P : Program) (alg x : Name) (name : Option Name) (f : Frame M.toSorts) : Bool :=
  match f with
  | .alg id .. => match Nat.beq id alg with
    | true => match aliasOf P x f with
      | .bool true => true
      | .enum e => name.any (Nat.beq e)
      | _ => false
    | false => false
  | .resumed .. => false

/-- Whether the text being parsed "is eval code that is being processed by a direct eval" (§16.1.1): the early
error rules run in ParseText, which PerformEval called with its parameter _direct_ (§19.2.1.1): *true* in ES2026, and ~direct-eval~ in the draft after
it. -/
def isDirectEval (P : Program) : List (Frame M.toSorts) → Bool
  | .alg id _ _ _ :: caller :: _ => match Nat.beq id n%"ParseText" with
    | true => says P n%"PerformEval" n%"direct" (some n%"direct-eval") caller
    | false => false
  | _ => false

/-- Whether an algorithm is being evaluated. -/
def isRunning (alg : AlgId) : List (Frame M.toSorts) → Bool
  | [] => false
  | .alg id _ _ _ :: fs => match Nat.beq id alg with
    | true => true
    | false => isRunning alg fs
  | .resumed .. :: fs => isRunning alg fs

/-- Whether a call that joins the elements of the object `o` has not returned: one of the functions that do it, with `o` as
the object it named first. -/
def isBeingJoined (P : Program) (o : Ref) (fs : List (Frame M.toSorts)) : Bool :=
  fs.any fun f => match f with
    | .alg id .. =>
      let first := match Nat.beq id n%"%Array.prototype.join%", Nat.beq id n%"%Array.prototype.toLocaleString%" with
        | true, _ => aliasOf P n%"O" f
        | _, true => aliasOf P n%"array" f
        | _, _ => .absent
      match first with
      | .obj r => Nat.beq r o
      | _ => false
    | .resumed .. => false

/-- Whether the innermost call of SortIndexedProperties was made by one of these functions. -/
def isSortingFor (of : Name → Bool) : List (Frame M.toSorts) → Bool
  | [] => false
  | f :: fs => match f, fs with
    | .alg id .., .alg caller .. :: _ => match Nat.beq id n%"SortIndexedProperties" with
      | true => of caller
      | false => isSortingFor of fs
    | _, _ => isSortingFor of fs

/-- Whether that was a function of the TypedArrays. -/
def isSortingTypedArray : List (Frame M.toSorts) → Bool :=
  isSortingFor fun caller => Nat.beq caller n%"%TypedArray.prototype.sort%" || Nat.beq caller n%"%TypedArray.prototype.toSorted%"

/-! ## Where a List has a value -/

/-- Lists with fewer elements than this are gone through, which takes less time than to ask a model where it has a key. -/
def fewest : Nat := 16

/-- The first position from `i` on of an element that `is` says yes to. -/
@[specialize] def positionIn (is : Value M → Bool) : (i : Nat) → List (Value M) → Option Nat
  | _, [] => none
  | i, w :: ws => match is w with
    | true => some i
    | false => positionIn is (i + 1) ws

/-- Where the List at `r` has the value `v` first, from `start` on, and the store. -/
def positionOf (v : Value M) (r : Ref) (start : Nat) (σ : M.Store) : Option Nat × M.Store :=
  (positionIn (isSame v) start ((M.elems σ r).drop start), σ)

/-- `positionOf`, as compiled code does it: the model knows where a List has an element (`Ops.locate`). -/
def positionKnowing (v : Value M) (r : Ref) (start : Nat) (σ : M.Store) : Option Nat × M.Store :=
  match Nat.blt (M.length σ r) fewest || !v.isKey with
  | true => (positionIn (isSame v) start ((M.elems σ r).drop start), σ)
  | false => match M.locate σ r none v start with
    | (some found, σ) => (found, σ)
    | (none, σ) => (positionIn (isSame v) start ((M.elems σ r).drop start), σ)

/-- `isSame` of a value that can be looked for by its key (§5.2.8). -/
theorem isSame_key {v : Value M} (h : v.isKey = true) (w : Value M) : isSame w v = sameKey M.strIs M.numIs M.bigIs w v := by
  cases w with
  | prop o k => cases v <;> first | (cases h; done) | (cases k <;> rfl)
  | _ => cases v <;> first | (cases h; done) | rfl

theorem isSame_key' {v : Value M} (h : v.isKey = true) (w : Value M) : isSame v w = sameKey M.strIs M.numIs M.bigIs w v := by
  have str (s t : M.Str) : M.strIs s t = M.strIs t s := by rw [Bool.eq_iff_iff, M.laws.strIs_iff, M.laws.strIs_iff]; exact eq_comm
  have num (x y : M.Number) : M.numIs x y = M.numIs y x := by rw [Bool.eq_iff_iff, M.laws.numIs_iff, M.laws.numIs_iff]; exact eq_comm
  have big (x y : M.BigInt) : M.bigIs x y = M.bigIs y x := by rw [Bool.eq_iff_iff, M.laws.bigIs_iff, M.laws.bigIs_iff]; exact eq_comm
  have nat (a b : Nat) : Nat.beq a b = Nat.beq b a := by rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact eq_comm
  cases v <;> first
    | (cases h; done)
    | (cases w <;> first | rfl | exact str .. | exact num .. | exact big .. | exact nat .. | exact Bool.beq_comm)

/-- What is found by its key is what is found when one goes through the List. -/
theorem positionIn_firstAt {v : Value M} (h : v.isKey = true) {field : Ref → Name → Value M} : ∀ {ws : List (Value M)} {i : Nat} {found : Option Nat},
    firstAt (keyIn field none) (sameKey M.strIs M.numIs M.bigIs · v) i ws = some found → positionIn (isSame v) i ws = found
  | [], _, _, hf => by cases hf; rfl
  | w :: ws, i, found, hf => by
    unfold firstAt at hf
    unfold positionIn
    rw [isSame_key' h]
    split at hf
    · cases hf
    · next k hk =>
      obtain ⟨rfl, _⟩ := there_iff.1 hk
      split at hf
      · next hs => rw [hs]; cases hf; rfl
      · next hs => rw [hs]; exact positionIn_firstAt h hf

/-- spec 011 FR18, spec 002 FR3: compiled code finds the same position, and the store is the same. -/
@[csimp] theorem positionOf_eq : @positionOf = @positionKnowing := by
  funext M v r start σ
  unfold positionKnowing
  split
  · rfl
  · next h =>
    have h : v.isKey = true := by simpa using (Bool.or_eq_false_iff.1 h).2
    rw [M.laws.locate_eq]
    split
    · next found σ' he =>
      injection he with hf hs
      subst hs
      rw [← positionIn_firstAt h hf]; rfl
    · next he => injection he with _ hs; subst hs; rfl

/-- There is a position when one of the elements is the value. -/
theorem isSome_positionIn (is : Value M → Bool) : ∀ (ws : List (Value M)) (i : Nat), (positionIn is i ws).isSome = ws.any is
  | [], _ => rfl
  | w :: ws, i => by
    unfold positionIn
    rw [List.any_cons]
    split
    · next h => rw [h]; rfl
    · next h => rw [h, Bool.false_or]; exact isSome_positionIn is ws (i + 1)

/-- Whether a List has an element twice. -/
def haveDuplicates (r : Ref) (σ : M.Store) : Bool := hasDuplicates isSame (M.elems σ r)

/-- Whether one of some values, the first of which is at `i`, is in the List again behind its place. The store knows more after each question. -/
def duplicatesFrom (r : Ref) : (i : Nat) → List (Value M) → M.Store → Bool
  | _, [], _ => false
  | i, v :: vs, σ => match positionOf v r (i + 1) σ with
    | (some _, _) => true
    | (none, σ) => duplicatesFrom r (i + 1) vs σ

/-- `haveDuplicates`, as compiled code does it: it asks for each element where it is the next time, and not for each two whether they are the same. -/
def haveDuplicatesKnowing (r : Ref) (σ : M.Store) : Bool := duplicatesFrom r 0 (M.elems σ r) σ

theorem duplicatesFrom_eq (r : Ref) (σ : M.Store) : ∀ (vs : List (Value M)) (i : Nat), (M.elems σ r).drop i = vs →
    duplicatesFrom r i vs σ = hasDuplicates isSame vs
  | [], _, _ => rfl
  | v :: vs, i, h => by
    have next : (M.elems σ r).drop (i + 1) = vs := by rw [← List.drop_drop, h]; rfl
    show (match (positionIn (isSame v) (i + 1) ((M.elems σ r).drop (i + 1)), σ) with
      | (some _, _) => true
      | (none, σ) => duplicatesFrom r (i + 1) vs σ) = _
    rw [next]
    have some_ := isSome_positionIn (isSame v) vs (i + 1)
    unfold hasDuplicates
    cases hp : positionIn (isSame v) (i + 1) vs with
    | some j => rw [hp] at some_; rw [← some_]; rfl
    | none => rw [hp] at some_; rw [← some_]; exact duplicatesFrom_eq r σ vs (i + 1) next

/-- spec 011 FR18, spec 002 FR3: compiled code gives the same answer. -/
@[csimp] theorem haveDuplicates_eq : @haveDuplicates = @haveDuplicatesKnowing := by
  funext M r σ
  exact (duplicatesFrom_eq r σ _ 0 rfl).symm

/-- The meaning of each `Ecma.Notation.Pred`: its constructor quotes the sentence. -/
def predicate (E : Env M) (σ : M.Store) : Pred → List (Value M) → Except Fault Bool
  | .isFinite, [.num x] => match M.numView x with
    | .real _ | .negZero => .ok true
    | _ => .ok false
  | .isFinite, [.math x] => .ok x.rat?.isSome
  | .isFinite, [.big _] => .ok true
  | .isEven, [.math (.int n)] => .ok (Int.emod n 2 == 0)
  | .isEven, [.num x] => .ok (match Prim.intOfNum x with
    | some n => Int.emod n 2 == 0
    | none => false)
  | .isOdd, [.math (.int n)] => .ok (Int.emod n 2 == 1)
  | .isOdd, [.num x] => .ok (match Prim.intOfNum x with
    | some n => Int.emod n 2 == 1
    | none => false)
  | .isEmpty, [.list r] => .ok (Nat.beq (M.length σ r) 0)
  | .isEmpty, [.text s] => .ok (Nat.beq (M.strLength s) 0)
  | .isEmpty, [.str s] => .ok (Nat.beq (M.strLength s) 0)
  | .hasDuplicates, [.list r] => .ok (haveDuplicates r σ)
  | .hasDuplicates, .list r :: _ => .ok (hasDuplicates isSameByValue (M.elems σ r))
  | .sameCodeUnits, [.str a, .str b] => .ok (M.strIs a b)
  | .isStrictModeCode, [.node _ n] => .ok n.strict
  | .hasUseStrictDirective, [.node t n] => hasUseStrict σ t n
  | .hasAtMostDigits, [.math x, .math (.int (.ofNat n))] => match x.hasAtMostDigits n with
    | some b => .ok b
    | none => badTest
  | .hasAtMostDigits, [.real (.decimal q _), .math (.int (.ofNat n))] => match (Math.ofRat q).hasAtMostDigits n with
    | some b => .ok b
    | none => badTest
  | .isInstanceOf, [.node t n, symbol] => isInstanceOfSymbol σ t n symbol
  -- ~empty~, where the text asks about the parent of a root
  | .isInstanceOf, [.enum _, _] => .ok false
  | .sameNode, [a, b] => .ok (isSame a b)
  | .hasOwnProperty, [.obj o, k] => match k.key? with
    | some k => .ok (M.prop σ o k).isSome
    | none => badTest
  | .isDataProperty, args => propertyIs (fun | .data .. => true | _ => false) args σ
  | .isAccessorProperty, args => propertyIs (fun | .accessor .. => true | _ => false) args σ
  | .hasSlotNamed, [.obj o, .enum f] => .ok (isThere (M.field σ o f))
  | .hasFieldNamed, [.record r, n] => Prim.hasFieldNamed σ r n
  | .isFullyPopulated, [.record d] => .ok (isFullyPopulated σ d)
  | .hasNoFields, [.record d] => (Prim.allFieldsOf σ d).map (·.isEmpty)
  | .hasNoOwnProperties, [.obj o] => .ok (M.propKeys σ o).isEmpty
  | .allConfigurable, [.obj o] => .ok (allConfigurable σ o (M.propKeys σ o))
  | .isIntrinsicName, [.str s] =>
    .ok (Prim.intrinsic E (Prim.nameOfUnits 0 (M.strUnits s)) σ).isSome
  | .hasBinding, [.record env, .str n] => .ok (M.binding σ env n).isSome
  | .isUninitialized, args => bindingIs (fun | .uninitialized .. => true | _ => false) args σ
  | .isMutable, args => bindingIs (fun | .direct _ m _ _ | .uninitialized m _ _ => m | _ => false) args σ
  | .isStrictBinding, args => bindingIs (fun | .direct _ _ s _ | .uninitialized _ s _ => s | .indirect .. => true) args σ
  | .isDeletable, args => bindingIs (fun | .direct _ _ _ d | .uninitialized _ _ d => d | _ => false) args σ
  | .isIndirect, args => bindingIs (fun | .indirect .. => true | _ => false) args σ
  | .contextStackEmpty, [] => .ok E.context.isEmpty
  | .isSuspended, [_] => .ok false
  | .hostSupports, _ => .ok M.annexB
  -- No profile is a web browser's yet.
  | .hostIsBrowser, _ => .ok false
  -- "an implementation may perform the following steps" (§9.12): every profile does.
  | .implementationDecides, _ => .ok true
  | .keepsPrefix, [.obj f] => match Prim.algorithmOf σ f with
    | some a => .ok (M.keepsPrefix a)
    | none => badTest
  | .canCreateDataBlock, [.math (.int (.ofNat n))] | .canCreateSharedDataBlock, [.math (.int (.ofNat n))] =>
    .ok (Prim.fitsBlock M n)
  | .isJsonText, [v] => match Prim.codePointsVal σ v with
    | some cps => isMatchedBy E cps n%"JSONText"
    | none => badTest
  | .isInTable, .enum table :: key :: more => match E.prog.tables.find? table with
    | some rows => Prim.isInRows E (sameIn (!more.isEmpty) key) σ rows
    | none => .error (.unsupported table)
  | .isReached, _ => .ok true
  | .isIntegerIndex, [v] => .ok (match v with
    | .str s => (Prim.integerIndex? s).isSome
    | _ => false)
  -- A rule is only asked about a Parse Node that matches its production.
  | .productionMatches, _ => .ok true
  | .hasParameter, [.node _ (.node _ _ p _ _ _ _ _), .math (.int (.ofNat k))] =>
    .ok (Nat.beq (Nat.mod (Nat.div p (2 ^ k)) 2) 1)
  | .isMatchedBy, [.math (.int (.ofNat cp)), .enum nt] => isMatchedBy E [cp] nt
  -- "any code unit other than …" for a String (§22.2.3.3).
  | .hasCodePointsOtherThan, [v, .list r] => match Prim.characterNumbers σ v, codePointsIn σ (M.elems σ r) with
    | some cps, some allowed => .ok (cps.any fun cp => !allowed.any (Nat.beq cp))
    | _, _ => badTest
  | .hasRepeatedCodePoint, [v] => match Prim.characterNumbers σ v with
    | some cps => .ok (hasRepeated cps)
    | none => badTest
  -- The text of JSON has no functions, so nothing else runs while it is parsed and evaluated (§25.5.2.1).
  | .isForParseJSON, [] => .ok (isRunning n%"ParseJSON" E.callers)
  | .has, [.enum x] => .ok (M.has x)
  | .isBeingJoined, [.obj o] => .ok (isBeingJoined E.prog o E.callers)
  | .isSortingTypedArray, [] => .ok (isSortingTypedArray E.callers)
  | .isSortingCopy, [] => .ok (isSortingFor (Nat.beq n%"%Array.prototype.toSorted%") E.callers)
  | .isDirectEval, [] => .ok (isDirectEval E.prog E.callers)
  | .isNestedWithin, [.node t n, .list r] => aroundIsAny σ t n r ParseNode.nestedWithin
  | .isContainedWithin, [.node t n, .list r] =>
    aroundIsAny σ t n r fun nts ns => ns.any (·.isInstanceOfAny nts)
  | .isBodyOf, [.node t n, .enum nt] => aroundIs σ t n fun
    | [] => false
    | m :: _ => m.isInstance nt
  | .isDeleteError, [.node _ n] => .ok n.isDeleteError
  | .hasSlotsOf, [.obj o, .enum kind] => match E.prog.slots.find? kind with
    | some fs => .ok (fs.all fun f => isThere (M.field σ o f))
    | none => .error (.unsupported kind)
  | .isValidUtf8, [.list r] => match Prim.unitsOfVals (M.elems σ r) with
    | some octets => .ok (Prim.decodeOctets octets).isSome
    | none => badTest
  | .isForCatchClause, [.record env] => .ok (E.callers.any fun f => match aliasOf E.prog n%"catchEnv" f with
    | .record r => Nat.beq r env
    | _ => false)
  -- Lowering turns these into code.
  | .isReservedWord, _ | .hasDuplicateProto, _ | .duplicatesAreFunctions, _ | .hasPrivateNameConflict, _
  | .areReplaceable, _ | .isInCriticalSection, _ =>
    .error (.stuck n%"not a condition")
  | .isSingleCodePoint, [v, .math (.int (.ofNat c))] => match Prim.codePointsVal σ v with
    | some [d] => .ok (Nat.beq c d)
    | some _ => .ok false
    | none => badTest
  | .startsWith, [.str s, .str t] => .ok (Prim.startsWith s t)
  | .startsWithDigits, [.str s, .str t, .math (.int (.ofNat n))] =>
    .ok (Prim.startsWith s t && Prim.digitsFrom s n (M.strLength t))
  -- A model that says nothing of time zones has UTC alone.
  | .hasOnlyUtc, [] => .ok (match M.implementation n%"hasOnlyUtc" [] σ with
    | some (.ok (.bool b, _)) => b
    | _ => true)
  | .isPrimaryTimeZone, [.str s] => .ok (match M.implementation n%"primaryTimeZone" [.str s] σ with
    | some (.ok (.str primary, _)) => M.strIs s primary
    | _ => M.strIs s (M.strLit u%"UTC"))
  | .hasDateTimeString, [.num t] => .ok (Prim.hasDateTimeString t)
  | .isWithin, [.node t n, .node t' m] => .ok (Nat.beq t t' && n.isWithin m)
  | .startsBefore, [.node _ n, .node _ m] => .ok (Nat.blt n.start m.start)
  | .hasOnlyCharacters, [.charSet A] => .ok A.hasOnlyCharacters
  | .hasOnlyOneCharacter, [.charSet A] => .ok (A.hasOnlyCharacters && Nat.beq A.chars.size 1)
  | .hasCanonical, [.charSet A, .record rer, .math (.int (.ofNat c))] => match Prim.flagsOf σ rer with
    | some (unicode, ignoreCase) => .ok (Prim.hasCanonical M.unicode unicode ignoreCase A.chars c)
    | none => badTest
  | .isPropertyValue, [p, v] => .ok (Prim.canonicalValue σ p v).isSome
  | _, _ => badTest

/-- Whether two numbers that are in this order are as an operator asks. -/
def isOrder (op : Compare) (o : Ordering) : Bool :=
  match op with
  | .lt => o == .lt
  | .le => o != .gt
  | .gt => o == .gt
  | .ge => o != .lt
  | .eq => o == .eq
  | .ne => o != .eq

/-- "`a` < `b`" and the like, "as determined by the type of the operands" (§5.2.6). On Numbers they are
the comparisons of IEEE 754-2019: false when an operand is *NaN* (but ≠), and *+0*𝔽 = *-0*𝔽. An integer that is too large to
be written out is compared by `NearPower.compare_spec` and `NearPower.lt_power`. -/
def compareValues (op : Compare) : Value M → Value M → Except Fault Bool
  | .real (.nearPower n a), .real (.nearPower m b) => match NearPower.compare n a m b with
    | some o => .ok (isOrder op o)
    | none => .error (.limit n%"representation of a number")
  | .math (.int a), .real (.nearPower n b) => match NearPower.isSmall a n && NearPower.isSmall b n with
    | true => .ok (isOrder op .lt)
    | false => .error (.limit n%"representation of a number")
  | .math a, .math b => .ok <| match op with
    | .lt => a.lt b
    | .le => a.le b
    | .gt => b.lt a
    | .ge => b.le a
    | .eq => Math.same a b
    | .ne => !Math.same a b
  | .num a, .num b =>
    let nan := M.numIs a M.numNaN || M.numIs b M.numNaN
    let lt := M.numLt a b
    let gt := M.numLt b a
    .ok <| match op with
    | .lt => lt
    | .le => !nan && !gt
    | .gt => gt
    | .ge => !nan && !lt
    | .eq => !nan && !lt && !gt
    | .ne => nan || lt || gt
  | .big a, .big b =>
    let a := M.bigInt a
    let b := M.bigInt b
    .ok <| match op with
    | .lt => decide (a < b)
    | .le => decide (a ≤ b)
    | .gt => decide (b < a)
    | .ge => decide (b ≤ a)
    | .eq => decide (a = b)
    | .ne => !decide (a = b)
  | _, _ => badTest

/-- `compareValues`, where a Number beside a mathematical value counts by its value. *NaN* has none, so every comparison with it is false, but ≠. -/
def compareByValue (op : Compare) : Value M → Value M → Except Fault Bool
  | .num x, w => match isMathematical w, extendedValue x with
    | true, some a => compareValues op (.math a) w
    | true, none => .ok (op == .ne)
    | false, _ => compareValues op (.num x) w
  | v, .num y => match isMathematical v, extendedValue y with
    | true, some b => compareValues op v (.math b)
    | true, none => .ok (op == .ne)
    | false, _ => compareValues op v (.num y)
  | v, w => compareValues op v w

/-- Whether the symbols of a right-hand side are there or not, as a rule or a pattern asks: `(i, b)` for
the symbol at position `i`. -/
def presentAs (kids : List ParseNode) : List (Nat × Bool) → Bool
  | [] => true
  | (i, b) :: rest => match (kids.getD i .absent).present == b with
    | true => presentAs kids rest
    | false => false

/-- Whether a Parse Node matches one of the alternatives. -/
def matchesAlt (n : ParseNode) : List AltPattern → Bool
  | [] => false
  | a :: as => match Nat.beq n.alt a.alt with
    | true => match presentAs n.kids a.optionals with
      | true => true
      | false => matchesAlt n as
    | false => matchesAlt n as

/-- Whether a Parse Node, or the one it stands for, matches one of the alternatives: "the derived
|UnaryExpression| is PrimaryExpression : IdentifierReference" (§13.5.1.1). There, an |OptionalExpression| is
spoken of as its |OptionalChain|, the last symbol of each of its alternatives. -/
def derives (alts : List AltPattern) (n : ParseNode) : Bool :=
  (n.through fun m => match matchesAlt m alts with
    | true => some ()
    | false => match m.isInstance n%"OptionalExpression" with
      | true => match m.kids.getLast? with
        | some k => match matchesAlt k alts with
          | true => some ()
          | false => none
        | none => none
      | false => none).isSome

/-! ## Expressions

A function that goes on with the result of an evaluation is a definition of its own, because the kernel
copies the body of a function each time it unfolds it (spec 011 FR14). -/

/-- The locals of an algorithm. -/
abbrev Locals (M : Model) := Array (Value M)

/-- The values of the captured locals. -/
def capture (L : Locals M) : List Nat → List (Value M)
  | [] => []
  | i :: is => local? L i :: capture L is

/-- The value of a local that has to have one. -/
def readLocal (v : Value M) (σ : M.Store) : Res M (Value M) :=
  match v with
  | .absent => .fail (.stuck n%"no value") σ
  | v => .ok v σ

/-- The value of a literal. -/
def readLiteral (v : Except Fault (Value M)) (σ : M.Store) : Res M (Value M) :=
  match v with
  | .ok v => .ok v σ
  | .error why => .fail why σ

/-- « `vs` » -/
def makeList : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => Prim.newList vs σ
  | .fail why σ => .fail why σ

/-- A field of a Completion Record (§6.2.4). -/
def completionField (f : Name) (t : Name) (v w : Value M) (σ : M.Store) : Res M (Value M) :=
  match Nat.beq f n%"Value" with
  | true => .ok v σ
  | false => match Nat.beq f n%"Type" with
    | true => .ok (.enum t) σ
    | false => match Nat.beq f n%"Target" with
      | true => .ok w σ
      | false => .fail (.stuck f) σ

/-- `v.[[f]]`: a field of a Record, an internal slot or internal method of an object, or the [[Description]] of a
Symbol. An object has the ordinary internal method where it has none of its own (§6.1.7.2, §10.1). -/
def getField (E : Env M) (f : Name) : Res M (Value M) → Res M (Value M)
  | .ok (.record r) σ => Prim.fieldOf σ r f
  | .ok (.obj r) σ => match internalMethodOf E σ r f with
    | .absent => .fail (.stuck f) σ
    | v => .ok v σ
  | .ok (.sym r) σ => Prim.fieldOf σ r f
  | .ok (.completion t v w) σ => completionField f t v w σ
  | .ok _ σ => .fail (.stuck f) σ
  | .fail why σ => .fail why σ

/-- The Completion Record with these fields. No algorithm puts one inside another. -/
def makeCompletion (fields : List (Name × Value M)) (σ : M.Store) : Res M (Value M) :=
  match find? n%"Type" fields, find? n%"Value" fields, find? n%"Target" fields with
  | some (.enum _), some (.completion ..), _ => .fail (.stuck n%"nested Completion Record") σ
  | some (.enum t), some v, some w => .ok (.completion t v w) σ
  | _, _, _ => .fail (.stuck n%"Completion Record") σ

/-- A new Record (§6.2.2). A Completion Record is a value; every other Record is in the store. -/
def makeRecord (schema : Name) (fields : List Name) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => match Nat.beq schema n%"Completion Record" with
    | true => makeCompletion (fields.zip vs) σ
    | false => match M.alloc σ schema (fields.zip vs) with
      | (r, σ) => .ok (.record r) σ
  | .fail why σ => .fail why σ

/-- Where the elements are that `v[i]` is about: those of a List (§6.2.2), or the bytes of a Data Block (§6.2.9). -/
def elements? : Value M → Option Ref
  | .list r | .record r => some r
  | _ => none

/-- `r[i]`, for the elements at `r`. -/
def elementAt (r : Ref) : Res M (Value M) → Res M (Value M)
  | .ok (.math (.int (.ofNat n))) σ => match M.elem σ r n with
    | some v => .ok v σ
    | none => .fail (.stuck n%"List index") σ
  | .ok _ σ => .fail (.stuck n%"List index") σ
  | .fail why σ => .fail why σ

/-- `e[i]` (§6.2.2), when `e` is evaluated and `i` is not. -/
def getElement (i : M.Store → Res M (Value M)) : Res M (Value M) → Res M (Value M)
  | .ok v σ => match elements? v with
    | some r => elementAt r (i σ)
    | none => .fail (.stuck n%"not a List") σ
  | .fail why σ => .fail why σ

/-- The value of a primitive, when its arguments are evaluated. -/
def runPrim (p : Notation.Prim) (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => Prim.run p E vs σ
  | .fail why σ => .fail why σ

/-- A primitive of evaluated arguments, by value (`Prim.runByValue`). -/
def runPrimByValue (p : Notation.Prim) (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok vs σ => Prim.runByValue p E vs σ
  | .fail why σ => .fail why σ

/-- The elements a "For each" step goes over. -/
def elementsOf : Res M (Value M) → Res M (Value M)
  | .ok (.list r) σ => .ok (.rest (M.elems σ r)) σ
  | .ok (.interval a n d) σ => .ok (.interval a n d) σ
  | .ok _ σ => .fail (.stuck n%"not a List") σ
  | .fail why σ => .fail why σ

/-- The child nodes a "For each" step goes over, of a node that is there. -/
def childNodesOf : Res M (List (Value M)) → Res M (Value M)
  | .ok [.node t n] σ => .ok (.rest (Prim.presentKids t n.kids)) σ
  | .ok _ σ => Prim.badArgs σ
  | .fail why σ => .fail why σ

/-- A value as a Completion Record. -/
def toCompletion : Res M (Value M) → Res M (Value M)
  | .ok (.completion t v w) σ => .ok (.completion t v w) σ
  | .ok v σ => .ok (.normal v) σ
  | .fail why σ => .fail why σ

/-- The children a rule refers to, as arguments. -/
def kidArgs (tree : Ref) (kids : List ParseNode) : List Nat → List (Value M)
  | [] => []
  | i :: is => (match nth .absent kids i with
    | .absent => .absent
    | k => .node tree k) :: kidArgs tree kids is

/-- Whether the text that ParseText is about to parse is that of "a direct eval that is contained in strict mode
code", which makes it strict mode code (§11.2.2): PerformEval's parameter _strictCaller_ says so. -/
def isStrictEval (P : Program) : List (Frame M.toSorts) → Bool
  | caller :: _ => says P n%"PerformEval" n%"strictCaller" none caller
  | [] => false

/-- The Parse Node of a source text (§11.1.6), or ~syntax-error~. The text becomes a Record of its own, whose
address tells the nodes of one parse from those of another: "New Parse Nodes are instantiated for each invocation of the parser"
(§5.1.4). -/
def parseText (E : Env M) (text : M.Str) (goal : Name) (σ : M.Store) : Res M (Value M) :=
  match E.prog.parser.parse (Prim.goalOf goal).1 (Prim.goalOf goal).2 (isStrictEval E.prog E.callers)
      (M.strUnits text) with
  | .ok root => match M.alloc σ n%"Source Text" [(n%"Text", .text text)] with
    | (tree, σ) => .ok (.node tree root) (M.setField σ tree n%"Root" (.node tree root))
  | .error (.syntaxError _) => .ok (.enum n%"syntax-error") σ
  | .error (.unsupported what) => .fail (.unsupported what) σ
  | .error .limit => .fail (.limit n%"parser") σ

/-- Whether a goal symbol is a |Pattern| without its first parameter, [UnicodeMode]. Its text comes from "interpreting each of
_P_'s 16-bit elements as a Unicode BMP code point. UTF-16 decoding is not applied to the elements" (§22.2.3.3). -/
def isUnitPattern (goal : Name) : Bool :=
  match Prim.goalOf goal with
  | (nt, args) => Nat.beq nt n%"Pattern" && Nat.beq (Nat.mod args 2) 0

/-- `parseText` for a String, or a sequence of code points, and a goal symbol. -/
def parseValues (E : Env M) : Res M (List (Value M)) → Res M (Value M)
  | .ok [.text s, .enum goal] σ => parseText E s goal σ
  | .ok [.str s, .enum goal] σ => parseText E s goal σ
  | .ok [v, .enum goal] σ => match Prim.codePointsVal σ v with
    -- The parser takes UTF-16, in which two code points that are surrogates can look like one, except in a pattern whose
    -- characters are code units.
    | some cps => match isUnitPattern goal || Prim.codePointsOf (Prim.encode cps) == cps with
      | true => parseText E (M.strOfUnits (Prim.encode cps)) goal σ
      | false => .fail (.unsupported n%"surrogate code points") σ
    | none => .fail (.stuck n%"source text") σ
  | .ok _ σ => .fail (.stuck n%"source text") σ
  | .fail why σ => .fail why σ

/-- The rules among `rs` for a node with these children, as Abstract Closures over the node and the children
they refer to. -/
def closuresFor (tree : Ref) (n : ParseNode) : List Rule → List (Value M)
  | [] => []
  | r :: rs => match presentAs n.kids r.optionals with
    | true => .closure r.proc (.node tree n :: kidArgs tree n.kids r.kids) :: closuresFor tree n rs
    | false => closuresFor tree n rs

/-- `closuresFor` for every node of a list. -/
def earlyErrorClosures (P : Program) (tree : Ref) : List ParseNode → List (Value M)
  | [] => []
  | n :: ns => match P.earlyErrors.find? n.alt with
    | some rs => closuresFor tree n rs ++ earlyErrorClosures P tree ns
    | none => earlyErrorClosures P tree ns

/-- `earlyErrorClosures` in a loop: a text can have millions of Parse Nodes. -/
def earlyLoop (P : Program) (tree : Ref) : (done : List (Value M)) → List ParseNode → List (Value M)
  | done, [] => done.reverse
  | done, n :: ns => match P.earlyErrors.find? n.alt with
    | some rs => earlyLoop P tree ((closuresFor tree n rs).reverseAux done) ns
    | none => earlyLoop P tree done ns

theorem earlyLoop_eq (P : Program) (tree : Ref) : ∀ (ns : List ParseNode) (done : List (Value M)),
    earlyLoop P tree done ns = done.reverse ++ earlyErrorClosures P tree ns
  | [], done => by simp [earlyLoop, earlyErrorClosures]
  | n :: ns, done => by
    rw [earlyLoop, earlyErrorClosures]
    split <;> rw [earlyLoop_eq P tree ns] <;> simp [List.reverseAux_eq]

def earlyByLoop (P : Program) (tree : Ref) (ns : List ParseNode) : List (Value M) := earlyLoop P tree [] ns

@[csimp] theorem earlyErrorClosures_eq : @earlyErrorClosures = @earlyByLoop := by
  funext M P tree ns; rw [earlyByLoop, earlyLoop_eq]; rfl

/-- The rules of the nodes of a tree that are asked. -/
def earlyErrorsIn (P : Program) (tree : Ref) (n : ParseNode) : List (Value M) := earlyErrorClosures P tree (n.earlyErrorNodes false [])

/-- Go over the nodes that are left and put their rules on `done`, the last one first. Few nodes have a rule, and a list of all nodes would be as long as the text. -/
def earlyIn (P : Program) (tree : Ref) (done : List (Value M)) (left : ParseNode.Left Bool) : List (Value M) :=
  match left with
  | [] => done.reverse
  | (first, n) :: left => match ParseNode.earlyTakes first n with
    | true => match P.earlyErrors.find? n.alt with
      | some rs => earlyIn P tree ((closuresFor tree n rs).reverseAux done) (ParseNode.earlyPush first n left)
      | none => earlyIn P tree done (ParseNode.earlyPush first n left)
    | false => earlyIn P tree done (ParseNode.earlyPush first n left)
termination_by ParseNode.weight left
decreasing_by all_goals exact ParseNode.earlyPush_down first n left

theorem earlyIn_eq (P : Program) (tree : Ref) (done : List (Value M)) (left : ParseNode.Left Bool) (found : List ParseNode)
    (h : done = (earlyErrorClosures P tree found.reverse).reverse) :
    earlyIn P tree done left = earlyErrorClosures P tree (ParseNode.gather ParseNode.earlyTakes ParseNode.earlyPush ParseNode.earlyPush_down [] found left) := by
  have append : ∀ (xs ys : List ParseNode), earlyErrorClosures (M := M) P tree (xs ++ ys) = earlyErrorClosures P tree xs ++ earlyErrorClosures P tree ys := fun xs ys => by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.cons_append, earlyErrorClosures, earlyErrorClosures, ih]
      split <;> simp
  fun_induction earlyIn P tree done left generalizing found with
  | case1 done => rw [ParseNode.gather, h, List.reverse_reverse, List.reverseAux_eq, List.append_nil]
  | case2 done first n left ht rs hr ih =>
    rw [ParseNode.gather, ht]
    refine ih (n :: found) ?_
    rw [h, List.reverse_cons, append, earlyErrorClosures, hr, earlyErrorClosures, List.reverseAux_eq, List.reverse_append]
    simp only [List.append_nil]
  | case3 done first n left ht hr ih =>
    rw [ParseNode.gather, ht]
    refine ih (n :: found) ?_
    rw [h, List.reverse_cons, append, earlyErrorClosures, hr, earlyErrorClosures]
    simp only [List.append_nil]
  | case4 done first n left ht ih =>
    rw [ParseNode.gather, ht]
    exact ih found h

def earlyErrorsByLoop (P : Program) (tree : Ref) (n : ParseNode) : List (Value M) := earlyIn P tree [] [(false, n)]

/-- spec 011 FR17, FR15: the loop is the definition. -/
@[csimp] theorem earlyErrorsIn_eq : @earlyErrorsIn = @earlyErrorsByLoop := by
  funext M P tree n
  rw [earlyErrorsByLoop, earlyIn_eq P tree [] _ [] rfl, earlyErrorsIn, ParseNode.earlyErrorNodes_eq]; rfl

/-- The early error rules of a parsed text. -/
def earlyErrorsOf (P : Program) : Res M (Value M) → Res M (Value M)
  | .ok (.node tree n) σ => .ok (.rest (earlyErrorsIn P tree n)) σ
  | .ok _ σ => .fail (.stuck n%"not a Parse Node") σ
  | .fail why σ => .fail why σ

/-- `v` in front of the values that come after it. -/
@[inline] def prependTo (v : Value M) : Res M (List (Value M)) → Res M (List (Value M))
  | .ok vs σ => .ok (v :: vs) σ
  | .fail why σ => .fail why σ

/-- A value in front of the ones that are still to be evaluated. -/
@[inline] def andThen (rest : M.Store → Res M (List (Value M))) : Res M (Value M) → Res M (List (Value M))
  | .ok v σ => prependTo v (rest σ)
  | .fail why σ => .fail why σ

/-- Whether a Number is *+0*𝔽 or *-0*𝔽. -/
def isZero (x : M.Number) : Bool := M.numIs x (M.numOf (.int 0)) || M.numIs x M.numNegZero

/-- Whether two values are of the same type of the language (SameType, §7.2.7). A value that is none of the language's has no type. -/
def areOfOneType : Value M → Value M → Bool
  | .undefined, .undefined | .null, .null | .bool _, .bool _ | .num _, .num _ | .big _, .big _ | .sym _, .sym _ | .str _, .str _ |
    .obj _, .obj _ => true
  | _, _ => false

/-- What Number::sameValue, Number::sameValueZero and Number::equal (§6.1.6.1) return. -/
def comparedNumbers (how : Sameness) (x y : M.Number) : Bool :=
  match how with
  | .type => true
  | .value => M.numIs x y
  | .valueZero => M.numIs x y || (isZero x && isZero y)
  | .strict => !M.numIs x M.numNaN && !M.numIs y M.numNaN && (M.numIs x y || (isZero x && isZero y))

/-- What an operation of §7.2 that compares two values returns. -/
def compared (how : Sameness) (v w : Value M) : Bool :=
  areOfOneType v w && match how, v, w with
    | .type, _, _ => true
    | how, .num x, .num y => comparedNumbers how x y
    | _, v, w => isSame v w

/-- The same, of evaluated expressions. -/
def compareTwoValues (how : Sameness) : Res M (List (Value M)) → Res M (Value M)
  | .ok [v, w] σ => .ok (.bool (compared how v w)) σ
  | .ok _ σ => .fail (.stuck n%"not two values") σ
  | .fail why σ => .fail why σ

mutual
/-- The value of an expression, and the store after it. -/
def eval (E : Env M) (L : Locals M) : Exp → M.Store → Res M (Value M)
  | .var i, σ => readLocal (local? L i) σ
  | .lit l, σ => readLiteral (Prim.literal E σ l) σ
  | .list items, σ => makeList (evalAll E L items σ)
  | .record schema fields values, σ => makeRecord schema fields (evalAll E L values σ)
  | .field e f, σ => getField E f (eval E L e σ)
  | .index e i, σ => getElement (eval E L i) (eval E L e σ)
  | .prim p args, σ => runPrim p E (evalArgs E L args σ)
  | .closure a captures, σ => .ok (.closure a (capture L captures)) σ
  | .elements e, σ => elementsOf (eval E L e σ)
  | .childNodes args, σ => childNodesOf (evalArgs E L args σ)
  | .asCompletion e, σ => toCompletion (eval E L e σ)
  | .parse e g, σ => parseValues E (andThen (fun σ => andThen (.ok []) (eval E L g σ)) (eval E L e σ))
  | .earlyErrors e, σ => earlyErrorsOf E.prog (eval E L e σ)
  | .byValue p args, σ => runPrimByValue p E (evalArgs E L args σ)
  | .same how a b, σ => compareTwoValues how (andThen (fun σ => andThen (.ok []) (eval E L b σ)) (eval E L a σ))
/-- The values of expressions, from left to right. -/
def evalAll (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | e :: es, σ => andThen (evalAll E L es) (eval E L e σ)
/-- The values of arguments, from left to right. An optional parameter that is not present can be passed
on, and is then not present there either. -/
def evalArgs (E : Env M) (L : Locals M) : List Exp → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | .var i :: es, σ => prependTo (local? L i) (evalArgs E L es σ)
  | e :: es, σ => andThen (evalArgs E L es) (eval E L e σ)
end

/-! ## Conditions -/

/-- Whether an optional parameter was passed, or an optional symbol matched. -/
def isPresent : Value M → Bool
  | .absent => false
  | .node _ n => n.present
  | _ => true

/-- A truth value and the store, from a predicate. -/
@[inline] def Res.ofExcept (σ : M.Store) : Except Fault Bool → Res M Bool
  | .ok b => .ok b σ
  | .error why => .fail why σ

/-- What a function of a value and the store says about an evaluated expression. -/
@[inline] def about (f : Value M → M.Store → Except Fault Bool) : Res M (Value M) → Res M Bool
  | .ok v σ => .ofExcept σ (f v σ)
  | .fail why σ => .fail why σ

/-- The largest of the integers from 0 on that are of a kind, when all of them up to it are. -/
def mostOf : Kind → Option Nat
  | .codePoint => some 0x10FFFF
  | .codeUnit => some 0xFFFF
  | .byte => some 0xFF
  | _ => none

theorem isKind_most {E : Env M} {σ : M.Store} {k : Kind} {most : Nat} (h : mostOf k = some most) (v : Value M) : isKind E σ v k = v.isUpTo most := by
  have up (n : Nat) : between 0 n v = v.isUpTo n := by
    unfold between Val.isUpTo
    split
    · next m => rw [show Nat.ble 0 m = true from by rw [Nat.ble_eq]; exact Nat.zero_le _, Bool.true_and]
    · next hv => split
                 · next m => exact (hv m rfl).elim
                 · rfl
  cases k <;> first | (cases h; done) | (cases h; exact up _)

/-- "`v` is a T", asked of an evaluated expression. -/
def isAOf (E : Env M) (t : Ty) : Res M (Value M) → Res M Bool := about fun v σ => .ok (isA E σ t v)

/-- `isAOf`, as compiled code does it: whether a List has nothing but characters or bytes is asked of the model (`Ops.characters`). The matcher of a regular expression asks it
for each place of a text, and always of the same List (§22.2.2.2). -/
def isAKnowing (E : Env M) (t : Ty) : Res M (Value M) → Res M Bool
  | .ok (.list r) σ => match t with
    | .listOf (.kind k) => match mostOf k with
      | some most => match M.characters σ r 0 with
        | (some (largest, _), σ) => .ok (Nat.ble largest most) σ
        | (none, σ) => .ok false σ
      | none => .ok (isA E σ t (.list r)) σ
    | _ => .ok (isA E σ t (.list r)) σ
  | .ok v σ => .ok (isA E σ t v) σ
  | .fail why σ => .fail why σ

/-- spec 011 FR18, spec 002 FR3: compiled code gets the same answer, and the store is the same. -/
@[csimp] theorem isAOf_eq : @isAOf = @isAKnowing := by
  funext M E t r
  unfold isAKnowing
  split
  · next r σ =>
    split
    · next k =>
      split
      · next most hk =>
        have each : (fun w => isKind E σ w k) = (·.isUpTo most) := funext (isKind_most hk)
        have : isA E σ (.listOf (.kind k)) (.list r) = (M.elems σ r).all (·.isUpTo most) := by
          show ((M.elems σ r).all fun w => isAIn false E σ (.kind k) w) = _
          rw [← each]; rfl
        show Res.ok (isA E σ (.listOf (.kind k)) (.list r)) σ = _
        rw [this, all_isUpTo, M.laws.characters_eq]
        unfold charactersOf
        cases natsOf (M.elems σ r) <;> rfl
      · rfl
    · rfl
  · rfl
  · rfl

/-- What a function of values and the store says about evaluated expressions. -/
@[inline] def aboutAll (f : List (Value M) → M.Store → Except Fault Bool) : Res M (List (Value M)) → Res M Bool
  | .ok vs σ => .ofExcept σ (f vs σ)
  | .fail why σ => .fail why σ

/-- "`a` is `b`" -/
@[inline] def areSame (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v, w] => .ok (isSame v w)
  | _ => badTest

/-- "`a` is one of" the others. -/
def firstIsAmong (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | v :: ws => .ok (isAmong v ws)
  | _ => badTest

/-- "`a` is one of" the others, by value. -/
def firstIsAmongByValue (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | v :: ws => .ok (isAmongByValue v ws)
  | _ => badTest

/-- "`a` < `b`" and the like, by value. -/
def compareTwoByValue (op : Compare) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v, w] => compareByValue op v w
  | _ => badTest

/-- "`a` < `b`" and the like. -/
def compareTwo (op : Compare) (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v, w] => compareValues op v w
  | _ => badTest

/-- "`e` is present" -/
@[inline] def onePresent (vs : List (Value M)) (_ : M.Store) : Except Fault Bool :=
  match vs with
  | [v] => .ok (isPresent v)
  | _ => badTest

/-- Whether `xs` starts with `ys`. -/
def startsWith : (xs ys : List Nat) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => Nat.beq x y && startsWith xs ys

/-- Whether `ys` stands somewhere in `xs`. -/
def hasPart (ys : List Nat) : (xs : List Nat) → Bool
  | [] => ys.isEmpty
  | x :: xs => startsWith (x :: xs) ys || hasPart ys xs

/-- "`xs` contains `x`": an element of a List or of a CharSet, a code point of a source text ("_flags_ contains `u`"), or a part of a
String ("_F_ contains *"u"*"), which can be a code unit. -/
def listHas (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match vs with
  | [.list r, v] => .ok (isAmong v (M.elems σ r))
  | [.charSet A, v] => match Prim.charSetElement σ v with
    | some s => .ok (A.contains s)
    | none => badTest
  | [.text s, .text t] => .ok (hasPart (Prim.codePointsOf (M.strUnits t)) (Prim.codePointsOf (M.strUnits s)))
  | [.text s, .math (.int (.ofNat c))] => .ok ((Prim.codePointsOf (M.strUnits s)).any (Nat.beq c))
  | [.str s, .str t] => .ok (hasPart (M.strUnits t) (M.strUnits s))
  | [.str s, .math (.int (.ofNat u))] => .ok ((M.strUnits s).any (Nat.beq u))
  | _ => badTest

/-- The same of evaluated expressions, and the store after it. -/
def containsOf (vs : Res M (List (Value M))) : Res M Bool := aboutAll listHas vs

/-- `containsOf`, as compiled code does it. -/
def containsKnowing : Res M (List (Value M)) → Res M Bool
  | .ok [.list r, v] σ => match positionOf v r 0 σ with
    | (found, σ) => .ok found.isSome σ
  | vs => aboutAll listHas vs

theorem isAmong_eq (v : Value M) : ∀ ws : List (Value M), isAmong v ws = ws.any (isSame v)
  | [] => rfl
  | w :: ws => by
    unfold isAmong
    rw [List.any_cons]
    split
    · next h => rw [h]; rfl
    · next h => rw [h, Bool.false_or]; exact isAmong_eq v ws

/-- spec 011 FR18, spec 002 FR3: it is the same answer, and the same store. -/
@[csimp] theorem containsOf_eq : @containsOf = @containsKnowing := by
  funext M vs
  unfold containsKnowing
  split
  · next r v σ =>
    show Res.ok (isAmong v (M.elems σ r)) σ = Res.ok (positionIn (isSame v) 0 (M.elems σ r)).isSome σ
    rw [isSome_positionIn, isAmong_eq]
  · rfl

/-- "`xs` contains `x`", by value. -/
def listHasByValue (vs : List (Value M)) (σ : M.Store) : Except Fault Bool :=
  match vs with
  | [.list r, v] => .ok (isAmongByValue v (M.elems σ r))
  | vs => listHas vs σ

/-- "`v` has a [[f]] field" -/
def hasFieldOf (f : Name) (v : Value M) (σ : M.Store) : Except Fault Bool :=
  match v with
  | .record r | .obj r => Prim.hasField σ r f
  | .completion .. => .ok (Nat.beq f n%"Type" || Nat.beq f n%"Value" || Nat.beq f n%"Target")
  | _ => badTest

/-- "`v` has an [[f]] internal slot" -/
def hasSlotOf (f : Name) (v : Value M) (σ : M.Store) : Except Fault Bool :=
  match v with
  | .obj r => .ok (isThere (M.field σ r f))
  | _ => badTest

/-- "`v` is" an instance of one of the alternatives. -/
def isOneOfAlts (alts : List AltPattern) (v : Value M) (_ : M.Store) : Except Fault Bool :=
  match v with
  | .node _ n => .ok (derives alts n)
  | _ => .ok false

/-- The opposite. -/
@[inline] def negate : Res M Bool → Res M Bool
  | .ok b σ => .ok (!b) σ
  | .fail why σ => .fail why σ

/-- `b` if the first condition holds. -/
@[inline] def ifTrue (b : M.Store → Res M Bool) : Res M Bool → Res M Bool
  | .ok true σ => b σ
  | r => r

/-- `b` if the first condition does not hold. -/
@[inline] def ifFalse (b : M.Store → Res M Bool) : Res M Bool → Res M Bool
  | .ok false σ => b σ
  | r => r

mutual
/-- Whether a condition holds, and the store after it. `and` and `or` stop at the first part that
decides. -/
def test (E : Env M) (L : Locals M) : Test → M.Store → Res M Bool
  | .is a b, σ => aboutAll areSame (evalAll E L [a, b] σ)
  | .isOneOf a bs, σ => aboutAll firstIsAmong (evalAll E L (a :: bs) σ)
  | .isA e t, σ => isAOf E t (eval E L e σ)
  | .compare op a b, σ => aboutAll (compareTwo op) (evalAll E L [a, b] σ)
  | .not c, σ => negate (test E L c σ)
  | .and cs, σ => testAll E L cs σ
  | .or cs, σ => testAny E L cs σ
  | .implies c d, σ => ifFalse (fun σ => .ok true σ) (ifTrue (test E L d) (test E L c σ))
  | .isPresent e, σ => aboutAll onePresent (evalArgs E L [e] σ)
  | .hasField e f, σ => about (hasFieldOf f) (eval E L e σ)
  | .hasSlot e f, σ => about (hasSlotOf f) (eval E L e σ)
  | .hasInternalMethod e m, σ => about (fun v σ => .ok (hasInternalMethod E σ m v)) (eval E L e σ)
  | .contains xs x, σ => containsOf (evalAll E L [xs, x] σ)
  | .isInstanceOf e alts, σ => about (isOneOfAlts alts) (eval E L e σ)
  | .pred p args, σ => aboutAll (fun vs σ => predicate E σ p vs) (evalAll E L args σ)
  | .isByValue a bs, σ => aboutAll firstIsAmongByValue (evalAll E L (a :: bs) σ)
  | .isAByValue a t, σ => about (fun v σ => .ok (isAIn true E σ t v)) (eval E L a σ)
  | .compareByValue op a b, σ => aboutAll (compareTwoByValue op) (evalAll E L [a, b] σ)
  | .containsByValue xs x, σ => aboutAll listHasByValue (evalAll E L [xs, x] σ)
/-- Whether all the conditions hold. -/
def testAll (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok true σ
  | c :: cs, σ => ifTrue (testAll E L cs) (test E L c σ)
/-- Whether one of the conditions holds. -/
def testAny (E : Env M) (L : Locals M) : List Test → M.Store → Res M Bool
  | [], σ => .ok false σ
  | c :: cs, σ => ifFalse (testAny E L cs) (test E L c σ)
end

/-! ## Searches -/

/-- The elements of a value that a "For each" step could go over. -/
def allElements : Res M (Value M) → Res M (List (Value M))
  | .ok (.rest vs) σ => .ok vs σ
  | .ok (.interval a n d) σ => match Nat.ble n intervalLimit with
    | true => .ok (Val.integers d a n) σ
    | false => .fail (.limit n%"interval") σ
  | .ok _ σ => .fail (.stuck n%"not a List") σ
  | .fail why σ => .fail why σ

/-- The first of some values that makes a condition on the local `x` true, or false when `wanted` is. -/
def seek (E : Env M) (c : Test) (x : Nat) (wanted : Bool) : List (Value M) → Locals M → M.Store → Res M (Option (Value M))
  | [], _, σ => .ok none σ
  | v :: vs, L, σ =>
    let L := setLocal L x v
    match test E L c σ with
    | .ok b σ => match b, wanted with
      | true, true | false, false => .ok (some v) σ
      | _, _ => seek E c x wanted vs L σ
    | .fail why σ => .fail why σ

/-- The only one of some values that makes a condition on the local `x` true, if there is exactly one. `found` is one that did
before these. -/
def seekOne (E : Env M) (c : Test) (x : Nat) :
    List (Value M) → (found : Option (Value M)) → Locals M → M.Store → Res M (Option (Value M))
  | [], found, _, σ => .ok found σ
  | v :: vs, found, L, σ =>
    let L := setLocal L x v
    match test E L c σ with
    | .ok true σ => match found with
      | some _ => .ok none σ
      | none => seekOne E c x vs (some v) L σ
    | .ok false σ => seekOne E c x vs found L σ
    | .fail why σ => .fail why σ

/-- The element that a search finds in a List. -/
def find (E : Env M) (L : Locals M) (what : Search) (c : Test) (x : Nat) : Res M (List (Value M)) → Res M (Option (Value M))
  | .ok vs σ => match what with
    | .any | .the => seek E c x true vs L σ
    | .all => seek E c x false vs L σ
    | .one => seekOne E c x vs none L σ
  | .fail why σ => .fail why σ

/-- Puts one value after the other in the local `x`, up to the first that makes a condition true: whether there is one. -/
def seekFirst (E : Env M) (c : Test) (x : Nat) : List (Value M) → Locals M → M.Store → Res M (Bool × Locals M)
  | [], L, σ => .ok (false, L) σ
  | v :: vs, L, σ =>
    let L := setLocal L x v
    match test E L c σ with
    | .ok true σ => .ok (true, L) σ
    | .ok false σ => seekFirst E c x vs L σ
    | .fail why σ => .fail why σ

/-- What a "For each" step goes over, and what is left of it after the last one. -/
def itemsOf : Value M → Option (List (Value M) × Value M)
  | .rest vs => some (vs, .rest [])
  | .interval a n d => some (Val.integers d a n, .interval (match d with | true => a - n | false => a + n) 0 d)
  | _ => none

/-- The locals after a loop, in which `rest` has what is left. -/
def withLeft (rest : Nat) (left : Value M) : Res M (Bool × Locals M) → Res M (Bool × Locals M)
  | .ok (found, L) σ => .ok (found, setLocal L rest left) σ
  | .fail why σ => .fail why σ

/-- Goes to the first of the elements of a value that makes a condition true. -/
def goToFirst (E : Env M) (L : Locals M) (c : Test) (x rest : Nat) : Res M (Value M) → Res M (Bool × Locals M)
  | .ok v σ => match itemsOf v with
    | some (vs, left) => withLeft rest left (seekFirst E c x vs L σ)
    | none => .fail (.stuck n%"not a List") σ
  | .fail why σ => .fail why σ

/-- What `search` finds in the List `xs`. -/
def lookFor (E : Env M) (L : Locals M) (what : Search) (x : Nat) (xs : Exp) (c : Test) (σ : M.Store) : Res M (Option (Value M)) :=
  find E L what c x (allElements (eval E L (.elements xs) σ))

/-- Whether `first` finds something in the List `xs`, and the locals after it. -/
def lookForFirst (E : Env M) (L : Locals M) (x rest : Nat) (xs : Exp) (c : Test) (σ : M.Store) : Res M (Bool × Locals M) :=
  goToFirst E L c x rest (eval E L (.elements xs) σ)

/-- The answer of a search, from the element that it found. -/
def Search.answer : Search → Option (Value M) → Option (Value M)
  | .any, found | .one, found => some (.bool found.isSome)
  | .all, found => some (.bool found.isNone)
  | .the, found => found

/-- spec 011 FR4, FR2: "contains an element `x` such that", "every element", "the element such that". When the condition is true or false
for each of the values, a search gives the first one for which it is what is wanted. -/
theorem seek_finds_the_first (E : Env M) (c : Test) (x : Nat) (wanted : Bool) (p : Value M → Bool) (σ : M.Store) :
    ∀ (vs : List (Value M)) (L : Locals M), (∀ v ∈ vs, test E (setLocal L x v) c σ = .ok (p v) σ) →
      seek E c x wanted vs L σ = .ok (vs.find? fun v => p v == wanted) σ
  | [], _, _ => rfl
  | v :: vs, L, h => by
    simp only [seek, h v (.head _), List.find?]
    have ih := seek_finds_the_first E c x wanted p σ vs (setLocal L x v) fun w hw => by
      rw [setLocal_again]; exact h w (.tail _ hw)
    cases p v <;> cases wanted <;> first | rfl | exact ih

/-- spec 011 FR4, FR2: "Exactly one element": then a search gives it, and otherwise nothing. -/
theorem seekOne_finds_the_only_one (E : Env M) (c : Test) (x : Nat) (p : Value M → Bool) (σ : M.Store) :
    ∀ (vs : List (Value M)) (L : Locals M) (found : Option (Value M)),
      (∀ v ∈ vs, test E (setLocal L x v) c σ = .ok (p v) σ) →
      seekOne E c x vs found L σ = .ok (match found.toList ++ vs.filter p with | [v] => some v | _ => none) σ
  | [], _, found, _ => by cases found <;> rfl
  | v :: vs, L, found, h => by
    simp only [seekOne, h v (.head _), List.filter]
    have ih := fun found => seekOne_finds_the_only_one E c x p σ vs (setLocal L x v) found fun w hw => by
      rw [setLocal_again]; exact h w (.tail _ hw)
    cases p v with
    | false => exact ih found
    | true => cases found with
      | none => exact ih (some v)
      | some w => rfl

/-- spec 011 FR4, FR2 (§8.5.1): "For each child node _child_ of" a Parse Node. A loop goes over the elements of the List that `children` makes, or it fails
as that does. Only the store is another one: it doesn't have that List, which nothing but the loop could refer to. -/
theorem childNodes_are_children (E : Env M) (L : Locals M) (args : List Exp) (σ : M.Store) :
    (∃ why σ', eval E L (.childNodes args) σ = .fail why σ' ∧ eval E L (.elements (.prim .children args)) σ = .fail why σ') ∨
    ∃ vs σ' r σ'', eval E L (.childNodes args) σ = .ok (.rest vs) σ' ∧ Prim.newList vs σ' = .ok (.list r) σ'' ∧
      eval E L (.elements (.prim .children args)) σ = .ok (.rest vs) σ'' := by
  show (∃ why σ', childNodesOf (evalArgs E L args σ) = .fail why σ' ∧ elementsOf (runPrim .children E (evalArgs E L args σ)) = .fail why σ') ∨
    ∃ vs σ' r σ'', childNodesOf (evalArgs E L args σ) = .ok (.rest vs) σ' ∧ Prim.newList vs σ' = .ok (.list r) σ'' ∧
      elementsOf (runPrim .children E (evalArgs E L args σ)) = .ok (.rest vs) σ''
  cases evalArgs E L args σ with
  | fail why σ => exact .inl ⟨why, σ, rfl, rfl⟩
  | ok vs σ =>
    show (∃ why σ', childNodesOf (.ok vs σ) = .fail why σ' ∧ elementsOf (Prim.children E vs σ) = .fail why σ') ∨
      ∃ ws σ' r σ'', childNodesOf (.ok vs σ) = .ok (.rest ws) σ' ∧ Prim.newList ws σ' = .ok (.list r) σ'' ∧
        elementsOf (Prim.children E vs σ) = .ok (.rest ws) σ''
    unfold Prim.children
    split
    · next t n =>
      have new := M.laws.alloc_contents σ n%"List" [] (M.alloc σ n%"List" []).1
      rw [ite_eq_left rfl] at new
      have kind : M.kind (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 = some n%"List" := congrArg Contents.kind new
      have set := M.laws.setElems_eq (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 (Prim.presentKids t n.kids)
        (by rw [kind]; exact nofun) (M.alloc σ n%"List" []).1
      rw [ite_eq_left rfl] at set
      refine .inr ⟨Prim.presentKids t n.kids, σ, _, _, rfl, rfl, ?_⟩
      show Res.ok (Val.rest (M.elems _ _)) _ = _
      rw [show M.elems (M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 (Prim.presentKids t n.kids)) (M.alloc σ n%"List" []).1 =
        Prim.presentKids t n.kids from congrArg Contents.elems set]
    · next h =>
      refine .inl ⟨.stuck n%"argument types", σ, ?_, rfl⟩
      unfold childNodesOf
      split
      · next he => cases he; exact absurd rfl (h _ _)
      · next he => cases he; rfl
      · next he => cases he

/-- How many elements of a List one step looks at that asks a question about each. So a step never takes long, however long a List is, and how many
steps a run takes says how much it does. -/
def mostInAStep : Nat := 1024

/-- What came of a look for the next element for which a condition holds. -/
inductive Sought where
  /-- It is in the local `x`. -/
  | found
  /-- There is none among those that were left. -/
  | nothing
  /-- There is none among those that the step looked at, and more are left. -/
  | more
deriving DecidableEq, Repr

/-- Takes elements out of the local `r`, `most` at most, each into `x`, up to the first for which the condition holds. -/
def seekNext (E : Env M) (c : Test) (x r : Nat) : (most : Nat) → Locals M → M.Store → Res M (Sought × Locals M)
  | 0, L, σ => .ok (.more, L) σ
  | most + 1, L, σ => match (local? L r).visit with
    | some (some (v, rest)) =>
      let L := setLocal (setLocal L r rest) x v
      match test E L c σ with
      | .ok true σ => .ok (.found, L) σ
      | .ok false σ => seekNext E c x r most L σ
      | .fail why σ => .fail why σ
    | some none => .ok (.nothing, L) σ
    | none => .fail (.stuck n%"not a List") σ

/-- The locals after a search. -/
def setFound (L : Locals M) (x : Nat) : Option (Value M) → Locals M
  | some v => setLocal L x v
  | none => L

end Ecma.Machine
