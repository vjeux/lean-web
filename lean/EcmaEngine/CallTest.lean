import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.Everywhere

/-!
# Every call finds its operation

A call of an operation that is not there, or with other arguments than it takes, would stop a run in the middle of it. The kernel looks through all
algorithms of the program: each has its steps, but for those that the text leaves to a host or an implementation, and each call in them finds its
operation and gives it as many arguments as it takes. So do the calls of syntax-directed operations, of the methods of Records and of the internal
methods of objects. What `missing.txt` lists of the text is not in the program at all, and nothing here speaks of it.
-/

namespace EcmaEngine.CallTest

open Ecma Ecma.Notation Everywhere

/-! ## Every algorithm has steps -/

/-- What the text leaves to somebody else: the abstract operations that a host defines (Annex D). -/
def left : List Name :=
  [n%"HostCallJobCallback", n%"HostCreateGlobalObject", n%"HostCreateGlobalThis", n%"HostDefineGlobalProperties",
    n%"HostEnqueueFinalizationRegistryCleanupJob", n%"HostEnqueueGenericJob", n%"HostEnqueuePromiseJob", n%"HostEnqueueTimeoutJob",
    n%"HostEnsureCanAddPrivateElement", n%"HostEnsureCanCompileStrings", n%"HostFinalizeImportMeta", n%"HostGetImportMetaProperties",
    n%"HostGetSupportedImportAttributes", n%"HostGrowSharedArrayBuffer", n%"HostHasSourceTextAvailable", n%"HostLoadImportedModule",
    n%"HostMakeJobCallback", n%"HostPromiseRejectionTracker", n%"HostReportCleanupError", n%"HostRequiresGlobalObject",
    n%"HostRequiresGlobalThis", n%"HostResizeArrayBuffer"]

/-- Whether an algorithm has steps, or is one of these. -/
def isThere (a : Alg) : Bool :=
  match a.body with
  | .steps _ => true
  | .hostDefined | .hostDefault _ => left.contains a.id
  | .untranscribed => false

/-! ## Every call finds what it calls -/

/-- An operation with the least and the most arguments that it takes; `none` for one that takes any number of them. -/
def takes (params : List Param) : Nat × Option Nat :=
  let isRest := params.any fun p => match p.mode with | .rest => true | _ => false
  let needed := params.countP fun p => match p.mode with | .required => true | _ => false
  (needed, if isRest then none else some params.length)

/-- Whether so many arguments are what an operation takes. -/
def allows : Nat × Option Nat → Nat → Bool
  | (least, some most), n => Nat.ble least n && Nat.ble n most
  | (least, none), n => Nat.ble least n

/-- What calls look for: the operations, the syntax-directed operations, and how many arguments the methods of Records and the internal methods of
objects take, which are found when a run gets there, by what the Record or the object is. -/
structure Callees where
  algs : NameMap Alg
  sdos : NameMap Sdo
  methods : List (Name × Nat × Option Nat)
  internal : List (Name × Nat × Option Nat)

/-- Whether a method is there, and takes so many arguments. -/
def allowsMethod (known : List (Name × Nat × Option Nat)) (m : Name) (n : Nat) : Bool :=
  match known.find? fun k => Nat.beq k.1 m with
  | some (_, one) => allows one n
  | none => false

mutual
/-- Whether the calls in an expression give what `P` takes. -/
def expr (P : Callees) : Expr → Bool
  | .call f es => (match P.algs.find? f with
      | some a => allows (takes a.params) es.length
      | none => false) && exprs P es
  | .sdo f e es => (match P.sdos.find? f with
      | some op => allows (takes op.params) es.length
      | none => false) && expr P e && exprs P es
  | .method e m es => allowsMethod P.methods m es.length && expr P e && exprs P es
  | .internalMethod e m es => allowsMethod P.internal m es.length && expr P e && exprs P es
  | .closure _ _ _ body => steps P body
  | .list es | .record _ _ es | .prim _ es => exprs P es
  | .field e _ | .returnIfAbrupt e | .mustBeNormal e => expr P e
  | .index e i => expr P e && expr P i
  | .apply e es => expr P e && exprs P es
  | .find _ xs c => expr P xs && cond P c
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => true
def exprs (P : Callees) : List Expr → Bool
  | [] => true
  | e :: es => expr P e && exprs P es
def cond (P : Callees) : Cond → Bool
  | .is a b | .compare _ a b | .contains a b => expr P a && expr P b
  | .isOneOf a bs => expr P a && exprs P bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ => expr P e
  | .not c => cond P c
  | .and cs | .or cs => conds P cs
  | .implies c d => cond P c && cond P d
  | .exists_ _ xs c | .forall_ _ xs c | .existsOne _ xs c => expr P xs && cond P c
  | .pred _ args => exprs P args
def conds (P : Callees) : List Cond → Bool
  | [] => true
  | c :: cs => cond P c && conds P cs
def step (P : Callees) : Step → Bool
  | .set _ to e => expr P to && expr P e
  | .act _ _ args => exprs P args
  | .let_ _ _ e | .lets _ _ e | .return_ _ e | .perform _ e => expr P e
  | .if_ _ c yes no => cond P c && steps P yes && steps P no
  | .while_ _ c body | .until_ _ c body => cond P c && steps P body
  | .repeat_ _ body => steps P body
  | .forEach _ _ xs body => expr P xs && steps P body
  | .assert _ c => cond P c
  | .throw_ _ _ | .break_ _ | .continue_ _ | .claim _ | .note _ => true
def steps (P : Callees) : List Step → Bool
  | [] => true
  | s :: ss => step P s && steps P ss
end

/-- Whether an algorithm has its steps, and what they call. -/
def isWhole (P : Callees) (a : Alg) : Bool :=
  isThere a && match a.body with
    | .steps ss | .hostDefault ss => steps P ss
    | .hostDefined | .untranscribed => true

/-- The methods of Environment Records (§9.1.1) and of Module Records (§16.2.1.5), with how many arguments they take. -/
def methods : List (Name × Nat × Option Nat) :=
  [(n%"LoadRequestedModules", 0, some 1), (n%"Link", 0, some 0), (n%"Evaluate", 0, some 0), (n%"GetExportedNames", 0, some 1),
    (n%"ResolveExport", 1, some 2), (n%"HasBinding", 1, some 1), (n%"CreateMutableBinding", 2, some 2), (n%"CreateImmutableBinding", 2, some 2),
    (n%"InitializeBinding", 2, some 2), (n%"SetMutableBinding", 3, some 3), (n%"GetBindingValue", 2, some 2), (n%"DeleteBinding", 1, some 1),
    (n%"HasThisBinding", 0, some 0), (n%"GetThisBinding", 0, some 0), (n%"HasSuperBinding", 0, some 0), (n%"WithBaseObject", 0, some 0),
    (n%"InitializeEnvironment", 0, some 0), (n%"ExecuteModule", 0, some 1)]

/-- The internal methods of objects (§6.1.7.2), and of functions. -/
def internal : List (Name × Nat × Option Nat) :=
  [(n%"PreventExtensions", 0, some 0), (n%"GetOwnProperty", 1, some 1), (n%"HasProperty", 1, some 1), (n%"DefineOwnProperty", 2, some 2),
    (n%"Get", 2, some 2), (n%"Set", 3, some 3), (n%"Delete", 1, some 1), (n%"OwnPropertyKeys", 0, some 0), (n%"GetPrototypeOf", 0, some 0),
    (n%"SetPrototypeOf", 1, some 1), (n%"IsExtensible", 0, some 0), (n%"Call", 2, some 2), (n%"Construct", 2, some 2)]

/-- What the tables of a program say that a method takes, wherever it is defined. -/
def tables (P : Notation.Program) : List (Name × List (Name × Option (Nat × Option Nat))) :=
  let of (m : Name × Name) := (m.1, (P.algs.find? m.2).map fun a => takes a.params)
  [(n%"methods", P.schemas.toList.flatMap fun (_, s) => s.methods.map of), (n%"internal", P.objects.toList.flatMap fun (_, ms) => ms.map of)]

/-- The lists have each method once, and what it takes is the same for every Record and every object that has it. -/
theorem methods_take_the_same : [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program].all (fun P =>
    (tables P).all fun (which, all) =>
      let known := if Nat.beq which n%"methods" then methods else internal
      all.all (fun (m, one) => known.any fun k => Nat.beq k.1 m && decide (one = some k.2)) &&
        known.all fun k => (all.any fun a => Nat.beq a.1 k.1) && Nat.beq (known.countP fun l => Nat.beq l.1 k.1) 1) = true := by
  decide +kernel

/-- What the calls of ES2026 can find. -/
def callees : Callees := { algs := Ecma.Gen.Es2026.program.algs, sdos := Ecma.Gen.Es2026.program.sdos, methods, internal }

/-- And those of ES2026 with Annex B. -/
def calleesOfAnnexB : Callees := { algs := Ecma.Gen.Es2026.AnnexB.program.algs, sdos := Ecma.Gen.Es2026.AnnexB.program.sdos, methods, internal }

/-- ES2026 is whole. -/
theorem es2026 : ∀ a ∈ algs Ecma.Gen.Es2026.program, isWhole callees a = true := by
  refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- And so is ES2026 with Annex B. -/
theorem annexB : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, isWhole calleesOfAnnexB a = true := by
  refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- spec 010 FR1, FR13 (§5.2.2, §5.2.3): every algorithm of the program has its steps, but for those that the text leaves to a host or an
implementation. Every call in them names an operation, a syntax-directed operation, a method of a Record or an internal method of an object that is
there, and gives it as many arguments as it takes, with Annex B or without. -/
theorem calls_find_their_operations : (∀ a ∈ algs Ecma.Gen.Es2026.program, isWhole callees a = true) ∧
    ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, isWhole calleesOfAnnexB a = true :=
  ⟨es2026, annexB⟩

/-- An operation with these steps, or none, that takes _x_ and maybe _y_. -/
def alg (id : Name) (body : Body) : Alg := { id, clause := n%"test", params := [{ name := n%"x" }, { name := n%"y", mode := .optional }], body }

/-- spec 010 FR1, spec 005 FR13: a call of something that is not there is refused, one with too few or too many arguments, whatever kind of
operation it is, and an operation without steps that the text does not leave to anybody. -/
theorem wrong_calls_are_refused :
    let op : Sdo := { id := n%"S", clause := n%"test", params := [{ name := n%"x" }], rules := .leaf }
    let P : Callees := ⟨.ofSorted [(n%"F", alg n%"F" (.steps []))], .ofSorted [(n%"S", op)], [(n%"M", 1, some 2)], [(n%"I", 0, some 0)]⟩
    let calls (e : Expr) := isWhole P (alg n%"G" (.steps [.if_ 1 (.is e .thisValue) [] []]))
    let x : Expr := .thisValue
    [calls (.call n%"F" [x]), calls (.call n%"F" [x, x]), calls (.sdo n%"S" x [x]), calls (.method x n%"M" [x]), calls (.internalMethod x n%"I" []),
        isWhole P (alg n%"HostResizeArrayBuffer" .hostDefined)].all (· == true) = true ∧
      [calls (.call n%"E" [x]), calls (.call n%"F" []), calls (.call n%"F" [x, x, x]), calls (.sdo n%"F" x [x]), calls (.sdo n%"S" x []),
        calls (.sdo n%"S" (.call n%"E" []) [x]), calls (.method x n%"I" []), calls (.method x n%"M" []), calls (.method x n%"M" [x, x, x]),
        calls (.internalMethod x n%"M" [x]), calls (.internalMethod x n%"I" [x]), isWhole P (alg n%"G" .hostDefined),
        isWhole P (alg n%"G" .untranscribed)].all (· == false) = true := by decide +kernel

end EcmaEngine.CallTest
