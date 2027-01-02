import Ecma.Gen.Es2026.Clauses.Canbeheldweakly
import Ecma.Gen.Es2026.Clauses.FinalizationRegistryObjects
import Ecma.Gen.Es2026.Clauses.WeakmapObjects
import Ecma.Gen.Es2026.Clauses.WeakRefObjects
import Ecma.Gen.Es2026.Clauses.WeaksetObjects
import Ecma.Machine.Addresses.Computed
import EcmaEngine.CollectionCorrect
import EcmaEngine.GarbageTest

/-!
# Tests of what a collection took

One run with everything that `gone_in` asks for: an object that is registered with itself as its token, and that a WeakRef, a WeakMap and a WeakSet hold, is taken. And what `gone_in` refuses: a program
that reads the token again, hosts that give away or change what they were never given, a collection while another one asks for its jobs, and a store with a Record of another agent.
-/

namespace EcmaEngine.CollectionTest

open Ecma Ecma.Notation Ecma.Machine Ecma.Machine.Addresses EcmaEngine.Test EcmaEngine.CollectionKeeps EcmaEngine.CollectionCorrect EcmaEngine.Lines

abbrev M : Model := withAnswers .v8 fun _ _ _ => none

/-! ## A program -/

/-- Calls a built-in function of the standard. -/
def perform (p : StepPath) (f : Name) (this : Expr) (args : List Expr) : Notation.Step :=
  .perform p (.prim .evaluateBuiltin [.prim .newBuiltinFunction [.lit (.algorithm f), .list []], this, .list args, none_])

/-- A new object with a slot that has an empty List. -/
def holder (x slot : Name) (p : StepPath) : List Notation.Step := [.let_ p x (.prim .newObject [.list [.lit (.field slot)]]), .set (p + 1) (.field (var x) slot) (.list [])]

/-- Makes two objects, x and y. Only x refers to a registry in which y is registered. x is registered with y as the held value and itself as its token, a WeakMap has it as a key and as its value, a
WeakSet has it, and a WeakRef that is returned. -/
def fill : Alg := alg n%"Fill" [n%"registry", n%"map", n%"set"] (holder n%"inner" n%"Cells" 1 ++ [
  .let_ 3 n%"x" (.prim .newObject [.list [.lit (.field n%"Inner")]]),
  .set 4 (.field (var n%"x") n%"Inner") (var n%"inner"),
  .let_ 5 n%"y" (.prim .newObject [.list []]),
  perform 6 n%"%FinalizationRegistry.prototype.register%" (var n%"inner") [var n%"y", num 0],
  perform 7 n%"%FinalizationRegistry.prototype.register%" (var n%"registry") [var n%"x", var n%"y", var n%"x"],
  perform 8 n%"%WeakMap.prototype.set%" (var n%"map") [var n%"x", var n%"x"],
  perform 9 n%"%WeakSet.prototype.add%" (var n%"set") [var n%"x"],
  .return_ 10 (.record n%"WeakRef" [n%"WeakRefTarget"] [var n%"x"])])

/-- Lets go of all cells of a registry, and of what is held for them, and collects garbage. -/
def clean : Alg := alg n%"Clean" [n%"registry"] [
  .set 1 (.field (var n%"registry") n%"Cells") (.list []),
  .perform 2 (.call n%"#collectGarbage" [.lit (.bool true)]),
  .return_ 3 (.lit (.enum n%"unused"))]

/-- Collects garbage while nothing but those four holds x, and then does `after`. -/
def main (after : List Notation.Step) : Alg := alg n%"Main" [] (holder n%"registry" n%"Cells" 1 ++ holder n%"map" n%"WeakMapData" 3 ++ holder n%"set" n%"WeakSetData" 5 ++ [
  .let_ 7 n%"weakRef" (.call n%"Fill" [var n%"registry", var n%"map", var n%"set"]),
  .perform 8 (.call n%"#collectGarbage" [.lit (.bool true)])] ++ after)

/-- What the programs here have of the standard. -/
def standard : List Alg := [Ecma.Gen.Es2026.«%FinalizationRegistry.prototype.register%», Ecma.Gen.Es2026.«%WeakMap.prototype.set%», Ecma.Gen.Es2026.«%WeakSet.prototype.add%»,
      Ecma.Gen.Es2026.«WeakRefDeref», Ecma.Gen.Es2026.«AddToKeptObjects», Ecma.Gen.Es2026.«RequireInternalSlot», Ecma.Gen.Es2026.«CanBeHeldWeakly», Ecma.Gen.Es2026.«SameValue»,
      Ecma.Gen.Es2026.«SameType», Ecma.Gen.Es2026.«SameValueNonNumber», Ecma.Gen.Es2026.«ThrowCompletion»,
      { id := n%"HostEnqueueFinalizationRegistryCleanupJob", clause := n%"test", params := [{ name := n%"registry" }], body := .hostDefined }]

/-- A text with these algorithms. -/
def textOf (algs : List Alg) : Notation.Program := { algs := .ofEntries ((standard ++ algs).map fun a => (a.id, a)) }

def text (after : List Notation.Step) : Notation.Program := textOf [fill, clean, main after]

def program (after : List Notation.Step) : Machine.Program := lower (text after) PrimTest.parser

/-- It asks the WeakRef for its target. -/
def asks : List Notation.Step := [.return_ 9 (.call n%"WeakRefDeref" [var n%"weakRef"])]

/-- It reads the token of the first cell again, which a collection leaves there. -/
def readsToken : List Notation.Step := [.return_ 9 (.field (.index (.field (var n%"registry") n%"Cells") (num 0)) n%"UnregisterToken")]

/-! ## A host -/

/-- What a host does when a registry has lost a target. -/
abbrev Job : Type := Ref → M.Store → HostAnswer M Nat Bool

/-- A host that keeps nothing. It collects when a program asks for it, and takes everything or nothing. -/
def host (job : Job) : HostOps M where
  State := Nat
  Choice := Bool
  op := fun alg args _ σ jobs => match args with
    | [] => .value (.enum n%"unused") σ jobs
    | [.bool false] => .value (.enum n%"empty") σ jobs
    | [.bool true] => match M.alloc σ n%"List" [] with | (r, σ) => .value (.list r) σ jobs
    | [.list r] => .choose fun all => match all, M.alloc σ n%"List" [] with
      | true, _ => some (.list r, σ, jobs)
      | false, (nothing, σ) => some (.list nothing, σ, jobs)
    | [.obj r] => job r σ
    | _ => .stop (.unsupported alg)

instance (job : Job) : Holds (host job).State := ⟨fun _ => []⟩

/-- It notes that there is something to clean up. -/
def notes : Job := fun _ σ => .value (.enum n%"unused") σ 1

/-- It cleans up at once. -/
def cleansAtOnce : Job := fun r σ => .call n%"Clean" [.obj r] σ 1

/-- A host gives away only what it was given, or what is new, when it does so for a job. -/
theorem host_keeps {job : Job} (hj : ∀ (G : Reach M) r σ, G.Good σ → G.Has σ r → G.HostAnswers (H := host job) σ (job r σ)) : Reach.HostKeeps (host job) := by
  intro G a args k σ h hσ ha _
  have keeps (τ : M.Store) (s : (host job).State) : G.In τ s := nofun
  have word (τ : M.Store) (e : Name) : G.In τ (.enum e : Value M) := by rw [Reach.in_enum]; trivial
  have new := Reach.alloc_goes (G := G) (k := n%"List") (fs := []) hσ (by rw [Reach.in_nil]; trivial)
  have newList : G.In (M.alloc σ n%"List" []).2 (.list (M.alloc σ n%"List" []).1 : Value M) := by rw [Reach.in_listRef]; exact new.2
  show G.HostAnswers σ ((host _).op a args k σ h)
  unfold host
  simp only
  split
  · exact ⟨⟨hσ, .refl σ⟩, word _ _, keeps _ _⟩
  · exact ⟨⟨hσ, .refl σ⟩, word _ _, keeps _ _⟩
  · exact ⟨new.1, newList, keeps _ _⟩
  · rw [Reach.in_cons, Reach.in_listRef] at ha
    intro all v τ s hx
    cases all with
    | true => cases hx; exact ⟨⟨hσ, .refl σ⟩, by rw [Reach.in_listRef]; exact ha.1, keeps _ _⟩
    | false => cases hx; exact ⟨new.1, newList, keeps _ _⟩
  · rw [Reach.in_cons, Reach.in_obj] at ha; exact hj G _ σ hσ ha.1
  · trivial

/-- A host answers a request with an algorithm only when it does so for a job. -/
theorem host_schedules {job : Job} (hj : ∀ r σ b vs τ s, job r σ ≠ .call b vs τ s) : SchedulesItself (host job) := by
  intro args k σ h b vs τ s he
  unfold host at he
  simp only at he
  split at he <;> first | exact hj _ _ _ _ _ _ he | cases he

theorem notes_schedules : SchedulesItself (host notes) := host_schedules fun _ _ _ _ _ _ h => by cases h

theorem notes_keeps : Reach.HostKeeps (host notes) := host_keeps fun _ _ σ hσ _ => ⟨⟨hσ, .refl σ⟩, by rw [Reach.in_enum]; trivial, nofun⟩

theorem cleansAtOnce_keeps : Reach.HostKeeps (host cleansAtOnce) := host_keeps fun _ _ σ hσ hr => ⟨⟨hσ, .refl σ⟩, by rw [Reach.in_cons, Reach.in_obj, Reach.in_nil]; exact ⟨hr, trivial⟩, nofun⟩

/-! ## A run -/

section
variable {job : Job}

/-- The first configuration of a run that `is` says yes to. -/
def moment (P : Machine.Program) (H : HostOps M) (is : Config M H → Bool) : Nat → Config M H → List H.Choice → Option (Config M H)
  | 0, _, _ => none
  | n + 1, c, cs => match is c with
    | true => some c
    | false => match step P H c, cs with
      | .next c', _ => moment P H is n c' cs
      | .needs _ k, x :: cs => (k x).bind fun c' => moment P H is n c' cs
      | _, _ => none

/-- The run of `program` up to where the first collection is about to take what the host chose, when everything is chosen. -/
def first (after : List Notation.Step) (job : Job) : Option (Config M (host job)) := match start (program after) (host job) n%"Main" [] (0 : Nat) with
  | .error _ => none
  | .ok c => moment (program after) (host job) (moment? · |>.isSome) 1000 c [true]

theorem moment_reaches {P : Machine.Program} {H : HostOps M} {is : Config M H → Bool} : ∀ {n : Nat} {c d : Config M H} {cs : List H.Choice}, moment P H is n c cs = some d → ∃ cs, Reaches P H c cs d
  | 0, _, _, _, h => by cases h
  | n + 1, c, d, cs, h => by
    unfold moment at h
    split at h
    · cases h; exact ⟨[], .refl⟩
    · split at h
      · next hs => obtain ⟨cs, hr⟩ := moment_reaches h; exact ⟨_, .step (x := none) (step_spec.2 (.inl ⟨hs, rfl⟩)) hr⟩
      · next hs =>
        obtain ⟨c', hk, h⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl := needs_config hs
        obtain ⟨cs, hr⟩ := moment_reaches h
        exact ⟨_, .step (x := some _) (step_spec.2 (.inr ⟨_, _, hs, rfl, hk⟩)) hr⟩
      · cases h

/-- It comes there from where the run starts. -/
theorem first_reaches {after : List Notation.Step} {d : Config M (host job)} (h : first after job = some d) : ∃ c₀, AtRest c₀ ∧ ∃ cs, Reaches (program after) (host job) c₀ cs d := by
  unfold first at h
  split at h
  · cases h
  · next hs => exact ⟨_, start_atRest (exact_cells _ _) (answers_add _ _) hs, moment_reaches h⟩

/-- What was chosen there. -/
def chosen (c : Config M (host job)) : List Ref := match moment? c with
  | some m => Val.refsOfList (M.elems c.store m.chosen)
  | none => []

/-- Whether the run returns *undefined* from there. -/
def givesNothing (after : List Notation.Step) (c : Config M (host job)) : Bool := match run 1000 (program after) (host job) c [] with
  | .done .undefined _ _ => true
  | _ => false

/-- Whether it returns an object that was chosen. -/
def givesChosen (after : List Notation.Step) (c : Config M (host job)) : Bool := match run 1000 (program after) (host job) c [] with
  | .done (.obj o) _ _ => (chosen c).contains o
  | _ => false

/-- Whether the configuration, and each object that was chosen, is as `gone_in` asks. -/
def isGood (c : Config M (host job)) : Bool := isReady c && (chosen c).all (isOut c)

/-- Whether a run that always takes everything comes to an activation with something that was out of reach in `c`. -/
def readsLost (after : List Notation.Step) (c : Config M (host job)) : Nat → Config M (host job) → Bool
  | 0, _ => false
  | n + 1, d => (afterwards.stillIn d.frames).any (isOut c) || match step (program after) (host job) d with
    | .next d' => readsLost after c n d'
    | .needs _ k => match k true with
      | some d' => readsLost after c n d'
      | none => false
    | _ => false

/-- What `readsLost` says of the configurations after the collection. -/
def losesSomething (after : List Notation.Step) (c : Config M (host job)) : Bool := match step (program after) (host job) c with
  | .next c' => readsLost after c 1000 c'
  | _ => false

end

/-- spec 013 FR5: there is a run with all that the theorem asks of a configuration. One object is chosen in it, and the WeakRef gives *undefined* then. -/
theorem covers_a_run : (first asks notes).map (fun c => (isGood c, (chosen c).length, givesNothing asks c, losesSomething asks c)) = some (true, 1, true, false) := by decide +kernel

/-- The program keeps to what a step needs. -/
theorem program_keeps : Keeps (program asks) ∧ haveCollector (program asks).defs = true := by
  have h : haveCollector (program asks).defs = true := by decide +kernel
  exact ⟨keeps_of h (fetch_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel), h⟩

/-- With a host that only notes that there is something to clean up, it collects atomically. -/
theorem collects_atomically : CollectsAtomically (program asks) (host notes) :=
  atomic_of (exact_cells _ _) (answers_add _ _) program_keeps.1 (quiet_of (ids := [enqueues]) (by decide +kernel)) notes_keeps (stays_of notes_schedules)

/-- spec 013 FR5: so what is chosen in that run is gone for good, with nothing left that is assumed. -/
theorem gone_in_a_run : ∃ c, first asks notes = some c ∧ chosen c ≠ [] ∧
    ∀ o ∈ chosen c, ∀ x c', Step (program asks) (host notes) c x c' → ∀ cs d, Reaches (program asks) (host notes) c' cs d → IsGone o c' d := by
  obtain ⟨c, hc, covered⟩ := Option.map_eq_some_iff.1 covers_a_run
  simp only [Prod.mk.injEq] at covered
  obtain ⟨good, one, _⟩ := covered
  refine ⟨c, hc, fun h => ?_, fun o ho x c' h cs d run => ?_⟩
  · rw [h] at one; cases one
  · unfold isGood at good
    rw [Bool.and_eq_true, List.all_eq_true] at good
    obtain ⟨m, hm, collectable⟩ := ready_spec (exact_cells _ _) good.1
    have out := out_spec (exact_cells _ _) hm (good.2 o ho)
    obtain ⟨c₀, rest, cs₀, before⟩ := first_reaches hc
    exact gone_in program_keeps.1 program_keeps.2 (by decide +kernel) notes_keeps collects_atomically rest before (moment_spec hm) collectable h run out.1 out.2.1 out.2.2

/-! ## What is refused -/

/-- spec 005 FR13, spec 013 FR5: a program that reads the token gets the object again that was taken. `Keeps` refuses it, and holds of the program without that step. -/
theorem refuses_a_program_that_reads_the_token : (first readsToken notes).map (givesChosen readsToken) = some true ∧
    Everywhere.all (inAlg (text readsToken) (eachLine Instr.isFine)) (text readsToken).algs = false ∧ Everywhere.all (inAlg (text asks) (eachLine Instr.isFine)) (text asks).algs = true := by decide +kernel

/-- spec 005 FR13, spec 013 FR5: a host that cleans up at once, as §9.9.3 and §9.9.4.1 do not allow it. y is garbage then, and the next collection begins at the activation of the first one, which still has
x. So it finds the registry that only x leads to, and asks for a job for it, though it was out of reach. The host gives away only what it was given (`cleansAtOnce_keeps`), and the configuration is as it
has to be: only `CollectsAtomically` refuses this. -/
theorem refuses_a_collection_within_another : (first asks cleansAtOnce).map (fun c => (isGood c, losesSomething asks c)) = some (true, true) ∧ ¬CollectsAtomically (program asks) (host cleansAtOnce) := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have found : (match start (program asks) (host cleansAtOnce) n%"Main" [] (0 : Nat) with
    | .ok c => isDisturbed (program asks) (host cleansAtOnce) 1000 c [true, true]
    | .error _ => false) = true := by decide +kernel
  split at found
  · next hs =>
    obtain ⟨_, _, run, hn⟩ := disturbed_spec found
    exact hn (h (start_atRest (exact_cells _ _) (answers_add _ _) hs) run)
  · cases found

/-- A store with one object that nobody has. -/
def lonely : M.Store := (M.alloc M.empty n%"Object" []).2

/-- What somebody gets to in it who has nothing. -/
abbrev nobody : Reach M := .from (exact_cells _ _) (answers_add _ _) (fun _ => False) lonely

theorem good_lonely : nobody.Good lonely := ⟨.refl nofun, fun _ _ hr => (hr.elim id fun h => h.1 h.2).elim, fun _ hr => (hr.elim id fun h => h.1 h.2).elim, fun _ _ _ _ _ => .inr trivial⟩

/-- A host that gives the first object of the store to whoever asks. -/
def finder : HostOps M := { State := Unit, Choice := Empty, op := fun _ _ _ σ _ => .value (.obj 0) σ () }

/-- A host that changes an object which it didn't get. -/
def meddler : HostOps M := { State := Unit, Choice := Empty, op := fun _ _ _ σ _ => .value .undefined (M.setField σ 0 n%"Extensible" (.bool false)) () }

instance : Holds finder.State := ⟨fun _ => []⟩
instance : Holds meddler.State := ⟨fun _ => []⟩

/-- spec 005 FR13, spec 013 FR5: `HostKeeps` refuses both. -/
theorem refuses_hosts : ¬Reach.HostKeeps finder ∧ ¬Reach.HostKeeps meddler := by
  constructor
  · intro h
    have := (h nobody 0 [] 0 lonely () good_lonely nofun nofun).2.1 0 (.head _)
    exact this.elim id fun h => h.1 h.2
  · intro h
    have := (h nobody 0 [] 0 lonely () good_lonely nofun nofun).1.1.1.others 0 (has_alloc (exact_cells _ _) M.empty n%"Object" []).2 nofun
    exact absurd (congrArg (fun c => c.map fun c => c.fields.length) this) (by decide)

/-- spec 005 FR13, spec 013 FR5: a store in which another agent's Waiter Record can be got to, with a promise that nobody looks at here. Without that Record the store is one that can be collected. -/
theorem refuses_a_record_of_another_agent :
    isCollectable (M := GarbageTest.M) n%"first" GarbageTest.store GarbageTest.used [.obj 4] 0 = false ∧
    isCollectable (M := GarbageTest.M) n%"first" (GarbageTest.M.setElems GarbageTest.store 22 [.record 23]) GarbageTest.used [.obj 4] 0 = true := by decide +kernel

end EcmaEngine.CollectionTest
