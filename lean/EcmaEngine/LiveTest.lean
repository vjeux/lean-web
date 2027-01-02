import Ecma.Machine.LiveComputed
import EcmaEngine.CollectionTest
import EcmaEngine.LiveCorrect

/-!
# Tests of what is live

One run with all that `not_live_in` asks for, in which the two readings of §9.9.2 differ: by its letter what is taken is live, and with the callbacks of registries that are out of reach left out it is not.
And what is refused: a host that keeps the garbage that it is shown, and a program that reads the target of a WeakRef without WeakRefDeref.
-/

namespace EcmaEngine.LiveTest

open Ecma Ecma.Notation Ecma.Machine Ecma.Machine.Addresses Ecma.Machine.Liveness Ecma.Machine.Garbage EcmaEngine.Test EcmaEngine.CollectionKeeps EcmaEngine.LiveCorrect EcmaEngine.Lines
open EcmaEngine.CollectionTest (M perform holder textOf moment moment_reaches)

/-! ## A program -/

/-- Makes an object y, and a registry x in which y is registered with x itself as the held value. A WeakSet has x, and a WeakRef that is returned. -/
def fill : Alg := alg n%"Fill" [n%"set"] ([.let_ 1 n%"y" (.prim .newObject [.list []])] ++ holder n%"x" n%"Cells" 2 ++ [
  perform 4 n%"%FinalizationRegistry.prototype.register%" (var n%"x") [var n%"y", var n%"x"],
  perform 5 n%"%WeakSet.prototype.add%" (var n%"set") [var n%"x"],
  .return_ 6 (.record n%"WeakRef" [n%"WeakRefTarget"] [var n%"x"])])

/-- The job of a registry: it reads what is held for the first cell. -/
def job : Alg := alg n%"Job" [n%"registry"] [
  .let_ 1 n%"held" (.field (.index (.field (var n%"registry") n%"Cells") (num 0)) n%"HeldValue"),
  .return_ 2 (.lit (.enum n%"unused"))]

def collects (p : StepPath) : Notation.Step := .perform p (.call n%"#collectGarbage" [.lit (.bool true)])

/-- Collects garbage, asks the WeakSet for another object, collects again, runs a job, and then has a value in a local. -/
def main (last : Expr) : Alg := alg n%"Main" [] (holder n%"set" n%"WeakSetData" 1 ++ [
  .let_ 3 n%"weakRef" (.call n%"Fill" [var n%"set"]),
  collects 4,
  .let_ 5 n%"z" (.prim .newObject [.list []]),
  perform 6 n%"%WeakSet.prototype.has%" (var n%"set") [var n%"z"],
  collects 7,
  .perform 8 (.call n%"HostTakeJob" []),
  .let_ 9 n%"last" last,
  .return_ 10 (.lit .undefined)])

def textWith (last : Expr) : Notation.Program := textOf [Ecma.Gen.Es2026.«%WeakSet.prototype.has%», { id := n%"HostTakeJob", clause := n%"test", body := .hostDefined }, fill, job, main last]

def program : Machine.Program := lower (textWith (.lit .undefined)) PrimTest.parser

/-- The same program, but what it has at the end is the target of the WeakRef, read without WeakRefDeref. -/
def reads : Machine.Program := lower (textWith (.field (var n%"weakRef") n%"WeakRefTarget")) PrimTest.parser

/-! ## Two hosts -/

/-- A host that remembers the registries with a job, and calls a job for the first one when it is asked for one. It takes the objects that a choice names. When it `hoards`, it also remembers the garbage that it
is shown. -/
def host (hoards : Bool) : HostOps M where
  State := List Ref
  Choice := List Ref
  op := fun alg args _ σ s => match args with
    | [] => match Nat.beq alg n%"HostTakeJob", s with
      | true, r :: s => .call n%"Job" [.obj r] σ s
      | _, _ => .value (.enum n%"unused") σ s
    | [.bool false] => .value (.enum n%"empty") σ s
    | [.bool true] => .value (.list (M.alloc σ n%"List" []).1) (M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 (s.map .obj)) s
    | [.list g] => .choose fun take => some (.list (M.alloc σ n%"List" []).1, M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 ((M.elems σ g).filter fun v => v.refs.any take.contains),
        match hoards with | true => (Val.refsOfList (M.elems σ g)).reverse ++ s | false => s)
    | [.obj r] => match Nat.beq alg enqueues with
      | true => .value (.enum n%"unused") σ (s ++ [r])
      | false => .stop (.unsupported alg)
    | _ => .stop (.unsupported alg)

instance (hoards : Bool) : Holds (host hoards).State := ⟨id⟩

/-- Both give away and keep only what they were given. -/
theorem host_keeps (hoards : Bool) : Reach.HostKeeps (host hoards) := by
  intro G a args k σ s hσ ha hs
  have word (τ : M.Store) (e : Name) : G.In τ (.enum e : Value M) := by rw [Reach.in_enum]; trivial
  change List Ref at s
  have hs : ∀ r ∈ s, G.Has σ r := hs
  have new := Reach.alloc_goes (G := G) (k := n%"List") (fs := []) hσ (by rw [Reach.in_nil]; trivial)
  have list {vs : List (Value M)} (hv : G.In σ vs) : G.Goes σ (M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 vs) ∧ G.In (M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 vs) (.list (M.alloc σ n%"List" []).1 : Value M) := by
    have h := Reach.setElems_goes (vs := vs) new.1.1 new.2 (new.1.2.in hv)
    exact ⟨⟨h.1, new.1.2.trans h.2⟩, by rw [Reach.in_listRef]; exact h.2.has new.2⟩
  show G.HostAnswers σ ((host hoards).op a args k σ s)
  unfold host
  simp only
  split
  · split
    · exact ⟨⟨hσ, .refl σ⟩, by rw [Reach.in_cons, Reach.in_obj, Reach.in_nil]; exact ⟨hs _ (.head _), trivial⟩, fun r hr => hs r (.tail _ hr)⟩
    · exact ⟨⟨hσ, .refl σ⟩, word _ _, hs⟩
  · exact ⟨⟨hσ, .refl σ⟩, word _ _, hs⟩
  · have h := list (vs := s.map .obj) (by rw [Reach.in_map]; exact fun r hr => by rw [Reach.in_obj]; exact hs r hr)
    exact ⟨h.1, h.2, fun r hr => h.1.2.has (hs r hr)⟩
  · next g =>
    rw [Reach.in_cons, Reach.in_listRef] at ha
    intro take v τ s' hx
    cases hx
    have he := Reach.elems_in hσ ha.1
    have h := list (vs := (M.elems σ g).filter fun v => v.refs.any take.contains) (Reach.in_filter he)
    refine ⟨h.1, h.2, fun r hr => h.1.2.has ?_⟩
    cases hoards with
    | false => exact hs r hr
    | true => exact (List.mem_append.1 hr).elim (fun hr => he r (mem_refs_vals.2 (List.mem_reverse.1 hr))) (hs r)
  · next r =>
    rw [Reach.in_cons, Reach.in_obj] at ha
    split
    · exact ⟨⟨hσ, .refl σ⟩, word _ _, fun t ht => (List.mem_append.1 ht).elim (hs t) fun ht => by rw [List.mem_singleton.1 ht]; exact ha.1⟩
    · trivial
  · trivial

theorem host_schedules (hoards : Bool) : SchedulesItself (host hoards) := by
  intro args k σ h b vs τ s he
  unfold host at he
  simp only at he
  split at he
  · split at he
    · next hn => exact absurd hn (by decide)
    · cases he
  all_goals first | (cases he; done) | (split at he <;> cases he)

/-- The one that hoards nothing keeps nothing of what it is shown to choose from. -/
theorem host_blind : ChoosesBlindly (host false) := by
  have cases_ {args : List (Value M)} {k : Nat} {σ : M.Store} {s : List Ref} : (∃ v τ, (host false).op n%"#garbageToTake" args k σ s = .value v τ s ∧ Leaks σ τ) ∨
      (∃ f, (host false).op n%"#garbageToTake" args k σ s = .choose f ∧ ∀ x v τ s', f x = some (v, τ, s') → Leaks σ τ ∧ s' = s) ∨ ∃ why, (host false).op n%"#garbageToTake" args k σ s = .stop why := by
    unfold host
    simp only
    split
    · exact .inl ⟨_, _, rfl, .refl (exact_cells _ _) σ⟩
    · exact .inl ⟨_, _, rfl, .refl (exact_cells _ _) σ⟩
    · exact .inl ⟨_, _, rfl, (leaks_list (exact_cells _ _) σ _ _).1⟩
    · exact .inr (.inl ⟨_, rfl, fun x v τ s' hx => by cases hx; exact ⟨(leaks_list (exact_cells _ _) σ _ _).1, rfl⟩⟩)
    · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl⟩)
  constructor
  · intro args k σ s v τ s' h
    rcases cases_ (args := args) (k := k) (σ := σ) (s := s) with ⟨_, _, e, hl⟩ | ⟨_, e, _⟩ | ⟨_, e⟩ <;> rw [e] at h <;> cases h
    exact ⟨hl, fun _ h => h⟩
  · intro args k σ s answer x v τ s' h hx
    rcases cases_ (args := args) (k := k) (σ := σ) (s := s) with ⟨_, _, e, _⟩ | ⟨_, e, hl⟩ | ⟨_, e⟩ <;> rw [e] at h <;> cases h
    obtain ⟨leaks, e⟩ := hl _ _ _ _ hx
    subst e
    exact ⟨leaks, fun _ h => h⟩
  · intro args k σ s a vs τ s' h
    rcases cases_ (args := args) (k := k) (σ := σ) (s := s) with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, e⟩ <;> rw [e] at h <;> cases h

/-! ## The run -/

/-- The configuration in which the first collection is about to look for garbage. -/
def firstOf (P : Machine.Program) (hoards : Bool) : Option (Config M (host hoards)) := match start P (host hoards) n%"Main" [] ([] : List Ref) with
  | .error _ => none
  | .ok c => moment P (host hoards) (look? · |>.isSome) 1000 c []

abbrev first (hoards : Bool) : Option (Config M (host hoards)) := firstOf program hoards

theorem first_reaches {hoards : Bool} {d : Config M (host hoards)} (h : first hoards = some d) : ∃ c₀, AtRest c₀ ∧ ∃ cs, Reaches program (host hoards) c₀ cs d := by
  unfold first firstOf at h
  split at h
  · cases h
  · next hs => exact ⟨_, start_atRest (exact_cells _ _) (answers_add _ _) hs, moment_reaches h⟩

/-- x is the only registry. -/
def isX (σ : M.Store) (r : Ref) : Bool := !(M.field σ r n%"Cells").refs.isEmpty

/-- x alone is chosen. -/
def chosen (σ : M.Store) : List (Value M) := ((List.range (next (M := M) σ)).filter (isX σ)).map .obj

/-- What is taken then. -/
def taken {hoards : Bool} (c : Config M (host hoards)) : List (Value M) := match look? c with
  | some l => takenIn l.home c.store (usedBy c l.below l.held) (chosen c.store)
  | none => []

/-- The registries that are out of reach then. -/
def isLost {hoards : Bool} (c : Config M (host hoards)) (r : Ref) : Bool := match look? c with
  | some l => isOutOfReach l.home c.store (usedBy c l.below l.held) (chosen c.store) r
  | none => false

/-- All the others, for a later collection. -/
def others (σ : M.Store) : List Ref := (List.range (next (M := M) σ)).filter (!isX σ ·)

/-- Whether the configuration is as `not_live_in` asks, and something is taken: x alone. -/
def isFit {hoards : Bool} (c : Config M (host hoards)) : Bool := match look? c with
  | some l => isCollectable l.home c.store (usedBy c l.below l.held) (chosen c.store) c.agent && isStartable c.store c.agent (usedBy c l.below l.held) &&
      (together l.home c.store (usedBy c l.below l.held) (chosen c.store)).isSome && !(taken c).isEmpty && (taken c).all fun v => v.refs.all (isX c.store)
  | none => false

/-- Whether an execution that is oblivious to what is taken, with these choices for its collections, comes to a configuration that has some of it in a local that `unseen` does not name. -/
def seesIn (P : Machine.Program) {hoards : Bool} (unseen : AlgId → Nat → Nat → Bool) (omits : Ref → Bool) (choices : List (List Ref)) (c : Config M (host hoards)) : Bool :=
  watches P (host hoards) (isOneOf (taken c)) omits (observed unseen (taken c)) 1000 c choices

abbrev sees {hoards : Bool} := seesIn program (hoards := hoards)

/-- Only the algorithm that collects has something which no program sees. -/
def onlyCollector (a : AlgId) (_ _ : Nat) : Bool := Nat.beq a collector

/-- Only what a search in a WeakSet has left is seen by no program. -/
def onlySearches (a : AlgId) (pc i : Nat) : Bool := !Nat.beq a collector && isUnseen a pc i

/-! ## Two readings -/

/-- spec 013 FR5: there is a run with all that the theorem asks of a configuration, in which x is taken. By the letter of §9.9.2 it is live: a collection may take y first and ask for the job of x, which has x
then. When the callbacks of registries that are out of reach are left out, this execution sees nothing of x. It would without one of the two exceptions that `isUnseen` makes, so both are needed. -/
theorem covers_a_run : (first false).map (fun c => (isFit c, sees isUnseen (fun _ => false) [[], others c.store] c, sees isUnseen (isLost c) [[], others c.store] c,
    sees onlyCollector (isLost c) [[], others c.store] c, sees onlySearches (isLost c) [[], others c.store] c)) = some (true, true, false, true, true) := by decide +kernel

/-- The program keeps to what both proofs ask of it. -/
theorem program_is_good : Keeps program ∧ Weakly program ∧ haveCollector program.defs = true := by
  have h : haveCollector program.defs = true := by decide +kernel
  have hi : program.intrinsics.all intrinsicIsPlain = true := by decide +kernel
  have good {a : AlgId} {d : Def} (hd : program.def? a = some d) : isGood (a, d) = true := def_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd
  exact ⟨keeps_of h (fun hf => (lines_of good hf).2) hi, weakly_of good hi (hosts_of (by decide +kernel)), h⟩

/-- Both hosts collect atomically. -/
theorem collects_atomically (hoards : Bool) : CollectsAtomically program (host hoards) :=
  atomic_of (exact_cells _ _) (answers_add _ _) program_is_good.1 (quiet_of (ids := [enqueues]) (by decide +kernel)) (host_keeps hoards) (stays_of (host_schedules hoards))

/-- What `isFit` says of a configuration. -/
theorem fit_spec {hoards : Bool} {c : Config M (host hoards)} (h : isFit c = true) : ∃ l, look? c = some l ∧ Ready c l.locals l.dst l.below l.home l.held (chosen c.store) [c.agent] ∧
    (Taken l.home c.store (usedBy c l.below l.held) (chosen c.store) = fun v => isOneOf (taken c) v = true) ∧ (OutOfReach l.home c.store (usedBy c l.below l.held) (chosen c.store) = fun r => isLost c r = true) ∧
    (∀ v ∈ taken c, isTarget v = true) ∧ ∃ v, Taken l.home c.store (usedBy c l.below l.held) (chosen c.store) v := by
  unfold isFit at h
  split at h
  · next l hl =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hc, hs⟩, ht⟩, hn⟩, _⟩ := h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
    have e : taken c = takenIn l.home c.store (usedBy c l.below l.held) (chosen c.store) := by unfold taken; rw [hl]
    have targets : ∀ v ∈ taken c, isTarget v = true := e ▸ takenIn_targets
    refine ⟨l, hl, ⟨look_spec hl, collectable_of (exact_cells _ _) hc, startable_of (exact_cells _ _) hs, fun a ha => .inl (List.mem_singleton.1 ha)⟩, by rw [e]; exact taken_eq ht, ?_, targets, ?_⟩
    · funext r
      unfold isLost; rw [hl]
      exact propext (isOutOfReach_iff (exact_cells _ _) ht).symm
    · rw [e] at hn
      cases hv : takenIn l.home c.store (usedBy c l.below l.held) (chosen c.store) with
      | nil => rw [hv] at hn; cases hn
      | cons v vs => exact ⟨v, (takenIn_iff ht).1 (by rw [hv]; exact .head _)⟩
  · cases h

/-- spec 013 FR5 (§9.9.2, §9.9.3): in that run, with nothing left that is assumed, what is taken is live by the letter of the text, and not when the callbacks of registries that are out of reach are left
out. -/
theorem the_readings_differ : ∃ c l, first false = some c ∧ look? c = some l ∧ (∃ v, Taken l.home c.store (usedBy c l.below l.held) (chosen c.store) v) ∧
    LiveByTheLetter program (host false) [c.agent] (Taken l.home c.store (usedBy c l.below l.held) (chosen c.store)) c ∧
    ¬Live program (host false) [c.agent] (OutOfReach l.home c.store (usedBy c l.below l.held) (chosen c.store)) (Taken l.home c.store (usedBy c l.below l.held) (chosen c.store)) c := by
  obtain ⟨c, hc, covered⟩ := Option.map_eq_some_iff.1 covers_a_run
  simp only [Prod.mk.injEq] at covered
  obtain ⟨l, hl, ready, e, _, targets, some_⟩ := fit_spec covered.1
  obtain ⟨c₀, rest, cs, run⟩ := first_reaches hc
  refine ⟨c, l, hc, hl, some_, ?_, (not_live_in program_is_good.1 program_is_good.2.1 (host_keeps false) host_blind (collects_atomically false) program_is_good.2.2 rest run ready).2⟩
  have live := live_of targets covered.2.1 [c.agent]
  rw [e]
  have none_ : (fun _ : Ref => false = true) = fun _ => False := funext fun _ => propext ⟨nofun, nofun⟩
  rw [none_] at live
  exact live

/-! ## What is refused -/

/-- spec 013 FR5: a host that keeps the garbage it is shown, for a job of its own. It gives away and keeps only what it was given, and collects atomically, and the configuration is as it has to be. But it can call
the job for x, which it leaves where it is, so what would be taken is live: only `ChoosesBlindly` refuses this. -/
theorem refuses_a_host_that_hoards : (∃ c l, first true = some c ∧ look? c = some l ∧ Ready c l.locals l.dst l.below l.home l.held (chosen c.store) [c.agent] ∧
    Live program (host true) [c.agent] (OutOfReach l.home c.store (usedBy c l.below l.held) (chosen c.store)) (Taken l.home c.store (usedBy c l.below l.held) (chosen c.store)) c) ∧
    ¬ChoosesBlindly (host true) := by
  have found : (first true).map (fun c => (isFit c, sees isUnseen (isLost c) [[], []] c)) = some (true, true) := by decide +kernel
  obtain ⟨c, hc, found⟩ := Option.map_eq_some_iff.1 found
  simp only [Prod.mk.injEq] at found
  obtain ⟨l, hl, ready, e, e', targets, _⟩ := fit_spec found.1
  have live : Live program (host true) [c.agent] (OutOfReach l.home c.store (usedBy c l.below l.held) (chosen c.store)) (Taken l.home c.store (usedBy c l.below l.held) (chosen c.store)) c := by
    rw [e, e']; exact live_of targets found.2 [c.agent]
  refine ⟨⟨c, l, hc, hl, ready, live⟩, fun hn => ?_⟩
  obtain ⟨c₀, rest, cs, run⟩ := first_reaches hc
  exact (not_live_in program_is_good.1 program_is_good.2.1 (host_keeps true) hn (collects_atomically true) program_is_good.2.2 rest run ready).2 live

/-- spec 013 FR5: a program that reads the target of a WeakRef itself. x is live then, for an execution in which WeakRefDeref does not give it can still have it from there. `isGood`, from which `Weakly`
follows, refuses this program, and accepts the other one. -/
theorem refuses_a_program_that_reads_a_target : (firstOf reads false).map (fun c => (isFit c, seesIn reads isUnseen (isLost c) [[], others c.store] c)) = some (true, true) ∧
    Everywhere.all (inAlg (textWith (.field (var n%"weakRef") n%"WeakRefTarget")) isGood) (textWith (.field (var n%"weakRef") n%"WeakRefTarget")).algs = false ∧
    Everywhere.all (inAlg (textWith (.lit .undefined)) isGood) (textWith (.lit .undefined)).algs = true := by decide +kernel

end EcmaEngine.LiveTest
