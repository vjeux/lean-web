import Ecma.Machine.NotLive
import Ecma.Machine.Addresses.Computed

/-!
# What `not_live` asks for, computed

`look?` and `isStartable` say of a configuration whether it is as `not_live` needs it (spec 013 FR5), `takenIn` has the values that a collection takes, and `watches` looks for an execution that observes one
of them. So a test can ask a run that is there.
-/

namespace Ecma.Machine.Liveness

open Ecma.Notation Ecma.Machine.Addresses Ecma.Machine.Garbage

variable {M : Model} {σ : M.Store} {home : Name} {roots : List Ref} {chosen : List (Value M)} {H : HostOps M} {P : Program}

/-! ## The configuration -/

/-- What `AboutToLook` names. -/
structure Look (M : Model) where
  locals : Locals M
  dst : Nat
  below : List (Frame M.toSorts)
  home : Name
  held : Ref

/-- The moment at which a collection looks for garbage, if that is the next step of a configuration. -/
def look? [Holds H.State] (c : Config M H) : Option (Look M) := match c.frames with
  | .alg a 3 L dst :: below => match Nat.beq a collector, local? L 1, M.field c.store c.agent n%"Signifier" with
    | true, .list held, .enum home =>
      match Nat.blt held (next c.store) && (List.range L.size).all (fun i => Nat.blt i 5 || noRefs (local? L i)) && (Holds.refs c.host).all fun r => (Val.refsOfList (M.elems c.store held)).contains r with
      | true => some ⟨L, dst, below, home, held⟩
      | false => none
    | _, _, _ => none
  | _ => none

theorem look_spec [Holds H.State] {c : Config M H} {l : Look M} (h : look? c = some l) : AboutToLook c l.locals l.dst l.below l.home l.held := by
  unfold look? at h
  split at h
  · next a L dst below hf =>
    split at h
    · next held home ha h₁ hh =>
      split at h
      · next hb =>
        cases h
        obtain rfl := Nat.eq_of_beq_eq_true ha
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, noRefs_iff] at hb
        refine ⟨hf, h₁, Nat.le_of_ble_eq_true hb.1.1, fun i hi => ?_, hh, fun r hr => Val.mem_refsOfList.1 (List.contains_iff_mem.1 (hb.2 r hr))⟩
        by_cases hl : i < L.size
        · exact (hb.1.2 i hl).resolve_left fun hlt => absurd (Nat.le_of_ble_eq_true hlt) (Nat.not_lt.2 hi)
        · rw [local_beyond (Nat.not_lt.1 hl)]; rfl
      · cases h
    · cases h
  · cases h

/-- All addresses in a cell. -/
def allAt (σ : M.Store) (r : Ref) : List Ref := (M.fields σ r).flatMap (·.2.refs) ++ (M.elems σ r).flatMap Val.refs ++ (M.props σ r).flatMap (fun q => q.1.val.refs ++ q.2.refs) ++
  (M.bindings σ r).flatMap (·.2.refs) ++ (M.suspended σ r).flatMap Frame.refs

/-- Whether a cell is there and holds nothing weakly. -/
def isBare (σ : M.Store) (r : Ref) : Bool := Nat.blt r (next σ) && (M.fields σ r).all fun p => !isAside p.1

def isStartable (σ : M.Store) (agent : Ref) (roots : List Ref) : Bool :=
  roots.all (Nat.blt · (next σ)) && isBare σ agent && (List.range (next σ)).all fun r => (allAt σ r).all (Nat.blt · (next σ)) &&
    (entriesOf σ r).all (fun p => (List.range (next σ)).all fun s => (held σ s).all fun v => !v.refs.contains p) &&
    match M.field σ r n%"Intrinsics" with
    | .record is => isBare σ is
    | _ => true

theorem isBare_spec {r : Ref} (h : isBare σ r = true) : Has σ r ∧ ∀ f v, (f, v) ∈ M.fields σ r → isAside f = false := by
  simp only [isBare, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, fun f v hm => by simpa using h.2 _ hm⟩

/-- spec 013 FR5: what is computed is so. -/
theorem startable_of (hM : CellLaws M) {agent : Ref} (h : isStartable σ agent roots = true) : Startable σ agent roots := by
  simp only [isStartable, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hr, ha⟩, hs⟩ := h
  have cell {r : Ref} (hn : ¬Has σ r) : M.kind σ r = none := Classical.byContradiction fun hk => hn (hM.below fun hc => hk (Option.map_eq_none_iff.1 hc))
  have holds {r : Ref} {v : Value M} (hv : v ∈ held σ r) : Has σ r := Classical.byContradiction fun hn => by
    have := isHolder_of_held hv
    unfold isHolder at this
    rw [show M.fields σ r = [] from congrArg Contents.fields (M.laws.contents_none σ r (cell hn))] at this
    cases this
  have field {r : Ref} {f : Name} (hf : M.field σ r f ≠ .absent) : Has σ r := Classical.byContradiction fun hn => hf (field_of_none (congrArg Contents.fields (M.laws.contents_none σ r (cell hn))))
  refine ⟨fun r t ht => ?_, fun r h => Nat.le_of_ble_eq_true (hr r h), fun m p hp r v hv hm => ?_, fun r h => ?_⟩
  · by_cases hh : Has σ r
    · refine Nat.le_of_ble_eq_true ((hs r hh).1.1 t ?_)
      simp only [allAt, List.mem_append, List.mem_flatMap]
      rcases ht with ht | ht | ht | ht | ht
      · exact .inl (.inl (.inl (.inl ht)))
      · exact .inl (.inl (.inl (.inr ht)))
      · obtain ⟨q, hq, ht⟩ := ht; exact .inl (.inl (.inr ⟨q, hq, ht⟩))
      · exact .inl (.inr ht)
      · exact .inr ht
    · have hk := cell hh
      rcases ht with ⟨v, hv, _⟩ | ⟨v, hv, _⟩ | ⟨v, hv, _⟩ | ⟨v, hv, _⟩ | ⟨v, hv, _⟩
      · rw [show M.fields σ r = [] from congrArg Contents.fields (M.laws.contents_none σ r hk)] at hv; cases hv
      · rw [show M.elems σ r = [] from congrArg Contents.elems (M.laws.contents_none σ r hk)] at hv; cases hv
      · have := hM.keys σ r
        rw [show M.propKeys σ r = [] from congrArg Contents.propKeys (M.laws.contents_none σ r hk)] at this
        rw [List.map_eq_nil_iff.1 this.symm] at hv; cases hv
      · rw [hM.bindings_none σ r hk] at hv; cases hv
      · rw [show M.suspended σ r = [] from congrArg Contents.suspended (M.laws.contents_none σ r hk)] at hv; cases hv
  · have hh : Has σ m := field (f := n%"WeakMapData") fun e => by unfold entriesOf at hp; rw [e] at hp; cases hp
    have := (hs m hh).1.2 p hp r (holds hv) v hv
    rw [List.contains_iff_mem.2 hm] at this; cases this
  · rcases h with rfl | ⟨m, hm⟩
    · exact isBare_spec ha
    · have := (hs m (field (f := n%"Intrinsics") (by rw [hm]; exact nofun))).2
      rw [hm] at this
      exact isBare_spec this

/-! ## What is taken -/

def takenIn (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : List (Value M) := match together home σ roots chosen with
  | some t => (t.holders.flatMap (held σ)).filter t.isTaken
  | none => []

theorem takenIn_iff {t : Taking M} (ht : together home σ roots chosen = some t) {v : Value M} : v ∈ takenIn home σ roots chosen ↔ Taken home σ roots chosen v := by
  rw [taken_iff ht]
  unfold takenIn
  simp only [ht, List.mem_filter, List.mem_flatMap]

/-- Whether an object or a Symbol is one of these. -/
def isOneOf (l : List (Value M)) : Value M → Bool
  | .obj r => l.any fun | .obj s => Nat.beq s r | _ => false
  | .sym r => l.any fun | .sym s => Nat.beq s r | _ => false
  | _ => false

theorem isOneOf_iff {l : List (Value M)} (hl : ∀ v ∈ l, isTarget v = true) {v : Value M} : isOneOf l v = true ↔ v ∈ l := by
  constructor
  · intro h
    unfold isOneOf at h
    split at h
    · obtain ⟨w, hw, h⟩ := List.any_eq_true.1 h
      split at h
      · rw [Nat.eq_of_beq_eq_true h] at hw; exact hw
      · cases h
    · obtain ⟨w, hw, h⟩ := List.any_eq_true.1 h
      split at h
      · rw [Nat.eq_of_beq_eq_true h] at hw; exact hw
      · cases h
    · cases h
  · intro h
    have ht := hl v h
    cases v with
    | obj r => exact List.any_eq_true.2 ⟨_, h, Nat.beq_refl r⟩
    | sym r => exact List.any_eq_true.2 ⟨_, h, Nat.beq_refl r⟩
    | _ => cases ht

theorem takenIn_targets : ∀ v ∈ takenIn home σ roots chosen, isTarget v = true := fun v hv => by
  unfold takenIn at hv
  split at hv
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.1 (List.mem_filter.1 hv).1; exact isTarget_of_held hr
  · cases hv

/-- The set of them is the one that `isOneOf` computes. -/
theorem taken_eq {t : Taking M} (ht : together home σ roots chosen = some t) : Taken home σ roots chosen = fun v => isOneOf (takenIn home σ roots chosen) v = true := funext fun _ => propext ((takenIn_iff ht).symm.trans (isOneOf_iff takenIn_targets).symm)

/-- Whether an address is out of reach before a collection (`OutOfReach`). -/
def isOutOfReach (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) (r : Ref) : Bool :=
  match staying home σ roots fun v => !(Marks.addAll (Val.refsOfList chosen) (.new σ)).hasAny v with
  | some F => !(F.marks.has r || (List.range (next σ)).any fun m => F.marks.has m && (entriesOf σ m).contains r && (M.field σ r n%"Key").refs.all F.marks.has)
  | none => false

theorem isOutOfReach_iff (hM : CellLaws M) {t : Taking M} (ht : together home σ roots chosen = some t) {r : Ref} : isOutOfReach home σ roots chosen r = true ↔ OutOfReach home σ roots chosen r := by
  unfold together at ht
  unfold isOutOfReach OutOfReach Begins
  cases hF : staying home σ roots fun v => !(Marks.addAll (Val.refsOfList chosen) (.new σ)).hasAny v with
  | none => simp only [hF] at ht; cases ht
  | some F =>
    have same (r : Ref) : F.marks.has r = true ↔ Staying home σ roots (NotChosen chosen) r := (staying_iff hF r).trans
      ⟨fun h => h.mono fun _ _ _ hy => notAsked_iff.1 hy, fun h => h.mono fun _ _ _ hy => notAsked_iff.2 hy⟩
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, same, and_assoc]
    refine not_congr (or_congr_right ⟨fun ⟨m, _, h⟩ => ⟨m, h⟩, fun ⟨m, hm, hr, hk⟩ => ⟨m, ?_, hm, hr, hk⟩⟩)
    -- where nothing is, there is no entry
    refine hM.below fun hc => ?_
    have hk : M.kind σ m = none := by
      cases hk : M.kind σ m with
      | none => rfl
      | some k => unfold cellAt at hc; rw [hk] at hc; cases hc
    unfold entriesOf at hr
    rw [(Addresses.nothing_there (home := home) hk).2.2.2] at hr
    cases hr

/-! ## An execution -/

def asksFor (P : Program) (omits : Ref → Bool) (c : Config M H) : Bool := match nextCall P c with
  | some (a, [v]) => Nat.beq a n%"HostEnqueueFinalizationRegistryCleanupJob" && v.refs.any omits
  | _ => false

theorem asksFor_iff {omits : Ref → Bool} {c : Config M H} : asksFor P omits c = true ↔ AsksFor P (omits · = true) c := by
  unfold asksFor AsksFor Asks
  constructor
  · intro h
    split at h
    · next a v he =>
      rw [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨r, hr, ho⟩ := h.2
      exact ⟨r, ⟨v, by rw [he, Nat.eq_of_beq_eq_true h.1], hr⟩, ho⟩
    · cases h
  · rintro ⟨r, ⟨v, he, hr⟩, ho⟩
    rw [he]; simp only [Nat.beq_refl, Bool.true_and]; exact List.any_eq_true.2 ⟨r, hr, ho⟩

/-- What comes after a configuration with this choice, or without one, in an execution that is oblivious to what `isIn` says yes to and leaves out the callbacks that `omits` names. -/
def later (P : Program) (H : HostOps M) (isIn : Value M → Bool) (omits : Ref → Bool) (c : Config M H) (x : Option H.Choice) : Option (Config M H) := match asksFor P omits c, x, c.frames with
  | true, none, .alg a pc L dst :: fs => match fetch P a pc with
    | some ⟨_, .call d _ args⟩ => match evalArgs (env P c fs) L args c.store with
      | .ok _ σ => some { tick c with frames := .alg a (pc + 1) (setLocal L d (.enum n%"unused")) dst :: fs, store := σ }
      | .fail _ _ => none
    | _ => none
  | true, _, _ => none
  | false, x, _ => after P H isIn c x

/-- §9.9.2: `later` is a step of such an execution. -/
theorem later_spec {isIn : Value M → Bool} {omits : Ref → Bool} {c c' : Config M H} {x : Option H.Choice} (h : later P H isIn omits c x = some c') : FutureStep P H (isIn · = true) (omits · = true) c x c' := by
  unfold later at h
  split at h
  · next hn hf =>
    have asks := asksFor_iff.1 hn
    split at h
    · next hl =>
      split at h
      · next he =>
        cases h
        obtain ⟨_, ⟨_, hn', _⟩, _⟩ := asks
        unfold nextCall at hn'
        rw [hf] at hn'
        simp only [hl] at hn'
        split at hn'
        · next hi =>
          cases hi
          split at hn' <;> cases hn'
          exact .unasked ⟨hf, hl⟩ he (asksFor_iff.1 hn)
        · cases hn'
      · cases h
    · cases h
  · cases h
  · next hn => exact .other (after_spec.1 h) fun ha => by rw [asksFor_iff.2 ha] at hn; cases hn

/-- Whether an activation has one of these values in a local that `unseen` does not name. -/
def observed (unseen : AlgId → Nat → Nat → Bool) (l : List (Value M)) (c : Config M H) : Bool := c.frames.any fun
  | .alg a pc L _ => (List.range L.size).any fun i => !unseen a pc i && (local? L i).refs.any fun o => l.any fun v => v.refs.contains o
  | .resumed _ _ => false

theorem observed_spec {l : List (Value M)} (hl : ∀ v ∈ l, isTarget v = true) {c : Config M H} (h : observed isUnseen l c = true) : Observes (isOneOf l · = true) c := by
  obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
  split at h
  · next a pc L d =>
    obtain ⟨i, _, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
    obtain ⟨hi, o, ho, v, hv, hm⟩ := h
    exact ⟨a, pc, L, d, hf, i, hi, o, ho, v, (isOneOf_iff hl).2 hv, List.contains_iff_mem.1 hm⟩
  · cases h

/-- Whether such an execution, with these choices, comes within `n` steps to a configuration that `sees` says yes to. -/
def watches (P : Program) (H : HostOps M) (isIn : Value M → Bool) (omits : Ref → Bool) (sees : Config M H → Bool) : Nat → Config M H → List H.Choice → Bool
  | 0, _, _ => false
  | n + 1, c, cs => sees c || match later P H isIn omits c none, cs with
    | some c', _ => watches P H isIn omits sees n c' cs
    | none, x :: cs => match later P H isIn omits c (some x) with
      | some c' => watches P H isIn omits sees n c' cs
      | none => false
    | none, [] => false

theorem watches_spec {isIn : Value M → Bool} {omits : Ref → Bool} {sees : Config M H → Bool} : ∀ {n : Nat} {c : Config M H} {cs : List H.Choice}, watches P H isIn omits sees n c cs = true →
    ∃ d, FutureReaches P H (isIn · = true) (omits · = true) c d ∧ sees d = true
  | 0, _, _, h => by cases h
  | n + 1, c, cs, h => by
    unfold watches at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨c, .refl, h⟩
    · split at h
      · next hs => obtain ⟨d, run, hd⟩ := watches_spec h; exact ⟨d, .step (later_spec hs) run, hd⟩
      · split at h
        · next hs => obtain ⟨d, run, hd⟩ := watches_spec h; exact ⟨d, .step (later_spec hs) run, hd⟩
        · cases h
      · cases h

/-- spec 013 FR5: an execution that observes one of these values makes the set of them live. -/
theorem live_of {l : List (Value M)} (hl : ∀ v ∈ l, isTarget v = true) {omits : Ref → Bool} {n : Nat} {c : Config M H} {cs : List H.Choice} (h : watches P H (isOneOf l) omits (observed isUnseen l) n c cs = true)
    (agents : List Ref) : Live P H agents (omits · = true) (isOneOf l · = true) c := by
  obtain ⟨d, run, hd⟩ := watches_spec h
  exact .inr ⟨d, run, observed_spec hl hd⟩

end Ecma.Machine.Liveness
