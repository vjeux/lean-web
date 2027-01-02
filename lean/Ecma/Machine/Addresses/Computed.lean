import Ecma.Machine.Addresses.Taken

/-!
# What `never_again` asks for, computed

`isReady` and `isOut` say of a configuration and of an address whether they are as `never_again` needs them (spec 013 FR5), and `isDisturbed` of a run whether something else goes on in it while a
collection asks for its jobs. So a test can ask a run that is there.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Machine.Garbage

variable {M : Model} {σ : M.Store} {home : Name}

/-! ## The store -/

def noRefs (v : Value M) : Bool := v.refs.isEmpty

def isRecord : Value M → Bool
  | .record _ => true
  | _ => false

def onlyElems (σ : M.Store) (l : Ref) : Bool := (M.fields σ l).isEmpty && (M.props σ l).isEmpty && (M.bindings σ l).isEmpty && (M.suspended σ l).isEmpty

def onlyEntry (σ : M.Store) (p : Ref) : Bool :=
  ((M.fields σ p).all fun q => Nat.beq q.1 n%"Key" || Nat.beq q.1 n%"Value" || noRefs q.2) && (M.elems σ p).isEmpty && (M.props σ p).isEmpty && (M.bindings σ p).isEmpty && (M.suspended σ p).isEmpty

/-- Whether a field has nothing, or a List with nothing but elements, each of which is nothing or what `is` says. -/
def onlyList (σ : M.Store) (is : Value M → Bool) : Value M → Bool
  | .list l => onlyElems σ l && (M.elems σ l).all fun v => noRefs v || is v
  | v => noRefs v

def wellHeld (σ : M.Store) (r : Ref) : Bool :=
  (noRefs (M.field σ r n%"WeakRefTarget") || isTarget (M.field σ r n%"WeakRefTarget")) && onlyList σ isRecord (M.field σ r n%"WeakMapData") && onlyList σ isTarget (M.field σ r n%"WeakSetData") &&
  (entriesOf σ r).all fun p => onlyEntry σ p && (isTarget (M.field σ p n%"Key") || (noRefs (M.field σ p n%"Key") && noRefs (M.field σ p n%"Value")))

/-- Whether no name is there twice. -/
def distinct : List Name → Bool
  | [] => true
  | x :: xs => !xs.any (Nat.beq x) && distinct xs

/-- Whether a cell is there and has no [[UnregisterToken]]. -/
def hasNoToken (σ : M.Store) (r : Ref) : Bool := Nat.blt r (next σ) && noRefs (M.field σ r n%"UnregisterToken")

/-- Whether no field is there twice, and the Record in [[Intrinsics]] has no [[UnregisterToken]]. -/
def isPlainCell (σ : M.Store) (r : Ref) : Bool := distinct ((M.fields σ r).map (·.1)) &&
  match M.field σ r n%"Intrinsics" with
  | .record is => hasNoToken σ is
  | _ => true

/-- The List in a weak field. -/
def weakList (σ : M.Store) (r : Ref) (f : Name) : List Ref := match M.field σ r f with
  | .list l => [l]
  | _ => []

/-- Whether a store is as `never_again` needs it. -/
def isCollectable (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) (agent : Ref) : Bool :=
  let asked := Marks.addAll (Val.refsOfList chosen) (.new σ)
  match staying home σ roots fun v => !asked.hasAny v with
  | none => false
  | some F => hasNoToken σ agent && (List.range (next σ)).all fun r => !F.marks.has r ||
      (wellHeld σ r && !isForeign home σ r && (r :: weakList σ r n%"WeakMapData" ++ weakList σ r n%"WeakSetData" ++ entriesOf σ r).all (isPlainCell σ))

theorem noRefs_iff {v : Value M} : noRefs v = true ↔ v.refs = [] := List.isEmpty_iff

theorem onlyElems_iff {l : Ref} : onlyElems σ l = true ↔ OnlyElems σ l := by
  simp only [onlyElems, OnlyElems, Bool.and_eq_true, List.isEmpty_iff, and_assoc]

theorem onlyEntry_iff {p : Ref} : onlyEntry σ p = true ↔ OnlyEntry σ p := by
  simp only [onlyEntry, OnlyEntry, Bool.and_eq_true, List.isEmpty_iff, and_assoc, List.all_eq_true, Bool.or_eq_true, noRefs_iff, Nat.beq_eq, or_assoc]

theorem onlyList_spec {is : Value M → Bool} {Q : Value M → Prop} (hq : ∀ v, is v = true → Q v) {v : Value M} (h : onlyList σ is v = true) :
    v.refs = [] ∨ ∃ l, v = .list l ∧ OnlyElems σ l ∧ ∀ w ∈ M.elems σ l, w.refs = [] ∨ Q w := by
  unfold onlyList at h
  split at h
  · next l =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, noRefs_iff, onlyElems_iff] at h
    exact .inr ⟨l, rfl, h.1, fun w hw => (h.2 w hw).imp_right (hq w)⟩
  · exact .inl (noRefs_iff.1 h)

theorem wellHeld_spec {r : Ref} (h : wellHeld σ r = true) : WellHeld σ r := by
  simp only [wellHeld, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨?_, onlyList_spec (fun v hv => ?_) h₂, onlyList_spec (fun _ hv => hv) h₃, fun p hp => ?_⟩
  · simpa only [Bool.or_eq_true, noRefs_iff] using h₁
  · cases v <;> first | exact ⟨_, rfl⟩ | cases hv
  · have := List.all_eq_true.1 h₄ p hp
    simpa only [Bool.and_eq_true, Bool.or_eq_true, noRefs_iff, onlyEntry_iff] using this

theorem distinct_spec : ∀ {xs : List Name}, distinct xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx (Nat.beq_refl x), distinct_spec h.2⟩

theorem hasNoToken_spec {r : Ref} (h : hasNoToken σ r = true) : Has σ r ∧ (M.field σ r n%"UnregisterToken").refs = [] := by
  simp only [hasNoToken, Bool.and_eq_true, noRefs_iff] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, h.2⟩

/-- An address without a cell is plain, and holds nothing. -/
theorem nothing_there {r : Ref} (h : M.kind σ r = none) : WellHeld σ r ∧ isForeign home σ r = false ∧ Once σ r ∧ ∀ f, M.field σ r f = .absent := by
  have hf : M.fields σ r = [] := congrArg Contents.fields (M.laws.contents_none σ r h)
  have field (f : Name) : M.field σ r f = .absent := field_of_none hf
  refine ⟨⟨.inl (by rw [field]; rfl), .inl (by rw [field]; rfl), .inl (by rw [field]; rfl), fun p hp => ?_⟩, by unfold isForeign; rw [field], by unfold Once; rw [hf]; exact .nil, field⟩
  unfold entriesOf at hp; rw [field] at hp; cases hp

/-- spec 013 FR5: what is computed is so. -/
theorem collectable_of (hM : CellLaws M) {roots : List Ref} {chosen : List (Value M)} {agent : Ref} (h : isCollectable home σ roots chosen agent = true) : Collectable home σ roots chosen agent := by
  unfold isCollectable at h
  simp only at h
  split at h
  · cases h
  · next F hF =>
    rw [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨ha, h⟩ := h
    have same (r : Ref) : F.marks.has r = true ↔ Staying home σ roots (NotChosen chosen) r := (staying_iff hF r).trans
      ⟨fun h => h.mono fun _ _ _ hy => notAsked_iff.1 hy, fun h => h.mono fun _ _ _ hy => notAsked_iff.2 hy⟩
    have each {r : Ref} (hr : Staying home σ roots (NotChosen chosen) r) : M.kind σ r = none ∨
        wellHeld σ r = true ∧ isForeign home σ r = false ∧ ∀ s ∈ r :: weakList σ r n%"WeakMapData" ++ weakList σ r n%"WeakSetData" ++ entriesOf σ r, isPlainCell σ s = true := by
      by_cases hk : M.kind σ r = none
      · exact .inl hk
      · have hh : Has σ r := hM.below (by unfold cellAt; intro hn; exact hk (Option.map_eq_none_iff.1 hn))
        have := h r (List.mem_range.2 hh)
        rw [(same r).2 hr] at this
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at this
        exact .inr ⟨this.1.1, this.1.2, this.2⟩
    have plain {r : Ref} (hr : Around home σ roots (NotChosen chosen) r) : Once σ r ∧ ∀ is, M.field σ r n%"Intrinsics" = .record is → Has σ is ∧ (M.field σ is n%"UnregisterToken").refs = [] := by
      have of {s : Ref} (hs : isPlainCell σ s = true) : Once σ s ∧ ∀ is, M.field σ s n%"Intrinsics" = .record is → Has σ is ∧ (M.field σ is n%"UnregisterToken").refs = [] := by
        unfold isPlainCell at hs
        rw [Bool.and_eq_true] at hs
        refine ⟨distinct_spec hs.1, fun is hi => ?_⟩
        have hs := hs.2
        rw [hi] at hs
        exact hasNoToken_spec hs
      cases hr with
      | staying hr =>
        rcases each hr with hk | ⟨_, _, hp⟩
        · have hn := nothing_there (home := home) hk
          exact ⟨hn.2.2.1, fun is hi => by rw [hn.2.2.2] at hi; cases hi⟩
        · exact of (hp r (by simp))
      | @list m f l hm hf hl =>
        rcases each hm with hk | ⟨_, _, hp⟩
        · rw [(nothing_there (home := home) hk).2.2.2] at hl; cases hl
        · refine of (hp r ?_)
          rcases hf with rfl | rfl <;> simp [weakList, hl]
      | @entry m p hm hpm =>
        rcases each hm with hk | ⟨_, _, hp⟩
        · unfold entriesOf at hpm; rw [(nothing_there (home := home) hk).2.2.2] at hpm; cases hpm
        · exact of (hp r (by simp [hpm]))
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => (plain hr).1, fun r hr => ?_⟩
    · rcases each hr with hk | ⟨hw, _, _⟩
      · exact (nothing_there (home := home) hk).1
      · exact wellHeld_spec hw
    · rcases each hr with hk | ⟨_, hn, _⟩
      · exact (nothing_there hk).2.1
      · exact hn
    · rcases hr with rfl | ⟨m, hm, hr⟩
      · exact hasNoToken_spec ha
      · exact (plain hm).2 r hr

/-! ## The configuration -/

section
variable {H : HostOps M} [Holds H.State]

/-- What is there for the agent, among the addresses of the store; *none* when the search has no answer. -/
def around? (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (List Ref) :=
  let asked := Marks.addAll (Val.refsOfList chosen) (.new σ)
  (staying home σ roots fun v => !asked.hasAny v).map fun F =>
    ((List.range (next σ)).filter F.marks.has).flatMap fun r => r :: weakList σ r n%"WeakMapData" ++ weakList σ r n%"WeakSetData" ++ entriesOf σ r

theorem around_spec (hM : CellLaws M) {roots rs : List Ref} {chosen : List (Value M)} (h : around? home σ roots chosen = some rs) {r : Ref} (hh : Has σ r)
    (hr : Around home σ roots (NotChosen chosen) r) : r ∈ rs := by
  unfold around? at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨F, hF, rfl⟩ := h
  have same (r : Ref) : F.marks.has r = true ↔ Staying home σ roots (NotChosen chosen) r := (staying_iff hF r).trans
    ⟨fun h => h.mono fun _ _ _ hy => notAsked_iff.1 hy, fun h => h.mono fun _ _ _ hy => notAsked_iff.2 hy⟩
  have cell {m : Ref} (hm : ∃ f v, M.field σ m f = v ∧ v ≠ .absent) : Has σ m := by
    obtain ⟨f, v, hf, hv⟩ := hm
    refine hM.below ?_
    intro hn
    exact hv (hf ▸ (nothing_there (home := home) (Option.map_eq_none_iff.1 hn)).2.2.2 f)
  have «in» {m s : Ref} (hm : Staying home σ roots (NotChosen chosen) m) (hh : Has σ m)
      (hs : s ∈ m :: weakList σ m n%"WeakMapData" ++ weakList σ m n%"WeakSetData" ++ entriesOf σ m) :
      s ∈ ((List.range (next σ)).filter F.marks.has).flatMap fun r => r :: weakList σ r n%"WeakMapData" ++ weakList σ r n%"WeakSetData" ++ entriesOf σ r :=
    List.mem_flatMap.2 ⟨m, List.mem_filter.2 ⟨List.mem_range.2 hh, (same m).2 hm⟩, hs⟩
  cases hr with
  | staying hr => exact «in» hr hh (by simp)
  | @list m f l hm hf hl =>
    refine «in» hm (cell ⟨f, _, hl, nofun⟩) ?_
    rcases hf with rfl | rfl <;> simp [weakList, hl]
  | @entry m p hm hp =>
    refine «in» hm (cell ?_) (by simp [hp])
    unfold entriesOf at hp
    split at hp
    · next hl => exact ⟨_, _, hl, nofun⟩
    · cases hp

/-- What `AboutToTake` names, and the addresses that a run uses then. -/
structure Moment (M : Model) where
  locals : Locals M
  dst : Nat
  below : List (Frame M.toSorts)
  home : Name
  held : Ref
  chosen : Ref
  list : Ref

/-- The moment at which garbage is taken, if that is the next step of a configuration. -/
def moment? (c : Config M H) : Option (Moment M) := match c.frames with
  | .alg a 6 L dst :: below => match Nat.beq a collector, local? L 1, local? L 3, local? L 4, M.field c.store c.agent n%"Signifier" with
    | true, .list held, .list chosen, .list list, .enum home =>
      match (List.range L.size).all (fun i => Nat.blt i 5 || noRefs (local? L i)) && onlyElems c.store list && (M.elems c.store list).isEmpty &&
          (Holds.refs c.host).all fun r => (Val.refsOfList (M.elems c.store held)).contains r with
      | true => some ⟨L, dst, below, home, held, chosen, list⟩
      | false => none
    | _, _, _, _, _ => none
  | _ => none

/-- The addresses that a run uses at that moment. -/
def Moment.roots (m : Moment M) (c : Config M H) : List Ref := Garbage.roots m.below c.context c.agent ++ Val.refsOfList (M.elems c.store m.held)

/-- Whether a configuration is one that `never_again` speaks of. -/
def isReady (c : Config M H) : Bool := match moment? c with
  | some m => isCollectable m.home c.store (m.roots c) (M.elems c.store m.chosen) c.agent
  | none => false

/-- Whether an address is out of reach then: nothing that is there has it, and it is not the new List for the registries. -/
def isOut (c : Config M H) (o : Ref) : Bool := match moment? c with
  | some m => Nat.blt o (next c.store) && !Nat.beq o m.list && match around? m.home c.store (m.roots c) (M.elems c.store m.chosen) with
    | some rs => !rs.contains o
    | none => false
  | none => false

theorem local_beyond {L : Locals M} {i : Nat} (h : L.size ≤ i) : local? L i = .absent := by
  unfold local?
  rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

theorem moment_spec {c : Config M H} {m : Moment M} (h : moment? c = some m) : AboutToTake c m.locals m.dst m.below m.home m.held m.chosen m.list := by
  unfold moment? at h
  split at h
  · next a L dst below hf =>
    split at h
    · next held chosen list home ha h₁ h₃ h₄ hh =>
      split at h
      · next hb =>
        cases h
        obtain rfl := Nat.eq_of_beq_eq_true ha
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, onlyElems_iff, noRefs_iff, List.isEmpty_iff] at hb
        refine ⟨hf, h₁, h₃, h₄, fun i hi => ?_, ⟨hb.1.1.2, hb.1.2⟩, hh, fun r hr => ?_⟩
        · by_cases hl : i < L.size
          · exact (hb.1.1.1 i hl).resolve_left fun hlt => absurd (Nat.le_of_ble_eq_true hlt) (Nat.not_lt.2 hi)
          · rw [local_beyond (Nat.not_lt.1 hl)]; rfl
        · exact Val.mem_refsOfList.1 (List.contains_iff_mem.1 (hb.2 r hr))
      · cases h
    · cases h
  · cases h

/-- spec 013 FR5: what is computed is so. -/
theorem ready_spec (hM : CellLaws M) {c : Config M H} (h : isReady c = true) : ∃ m, moment? c = some m ∧ Collectable m.home c.store (m.roots c) (M.elems c.store m.chosen) c.agent := by
  unfold isReady at h
  split at h
  · next m hm => exact ⟨m, hm, collectable_of hM h⟩
  · cases h

theorem out_spec (hM : CellLaws M) {c : Config M H} {m : Moment M} (hm : moment? c = some m) {o : Ref} (h : isOut c o = true) :
    Has c.store o ∧ ¬There c m.below m.home m.held m.chosen o ∧ o ≠ m.list := by
  unfold isOut at h
  simp only [hm, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hb, hl⟩, hr⟩ := h
  have hh : Has c.store o := Nat.le_of_ble_eq_true hb
  refine ⟨hh, fun ht => ?_, fun e => by rw [e, Nat.beq_refl] at hl; cases hl⟩
  split at hr
  · next rs hrs =>
    have := around_spec hM hrs hh ht
    rw [List.contains_iff_mem.2 this] at hr; cases hr
  · cases hr

end

/-! ## The run -/

variable {H : HostOps M} {P : Program}

def isCalm (P : Program) (c : Config M H) : Bool := !Reach.looksBelow P c || (c.frames.drop 1).all fun f => !isAsking f

theorem isCalm_iff {c : Config M H} : isCalm P c = true ↔ Reach.IsCalm P c := by
  unfold isCalm Reach.IsCalm NoneAsks View.NoneBusy
  cases Reach.looksBelow P c <;> simp

/-- Whether a run with these choices comes, within `n` steps, to a configuration in which something else goes on while a collection asks for its jobs. -/
def isDisturbed (P : Program) (H : HostOps M) : Nat → Config M H → List H.Choice → Bool
  | 0, _, _ => false
  | n + 1, c, cs => !isCalm P c || match step P H c, cs with
    | .next c', _ => isDisturbed P H n c' cs
    | .needs _ k, x :: cs => match k x with
      | some c' => isDisturbed P H n c' cs
      | none => false
    | _, _ => false

/-- spec 013 FR5: then a run does come there. -/
theorem disturbed_spec : ∀ {n : Nat} {c : Config M H} {cs : List H.Choice}, isDisturbed P H n c cs = true → ∃ cs e, Reaches P H c cs e ∧ ¬Reach.IsCalm P e
  | 0, _, _, h => by cases h
  | n + 1, c, cs, h => by
    unfold isDisturbed at h
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact ⟨[], c, .refl, fun hc => by rw [isCalm_iff.2 hc] at h; cases h⟩
    · split at h
      · next hs => obtain ⟨cs, e, run, hn⟩ := disturbed_spec h; exact ⟨_, e, .step (x := none) (step_spec.2 (.inl ⟨hs, rfl⟩)) run, hn⟩
      · next hs =>
        split at h
        · next hk =>
          obtain rfl := needs_config hs
          obtain ⟨cs, e, run, hn⟩ := disturbed_spec h
          exact ⟨_, e, .step (x := some _) (step_spec.2 (.inr ⟨_, _, hs, rfl, hk⟩)) run, hn⟩
        · cases h
      · cases h

end Ecma.Machine.Addresses
