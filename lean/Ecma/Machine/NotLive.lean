import Ecma.Machine.Live

/-!
# What a collection takes was not live (§9.9.3)

"At any time, if a set of objects and/or symbols _S_ is not live, an ECMAScript implementation may perform the following steps atomically". `not_live` (spec 013 FR5) says of the values that
`#collectGarbage` takes that they are not live when it begins to look for them, whatever is chosen. `TakenLater` adds that they are the same when it takes them, three steps later.
-/

namespace Ecma.Machine.Liveness

open Ecma.Notation Ecma.Machine.Addresses Ecma.Machine.Garbage Ecma.Machine.Addresses.Reach

variable {M : Model} {σ : M.Store} {home : Name} {roots : List Ref} {chosen : List (Value M)}

/-- What a collection takes: of what is held weakly by something that stays, the values that were chosen and that nothing leads to which stays. -/
def Taken (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) (v : Value M) : Prop :=
  (∃ r, Staying home σ roots (NotChosen chosen) r ∧ v ∈ held σ r) ∧ ¬NotChosen chosen v ∧ ∀ o ∈ v.refs, ¬Staying home σ roots (NotChosen chosen) o

/-- spec 013 FR5: and that is what the search for it finds, when it comes to an end. -/
theorem taken_iff {t : Taking M} (ht : together home σ roots chosen = some t) {v : Value M} : Taken home σ roots chosen v ↔ (∃ r ∈ t.holders, v ∈ held σ r) ∧ t.isTaken v = true := by
  rw [(together_staying ht).1 v]
  exact and_congr ⟨fun ⟨r, hr, hv⟩ => ⟨r, (together_spec ht).2.2 r hr (isHolder_of_held hv), hv⟩, fun ⟨r, hr, hv⟩ => ⟨r, holders_staying ht r hr, hv⟩⟩
    (and_congr_left' ⟨fun hn => Classical.byContradiction fun h => hn fun o ho hm => h ⟨o, ho, hm⟩, fun ⟨o, ho, hm⟩ hn => hn o ho hm⟩)

/-- What can be got to before a collection: what stays, and the entries of a WeakMap that stays, when their key stays or there is none. -/
def Begins (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) (r : Ref) : Prop :=
  Staying home σ roots (NotChosen chosen) r ∨ ∃ m, Staying home σ roots (NotChosen chosen) m ∧ r ∈ entriesOf σ m ∧ ∀ k ∈ (M.field σ r n%"Key").refs, Staying home σ roots (NotChosen chosen) k

/-- What is out of reach then. -/
def OutOfReach (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) (r : Ref) : Prop := ¬Begins home σ roots chosen r

/-- What has to hold of the store, besides `Collectable`. The algorithms of the standard see to it, but that is not proved yet. -/
structure Startable (σ : M.Store) (agent : Ref) (roots : List Ref) : Prop where
  /-- Every address that is in something was given out. -/
  given : ∀ r t, (∃ v ∈ M.fields σ r, t ∈ v.2.refs) ∨ (∃ v ∈ M.elems σ r, t ∈ v.refs) ∨ (∃ q ∈ M.props σ r, t ∈ q.1.val.refs ∨ t ∈ q.2.refs) ∨ (∃ b ∈ M.bindings σ r, t ∈ b.2.refs) ∨ (∃ f ∈ M.suspended σ r, t ∈ f.refs) → Has σ t
  used : ∀ r ∈ roots, Has σ r
  /-- An entry of a WeakMap is no object or Symbol, so nothing holds it weakly. -/
  entries : ∀ m, ∀ p ∈ entriesOf σ m, ∀ r, ∀ v ∈ held σ r, p ∉ v.refs
  /-- The Agent Record and the Records in [[Intrinsics]] hold nothing weakly. -/
  plain : ∀ r, r = agent ∨ (∃ m, M.field σ m n%"Intrinsics" = .record r) → Has σ r ∧ ∀ f v, (f, v) ∈ M.fields σ r → isAside f = false

theorem weak_open {f : Name} (h : isAside f = false) : isWeak f = false := by
  unfold isAside at h; unfold isWeak
  simp only [Bool.or_eq_false_iff] at h ⊢
  exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2⟩, h.2⟩

theorem entry_elem {m p : Ref} (h : p ∈ entriesOf σ m) : ∃ l, M.field σ m n%"WeakMapData" = .list l ∧ ∃ v ∈ M.elems σ l, p ∈ v.refs := by
  unfold entriesOf at h
  split at h
  · next l hl => exact ⟨l, hl, Val.mem_refsOfList.1 h⟩
  · cases h

section
variable {agent : Ref} (hc : Collectable home σ roots chosen agent) (hs : Startable σ agent roots)
include hs

theorem given_field {r o : Ref} {f : Name} (h : o ∈ (M.field σ r f).refs) : Has σ o := by
  obtain ⟨v, hv, ho⟩ := mem_fields_of h
  exact hs.given r o (.inl ⟨_, hv, ho⟩)

theorem given_entry {m p : Ref} (h : p ∈ entriesOf σ m) : Has σ p := by
  obtain ⟨l, _, v, hv, hp⟩ := entry_elem h
  exact hs.given l p (.inr (.inl ⟨v, hv, hp⟩))

theorem given_held {r o : Ref} {v : Value M} (h : v ∈ held σ r) (ho : o ∈ v.refs) : Has σ o := by
  rcases List.mem_append.1 (List.mem_filter.1 h).1 with h | h
  · rcases List.mem_cons.1 h with rfl | h
    · exact given_field hs ho
    · unfold elemsOf at h
      split at h
      · next l _ => exact hs.given l o (.inr (.inl ⟨v, h, ho⟩))
      · cases h
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
    exact given_field hs ho

theorem given_staying {stays : Value M → Prop} {r : Ref} (h : Staying home σ roots stays r) : Has σ r := by
  cases h with
  | root h => exact hs.used r h
  | @keeps m _ h hk =>
    cases hk.2 with
    | field h _ ho => exact hs.given m r (.inl ⟨_, h, ho⟩)
    | elem h ho => exact hs.given m r (.inr (.inl ⟨_, h, ho⟩))
    | prop h ho => exact hs.given m r (.inr (.inr (.inl ⟨_, h, ho⟩)))
    | binding h ho => exact hs.given m r (.inr (.inr (.inr (.inl ⟨_, h, ho⟩))))
    | frame h ho => exact hs.given m r (.inr (.inr (.inr (.inr ⟨_, h, ho⟩))))
  | value _ _ _ _ ho => exact given_field hs ho
  | weak _ hv _ ho => exact given_held hs hv ho

include hc

omit hs in
theorem begins_shut {O out : Ref → Prop} : Shut (beforehand O out) (Begins home σ roots chosen) σ := fun {r x} hr hx t ht => by
  obtain ⟨xf, xe, xp, xb, xs⟩ := parts_of_cell hx
  simp only [Cell.leads, List.mem_append, xf, xe, xp, xb, xs] at ht
  rcases hr with hr | ⟨m, hm, hp, hk⟩
  · have keeps (h : Refers σ r t) : Begins home σ roots chosen t := .inl (.keeps hr ⟨hc.near r hr, h⟩)
    rcases ht with ht | ht | ht | ht | ht
    · obtain ⟨⟨f, v⟩, hq, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨hq, hh⟩ := List.mem_filter.1 hq
      change (!isAside f) = true at hh
      exact keeps (.field hq (weak_open (by simpa using hh)) ht)
    · obtain ⟨v, hv, ht⟩ := List.mem_flatMap.1 ht; exact keeps (.elem hv ht)
    · obtain ⟨⟨k, q⟩, hq, ht⟩ := List.mem_flatMap.1 ht; exact keeps (.prop hq (List.mem_append.1 ht))
    · obtain ⟨⟨n, q⟩, hq, ht⟩ := List.mem_flatMap.1 ht; exact keeps (.binding hq ht)
    · obtain ⟨f, hf, ht⟩ := List.mem_flatMap.1 ht; exact keeps (.frame hf (View.still_sub ht))
  · obtain ⟨⟨nf, ne, np, nb, ns⟩, hkey⟩ := (hc.well m hm).entries r hp
    rw [ne, np, nb, ns] at ht
    rcases ht with ht | ht | ht | ht | ht
    · obtain ⟨⟨f, v⟩, hq, ht⟩ := List.mem_flatMap.1 ht
      have hq := (List.mem_filter.1 hq).1
      have hv := field_of_mem (hc.once r (.entry hm hp)) hq
      have ht : t ∈ v.refs := ht
      rcases nf _ hq with hf | hf | h
      · simp only at hf; subst hf; exact .inl (hk t (hv ▸ ht))
      · simp only at hf; subst hf
        rcases hkey with h | ⟨_, h⟩
        · obtain ⟨k, hkr⟩ := refs_of_isTarget h
          have hkr : k ∈ (M.field σ r n%"Key").refs := by rw [hkr]; exact .head _
          exact .inl (.value hm hp hkr (hk k hkr) (hv ▸ ht))
        · have ht : t ∈ v.refs := ht
          rw [hv] at h; rw [h] at ht; cases ht
      · have ht : t ∈ v.refs := ht
        rw [show v.refs = [] from h] at ht; cases ht
    all_goals cases ht

include hs

/-- spec 013 FR5: the store is one that an execution can begin with, which is oblivious to what is taken. -/
theorem begins_sound (hw : ∀ r, (beforehand (refsOf (Taken home σ roots chosen)) (OutOfReach home σ roots chosen)).NoneBusy (M.suspended σ r)) :
    Sound (Taken home σ roots chosen) (OutOfReach home σ roots chosen) (Begins home σ roots chosen) σ := by
  have shut : Shut (beforehand (refsOf (Taken home σ roots chosen)) (OutOfReach home σ roots chosen)) (Begins home σ roots chosen) σ := begins_shut hc
  -- what is held weakly stays or is taken
  have either {r : Ref} {v : Value M} (hr : Staying home σ roots (NotChosen chosen) r) (hv : v ∈ held σ r) : Taken home σ roots chosen v ∨ ∀ o ∈ v.refs, Begins home σ roots chosen o :=
by
    by_cases hc : NotChosen chosen v
    · exact .inr fun o ho => .inl (.weak hr hv hc ho)
    · obtain ⟨k, hk⟩ := refs_of_isTarget (isTarget_of_held hv)
      by_cases hs : Staying home σ roots (NotChosen chosen) k
      · exact .inr fun o ho => by rw [hk, List.mem_singleton] at ho; exact ho ▸ .inl hs
      · exact .inl ⟨⟨r, hr, hv⟩, hc, fun o ho => by rw [hk, List.mem_singleton] at ho; exact ho ▸ hs⟩
  have apart {p m : Ref} (hp : p ∈ entriesOf σ m) : ¬refsOf (Taken home σ roots chosen) p := fun ⟨v, ⟨⟨r, _, hv⟩, _⟩, ho⟩ => hs.entries m p hp r v hv ho
  refine ⟨fun v h => isTarget_of_held h.1.choose_spec.2, shut, fun r p hr hp hh => ?_, fun r is hr hm => ?_, fun r _ => hw r, ?_, fun r ⟨v, ⟨⟨m, _, hv⟩, _⟩, ho⟩ => given_held hs hv ho, ?_, fun r => ?_⟩
  · rcases hr with hr | ⟨m, hm, he, hk⟩
    · have well := hc.well r hr
      obtain ⟨f, v⟩ := p
      have hv := field_of_mem (hc.once r (.staying hr)) hp
      rcases aside_cases hh with hf | hf | hf | hf <;> (simp only at hf; subst hf)
      · exact .inr (.inl rfl)
      · rcases well.target with h | h
        · exact .inl fun o ho => by have ho : o ∈ v.refs := ho; rw [hv] at h; rw [h] at ho; cases ho
        · rcases either hr (v := M.field σ r n%"WeakRefTarget") (List.mem_filter.2 ⟨.head _, h⟩) with h | h
          · exact .inr (.inr (.inl ⟨rfl, .inl (hv ▸ h)⟩))
          · exact .inl fun o ho => h o (hv ▸ ho)
      · rcases well.map with h | ⟨l, hl, _, he⟩
        · exact .inl fun o ho => by have ho : o ∈ v.refs := ho; rw [hv] at h; rw [h] at ho; cases ho
        · refine .inr (.inr (.inr (.inl ⟨rfl, l, hv.symm.trans hl, given_field hs (r := r) (f := n%"WeakMapData") (by rw [hl]; exact .head _), fun w hw' => ?_⟩)))
          rcases he w hw' with h | ⟨q, rfl⟩
          · exact .inl fun o ho => by rw [h] at ho; cases ho
          · have hq : q ∈ entriesOf σ r := by unfold entriesOf; rw [hl]; exact Val.mem_refsOfList.2 ⟨_, hw', .head _⟩
            have begins (h : ∀ k ∈ (M.field σ q n%"Key").refs, Staying home σ roots (NotChosen chosen) k) : ∀ o ∈ (Val.record q : Value M).refs, Begins home σ roots chosen o := fun o ho => by
              rw [List.mem_singleton.1 ho]; exact .inr ⟨r, hr, hq, h⟩
            rcases (well.entries q hq).2 with h | ⟨h, _⟩
            · have hk : M.field σ q n%"Key" ∈ held σ r := List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩), h⟩
              rcases either hr hk with h' | h'
              · exact .inr ⟨q, rfl, apart hq, given_entry hs hq, .inl h'⟩
              · refine .inl (begins fun k hm => ?_)
                rcases h' k hm with h' | ⟨m, _, he, _⟩
                · exact h'
                · exact absurd hm (hs.entries m k he r _ hk)
            · exact .inl (begins fun k hk => by rw [h] at hk; cases hk)
      · rcases well.set with h | ⟨l, hl, _, he⟩
        · exact .inl fun o ho => by have ho : o ∈ v.refs := ho; rw [hv] at h; rw [h] at ho; cases ho
        · refine .inr (.inr (.inr (.inr ⟨rfl, l, hv.symm.trans hl, given_field hs (r := r) (f := n%"WeakSetData") (by rw [hl]; exact .head _), fun w hw' => ?_⟩)))
          rcases he w hw' with h | h
          · exact .inl fun o ho => by rw [h] at ho; cases ho
          · exact (either hr (v := w) (List.mem_filter.2 ⟨List.mem_append_left _ (.tail _ (by unfold elemsOf; rw [hl]; exact hw')), h⟩)).symm
    · refine .inl fun o ho => ?_
      rcases ((hc.well m hm).entries r he).1.1 p hp with h | h | h
      · rw [h] at hh; rw [View.follows _ (by decide)] at hh; cases hh
      · rw [h] at hh; rw [View.follows _ (by decide)] at hh; cases hh
      · have ho : o ∈ p.2.refs := ho
        rw [h] at ho; cases ho
  · have around : Around home σ roots (NotChosen chosen) r := hr.elim .staying fun ⟨m, hm, hp, _⟩ => .entry hm hp
    have plain := hs.plain is (.inr ⟨r, field_of_mem (hc.once r around) hm⟩)
    have lead {r : Ref} {p : Name × Value M} (hr : Begins home σ roots chosen r) (hp : p ∈ M.fields σ r) (hf : isAside p.1 = false) : ∀ o ∈ p.2.refs, Begins home σ roots chosen o := fun o ho => by
      obtain ⟨y, hy, he⟩ := cell_of_fields hp
      exact shut hr hy o (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨he ▸ hp, by show (!isAside p.1) = true; rw [hf]; rfl⟩, ho⟩))
    have his := lead hr hm (show isAside n%"Intrinsics" = false by decide) is (.head _)
    refine ⟨plain.1, fun o ho => ?_⟩
    obtain ⟨⟨f, v⟩, hp, ho⟩ := List.mem_flatMap.1 ho
    exact lead his hp (plain.2 f v hp) o ho
  · rintro r ⟨v, hv, ho⟩ (h | ⟨m, _, hp, _⟩)
    · exact hv.2.2 r ho h
    · exact apart hp ⟨v, hv, ho⟩
  · rintro r (h | ⟨m, _, hp, _⟩)
    · exact given_staying hs h
    · exact given_entry hs hp
  · by_cases h : Begins home σ roots chosen r
    · exact .inl h
    · exact .inr (.inl h)

end

/-! ## The theorem -/

section
variable {H : HostOps M} [Holds H.State] {P : Program} {c : Config M H} {L : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)} {held_ : Ref}

/-- The algorithm that collects is about to look for garbage, as its steps before that leave it. -/
structure AboutToLook (c : Config M H) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (home : Name) (held_ : Ref) : Prop where
  frames : c.frames = .alg collector 3 L dst :: fs
  one : local? L 1 = .list held_
  there : Has c.store held_
  /-- The locals behind the first five have nothing yet. -/
  others : ∀ i, 5 ≤ i → (local? L i).refs = []
  home : M.field c.store c.agent n%"Signifier" = .enum home
  /-- What the host keeps is in the List that it gave. -/
  host : ∀ r ∈ Holds.refs c.host, ∃ v ∈ M.elems c.store held_, r ∈ v.refs

/-- What is used at that moment: what the other activations, the contexts, the agent and the host have. -/
abbrev usedBy (c : Config M H) (fs : List (Frame M.toSorts)) (held_ : Ref) : List Ref := Garbage.roots fs c.context c.agent ++ Val.refsOfList (M.elems c.store held_)

/-- An agent that shares the store: nothing of `S` is in its [[KeptAlive]] List. -/
def KeepsNone (σ : M.Store) (S : Value M → Prop) (a : Ref) : Prop := ∀ l, M.field σ a n%"KeptAlive" = .list l → ∀ v ∈ M.elems σ l, ¬S v

variable {hM : CellLaws M} {hA : AnswersAdd M}

/-- spec 013 FR5: an execution can begin there. -/
theorem about_before (at_ : AboutToLook c L dst fs home held_) (hc : Collectable home c.store (usedBy c fs held_) chosen c.agent) (hs : Startable c.store c.agent (usedBy c fs held_))
    (hq : ∀ r, NoneAsks (M.suspended c.store r)) (hf : NoneAsks fs) :
    Before hM hA (Taken home c.store (usedBy c fs held_) chosen) (OutOfReach home c.store (usedBy c fs held_) chosen) (Begins home c.store (usedBy c fs held_) chosen) c := by
  have quiet {gs : List (Frame M.toSorts)} (h : NoneAsks gs) : (beforehand (refsOf (Taken home c.store (usedBy c fs held_) chosen)) (OutOfReach home c.store (usedBy c fs held_) chosen)).NoneBusy gs := fun g hg => by
    have h := h g hg
    cases g with
    | resumed => rfl
    | alg a pc L d =>
      change (Nat.beq a collector && Nat.ble 6 pc) = false at h
      show (Nat.beq a collector && (Nat.beq pc 6 || Nat.beq pc 7)) = false
      rw [← Bool.not_eq_true] at h ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h ⊢
      rintro ⟨ha, rfl | rfl⟩ <;> exact h ⟨ha, by decide⟩
  have sound := begins_sound hc hs fun r => quiet (hq r)
  have root {r : Ref} (h : r ∈ usedBy c fs held_) : Begins home c.store (usedBy c fs held_) chosen r := .inl (.root h)
  have agent : Begins home c.store (usedBy c fs held_) chosen c.agent := root (List.mem_append_left _ (List.mem_append_left _ (.head _)))
  have below : (beforehand (refsOf (Taken home c.store (usedBy c fs held_) chosen)) (OutOfReach home c.store (usedBy c fs held_) chosen)).NoneBusy (c.frames.drop 1) := by rw [at_.frames]; exact quiet hf
  have plain := hs.plain c.agent (.inl rfl)
  refine ⟨sound, ⟨sound.good, ?_, fun r h => now_has.2 (root (List.mem_append_left _ (List.mem_append_left _ (.tail _ h)))), now_has.2 agent, ⟨plain.1, fun o ho => now_has.2 ?_⟩, fun r h => ?_⟩, below, ?_⟩
  · rw [at_.frames, kept_alg]
    refine ⟨fun i r hr hd => now_has.2 ((top_iff (S := Taken home c.store (usedBy c fs held_) chosen) (Nat.le_refl 3)).2 (fun i hi r hr => by rw [at_.others i hi] at hr; cases hr) i r hr hd), fun r hr => now_has.2 ?_⟩
    obtain ⟨f, hf, hr⟩ := List.mem_flatMap.1 (View.stillIn_sub hr)
    exact root (List.mem_append_left _ (List.mem_append_right _ (mem_addFrames.2 (.inl ⟨f, hf, hr⟩))))
  · obtain ⟨⟨f, v⟩, hp, ho⟩ := List.mem_flatMap.1 ho
    obtain ⟨y, hy, he⟩ := cell_of_fields hp
    exact sound.shut agent hy o (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨he ▸ hp, by show (!isAside f) = true; rw [plain.2 f v hp]; rfl⟩, ho⟩))
  · obtain ⟨v, hv, hr⟩ := at_.host r h
    exact now_has.2 (root (List.mem_append_right _ (Val.mem_refsOfList.2 ⟨v, hv, hr⟩)))
  · rw [at_.frames]; exact fun _ => ⟨nofun, nofun⟩

/-- spec 013 FR5 (§9.9.2, §9.9.3): **what a collection takes was not live, or a callback would have observed it.** `c` is a configuration in which `#collectGarbage` is about to look for garbage, and
`chosen` are any values that the host may choose then. The set of the values that the collection takes is not live in `c`, as §9.9.2 defines it, unless an execution asks the host for the job of a
registry that is out of reach itself. -/
theorem not_live_or_asked (hP : Weakly P) (hH : Reach.HostKeeps H) (hC : ChoosesBlindly H) (hM : CellLaws M) (hA : AnswersAdd M) (at_ : AboutToLook c L dst fs home held_)
    (hc : Collectable home c.store (usedBy c fs held_) chosen c.agent) (hs : Startable c.store c.agent (usedBy c fs held_))
    (hq : ∀ r, NoneAsks (M.suspended c.store r)) (hf : NoneAsks fs) {agents : List Ref} (ha : ∀ a ∈ agents, a = c.agent ∨ KeepsNone c.store (Taken home c.store (usedBy c fs held_) chosen) a)
    {omits : Ref → Prop} (h : Live P H agents omits (Taken home c.store (usedBy c fs held_) chosen) c) :
    ∃ e r, FutureReaches P H (Taken home c.store (usedBy c fs held_) chosen) omits c e ∧ Asks P e r ∧ OutOfReach home c.store (usedBy c fs held_) chosen r ∧ ¬omits r := by
  have b := about_before (hM := hM) (hA := hA) at_ hc hs hq hf
  rcases h with ⟨v, hv, a, ha', l, hl, hm⟩ | ⟨d, run, hd⟩
  · rcases ha a ha' with rfl | hn
    · -- what the agent keeps alive stays
      have agent : Staying home c.store (usedBy c fs held_) (NotChosen chosen) c.agent := .root (List.mem_append_left _ (List.mem_append_left _ (.head _)))
      have list : Staying home c.store (usedBy c fs held_) (NotChosen chosen) l := .keeps agent ⟨hc.near _ agent, refers_of_field (f := n%"KeptAlive") (by decide) (by rw [hl]; exact .head _)⟩
      obtain ⟨o, ho⟩ := refs_of_isTarget (b.sound.targets v hv)
      have ho : o ∈ v.refs := by rw [ho]; exact .head _
      exact absurd (.inl (.keeps list ⟨hc.near _ list, .elem hm ho⟩)) (b.sound.apart o ⟨v, hv, ho⟩)
    · exact absurd hv (hn l hl v hm)
  · rcases future_before hP hH hC run b with ⟨T', _, b'⟩ | h
    · exact absurd hd (not_observed b')
    · exact h

/-- spec 013 FR5 (§9.9.2, §9.9.3): **what a collection takes was not live**, when the callbacks of registries that are out of reach are left out. -/
theorem not_live (hP : Weakly P) (hH : Reach.HostKeeps H) (hC : ChoosesBlindly H) (hM : CellLaws M) (hA : AnswersAdd M) (at_ : AboutToLook c L dst fs home held_)
    (hc : Collectable home c.store (usedBy c fs held_) chosen c.agent) (hs : Startable c.store c.agent (usedBy c fs held_))
    (hq : ∀ r, NoneAsks (M.suspended c.store r)) (hf : NoneAsks fs) {agents : List Ref} (ha : ∀ a ∈ agents, a = c.agent ∨ KeepsNone c.store (Taken home c.store (usedBy c fs held_) chosen) a) :
    ¬Live P H agents (OutOfReach home c.store (usedBy c fs held_) chosen) (Taken home c.store (usedBy c fs held_) chosen) c := fun h =>
  have ⟨_, _, _, _, ho, hn⟩ := not_live_or_asked hP hH hC hM hA at_ hc hs hq hf ha h
  hn ho

end

end Ecma.Machine.Liveness
