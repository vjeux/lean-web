import Ecma.Machine.Addresses.WeakSteps

/-!
# A collection in an execution before a collection

Such an execution can collect garbage itself. What it finds and takes is nobody's, so the algorithm that collects may have it in its own locals. The registries that lost something may be out of reach, and
the algorithm asks for their jobs.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation Reach

variable {M : Model} {H : HostOps M} [Holds H.State] {P : Program} {S : Value M → Prop} {out T : Ref → Prop} {hM : CellLaws M} {hA : AnswersAdd M}
variable {c c' : Config M H} {dst : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} {p : StepPath}

/-- The host chooses what to take without keeping any of it: it has nothing that it did not have before, changes nothing, and what it makes for its answer has no field. And it answers by itself. -/
structure ChoosesBlindly (H : HostOps M) [Holds H.State] : Prop where
  value : ∀ {args k σ s v τ s'}, H.op n%"#garbageToTake" args k σ s = .value v τ s' → Leaks σ τ ∧ ∀ r ∈ Holds.refs s', r ∈ Holds.refs s
  choose : ∀ {args k σ s answer x v τ s'}, H.op n%"#garbageToTake" args k σ s = .choose answer → answer x = some (v, τ, s') → Leaks σ τ ∧ ∀ r ∈ Holds.refs s', r ∈ Holds.refs s
  call : ∀ {args k σ s a vs τ s'}, H.op n%"#garbageToTake" args k σ s ≠ .call a vs τ s'

open Classical in
theorem drops_looking {pc i : Nat} {r : Ref} (hp : 3 ≤ pc) : (beforehand (refsOf S) out).drops collector pc i r = (Nat.blt i 5 || decide (out r)) := by
  show (isLooking collector pc && (Nat.blt i 5 || decide (out r)) || match left collector pc with | some (x, isSet) => Nat.beq i x && (isSet || !decide (refsOf S r)) | none => false) = _
  rw [left_collector, show isLooking collector pc = true from by unfold isLooking; rw [Nat.beq_refl, Nat.ble_eq_true_of_le hp]; rfl, Bool.true_and, Bool.or_false]

theorem local_cases {d i : Nat} {v : Value M} {r : Ref} (h : r ∈ (local? (setLocal L d v) i).refs) : i = d ∧ r ∈ v.refs ∨ i ≠ d ∧ r ∈ (local? L i).refs := by
  by_cases hi : i = d
  · exact .inl ⟨hi, (mem_setLocal h).elim id fun h => absurd hi h.1⟩
  · rw [local?_apart v fun e => hi e.symm] at h; exact .inr ⟨hi, h⟩

/-- What counts from instruction 3 on: what is in the locals behind the first five, and not out of reach. -/
theorem top_iff {pc : Nat} (hp : 3 ≤ pc) : Top S out T collector pc L ↔ ∀ i, 5 ≤ i → ∀ r ∈ (local? L i).refs, T r ∨ out r := by
  constructor
  · intro h i hi r hr
    by_cases ho : out r
    · exact .inr ho
    · refine .inl (h i r hr ?_)
      rw [drops_looking hp, show Nat.blt i 5 = false from by rw [← Bool.not_eq_true]; exact fun h => absurd (Nat.le_of_ble_eq_true h) (Nat.not_le.2 (Nat.lt_succ_of_le hi))]
      simpa using ho
  · intro h i r hr hd
    rw [drops_looking hp, Bool.or_eq_false_iff] at hd
    have hi : 5 ≤ i := Nat.le_of_not_lt fun hlt => by rw [show Nat.blt i 5 = true from Nat.ble_eq_true_of_le hlt] at hd; cases hd.1
    exact (h i hi r hr).resolve_right (by simpa using hd.2)

/-- Before that all locals count. -/
theorem top_start {pc : Nat} (hp : pc < 3) (h : Top S out T collector pc L) (i : Nat) : ∀ r ∈ (local? L i).refs, T r := fun r hr => h i r hr (drops_nothing (by
  unfold isLooking
  rw [show Nat.ble 3 pc = false from by rw [← Bool.not_eq_true]; exact fun h => absurd (Nat.le_of_ble_eq_true h) (Nat.not_le.2 hp), Bool.and_false]) (left_collector pc) i r)

theorem not_six {pc : Nat} (h₆ : pc ≠ 6) (h₇ : pc ≠ 7) : (beforehand (refsOf S) out).busy collector pc = false := by
  rw [← Bool.not_eq_true]
  exact fun h => (before_busy h).2.elim h₆ h₇

/-- What the algorithm that collects asks the host for. -/
def Asks (P : Program) (c : Config M H) (r : Ref) : Prop := ∃ v, nextCall P c = some (n%"HostEnqueueFinalizationRegistryCleanupJob", [v]) ∧ r ∈ v.refs

theorem garbage_result {E : Env M} {args : List (Value M)} {σ : M.Store} : (∃ why, Prim.garbage E args σ = .fail why σ) ∨ ∃ vs, Prim.garbage E args σ = Prim.newList vs σ := by
  unfold Prim.garbage
  (repeat' split) <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩

theorem visit_sub {v w rest : Value M} (h : v.visit = some (some (w, rest))) : (∀ r ∈ w.refs, r ∈ v.refs) ∧ ∀ r ∈ rest.refs, r ∈ v.refs := by
  unfold Val.visit at h
  split at h
  · next w' vs => cases h; exact ⟨fun r hr => Val.mem_refsOfList.2 ⟨_, .head _, hr⟩, fun r hr => by obtain ⟨u, hu, hr⟩ := Val.mem_refsOfList.1 hr; exact Val.mem_refsOfList.2 ⟨u, .tail _ hu, hr⟩⟩
  · cases h
  · cases h; exact ⟨nofun, nofun⟩
  · cases h
  · cases h

omit [Holds H.State] in
theorem limit_sub {which : Name} {c : Config M H} {e : Value M} {τ : M.Store} {gs : List (Frame M.toSorts)} {d : Nat} (h : limitError P which c = some (e, τ, gs, d)) : ∀ g ∈ gs, g ∈ c.frames.drop 1 := by
  unfold limitError at h
  split at h
  · split at h
    · next ht =>
      split at h
      · cases h; exact thrower_sub ht
      · cases h
    · cases h
  · cases h

omit [Holds H.State] in
theorem stops_quiet {V : View} {c₁ c₂ : Config M H} {why : Stop} {k : Nat} (h : seenByProgram P k (.stop why c₁) = .next c₂) (hf : V.NoneBusy (c₁.frames.drop 1)) : V.NoneBusy c₂.frames := by
  cases why with
  | limit which =>
    unfold seenByProgram at h
    split at h
    · next hl =>
      unfold returnValue at h
      split at h
      · next hd => cases h; exact noneAsks_deliver (fun g hg => hf g (limit_sub hl g hg)) hd
      · cases h
    · cases h
  | _ => cases h

omit [Holds H.State] in
theorem stops_known {c₁ c₂ : Config M H} {why : Stop} {k : Nat} {f : H.Choice → Option (Config M H)} : seenByProgram P k (.stop why c₁) ≠ .needs c₂ f := fun h => by
  cases why with
  | limit which =>
    unfold seenByProgram at h
    split at h
    · unfold returnValue at h; split at h <;> cases h
    · cases h
  | _ => cases h

/-- When an instruction reaches a limit, an algorithm below gets the error, if there is a step at all. -/
theorem Before.stops (b : Before hM hA S out T c) (hP : Suits P (beforehand (refsOf S) out)) {alg : AlgId} {pc : Nat} {i : Instr} (r : Runs1 P c alg pc L dst fs p i) {x : Option H.Choice} (h : Step P H c x c')
    {why : Fault} (he : exec alg pc L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store i = stopHere alg pc L dst fs c.context c.agent c.host (c.steps + 1) p why c.store) : Comes hM hA S out T c' := by
  have e := step_of_runs1 (H := H) r
  rw [he] at e
  have hs := seenByProgram_ends (k := c.steps + 1) hP (x := stopHere alg pc L dst fs c.context c.agent c.host (c.steps + 1) p why c.store) (σ := c.store) (G := now hM hA S out T c.store) ⟨b.fineAt r, .refl _⟩
  rw [← e] at hs
  have under : (beforehand (refsOf S) out).NoneBusy fs := by have := b.below; rw [r.frames] at this; exact this
  rcases step_spec.1 h with ⟨e', _⟩ | ⟨k, y, e', _, _⟩
  · rw [e'] at hs
    exact ⟨_, fun _ => .inl, b.next hs.1 (stops_quiet (e.symm.trans e') under)⟩
  · exact absurd (e.symm.trans e') stops_known

/-- What loses a target has cells. -/
theorem cells_of_taken {σ : M.Store} {isTaken : Value M → Bool} {r : Ref} (h : Garbage.hasTaken σ isTaken r = true) : (M.field σ r n%"Cells").refs ≠ [] := fun hn => by
  unfold Garbage.hasTaken Garbage.elemsOf at h
  split at h
  · next he => rw [he] at hn; cases hn
  · cases h

omit [Holds H.State] in
/-- It has the host choose. -/
theorem exec_choice (hP : Weakly P) {c : Config M H} : exec collector 4 L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store (.call 3 (.alg n%"#garbageToTake") [.var 2]) =
    answered collector 4 L dst fs c.context c.agent (c.steps + 1) p P 3 c.store c.host (H.op n%"#garbageToTake" [local? L 2] (c.steps + 1) c.store c.host) := by
  simp only [exec, evalArgs, prependTo, callWith, tooMuch, resolve, enter]
  rw [show (env P c fs).prog.def? n%"#garbageToTake" = some .host from hP.hosts.1]; rfl

omit [Holds H.State] in
/-- It makes a List. -/
theorem exec_list {c : Config M H} : exec collector 5 L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store (.eval 4 (.list [])) =
    .next { tick c with frames := .alg collector 6 (setLocal L 4 (.list (M.alloc c.store n%"List" []).1)) dst :: fs, store := M.setElems (M.alloc c.store n%"List" []).2 (M.alloc c.store n%"List" []).1 [] } := by
  simp only [exec, eval, evalAll]; rfl

section
variable (b : Before hM hA S out T c) (hP : Weakly P) {x : Option H.Choice} (h : Step P H c x c')
include b hP h

/-- spec 013 FR5: the algorithm that collects asks whether there is something to collect, and returns when there is not. -/
theorem collects_start {pc : Nat} {i : Instr} (r : Runs1 P c collector pc L dst fs p i) (hp : pc < 3) (hi : ∃ e, i = .ret (.lit (.enum e)) ∨ i = .branch (.is (.var 1) (.lit (.enum e))) 1 ∧ pc = 1) :
    Comes hM hA S out T c' := by
  have all := top_start hp (b.top r)
  have ready := b.ready r fun j t ht _ => all j t ht
  have here : (now hM hA S out T c.store).Here c.store L := fun t ht => by
    obtain ⟨j, hj⟩ := mem_locals.1 (mem_refs_vals.1 ht)
    exact now_has.2 (all j t hj)
  obtain ⟨e, rfl | ⟨rfl, rfl⟩⟩ := hi
  · exact b.goes hP.suits r h (returned_ends (p := p) ready (eval_gives (.lit (.enum e)) rfl (ready.around hP.suits) here b.fine.good)) nofun nofun
  · refine b.goes hP.suits r h (branchOn_ends ready (fun j t ht _ => now_has.2 (all j t ht)) (test_keeps (.is (.var 1) (.lit (.enum e))) rfl (ready.around hP.suits) here b.fine.good)) (fun pc' hm => ?_) nofun
    simp only [nexts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact not_six (by decide) (by decide)

/-- spec 013 FR5: it finds garbage, which is nobody's. -/
theorem collects_garbage (r : Runs1 P c collector 3 L dst fs p (.eval 2 (.prim .garbage [.var 1]))) : Comes hM hA S out T c' := by
  refine b.either hP.suits r h ?_ (fun pc' hm => by rw [List.mem_singleton.1 hm]; exact not_six (by decide) (by decide)) nofun
  have he : eval (env P c fs) L (.prim .garbage [.var 1]) c.store = Prim.garbage (env P c fs) [local? L 1] c.store := by rw [eval, evalArgs, evalArgs]; rfl
  simp only [exec, he]
  rcases garbage_result (E := env P c fs) (args := [local? L 1]) (σ := c.store) with ⟨why, e⟩ | ⟨vs, e⟩
  · rw [e]; exact .inl ⟨b.fineAt r, .refl _⟩
  · rw [e]
    obtain ⟨hl, _, _⟩ := leaks_list hM c.store n%"List" vs
    refine .inr (.inl ⟨_, rfl, b.same r (b.sound.leaks hl) ((top_iff (by decide)).2 fun i hi t hr => ?_) (fun r hr => (hl.old r hr).1) (fun r hr => fields_of_cell (hl.old r (b.sound.there r hr)).2)
      (not_six (by decide) (by decide))⟩)
    rcases local_cases hr with ⟨rfl, _⟩ | ⟨_, hr⟩
    · exact absurd hi (by decide)
    · exact (top_iff (Nat.le_refl 3)).1 (b.top r) i hi _ hr

/-- spec 013 FR5: the host chooses what to take, and keeps nothing of it. -/
theorem collects_choice (hC : ChoosesBlindly H) (r : Runs1 P c collector 4 L dst fs p (.call 3 (.alg n%"#garbageToTake") [.var 2])) : Comes hM hA S out T c' := by
  refine b.either hP.suits r h ?_ (fun pc' hm => by rw [List.mem_singleton.1 hm]; exact not_six (by decide) (by decide)) nofun
  have top₄ := (top_iff (by decide)).1 (b.top r)
  -- whatever it answers, the locals behind the first five stay
  have next {v : Value M} {τ : M.Store} {s : H.State} (hl : Leaks c.store τ) (hs : ∀ t ∈ Holds.refs s, t ∈ Holds.refs c.host) :
      Comes hM hA S out T { tick c with frames := .alg collector 5 (setLocal L 3 v) dst :: fs, store := τ, host := s } := by
    refine b.put r (b.sound.leaks hl) ((top_iff (by decide)).2 fun i hi t ht => ?_) (fun t ht => (hl.old t ht).1) ?_ (fun t ht => now_has.1 (b.fine.host t (hs t ht)))
      (fun _ => ⟨nofun, nofun⟩)
    · rcases local_cases ht with ⟨rfl, _⟩ | ⟨_, ht⟩
      · exact absurd hi (by decide)
      · exact top₄ i hi t ht
    · rw [fields_of_cell (hl.old _ b.fine.whole.1).2]; exact b.agentFields
  rw [exec_choice hP]
  cases ho : H.op n%"#garbageToTake" [local? L 2] (c.steps + 1) c.store c.host with
  | value v τ s =>
    obtain ⟨hl, hs⟩ := hC.value ho
    exact .inr (.inl ⟨_, rfl, next hl hs⟩)
  | call a vs τ s => exact absurd ho hC.call
  | choose answer =>
    refine .inr (.inr ⟨_, _, rfl, fun y c₁ hy => ?_⟩)
    split at hy
    · next v τ s ha => cases hy; obtain ⟨hl, hs⟩ := hC.choose ho ha; exact next hl hs
    · cases hy
  | stop why => exact .inl ⟨⟨b.fine.good, (b.fineAt r).frames, b.fine.context, b.fine.agent, b.fine.whole, b.fine.host⟩, .refl _⟩

omit hP in
/-- spec 013 FR5: it makes a List for the registries, which nobody else has. -/
theorem collects_list (r : Runs1 P c collector 5 L dst fs p (.eval 4 (.list []))) : Comes hM hA S out T c' := by
  have hs := step_of_runs1 (H := H) r
  rw [exec_list] at hs
  have hc' : c' = { tick c with frames := .alg collector 6 (setLocal L 4 (.list (M.alloc c.store n%"List" []).1)) dst :: fs, store := M.setElems (M.alloc c.store n%"List" []).2 (M.alloc c.store n%"List" []).1 [] } := by
    rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, _⟩
    · rw [e] at hs; cases hs; rfl
    · rw [e] at hs; cases hs
  subst hc'
  obtain ⟨hl, hn, hh⟩ := leaks_list hM c.store n%"List" []
  refine b.put r (s := c.host) (b.sound.leaks hl) ((top_iff (by decide)).2 fun i hi t ht => ?_) (fun t ht => (hl.old t ht).1) (by rw [fields_of_cell (hl.old _ b.fine.whole.1).2]; exact b.agentFields)
    (fun t ht => now_has.1 (b.fine.host t ht)) fun _ => ⟨fun _ q hq => ?_, nofun⟩
  · rcases local_cases ht with ⟨rfl, _⟩ | ⟨_, ht⟩
    · exact absurd hi (by decide)
    · exact (top_iff (by decide)).1 (b.top r) i hi t ht
  · rcases local_set L 4 (.list (M.alloc c.store n%"List" []).1 : Value M) with e | e <;> rw [e] at hq <;> cases hq
    refine ⟨fun ht => hn (b.sound.there _ ht), ?_, fun t f ht hf hm => ?_⟩
    · have hk := hM.setElems (M.alloc c.store n%"List" []).2 (M.alloc c.store n%"List" []).1 []
      rw [elems_at, hk.cells, ite_eq_left rfl]
      cases cellAt (M.alloc c.store n%"List" []).2 (M.alloc c.store n%"List" []).1 <;> rfl
    · rw [fields_of_cell (hl.old t (b.sound.there t ht)).2] at hm
      -- a List that holds something weakly was there
      have aside : isAside f = true ∧ f ≠ n%"UnregisterToken" ∧ f ≠ n%"WeakRefTarget" := by rcases hf with rfl | rfl <;> decide
      rcases b.sound.aside t _ ht hm aside.1 with h' | h' | ⟨h', _⟩ | ⟨_, l, e, hl, _⟩ | ⟨_, l, e, hl, _⟩
      · exact hn (b.sound.there _ (h' _ (.head _)))
      · exact absurd h' aside.2.1
      · exact absurd h' aside.2.2
      · cases e; exact hn hl
      · cases e; exact hn hl

/-- spec 013 FR5: when it takes the garbage, nothing comes to anybody. What loses a target is a registry that can be got to, or one that is out of reach. -/
theorem collects_taking (r : Runs1 P c collector 6 L dst fs p takes) : Comes hM hA S out T c' := by
  have own := b.own
  rw [r.frames] at own
  have own := (own rfl).1 rfl
  have top₆ := (top_iff (by decide)).1 (b.top r)
  have run : exec collector 6 L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store takes =
      acted collector 6 L dst fs c.context c.agent c.host (c.steps + 1) p (Act.takeGarbage (env P c fs) [local? L 3, local? L 1, local? L 4] c.store c.context) := by
    have args : evalArgs (env P c fs) L [.var 3, .var 1, .var 4] c.store = .ok [local? L 3, local? L 1, local? L 4] c.store := by simp only [evalArgs, prependTo]
    unfold takes
    simp only [exec, args]; rfl
  have cases_ : (∃ why, Act.takeGarbage (env P c fs) [local? L 3, local? L 1, local? L 4] c.store c.context = .fail why c.store) ∨
      ∃ (q : Ref) (t : Garbage.Taking M), local? L 4 = .list q ∧ Act.takeGarbage (env P c fs) [local? L 3, local? L 1, local? L 4] c.store c.context =
        .ok (M.setElems (Garbage.take t.isTaken t.holders c.store) q (M.elems (Garbage.take t.isTaken t.holders c.store) q ++ (t.holders.filter (Garbage.hasTaken c.store t.isTaken)).map .obj)) c.context := by
    unfold Act.takeGarbage
    split
    · next chosen held q home he _ =>
      simp only [List.cons.injEq, and_true] at he
      unfold Garbage.collect
      cases ht : Garbage.together home c.store _ _ with
      | none => exact .inl ⟨_, rfl⟩
      | some t => exact .inr ⟨q, t, he.2.2, rfl⟩
    · exact .inl ⟨_, rfl⟩
  rcases cases_ with ⟨why, e⟩ | ⟨q, t, hq, e⟩
  · rw [e] at run; exact b.stops hP.suits r h run
  · rw [e] at run
    obtain ⟨hn, hempty, hnot⟩ := own q hq
    have he := empties_take hM (isTaken := t.isTaken) t.holders c.store
    have change := hM.setElems (Garbage.take t.isTaken t.holders c.store) q (M.elems (Garbage.take t.isTaken t.holders c.store) q ++ (t.holders.filter (Garbage.hasTaken c.store t.isTaken)).map .obj)
    have hel := ElemsOnly.of_changes change fun _ => rfl
    have sound := b.sound.empties he
    have same {l : Ref} (hl : l ≠ q) : M.elems (M.setElems (Garbage.take t.isTaken t.holders c.store) q (M.elems (Garbage.take t.isTaken t.holders c.store) q ++
        (t.holders.filter (Garbage.hasTaken c.store t.isTaken)).map .obj)) l = M.elems (Garbage.take t.isTaken t.holders c.store) l := by rw [elems_at, change.cells, ite_eq_right hl, ← elems_at]
    have weak {o l : Ref} {f : Name} (ho : T o) (hf : f = n%"WeakMapData" ∨ f = n%"WeakSetData") (hm : (f, .list l) ∈ M.fields (Garbage.take t.isTaken t.holders c.store) o) : l ≠ q := fun e => by
      subst e
      rcases he.names o _ hm with hm | ⟨e, _⟩
      · exact hnot o f ho hf hm
      · cases e
    have sound₂ := sound.elems hel (fun o ho v hv u hu => by
        rw [same fun e => hn (e ▸ ho)] at hv
        obtain ⟨y, hy, hu⟩ := mem_cell_elems (V := beforehand (refsOf S) out) (σ := Garbage.take t.isTaken t.holders c.store) (r := o) (t := u) (List.mem_flatMap.2 ⟨v, hv, hu⟩)
        exact sound.shut ho hy u hu)
      (fun o l ho _ hm hw w h => by rw [same (weak ho (.inl rfl) hm)] at h; exact hw w h) (fun o l ho _ hm hw w h => by rw [same (weak ho (.inr rfl) hm)] at h; exact hw w h)
    have agent : ∀ u ∈ Holds.refs (M.fields (Garbage.take t.isTaken t.holders c.store) c.agent), T u := fun u hu => by
      obtain ⟨p, hp, hu⟩ := List.mem_flatMap.1 hu
      rcases he.names _ p hp with hp | ⟨e, _⟩
      · exact b.agentFields u (List.mem_flatMap.2 ⟨p, hp, hu⟩)
      · have hu : u ∈ p.2.refs := hu
        rw [e] at hu; cases hu
    have comes := b.put r (pc' := 7) (L' := L) (s := c.host) sound₂ ((top_iff (by decide)).2 top₆) (fun u hu => hel.has.2 (by unfold Has; rw [he.next]; exact hu)) (by rw [hel.fields]; exact agent)
      (fun u hu => now_has.1 (b.fine.host u hu)) fun _ => ⟨nofun, fun _ q' hq' v hv u hu => ?_⟩
    · have hs := step_of_runs1 (H := H) r
      rw [run] at hs
      rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, _⟩
      · rw [e] at hs; cases hs; exact comes
      · rw [e] at hs; cases hs
    · rw [hq] at hq'; cases hq'
      have hv : v ∈ M.elems (Garbage.take t.isTaken t.holders c.store) q ∨ v ∈ (t.holders.filter (Garbage.hasTaken c.store t.isTaken)).map (.obj · : Ref → Value M) := by
        rw [elems_at, change.cells, ite_eq_left rfl] at hv
        cases hx : cellAt (Garbage.take t.isTaken t.holders c.store) q with
        | none => rw [hx] at hv; cases hv
        | some y => rw [hx] at hv; exact List.mem_append.1 hv
      rcases hv with hv | hv
      · rcases he.less.elems q v hv with hv | rfl
        · rw [hempty] at hv; cases hv
        · cases hu
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hv
        rw [List.mem_singleton.1 hu]
        rcases b.sound.rest o with h | h | h
        · exact .inl h
        · exact .inr h
        · exact absurd h (cells_of_taken (List.mem_filter.1 ho).2)

/-- spec 013 FR5: it goes through the registries. -/
theorem collects_elements (r : Runs1 P c collector 7 L dst fs p (.eval 6 (.elements (.var 4)))) : Comes hM hA S out T c' := by
  refine b.either hP.suits r h ?_ (fun pc' hm => by rw [List.mem_singleton.1 hm]; exact not_six (by decide) (by decide)) nofun
  have own := b.own
  rw [r.frames] at own
  have own := (own rfl).2 rfl
  have top₇ := (top_iff (by decide)).1 (b.top r)
  simp only [exec, eval]
  have put {v : Value M} (hv : ∀ t ∈ v.refs, T t ∨ out t) : Comes hM hA S out T { tick c with frames := .alg collector 8 (setLocal L 6 v) dst :: fs, store := c.store } :=
    b.same r b.sound ((top_iff (by decide)).2 fun i hi t ht => (local_cases ht).elim (fun h => hv t h.2) fun h => top₇ i hi t h.2) (fun _ h => h) (fun _ _ => rfl) (not_six (by decide) (by decide))
  have stop (why : Fault) : (now hM hA S out T c.store).Ends c.store (stopHere (H := H) collector 7 L dst fs c.context c.agent c.host (c.steps + 1) p why c.store) := ⟨b.fineAt r, .refl _⟩
  cases hq : local? L 4 with
  | list q => exact .inr (.inl ⟨_, rfl, put fun t ht => by obtain ⟨v, hv, ht⟩ := Val.mem_refsOfList.1 ht; exact own q hq v hv t ht⟩)
  | interval a n d => exact .inr (.inl ⟨_, rfl, put nofun⟩)
  | _ => exact .inl (stop _)

/-- spec 013 FR5: to the next one, or to the end. -/
theorem collects_next (r : Runs1 P c collector 8 L dst fs p (.next 5 6 2)) : Comes hM hA S out T c' := by
  refine b.either hP.suits r h ?_ (fun pc' hm => ?_) nofun
  · have top₈ := (top_iff (by decide)).1 (b.top r)
    simp only [exec, nextOf]
    cases hv : (local? L 6).visit with
    | none => exact .inl ⟨b.fineAt r, .refl _⟩
    | some o =>
      cases o with
      | none => exact .inr (.inl ⟨_, rfl, b.same r b.sound ((top_iff (by decide)).2 top₈) (fun _ h => h) (fun _ _ => rfl) (not_six (by decide) (by decide))⟩)
      | some o =>
        obtain ⟨v, rest⟩ := o
        have hs := visit_sub hv
        refine .inr (.inl ⟨_, rfl, b.same r b.sound ((top_iff (by decide)).2 fun i hi t ht => ?_) (fun _ h => h) (fun _ _ => rfl) (not_six (by decide) (by decide))⟩)
        rcases local_cases ht with ⟨_, ht⟩ | ⟨_, ht⟩
        · exact top₈ 6 (by decide) t (hs.1 t ht)
        · rcases local_cases ht with ⟨_, ht⟩ | ⟨_, ht⟩
          · exact top₈ 6 (by decide) t (hs.2 t ht)
          · exact top₈ i hi t ht
  · simp only [nexts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact not_six (by decide) (by decide)

theorem collects_loop (r : Runs1 P c collector 10 L dst fs p (.loop 2)) : Comes hM hA S out T c' := by
  refine b.either hP.suits r h (.inr (.inl ⟨_, rfl, ?_⟩)) (fun pc' hm => by rw [List.mem_singleton.1 hm]; exact not_six (by decide) (by decide)) nofun
  exact b.same r b.sound ((top_iff (by decide)).2 ((top_iff (by decide)).1 (b.top r))) (fun _ h => h) (fun _ _ => rfl) (not_six (by decide) (by decide))

theorem collects_end {e : Name} (r : Runs1 P c collector 11 L dst fs p (.ret (.lit (.enum e)))) : Comes hM hA S out T c' := by
  have g : (now hM hA S out T c.store).Gives c.store (eval (env P c fs) L (.lit (.enum e)) c.store) := by rw [eval]; exact ⟨b.fine.good, .refl _, by rw [in_enum]; trivial⟩
  have top₁ : Top S out T collector (11 + 1) L := (top_iff (by decide)).2 ((top_iff (by decide)).1 (b.top r))
  exact b.goes hP.suits r h (returned_ends (H := H) (dst := dst) (k := c.steps + 1) (p := p) (b.ready r top₁) g) nofun nofun

/-- spec 013 FR5: a registry that is out of reach is asked for, or what is called can be got to. -/
theorem collects_asks (hH : HostKeeps H) (r : Runs1 P c collector 9 L dst fs p (.call 7 (.alg n%"HostEnqueueFinalizationRegistryCleanupJob") [.var 5])) :
    Comes hM hA S out T c' ∨ ∃ t, Asks P c t ∧ out t := by
  by_cases ho : ∃ t ∈ (local? L 5).refs, out t
  · obtain ⟨t, ht, ho⟩ := ho
    refine .inr ⟨t, ⟨local? L 5, ?_, ht⟩, ho⟩
    unfold nextCall
    rw [r.frames]
    simp only [r.fetch, evalArgs, prependTo]
  · have g : (now hM hA S out T c.store).Gives c.store (evalArgs (env P c fs) L [.var 5] c.store) := by
      rw [evalArgs, evalArgs]
      refine prependTo_gives (nothing_gives b.fine.good) fun t ht => now_has.2 ?_
      exact ((top_iff (by decide)).1 (b.top r) 5 (by decide) t ht).resolve_right fun h => ho ⟨t, ht, h⟩
    have top₁ : Top S out T collector (9 + 1) L := (top_iff (by decide)).2 ((top_iff (by decide)).1 (b.top r))
    exact .inl (b.goes hP.suits r h (callWith_ends (H := H) (dst := dst) (k := c.steps + 1) (p := p) (d := 7) (f := .alg n%"HostEnqueueFinalizationRegistryCleanupJob") (b.ready r top₁) hP.suits hH rfl g)
      (fun pc' hm => by rw [List.mem_singleton.1 hm]; exact not_six (by decide) (by decide)) nofun)

end

end Ecma.Machine.Addresses
