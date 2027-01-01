import Wasm.Steps.Calls

/-!
# Exceptions

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

theorem plain_throw {x : Idx} : Plain (.THROW x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

theorem later_on (c : Config) (a : ExnAddr) (blocks : List Block) : Later (throwing.on c a blocks) := trivial

theorem later_caught (c : Config) (a : ExnAddr) (cs : List Catch) (b : Block) (blocks : List Block) : Later (throwing.caughtBy c a cs b blocks) := by
  unfold throwing.caughtBy
  split
  · exact later_branch _ _
  · trivial

theorem later_out (c : Config) (a : ExnAddr) : Later (throwing.out c a) := by unfold throwing.out; split <;> trivial

theorem later_throwing (c : Config) (a : ExnAddr) : Later (throwing c a) := by
  unfold throwing
  simp only
  split
  · split
    · trivial
    · trivial
    · exact later_caught _ _ _ _ _
    · split <;> trivial
    · split
      · trivial
      · split
        · split
          · exact later_caught _ _ _ _ _
          · trivial
        · split
          · exact later_out _ _
          · trivial
  · split
    · trivial
    · exact later_out _ _

theorem tag_eq (x : Idx) : Spec.tag c.state x = (c.frame.home.tags[x.toNat]?).bind fun a => (c.store.tags[a]?).map fun d => ⟨d.toTypeUse⟩ := by
  show (c.frame.home.tags.toList[x.toNat]?).bind (fun a => (c.store.tags.toList.map fun d => (⟨d.toTypeUse⟩ : TagInst))[a]?) = _
  rw [Array.getElem?_toList]
  simp only [List.getElem?_map, Array.getElem?_toList]

theorem state_thrown (e : Exn) : (c.withExn e).state = Spec.add_exninst c.state e.spec := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  simp only [Config.state, Config.withExn, Spec.add_exninst, Spec.sof, Spec.fof, Spec.store, Spec.frame, Store.spec, Array.toList_push, List.map_append, List.map_cons, List.map_nil]

theorem exns_size : (Spec.s c.state).EXNS.length = c.store.exns.size := by show (c.store.exns.toList.map Exn.spec).length = _; rw [List.length_map, Array.length_toList]

theorem tagShape_iff {x : Idx} {a : TagAddr} {n : Nat} : tagShape c x = some (a, n) ↔ ∃ d ts, c.frame.home.tags[x.toNat]? = some a ∧ c.store.tags[a]? = some d ∧ expand d = some (.FUNC ts []) ∧ ts.length = n := by
  unfold tagShape
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b, h₁, d, h₂, h₃⟩
    split at h₃
    · next ts e => cases h₃; exact ⟨d, ts, h₁, h₂, e, rfl⟩
    · cases h₃
  · rintro ⟨d, ts, h₁, h₂, e, rfl⟩
    exact ⟨a, h₁, d, h₂, by rw [e]⟩

theorem as_def (d : DefType) : Spec.as_deftype d.toTypeUse = some d := by cases d; rfl

/-- spec 016 FR16: `throw`, which makes the exception and throws it. -/
theorem does_throw_tag (good : GoodBlocks c) {x : Idx} : Does H P.choices (c.taking (.THROW x)) (exec P (.THROW x) c) := by
  have step : exec P (.THROW x) c = (tagShape c x).bind fun q => (split q.2 c.frame.vals).bind fun r => throwing (c.withExn ⟨q.1, r.1.reverse⟩) c.store.exns.size := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
  rw [step]
  have only {vs z' o} (r : Redex H P.choices c.state vs (.THROW x) z' o) : ∃ a n, tagShape c x = some (a, n) ∧ vs.length = n ∧ z' = (c.withExn ⟨a, vs⟩).state ∧ o = thrown c.store.exns.size := by
    cases r with
    | throw l g as len exp addr tag exn =>
      subst exn addr
      rw [tag_eq] at g
      have tag : c.frame.home.tags.toList[x.toNat]? = some _ := tag
      rw [Array.getElem?_toList] at tag
      rw [tag, Option.bind_some] at g
      obtain ⟨d, there, rfl⟩ := Option.map_eq_some_iff.mp g
      rw [as_def] at as
      cases as
      exact ⟨_, _, tagShape_iff.mpr ⟨_, _, tag, there, expand_iff.mp exp, len⟩, l, by rw [state_thrown]; rfl, by rw [exns_size]⟩
  cases shape : tagShape c x with
  | none =>
    refine does_nothing plain_throw fun ws vs z' o e r => ?_
    obtain ⟨_, _, h, _⟩ := only r; rw [shape] at h; cases h
  | some q =>
    obtain ⟨a, n⟩ := q
    obtain ⟨d, ts, tag, there, exp, len⟩ := tagShape_iff.mp shape
    simp only [Option.bind_some]
    cases s : split n c.frame.vals with
    | none =>
      refine does_nothing plain_throw fun ws vs z' o e r => ?_
      obtain ⟨_, _, h, l, _⟩ := only r
      cases shape.symm.trans h
      have := split_iff.mpr ⟨e, show vs.reverse.length = n by rw [List.length_reverse, l]⟩
      rw [s] at this; cases this
    | some r =>
      obtain ⟨taken, below⟩ := r
      obtain ⟨e, l⟩ := split_iff.mp s
      simp only [Option.bind_some]
      refine does_one plain_throw (ws := below) (vs := taken.reverse) (z' := (c.withExn ⟨a, taken.reverse⟩).state) (o := thrown c.store.exns.size) (by rw [List.reverse_reverse]; exact e) ?_ (fun ws' vs' z'' o' e' r' => ?_) ?_ (later_throwing _ _)
      · rw [state_thrown]
        refine .throw (n := n) (taginst := ⟨d.toTypeUse⟩) (by rw [List.length_reverse, l]) (by rw [tag_eq, tag, Option.bind_some, there]; rfl) (as_def d) len (expand_iff.mpr exp) exns_size.symm (Array.getElem?_toList.trans tag) rfl
      · obtain ⟨_, _, h, l', rfl, rfl⟩ := only r'
        cases shape.symm.trans h
        have := split_iff.mpr ⟨e', show vs'.reverse.length = n by rw [List.length_reverse, l']⟩
        cases s.symm.trans this
        rw [List.reverse_reverse]; exact ⟨rfl, rfl, rfl⟩
      · exact does_throw (c := c.withExn ⟨a, taken.reverse⟩) good (us := below.reverse) (is := c.frame.code)

/-! ## An exception that is on the stack -/

/-- No rule takes these in the code away: an exception on its way, without the exception. -/
theorem throw_nothing {P : Choices} (no : ∀ vs, c.frame.vals ≠ .REF_NULL_ADDR :: vs) (no' : ∀ a vs, c.frame.vals ≠ .REF_EXN_ADDR a :: vs) : Stays H P c.state (valueCode c.frame.vals.reverse ++ .THROW_REF :: c.frame.code) := by
  have last {us : List Val} {w : Val} (e : c.frame.vals.reverse = us ++ [w]) : c.frame.vals = w :: us.reverse := by rw [← List.reverse_reverse c.frame.vals, e]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z', o⟩ s
    cases (step_at (i := .THROW_REF) rfl).mp s with
    | @rule ws vs _ _ e r =>
      cases r with
      | throw_ref_null => exact no _ (last e)
    | trap e => cases e
    | @exception ws vs a _ _ _ e => exact no' a _ (last e)
  · exact quiet_at rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]
  · intro o
    have lone : ∀ a, c.frame.vals.reverse ≠ [.REF_EXN_ADDR a] := fun a e => no' a _ (last (us := []) e)
    generalize c.frame.vals.reverse = us at lone
    unfold exitOf
    rw [front_at rfl]
    rcases us with _ | ⟨u, _ | ⟨w, us⟩⟩
    · cases c.frame.code <;> rfl
    · cases u with
      | REF_EXN_ADDR a => exact (lone a rfl).elim
      | _ => cases c.frame.code <;> rfl
    · cases u <;> cases c.frame.code <;> rfl
  · intro n out l
    generalize m : valueCode c.frame.vals.reverse ++ .THROW_REF :: c.frame.code = v at l
    cases l with
    | values => exact values_ne rfl m.symm
    | return_ => cases (first_unique rfl rfl m).2.1
    | call => cases (first_unique rfl rfl m).2.1
    | null => cases (first_unique rfl rfl m).2.1
    | trap => cases (first_unique (vs := []) (js := []) (j := .TRAP) rfl rfl m).2.1
    | exception => exact no' _ _ (last (us := []) (first_unique (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl rfl m).1)
  · rintro (⟨vs, e⟩ | e | ⟨a, e⟩)
    · exact values_ne rfl e.symm
    · cases (first_unique (vs := []) (js := []) (j := .TRAP) rfl rfl e).2.1
    · exact no' _ _ (last (us := []) (first_unique (vs := [.REF_EXN_ADDR a]) (js := []) (j := .THROW_REF) rfl rfl e).1)

/-- spec 016 FR16: `throw_ref`. -/
theorem does_throw_ref (good : GoodBlocks c) : Does H P.choices (c.taking .THROW_REF) (exec P .THROW_REF c) := by
  have step : exec P .THROW_REF c = match c.frame.vals with | .REF_NULL_ADDR :: _ => c.trap .nullException | .REF_EXN_ADDR a :: _ => throwing c a | _ => none := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    rcases va with _ | ⟨v, vs⟩
    · rfl
    · cases v <;> rfl
  rw [step]
  have nothing (no : ∀ vs, c.frame.vals ≠ .REF_NULL_ADDR :: vs) (no' : ∀ a vs, c.frame.vals ≠ .REF_EXN_ADDR a :: vs) : Does H P.choices (c.taking .THROW_REF) none := ⟨_, .here, (throw_nothing no no').at_ c⟩
  cases e : c.frame.vals with
  | nil => exact nothing (by rw [e]; simp) (by rw [e]; simp)
  | cons v vs =>
    cases v with
    | REF_NULL_ADDR =>
      have before : c.taking .THROW_REF = c.at_ (valueCode (vs.reverse ++ [.REF_NULL_ADDR]) ++ .THROW_REF :: c.frame.code) := by unfold Config.taking; rw [e, List.reverse_cons]
      have here : Goes H P.choices (c.taking .THROW_REF) (c.at_ (valueCode vs.reverse ++ ([.TRAP] ++ c.frame.code))) := by
        rw [before]
        refine goes_inCallers (goes_inBlocks (.one (quiet_at rfl (by simp) fun b m => by cases b <;> simp [Around.wrap]) ((step_at (i := .THROW_REF) rfl).mpr (.rule rfl .throw_ref_null)) fun ⟨z', o⟩ s => ?_))
        cases (step_at (i := .THROW_REF) rfl).mp s with
        | @rule ws us _ _ e' r =>
          cases r with
          | throw_ref_null => obtain ⟨rfl, _⟩ := last_inj e'; rfl
        | trap e' => cases e'
        | @exception ws us a _ _ _ e' => cases (last_inj e').2
      exact (does_trap (H := H) (P := P) (c := c) .nullException vs.reverse).after here trivial
    | REF_EXN_ADDR a =>
      have before : c.taking .THROW_REF = c.at_ (valueCode vs.reverse ++ (thrown a ++ c.frame.code)) := by unfold Config.taking; rw [e]; simp [valueCode, Val.toInstr]
      rw [before]; exact does_throw good
    | _ => exact nothing (by rw [e]; simp) (by rw [e]; simp)

/-! ## `rethrow` -/

/-- A `rethrow` in these blocks, whose label is the one behind them: the exception is there instead. -/
theorem rethrow_in {a : ExnAddr} : ∀ (bs : List Block) {k : Nat} {l : List Instr} {l' : List Instr}, Spec.Rethrow a (k + bs.length) l l' → Spec.Rethrow a k (inBlocks bs l) (inBlocks bs l')
  | [], k, l, l', h => h
  | b :: bs, k, l, l', h => by
    refine rethrow_in bs (k := k) ?_
    have h : Spec.Rethrow a (k + bs.length + 1) l l' := h
    unfold Block.within Block.around
    cases b.handler with
    | none => simpa [wraps, Around.wrap] using Spec.Rethrow.label (vals := b.below.reverse) (n := b.arity) (instr_0s := b.again) (instr_1s := b.rest) h
    | table cs => simpa [wraps, Around.wrap] using Spec.Rethrow.handler (vals := b.below.reverse) (n := b.arity) (catchs := cs) (instr_1s := b.rest) (Spec.Rethrow.label (vals := []) (n := b.arity) (instr_0s := b.again) (instr_1s := []) h)
    | legacy cs => simpa [wraps, Around.wrap] using Spec.Rethrow.label (vals := b.below.reverse) (n := b.arity) (instr_0s := b.again) (instr_1s := b.rest) (Spec.Rethrow.legacy (vals := []) (n := b.arity) (clauses := cs) (instr_1s := []) h)
    | delegate x => simpa [wraps, Around.wrap] using Spec.Rethrow.label (vals := b.below.reverse) (n := b.arity) (instr_0s := b.again) (instr_1s := b.rest) (Spec.Rethrow.delegate (vals := []) (n := b.arity) (l := x) (instr_1s := []) h)
    | caught a' => simpa [wraps, Around.wrap] using Spec.Rethrow.label (vals := b.below.reverse) (n := b.arity) (instr_0s := b.again) (instr_1s := b.rest) (Spec.Rethrow.caught (vals := []) (n := b.arity) (a' := a') (instr_1s := []) h)

/-- Where a `rethrow` can be: what is rewritten is one place only. -/
theorem rethrow_only {a : ExnAddr} {us : List Val} {l : LabelIdx} {is : List Instr} {k : Nat} {out : List Instr} (h : Spec.Rethrow a k (valueCode us ++ .RETHROW l :: is) out) : l.toNat = k ∧ out = valueCode us ++ (thrown a ++ is) := by
  obtain ⟨us', i, is', e, ⟨x, rfl, rfl, rfl⟩ | ⟨b, m, m', rfl, _, _⟩⟩ := rethrow_front h
  · obtain ⟨rfl, e', rfl⟩ := first_unique rfl rfl e
    cases e'; exact ⟨rfl, rfl⟩
  · have := (first_unique rfl (b.no_value m) e).2.1
    cases b <;> cases this

theorem rethrow_wrap {a : ExnAddr} {b : Around} {us : List Val} {is m out : List Instr} {k : Nat} (h : Spec.Rethrow a k (valueCode us ++ b.wrap m :: is) out) :
    ∃ m', Spec.Rethrow a (match b with | .label .. => k + 1 | _ => k) m m' ∧ out = valueCode us ++ b.wrap m' :: is := by
  obtain ⟨us', i, is', e, ⟨x, rfl, _⟩ | ⟨b', m₁, m', rfl, r, rfl⟩⟩ := rethrow_front h
  · have := (first_unique (b.no_value m) rfl e).2.1
    cases b <;> cases this
  · obtain ⟨rfl, e', rfl⟩ := first_unique (b.no_value m) (b'.no_value m₁) e
    obtain ⟨rfl, rfl⟩ := wrap_inj e'
    exact ⟨m', r, rfl⟩

theorem rethrow_within {a : ExnAddr} {b : Block} {m out : List Instr} {k : Nat} (h : Spec.Rethrow a k (b.within m) out) : ∃ m', Spec.Rethrow a (k + 1) m m' ∧ out = b.within m' := by
  have two (o : Around) (no : ∀ n again, o ≠ .label n again) (h : Spec.Rethrow a k (valueCode b.below.reverse ++ (Around.label b.arity b.again).wrap [o.wrap m] :: b.rest) out) :
      ∃ m', Spec.Rethrow a (k + 1) m m' ∧ out = valueCode b.below.reverse ++ (Around.label b.arity b.again).wrap [o.wrap m'] :: b.rest := by
    obtain ⟨m₁, r₁, rfl⟩ := rethrow_wrap h
    obtain ⟨m', r, rfl⟩ := rethrow_wrap (b := o) (us := []) (is := []) r₁
    refine ⟨m', ?_, rfl⟩
    cases o with
    | label n again => exact (no n again rfl).elim
    | _ => exact r
  unfold Block.within Block.around at h ⊢
  cases e : b.handler with
  | none =>
    rw [e] at h
    obtain ⟨m', r, e'⟩ := rethrow_wrap (us := b.below.reverse) (is := b.rest) (b := .label b.arity b.again) (m := m) h
    exact ⟨m', r, e'⟩
  | table cs =>
    rw [e] at h
    obtain ⟨m₁, r₁, rfl⟩ := rethrow_wrap (us := b.below.reverse) (is := b.rest) (b := .handler b.arity cs) (m := [Around.wrap (.label b.arity b.again) m]) h
    obtain ⟨m', r, rfl⟩ := rethrow_wrap (b := .label b.arity b.again) (us := []) (is := []) r₁
    exact ⟨m', r, rfl⟩
  | legacy cs => rw [e] at h; exact two (.legacy b.arity cs) (by simp) h
  | delegate x => rw [e] at h; exact two (.delegate b.arity x) (by simp) h
  | caught a' => rw [e] at h; exact two (.caught b.arity a') (by simp) h

/-- The blocks that a `rethrow` in them goes through, one label each. -/
theorem rethrow_blocks {a : ExnAddr} : ∀ (bs : List Block) {m out : List Instr} {k : Nat}, Spec.Rethrow a k (inBlocks bs m) out → ∃ m', Spec.Rethrow a (k + bs.length) m m' ∧ out = inBlocks bs m'
  | [], _, _, _, h => ⟨_, h, rfl⟩
  | b :: bs, m, out, k, h => by
    obtain ⟨m₁, h₁, rfl⟩ := rethrow_blocks bs (m := b.within m) h
    obtain ⟨m', h₂, rfl⟩ := rethrow_within h₁
    exact ⟨m', h₂, rfl⟩

theorem inBlocks_append : ∀ (as bs : List Block) (m : List Instr), inBlocks (as ++ bs) m = inBlocks bs (inBlocks as m)
  | [], _, _ => rfl
  | a :: as, bs, m => inBlocks_append as bs (a.within m)

/-- Instructions that go nowhere by themselves. -/
def Firm (l : List Instr) : Prop := ∃ (us : List Val) (i : Instr) (is : List Instr), l = valueCode us ++ i :: is ∧ Solid i

theorem Firm.no_exit {z : State} {l : List Instr} : Firm l → ∀ o, exitOf z o l = none := fun ⟨_, _, _, e, solid⟩ o => e ▸ solid_no_exit solid o

theorem firm_wrap (o : Around) (m : List Instr) : Firm [o.wrap m] := ⟨[], _, [], rfl, solid_wrap o m⟩

theorem firm_within (b : Block) (m : List Instr) : Firm (b.within m) := by
  unfold Block.within
  rcases around_cases b with ⟨a, e⟩ | ⟨a, a', e⟩ <;> rw [e]
  · exact ⟨b.below.reverse, a.wrap m, b.rest, by simp [wraps], solid_wrap ..⟩
  · exact ⟨b.below.reverse, a'.wrap [a.wrap m], b.rest, by simp [wraps], solid_wrap ..⟩

theorem firm_blocks : ∀ (bs : List Block) {m : List Instr}, Firm m → Firm (inBlocks bs m)
  | [], _, h => h
  | b :: bs, m, _ => firm_blocks bs (firm_within b m)

/-- A block in which nothing has a step has none, if no exception of its own goes out again in it. -/
theorem within_waits {P : Choices} {z : State} {m : List Instr} (b : Block) (halts : ∀ d, ¬ Spec.Step H P ⟨z, m⟩ d) (firm : Firm m) (own : ∀ a m', b.handler = .caught a → ¬ Spec.Rethrow a 0 m m') : ∀ d, ¬ Spec.Step H P ⟨z, b.within m⟩ d := by
  have one (o : Around) (own : ∀ n a l', o = .caught n a → ¬ Spec.Rethrow a 0 m l') : ∀ d, ¬ Spec.Step H P ⟨z, [o.wrap m]⟩ d := by simpa using wrap_waits (us := []) (is := []) o halts own (firm.no_exit o)
  have two (o o' : Around) (own : ∀ n a l', o = .caught n a → ¬ Spec.Rethrow a 0 m l') (no : ∀ n a, o' ≠ .caught n a) : ∀ d, ¬ Spec.Step H P ⟨z, valueCode b.below.reverse ++ o'.wrap [o.wrap m] :: b.rest⟩ d :=
    wrap_waits o' (one o own) (fun n a _ e => (no n a e).elim) ((firm_wrap o m).no_exit o')
  unfold Block.within Block.around
  cases e : b.handler with
  | none => simpa [wraps] using wrap_waits (us := b.below.reverse) (is := b.rest) (.label b.arity b.again) halts (by simp) (firm.no_exit _)
  | table cs => simpa [wraps] using two (.label b.arity b.again) (.handler b.arity cs) (by simp) (by simp)
  | legacy cs => simpa [wraps] using two (.legacy b.arity cs) (.label b.arity b.again) (by simp) (by simp)
  | delegate x => simpa [wraps] using two (.delegate b.arity x) (.label b.arity b.again) (by simp) (by simp)
  | caught a => simpa [wraps] using two (.caught b.arity a) (.label b.arity b.again) (fun n a' l' e' => by cases e'; exact own _ l' e) (by simp)

theorem blocks_wait {P : Choices} {z : State} : ∀ (bs : List Block) {m : List Instr}, (∀ d, ¬ Spec.Step H P ⟨z, m⟩ d) → Firm m → (∀ j b a m', bs[j]? = some b → b.handler = .caught a → ¬ Spec.Rethrow a j m m') → ∀ d, ¬ Spec.Step H P ⟨z, inBlocks bs m⟩ d
  | [], _, halts, _, _ => halts
  | b :: bs, m, halts, firm, own => by
    refine blocks_wait bs (within_waits b halts firm fun a m' e => own 0 b a m' rfl e) (firm_within b m) fun j b' a m' e h r => ?_
    obtain ⟨m'', r', _⟩ := rethrow_within r
    exact own (j + 1) b' a m'' (by simpa using e) h r'

/-- Where no instruction of the innermost function has a step, nothing has. -/
theorem firm_stuck {P : Choices} {s : Wasm.Store} {f : Wasm.Frame} {n : Nat} {l : List Instr} (gs : List Frame) (halts : ∀ d, ¬ Spec.Step H P ⟨⟨s, f⟩, l⟩ d) (firm : Firm l) : Stuck H P (inCallers s n f gs l) := by
  cases gs with
  | nil => obtain ⟨us, i, is, rfl, solid⟩ := firm; exact ⟨halts, solid_no_result solid⟩
  | cons g gs =>
    have body : ∀ d, ¬ Spec.Step H P ⟨⟨s, f⟩, [.LABEL n [] l]⟩ d := by simpa [Around.wrap] using wrap_waits (us := []) (is := []) (.label n []) halts (by simp) (firm.no_exit _)
    exact Stays.inCallers gs (Stays.inBlocks g.blocks (by simpa using stays_frame (g := g.spec) body (fun out => solid_no_leave (us := []) (is := []) (i := .LABEL n [] l) rfl n out) g.vals.reverse g.code))

theorem firm_rethrow {us : List Val} {l : LabelIdx} {is : List Instr} : Firm (valueCode us ++ .RETHROW l :: is) := ⟨us, _, is, rfl, rfl⟩

/-- The rules for a clause in which nothing has a step and nothing goes out: only its exception goes out again. -/
theorem caught_rule {P : Choices} {z z' : State} {n : Nat} {a : ExnAddr} {m out : List Instr} {vs : List Val} (halts : ∀ d, ¬ Spec.Step H P ⟨z, m⟩ d) (firm : Firm m) (h : Redex H P z vs (.CAUGHT n a m) z' out) :
    ∃ m', vs = [] ∧ z' = z ∧ Spec.Rethrow a 0 m m' ∧ out = [.CAUGHT n a m'] := by
  have none_ := firm.no_exit (z := z) (.caught n a)
  cases h
  case rethrow r => exact ⟨_, rfl, rfl, r, rfl⟩
  all_goals first
    | exact (halts _ (by assumption)).elim
    | simp [exitOf, front_append, front, value?, thrownTo] at none_

/-- In the clause that caught it: the exception is thrown again where the `rethrow` stands, and nothing else can happen. -/
theorem goes_rethrow {P : Choices} {z : State} {us : List Val} {l : LabelIdx} {is : List Instr} {inner : List Block} {b : Block} {a : ExnAddr} (deep : inner.length = l.toNat) (h : b.handler = .caught a) :
    Goes H P ⟨z, b.within (inBlocks inner (valueCode us ++ .RETHROW l :: is))⟩ ⟨z, b.within (inBlocks inner (valueCode us ++ (thrown a ++ is)))⟩ := by
  have around (m : List Instr) : b.within m = valueCode b.below.reverse ++ (Around.label b.arity b.again).wrap [Around.wrap (.caught b.arity a) m] :: b.rest := by unfold Block.within Block.around; rw [h]; rfl
  have halts : ∀ d, ¬ Spec.Step H P ⟨z, inBlocks inner (valueCode us ++ .RETHROW l :: is)⟩ d := blocks_wait inner (halts_rethrow _) firm_rethrow fun j b' a' m' e _ r => by
    obtain ⟨rfl, _⟩ := rethrow_only r
    have := (List.getElem?_eq_some_iff.mp e).1
    omega
  have firm : Firm (inBlocks inner (valueCode us ++ .RETHROW l :: is)) := firm_blocks _ firm_rethrow
  have out {a' : ExnAddr} {k : Nat} {m' : List Instr} (r : Spec.Rethrow a' k (inBlocks inner (valueCode us ++ .RETHROW l :: is)) m') : k = 0 ∧ m' = inBlocks inner (valueCode us ++ (thrown a' ++ is)) := by
    obtain ⟨m'', r', rfl⟩ := rethrow_blocks inner r
    obtain ⟨e, rfl⟩ := rethrow_only r'
    exact ⟨by omega, rfl⟩
  have again : Spec.Rethrow a 0 (inBlocks inner (valueCode us ++ .RETHROW l :: is)) (inBlocks inner (valueCode us ++ (thrown a ++ is))) := rethrow_in inner (by rw [Nat.zero_add, deep]; exact .here rfl)
  have inside : Spec.Step H P ⟨z, [Around.wrap (.caught b.arity a) (inBlocks inner (valueCode us ++ .RETHROW l :: is))]⟩ ⟨z, [Around.wrap (.caught b.arity a) (inBlocks inner (valueCode us ++ (thrown a ++ is)))]⟩ :=
    (step_at (us := []) (is := []) ((Around.caught b.arity a).no_value _)).mpr (.rule (ws := []) (vs := []) rfl (.rethrow z again))
  refine .one (fun a' k out' r => ?_) ?_ fun e s => ?_
  · obtain ⟨m', r', _⟩ := rethrow_within r
    cases (out r').1
  · rw [around, around]; exact wrap_step _ inside _ _
  · rw [around] at s ⊢
    obtain ⟨z', l', s', rfl⟩ := wrap_only _ inside (by simp) s
    cases (step_at (us := []) (is := []) ((Around.caught b.arity a).no_value _)).mp s' with
    | rule e r =>
      obtain ⟨m', rfl, rfl, r', rfl⟩ := caught_rule halts firm r
      obtain ⟨_, rfl⟩ := out r'
      obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp e.symm
      rfl
    | trap e => cases e
    | exception e => simp [Around.wrap] at e

/-- spec 016 FR16: **`rethrow`** has its exception thrown again where it stands, if its label is one of a clause that caught it. -/
theorem does_rethrow (good : GoodBlocks c) {l : LabelIdx} : Does H P.choices (c.taking (.RETHROW l)) (exec P (.RETHROW l) c) := by
  have step : exec P (.RETHROW l) c = (c.frame.blocks[l.toNat]?).bind fun b => match b.handler with | .caught a => throwing c a | _ => none := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases va <;> (show (bl[l.toNat]?).bind _ = (bl[l.toNat]?).bind _; rfl)
  rw [step]
  have nothing (no : ∀ b a, c.frame.blocks[l.toNat]? = some b → b.handler ≠ .caught a) : Does H P.choices (c.taking (.RETHROW l)) none := by
    refine ⟨_, .here, firm_stuck c.callers (blocks_wait c.frame.blocks (halts_rethrow _) firm_rethrow fun j b a m' e h r => ?_) (firm_blocks _ firm_rethrow)⟩
    obtain ⟨rfl, _⟩ := rethrow_only r
    exact no b a e h
  cases at_ : c.frame.blocks[l.toNat]? with
  | none => exact nothing (by rw [at_]; simp)
  | some b =>
    simp only [Option.bind_some]
    cases h : b.handler with
    | caught a =>
      simp only
      obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.mp at_
      have blocks : c.frame.blocks = c.frame.blocks.take l.toNat ++ c.frame.blocks[l.toNat] :: c.frame.blocks.drop (l.toNat + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
      have g : Goes H P.choices ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks c.frame.blocks (valueCode c.frame.vals.reverse ++ .RETHROW l :: c.frame.code)⟩ ⟨⟨c.store.spec, c.frame.spec⟩, inBlocks c.frame.blocks (valueCode c.frame.vals.reverse ++ (thrown a ++ c.frame.code))⟩ := by
        rw [blocks, inBlocks_append, inBlocks_append]
        exact goes_inBlocks (bs := c.frame.blocks.drop (l.toNat + 1)) (goes_rethrow (by rw [List.length_take]; omega) h)
      exact Does.after (goes_inCallers g) (does_throw (c := c) good) (later_throwing _ _)
    | _ => exact nothing (by rw [at_]; rintro _ _ ⟨⟩; rw [h]; simp)

end Wasm.Machine
