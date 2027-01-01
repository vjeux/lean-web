import Wasm.Steps.Runs

/-!
# The values of constant expressions

A constant expression takes one step for each of its instructions, and nothing can happen in between: no choice, no trap and no call. So as many steps are enough, and the value that the machine finds is the one that
the source's `$Eval_expr` allows (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types Validation

variable {H : Host} {P : Profile}

/-- One of the instructions that stand in constant expressions. -/
def IsConstant (i : Instr) : Prop := ∃ C, Spec.Instr_const C i

/-- Only the values on the stack, structures and arrays are others. -/
structure Beside (c c' : Config) : Prop where
  code : c'.frame.code = c.frame.code
  blocks : c'.frame.blocks = c.frame.blocks
  callers : c'.callers = c.callers
  home : c'.frame.home = c.frame.home
  locals : c'.frame.locals = c.frame.locals

theorem beside_put (c : Config) (vs : List Val) : Beside c (c.put vs) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What a constant instruction does: a next configuration, or nothing. -/
def Calm (c : Config) (o : Option Next) : Prop := o = none ∨ ∃ c', o = some (.step c') ∧ Beside c c'

theorem calm_none {c : Config} : Calm c none := .inl rfl
theorem calm_put {c : Config} (vs : List Val) : Calm c (some (.step (c.put vs))) := .inr ⟨_, rfl, beside_put c vs⟩

theorem calm_bind {α : Type} {c : Config} {o : Option α} {f : α → Option Next} (h : ∀ a, Calm c (f a)) : Calm c (o.bind f) := by
  cases o with
  | none => exact calm_none
  | some a => exact h a

theorem calm_newStruct (c : Config) (x : Idx) (fields : Array FieldVal) (vs : List Val) : Calm c (c.newStruct x fields vs) := by
  unfold Config.newStruct
  exact calm_bind fun dt => .inr ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem calm_newArray (c : Config) (x : Idx) (fields : Array FieldVal) (vs : List Val) : Calm c (c.newArray x fields vs) := by
  unfold Config.newArray
  exact calm_bind fun dt => .inr ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem calm_same {c : Config} : Calm c (some (.step c)) := .inr ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An operator with one result at most does nothing but compute it. -/
theorem calm_binop {nt : NumType} {op : BinOp nt} (one : ∀ a b : Num_ nt, binop P.choices nt op a b = none ∨ ∃ r, binop P.choices nt op a b = some (.ofList [r])) (c : Config) : Calm c (compute P (.BINOP nt op) c) := by
  rw [compute_eq]
  generalize c.frame.vals = vals
  rcases vals with _ | ⟨v_2, _ | ⟨v_1, vs⟩⟩
  · exact calm_none
  · exact calm_none
  · cases e₁ : num? nt v_1 with
    | none => simp only [numeric, e₁, Option.bind_eq_bind, Option.bind_none]; exact calm_none
    | some a =>
      cases e₂ : num? nt v_2 with
      | none => simp only [numeric, e₁, e₂, Option.bind_eq_bind, Option.bind_some, Option.bind_none]; exact calm_none
      | some b =>
        rcases one a b with e | ⟨r, e⟩
        · have : numeric P.choices (.BINOP nt op) (v_2 :: v_1 :: vs) = none := by
            simp only [numeric, e₁, e₂, e, Option.bind_eq_bind, Option.bind_some]; rfl
          rw [this]; exact calm_none
        have : numeric P.choices (.BINOP nt op) (v_2 :: v_1 :: vs) = some (.ok ((Results.ofList [r]).map (.CONST nt)), vs) := by
          simp only [numeric, e₁, e₂, e, Option.bind_eq_bind, Option.bind_some]; rfl
        rw [this]
        exact calm_put _

theorem calm_exec {i : Instr} (h : IsConstant i) (c : Config) : Calm c (exec P i c) := by
  obtain ⟨C, h⟩ := h
  cases h with
  | @const nt n => rw [show exec P (.CONST nt n) c = _ from exec_value (.CONST nt n)]; exact calm_put _
  | @vconst vt n => rw [show exec P (.VCONST vt n) c = _ from exec_value (.VCONST vt n)]; exact calm_put _
  | @ref_null ht =>
    have : exec P (.REF_NULL ht) c = heap (.REF_NULL ht) c := by unfold exec; cases c.frame.vals <;> rfl
    rw [this]; unfold heap; cases c.frame.vals <;> exact calm_put _
  | ref_i31 =>
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    rcases va with _ | ⟨v, va⟩
    · exact calm_none
    · cases v with
      | CONST nt n => cases nt <;> first | exact calm_none | exact calm_put _
      | _ => exact calm_none
  | @ref_func x =>
    have : exec P (.REF_FUNC x) c = (c.frame.home.funcs[x.toNat]?).bind fun a => some (.step (c.put (.REF_FUNC_ADDR a :: c.frame.vals))) := by unfold exec heap; cases c.frame.vals <;> rfl
    rw [this]; exact calm_bind fun a => calm_put _
  | @struct_new x =>
    have : exec P (.STRUCT_NEW x) c = structNew c x c.frame.vals := by unfold exec heap; cases c.frame.vals <;> rfl
    rw [this]; unfold structNew
    exact calm_bind fun fts => calm_bind fun p => calm_bind fun fs => calm_newStruct ..
  | @struct_new_default x =>
    have : exec P (.STRUCT_NEW_DEFAULT x) c = structNewDefault c x c.frame.vals := by unfold exec heap; cases c.frame.vals <;> rfl
    rw [this]; unfold structNewDefault
    exact calm_bind fun fts => calm_bind fun fs => calm_newStruct ..
  | @array_new x =>
    have : exec P (.ARRAY_NEW x) c = arrayNew c x c.frame.vals := by unfold exec heap; cases c.frame.vals <;> rfl
    rw [this]; unfold arrayNew
    split
    · exact calm_bind fun n => calm_bind fun zt => calm_bind fun fs => calm_newArray ..
    · exact calm_none
  | @array_new_default x =>
    have : exec P (.ARRAY_NEW_DEFAULT x) c = arrayNewDefault c x c.frame.vals := by unfold exec heap; cases c.frame.vals <;> rfl
    rw [this]; unfold arrayNewDefault
    split
    · exact calm_bind fun n => calm_bind fun zt => calm_bind fun f => calm_newArray ..
    · exact calm_none
  | @array_new_fixed x n =>
    have : exec P (.ARRAY_NEW_FIXED x n) c = arrayNewFixed c x n.toNat c.frame.vals := by unfold exec heap; cases c.frame.vals <;> rfl
    rw [this]; unfold arrayNewFixed
    exact calm_bind fun p => calm_bind fun zt => calm_bind fun fs => calm_newArray ..
  | any_convert_extern =>
    have : exec P .ANY_CONVERT_EXTERN c = heap .ANY_CONVERT_EXTERN c := by unfold exec; cases c.frame.vals <;> rfl
    rw [this]
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    rcases va with _ | ⟨v, vs⟩
    · exact calm_none
    · cases v <;> first | exact calm_none | exact calm_put _ | exact calm_same
  | extern_convert_any =>
    have : exec P .EXTERN_CONVERT_ANY c = heap .EXTERN_CONVERT_ANY c := by unfold exec; cases c.frame.vals <;> rfl
    rw [this]
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    rcases va with _ | ⟨v, vs⟩
    · exact calm_none
    · cases v <;> first | exact calm_none | exact calm_same | exact calm_put _
  | @global_get x =>
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    have : exec P (.GLOBAL_GET x) ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = (ho.globals[x.toNat]?).bind fun a => (s.globals[a]?).bind fun g => some (.step ((⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ : Config).put (g.VALUE :: va))) := by
      cases va <;> rfl
    rw [this]; exact calm_bind fun a => calm_bind fun g => calm_put _
  | @binop inn op _ m =>
    have : exec P (.BINOP inn.toNumType op) c = compute P (.BINOP inn.toNumType op) c := by obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
    rw [this]
    refine calm_binop (fun a b => ?_) c
    have sub (N : Nat) (e : Option (iN N)) : (e.bind fun i => some [i]) = none ∨ ∃ r, (e.bind fun i => some [i]) = some [r] := by cases e with | none => exact .inl rfl | some i => exact .inr ⟨i, rfl⟩
    cases inn <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl)
    · exact .inr ⟨_, rfl⟩
    · rcases sub 32 (Spec.isub_ 32 a b) with e | ⟨r, e⟩
      · exact .inl (show (Option.map Results.ofList ((Spec.isub_ 32 a b).bind fun i => some [i])) = none by rw [e]; rfl)
      · exact .inr ⟨r, show (Option.map Results.ofList ((Spec.isub_ 32 a b).bind fun i => some [i])) = _ by rw [e]; rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · rcases sub 64 (Spec.isub_ 64 a b) with e | ⟨r, e⟩
      · exact .inl (show (Option.map Results.ofList ((Spec.isub_ 64 a b).bind fun i => some [i])) = none by rw [e]; rfl)
      · exact .inr ⟨r, show (Option.map Results.ofList ((Spec.isub_ 64 a b).bind fun i => some [i])) = _ by rw [e]; rfl⟩
    · exact .inr ⟨_, rfl⟩

/-! ## Whole expressions -/

theorem constant_noFence {i : Instr} (h : IsConstant i) : NoFence i := by obtain ⟨C, h⟩ := h; cases h <;> trivial

/-- At the end of the code, with no block and no call around it. -/
structure AtEnd (c c' : Config) : Prop where
  code : c'.frame.code = []
  blocks : c'.frame.blocks = []
  callers : c'.callers = []
  home : c'.frame.home = c.frame.home
  locals : c'.frame.locals = c.frame.locals

theorem AtEnd.spec {c c' : Config} (h : AtEnd c c') : c'.spec = ⟨⟨c'.store.spec, c.frame.spec⟩, valueCode c'.frame.vals.reverse⟩ := by
  unfold Config.spec Config.at_ Frame.here
  rw [h.code, h.blocks, h.callers, List.append_nil]
  show (⟨⟨_, c'.frame.spec⟩, _⟩ : Wasm.Config) = _
  unfold Frame.spec
  rw [h.home, h.locals]; rfl

/-- What the function for constant expressions makes of the values at the end. -/
def valueOf (c : Config) : Option (Store × Val) := match c.frame.vals.reverse with
  | [v] => some (c.store, v)
  | _ => none

/-- So many steps are enough, one for each instruction and one for the end. Every run of the source comes to the same end, or stands still where the machine does. -/
theorem constant_goes (u : P.pages = none ∧ P.entries = none) : ∀ (code : List Instr) (n : Nat) (c : Config), c.frame.code = code → c.frame.blocks = [] → c.callers = [] → (∀ i ∈ code, IsConstant i) → Kept c → code.length + 1 ≤ n →
    (∃ c', AtEnd c c' ∧ Kept c' ∧ Must H P.choices c.spec c'.spec ∧ (constant.go P n c).toOption = valueOf c') ∨ (Ends H P.choices c.spec ∧ (constant.go P n c).toOption = none)
  | [], n, c, co, bl, ca, all, k, le => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e : next P c = .done c.store (.values c.frame.vals.reverse) := by unfold next; simp only; rw [co, bl, ca]; rfl
    refine .inl ⟨c, ⟨co, bl, ca, rfl, rfl⟩, k, .here, ?_⟩
    unfold constant.go valueOf
    simp only [e]
    rcases c.frame.vals.reverse with _ | ⟨v', _ | ⟨_, _⟩⟩ <;> rfl
  | i :: is, n, c, co, bl, ca, all, k, le => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    let c₁ : Config := { c with frame := { c.frame with code := is } }
    have e : next P c = match exec P i c₁ with | some n => n | none => .stuck (nameOf i) := by unfold next; simp only; rw [co]; rfl
    have says := step_spec (H := H) (P := P) k.sound u k.next_runs
    have keeps := next_keeps (P := P) k
    rcases calm_exec (P := P) (all i (.head _)) c₁ with h | ⟨c', h, b⟩
    · rw [h] at e
      rw [e] at says
      refine .inr ⟨says, ?_⟩
      unfold constant.go
      simp only [e]; rfl
    · rw [h] at e
      rw [e] at says keeps
      have same : constant.go P (n + 1) c = constant.go P n c' := by conv => lhs; unfold constant.go
                                                                     simp only [e]
      rw [same]
      have next_ := constant_goes u is n c' b.code (b.blocks.trans bl) (b.callers.trans ca) (fun j m => all j (.tail _ m)) keeps (by simp only [List.length_cons] at le; omega)
      rcases next_ with ⟨d, a, kd, m, v⟩ | ⟨m, v⟩
      · exact .inl ⟨d, ⟨a.code, a.blocks, a.callers, a.home.trans b.home, a.locals.trans b.locals⟩, kd, Must.trans says m, v⟩
      · exact .inr ⟨Ends.behind says m, v⟩

/-- An expression whose instructions are constant, as a module has it. -/
structure ConstantCode (e : Expr) : Prop where
  written : AllWritten e
  constant : ∀ i ∈ e, IsConstant i

/-- Where constant expressions are evaluated: with the addresses of an instance, and no locals. -/
def stateOf (s : Store) (home : Instance) : State := ⟨s.spec, ⟨[], home.spec⟩⟩

/-- spec 016 FR16: **the value of a constant expression** that the machine finds is the one that `$Eval_expr` has, and it leaves the same store. Nothing else can come of the expression. -/
theorem constant_spec (u : P.pages = none ∧ P.entries = none) {s : Store} (k : StoreKept s) {home : Instance} (t : TypesOf home) {e : Expr} (w : ConstantCode e) (z : State) (v : Val) :
    Spec.Eval_expr H P.choices (stateOf s home) e z [v] ↔ ∃ s', constant P s home e = .ok (s', v) ∧ z = stateOf s' home := by
  let c : Config := { store := s, frame := { arity := 1, home := home, code := e } }
  have kc : Kept c := ⟨k, ⟨t, fun b m => (by cases m), fun i m => ⟨.written (allWritten_iff.mp w.written i m), constant_noFence (w.constant i m)⟩⟩, fun f m => (by cases m), rfl⟩
  have begins : c.spec = ⟨stateOf s home, e⟩ := rfl
  have all := constant_goes (H := H) u e (e.length + 2) c rfl rfl rfl w.constant kc (by omega)
  have ok {s' : Store} {v : Val} : constant P s home e = .ok (s', v) ↔ (constant.go P (e.length + 2) c).toOption = some (s', v) := by
    show constant.go P (e.length + 2) c = _ ↔ _
    cases constant.go P (e.length + 2) c with
    | error _ => simp [Except.toOption]
    | ok p => simp [Except.toOption]
  constructor
  · rintro ⟨steps⟩
    have halted : Halted H P.choices ⟨z, [v].map Val.toInstr⟩ := halts_values [v] z
    obtain ⟨n, p⟩ := path_of steps
    rw [← begins] at p
    rcases all with ⟨c', a, k', m, e'⟩ | ⟨⟨D, m, still, no⟩, _⟩
    · obtain ⟨_, _, q⟩ := must_rest m p halted
      have end_ : Halted H P.choices c'.spec := by rw [a.spec]; exact halts_values _ _
      have same := path_halted q end_
      rw [a.spec, Wasm.Config.mk.injEq] at same
      obtain ⟨rfl, vs⟩ := same
      have vs : [v] = c'.frame.vals.reverse := by
        have := congrArg (fun l => (front l).1) (show valueCode [v] = valueCode c'.frame.vals.reverse from vs)
        simpa only [front_values] using this
      refine ⟨c'.store, ok.mpr ?_, rfl⟩
      rw [e', valueOf, ← vs]
    · obtain ⟨_, _, q⟩ := must_rest m p halted
      have same := path_halted q still
      rw [← same] at no
      exact (no (.inl ⟨[v], rfl⟩)).elim
  · rintro ⟨s', h, rfl⟩
    have h := ok.mp h
    rcases all with ⟨c', a, k', m, e'⟩ | ⟨_, e'⟩
    · rw [e'] at h
      unfold valueOf at h
      split at h
      · next v' vs =>
        cases h
        have := m.steps
        rw [a.spec, vs, begins] at this
        exact .mk this
      · cases h
    · rw [e'] at h; cases h

/-- The store that a constant expression leaves is as good as the one before. -/
theorem constant_kept (u : P.pages = none ∧ P.entries = none) {s : Store} (k : StoreKept s) {home : Instance} (t : TypesOf home) {e : Expr} (w : ConstantCode e) {s' : Store} {v : Val} (h : constant P s home e = .ok (s', v)) : StoreKept s' := by
  let c : Config := { store := s, frame := { arity := 1, home := home, code := e } }
  have kc : Kept c := ⟨k, ⟨t, fun b m => (by cases m), fun i m => ⟨.written (allWritten_iff.mp w.written i m), constant_noFence (w.constant i m)⟩⟩, fun f m => (by cases m), rfl⟩
  have h : constant.go P (e.length + 2) c = .ok (s', v) := h
  rcases constant_goes (H := ⟨fun _ _ _ _ => False⟩) u e (e.length + 2) c rfl rfl rfl w.constant kc (by omega) with ⟨c', _, k', _, e'⟩ | ⟨_, e'⟩
  · rw [h] at e'
    have e' : some (s', v) = valueOf c' := e'
    unfold valueOf at e'
    split at e'
    · cases e'; exact k'.store
    · cases e'
  · rw [h] at e'; cases e'

end Wasm.Machine
