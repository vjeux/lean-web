import Wasm.Steps.Instantiate
import Wasm.Steps.Limits

/-!
# Instances under limits

Where a machine with limits makes an instance of a module, it is the one that a machine without them makes, with the same store: a limit on the values, the structures or the pages can only be the reason that there is none
(spec 016 FR13, FR15).
-/

namespace Wasm.Machine

open Steps Types Validation

variable {P Q : Profile}

/-- A constant instruction asks for no limit. -/
theorem exec_constant {i : Instr} (h : IsConstant i) (same : P.choices = Q.choices) (c : Config) : exec P i c = exec Q i c := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  obtain ⟨C, h⟩ := h
  cases h <;> cases va <;> first | rfl | (unfold exec; dsimp only; simp only [family]; rw [compute_eq, compute_eq, same])

theorem advance_constant (same : P.choices = Q.choices) {c : Config} (all : ∀ i ∈ c.frame.code, IsConstant i) : advance P c = advance Q c := by
  unfold advance
  dsimp only
  cases code : c.frame.code with
  | nil => rfl
  | cons i is => simp only [exec_constant (all i (by rw [code]; exact .head _)) same]

/-- What comes behind a constant instruction: the rest of the code. -/
theorem constant_rest {c c' : Config} (all : ∀ i ∈ c.frame.code, IsConstant i) (alone : c.frame.blocks = []) (top : c.callers = []) (h : advance P c = .step c') :
    (∀ i ∈ c'.frame.code, IsConstant i) ∧ c'.frame.blocks = [] ∧ c'.callers = [] := by
  unfold advance at h
  dsimp only at h
  cases code : c.frame.code with
  | nil => rw [code, alone] at h; simp only at h; rw [top] at h; cases h
  | cons i is =>
    rw [code] at h
    simp only at h
    rcases calm_exec (P := P) (all i (by rw [code]; exact .head _)) { c with frame := { c.frame with code := is } } with e | ⟨d, e, b⟩
    · rw [e] at h; cases h
    · rw [e] at h
      cases h
      have rest : c'.frame.code = is := b.code
      exact ⟨fun j m => all j (by rw [rest] at m; rw [code]; exact .tail _ m), b.blocks.trans alone, b.callers.trans top⟩

/-- A value that is found under limits is found without them. -/
theorem constant_within (u : Unlimited Q) (same : P.choices = Q.choices) : ∀ (n : Nat) {c : Config} {r : Store × Val}, (∀ i ∈ c.frame.code, IsConstant i) → c.frame.blocks = [] → c.callers = [] →
    constant.go P n c = .ok r → constant.go Q n c = .ok r
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, c, r, all, alone, top, h => by
    unfold constant.go at h ⊢
    rw [u.next, ← advance_constant same all]
    unfold next at h
    cases o : P.over c with
    | some over => rw [o] at h; cases h
    | none =>
      rw [o] at h
      dsimp only at h
      cases e : advance P c with
      | step c' =>
        rw [e] at h
        obtain ⟨all', alone', top'⟩ := constant_rest all alone top e
        exact constant_within u same n all' alone' top' h
      | done s o' =>
        rw [e] at h
        cases o' with
        | values vs => rcases vs with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> exact h
        | _ => exact h
      | ask | host | wait | notify | stuck => rw [e] at h; exact h

theorem value_within (u : Unlimited Q) (same : P.choices = Q.choices) {s : Store} {home : Instance} {e : Expr} (w : ConstantCode e) {r : Store × Val} (h : constant P s home e = .ok r) : constant Q s home e = .ok r :=
  constant_within u same _ w.constant rfl rfl h

/-- A list of steps, each of which gives under limits what it gives without them. -/
theorem fold_within {α β : Type} {f g : β → α → Except LinkError β} : ∀ {xs : List α} {b r : β}, (∀ x ∈ xs, ∀ b r, f b x = .ok r → g b x = .ok r) → xs.foldlM f b = .ok r → xs.foldlM g b = .ok r
  | [], _, _, _, h => h
  | x :: xs, b, r, each, h => by
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨b', e, h⟩ := bind_ok.mp h
    exact bind_ok.mpr ⟨b', each x (.head _) b b' e, fold_within (fun y m => each y (.tail _ m)) h⟩

/-- The constant expressions of a valid module. -/
theorem codes_of {m : Module} (w : AsRead m) (a : OneThread m) (ok : ∃ mt, Spec.Module_ok m mt) :
    (∀ g ∈ m.globals, ConstantCode g.expr) ∧ (∀ t ∈ m.tables, ConstantCode t.expr) ∧ ∀ e ∈ m.elems, ∀ ex ∈ e.exprs, ConstantCode ex := by
  obtain ⟨mt, ok⟩ := ok
  obtain ⟨dts, cs, c⟩ := (module_ok_iff w).mp ok
  obtain ⟨cs', shapes, types, made, r, own⟩ := types_of w.types c.types
  cases Option.some.inj (r.closed.clos.symm.trans c.closures)
  have sane := sane_of w c r own a.mems a.funcs
  exact ⟨fun g mem => (sane.globalCode g mem).1, sane.tableCode, fun e mem => (sane.elemCode e mem).1⟩

/-- spec 016 FR13: **an instance under limits is the one without them.** -/
theorem instantiate_within (u : Unlimited Q) (same : P.choices = Q.choices) {s : Store} {m : Module} (globals : ∀ g ∈ m.globals, ConstantCode g.expr) (tables : ∀ t ∈ m.tables, ConstantCode t.expr) (elems : ∀ e ∈ m.elems, ∀ ex ∈ e.exprs, ConstantCode ex)
    {imports : List ExternAddr} {r : Nat × Config} (h : instantiate P s m imports = .ok r) : instantiate Q s m imports = .ok r := by
  unfold instantiate at h ⊢
  obtain ⟨⟨types, shapes⟩, made, h⟩ := bind_ok.mp h
  obtain ⟨_, linked, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨⟨s₁, home, vals⟩, e₁, h⟩ := bind_ok.mp h
  obtain ⟨⟨s₂, refs⟩, e₂, h⟩ := bind_ok.mp h
  obtain ⟨⟨s₃, segments⟩, e₃, h⟩ := bind_ok.mp h
  have refsToo {home : Instance} {es : List Expr} (w : ∀ e ∈ es, ConstantCode e) {s : Store} {r : Store × Array Ref} (h : refValues P s home es = .ok r) : refValues Q s home es = .ok r := by
    refine fold_within (fun e m b r h => ?_) h
    obtain ⟨⟨s', v⟩, e', h⟩ := bind_ok.mp h
    exact bind_ok.mpr ⟨_, value_within u same (w e m) e', h⟩
  refine bind_ok.mpr ⟨_, made, bind_ok.mpr ⟨_, linked, bind_ok.mpr ⟨_, room u m, bind_ok.mpr ⟨_, fold_within (fun g mem b r h => ?_) e₁, bind_ok.mpr ⟨_, refsToo (fun e mem => ?_) e₂, bind_ok.mpr ⟨_, fold_within (fun es mem b r h => ?_) e₃, h⟩⟩⟩⟩⟩⟩
  · obtain ⟨⟨s', v⟩, e', h⟩ := bind_ok.mp h
    exact bind_ok.mpr ⟨_, value_within u same (globals g mem) e', h⟩
  · obtain ⟨t, there, rfl⟩ := List.mem_map.mp mem; exact tables t there
  · obtain ⟨e, there, rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨s', rs⟩, e', h⟩ := bind_ok.mp h
    exact bind_ok.mpr ⟨_, refsToo (elems e there) e', h⟩

end Wasm.Machine
