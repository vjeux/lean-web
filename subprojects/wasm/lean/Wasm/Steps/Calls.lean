import Wasm.Steps.Blocks

/-!
# Calls

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- The functions of a store have as many parameters and results as their types, and those of a module have its instance. -/
structure FunctionsIn (s : Store) : Prop where
  shape : ∀ (a : Nat) (f : Function), s.funcs[a]? = some f → ∃ ts us, expand f.type = some (.FUNC ts us) ∧ ts.length = f.params ∧ us.length = f.results
  home : ∀ (a : Nat) (f : Function) (x : TypeIdx) (ls : List Local) (body : List Instr), s.funcs[a]? = some f → f.code = .FUNC x ls body → ∃ i, s.instances[f.home]? = some i

/-- The steps where a plain instruction comes next, also if there are none. -/
theorem taking_steps {P : Choices} {i : Instr} (p : Plain i) (D : Wasm.Config) : Spec.Step H P (c.taking i) D ↔ ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o ∧
    D = inCallers z'.store c.frame.arity z'.frame c.callers (inBlocks c.frame.blocks (valueCode ws.reverse ++ (o ++ c.frame.code))) := by
  by_cases some_ : ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o
  · exact taking_step p some_ D
  · constructor
    · intro s; exact ((no_rule_stays p fun ws vs z' o e r => some_ ⟨ws, vs, z', o, e, r⟩).1 D s).elim
    · rintro ⟨ws, vs, z', o, e, r, _⟩; exact (some_ ⟨ws, vs, z', o, e, r⟩).elim

theorem plain_call_ref {yy : TypeUse} : Plain (.CALL_REF yy) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_call {x : Idx} : Plain (.CALL x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_call_indirect {x : Idx} {yy : TypeUse} : Plain (.CALL_INDIRECT x yy) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_return_call {x : Idx} : Plain (.RETURN_CALL x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_return_call_indirect {x : Idx} {yy : TypeUse} : Plain (.RETURN_CALL_INDIRECT x yy) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-! ## The function that is called -/

theorem funcs_eq (a : Nat) : (Spec.s c.state).FUNCS[a]? = (c.store.funcs[a]?).map (Function.spec c.store.instances) := by
  show (c.store.funcs.toList.map _)[a]? = _; rw [List.getElem?_map, Array.getElem?_toList]

/-- The values that the locals of a function begin with, behind its arguments. -/
def startLocals (ls : List Local) : Option (List (Option Val)) := ls.mapM fun l => Spec.default_ l.valtype

theorem locals_eq : ∀ ls : List Local, startLocals ls = (ls.map Local.valtype).mapM fun t => Spec.default_ t
  | [] => rfl
  | l :: ls => by
    have := locals_eq ls
    unfold startLocals at this ⊢
    rw [List.mapM_cons, List.map_cons, List.mapM_cons, this]

theorem locals_list (ts : List ValType) : (ts.map Local.LOCAL).map Local.valtype = ts := by rw [List.map_map]; exact List.map_id'' (fun _ => rfl) ts

theorem locals_all (ls : List Local) : ls = (ls.map Local.valtype).map Local.LOCAL := by rw [List.map_map]; exact (List.map_id'' (fun ⟨_⟩ => rfl) ls).symm

/-- What the rules have for a function that is called with these values, the last one on top. -/
inductive Call (H : Host) (s : Store) (z : State) (a : FuncAddr) (vals : List Val) (yy : TypeUse) : State → List Instr → Prop where
  | func {f : Function} {home : Instance} {x : TypeIdx} {ls : List Local} {body : List Instr} {more : List (Option Val)} : s.funcs[a]? = some f → vals.length = f.params → f.code = .FUNC x ls body → s.instances[f.home]? = some home →
      startLocals ls = some more → Call H s z a vals yy z [.FRAME f.results ⟨vals.map some ++ more, home.spec⟩ [.LABEL f.results [] body]]
  | host {f : Function} {name : String} {s' : Wasm.Store} {r : Result} : s.funcs[a]? = some f → vals.length = f.params → f.code = .HOSTFUNC name → H.hostcall (.HOSTFUNC name) z.store vals (.RES s' r) → Call H s z a vals yy ⟨s', z.frame⟩ (Spec.lift_result r)
  | forever {f : Function} {name : String} : s.funcs[a]? = some f → vals.length = f.params → f.code = .HOSTFUNC name → H.hostcall (.HOSTFUNC name) z.store vals .BOT → Call H s z a vals yy z (valueCode vals ++ [.REF_FUNC_ADDR a, .CALL_REF yy])

theorem last_inj {vs ws : List Val} {v w : Val} (e : vs ++ [v] = ws ++ [w]) : vs = ws ∧ v = w := by
  obtain ⟨a, b⟩ := List.append_inj' e rfl
  exact ⟨a, (List.cons.inj b).1⟩

/-- The values of a call, and the function. -/
theorem call_vals {vs us : List Val} {a b : FuncAddr} (e : vs ++ [.REF_FUNC_ADDR a] = us ++ [.REF_FUNC_ADDR b]) : us = vs ∧ b = a := by
  obtain ⟨h₁, h₂⟩ := last_inj e; cases h₂; exact ⟨h₁.symm, rfl⟩

/-- The function at an address, as the source has it. -/
theorem is_function (fs : FunctionsIn c.store) {a : Nat} {fi : FuncInst} (g : (Spec.s c.state).FUNCS[a]? = some fi) {ts us : List ValType} (exp : Spec.Expand fi.TYPE (.FUNC ts us)) :
    ∃ f, c.store.funcs[a]? = some f ∧ fi = f.spec c.store.instances ∧ ts.length = f.params ∧ us.length = f.results := by
  rw [funcs_eq] at g
  obtain ⟨f, there, rfl⟩ := Option.map_eq_some_iff.mp g
  obtain ⟨ts', us', e, p, q⟩ := fs.shape a f there
  cases (expand_iff.mp exp).symm.trans e
  exact ⟨f, there, rfl, p, q⟩

theorem call_iff (fs : FunctionsIn c.store) {P : Choices} {vs : List Val} {yy : TypeUse} {z' : State} {o : List Instr} {a : FuncAddr} : Redex H P c.state (vs ++ [.REF_FUNC_ADDR a]) (.CALL_REF yy) z' o ↔ Call H c.store c.state a vs yy z' o := by
  constructor
  · intro r
    generalize e : vs ++ [.REF_FUNC_ADDR a] = us at r
    cases r with
    | call_ref_null => cases (last_inj (ws := []) e).2
    | call_ref_func l g l₁ l₂ exp code more frame =>
      obtain ⟨rfl, rfl⟩ := call_vals e
      obtain ⟨f, there, rfl, p, q⟩ := is_function fs g exp
      obtain ⟨i, home⟩ := fs.home _ f _ _ _ there code
      subst frame
      rw [← l₂, q]
      have same : (f.spec c.store.instances).MODULE = i.spec := by show (f.module c.store.instances).spec = _; rw [Function.module, show f.code = _ from code]; simp only [home, Option.getD_some]
      rw [same]
      exact .func there (l.trans (l₁.symm.trans p)) code home (by rw [locals_eq, locals_list]; exact more)
    | call_ref_hostfunc_res l g l₁ l₂ exp code run =>
      obtain ⟨rfl, rfl⟩ := call_vals e
      obtain ⟨f, there, rfl, p, q⟩ := is_function fs g exp
      exact .host there (l.trans (l₁.symm.trans p)) code run
    | call_ref_hostfunc_div l g l₁ l₂ exp code run =>
      obtain ⟨rfl, rfl⟩ := call_vals e
      obtain ⟨f, there, rfl, p, q⟩ := is_function fs g exp
      exact .forever there (l.trans (l₁.symm.trans p)) code run
  · intro r
    cases r with
    | @func f home x ls body more g l code there start =>
      obtain ⟨ts, us, e, p, q⟩ := fs.shape a f g
      have same : (f.spec c.store.instances).MODULE = home.spec := by show (f.module c.store.instances).spec = _; rw [Function.module, code]; simp only [there, Option.getD_some]
      rw [← same, ← q]
      refine .call_ref_func (fi := f.spec c.store.instances) (ts := ls.map Local.valtype) (x := x) (n := vs.length) rfl (by rw [funcs_eq, g]; rfl) (p.trans l.symm) rfl (expand_iff.mpr e) ?_ (by rw [← locals_eq]; exact start) rfl
      rw [← locals_all]; exact code
    | @host f name s' r g l code run =>
      obtain ⟨ts, us, e, p, q⟩ := fs.shape a f g
      exact .call_ref_hostfunc_res (fi := f.spec c.store.instances) (n := vs.length) rfl (by show (Spec.s c.state).FUNCS[a]? = _; rw [funcs_eq, g]; rfl) (p.trans l.symm) rfl (expand_iff.mpr e) code run
    | @forever f name g l code run =>
      obtain ⟨ts, us, e, p, q⟩ := fs.shape a f g
      exact .call_ref_hostfunc_div (fi := f.spec c.store.instances) (n := vs.length) rfl (by show (Spec.s c.state).FUNCS[a]? = _; rw [funcs_eq, g]; rfl) (p.trans l.symm) rfl (expand_iff.mpr e) code run

/-- A call on a machine that has room for every one: what a limit of calls stops otherwise. -/
def calling (c : Config) (a : FuncAddr) (vals : List Val) : Option Next := do
  let f ← c.store.funcs[a]?
  let (arguments, below) ← split f.params vals
  match f.code with
  | .HOSTFUNC name => some (.host name arguments.reverse (c.put below))
  | .FUNC _ ls body =>
    let home ← c.store.instances[f.home]?
    let more ← startLocals ls
    some (.step { c with frame := { arity := f.results, locals := arguments.reverse.toArray.map some ++ more.toArray, home := home, code := body }, callers := { c.frame with vals := below } :: c.callers, depth := c.depth + 1 })

theorem calling_later (c : Config) (a : FuncAddr) (vals : List Val) : Later (calling c a vals) := by
  unfold calling
  refine later_bind fun f _ => later_bind fun ⟨arguments, below⟩ _ => ?_
  simp only
  split
  · trivial
  · exact later_bind fun _ _ => later_bind fun _ _ => trivial

/-- The values on the stack where a function of the host is called, as the source has them. -/
theorem before_call {a : FuncAddr} {arguments below : List Val} {yy : TypeUse} (e : c.frame.vals = .REF_FUNC_ADDR a :: (arguments ++ below)) :
    c.taking (.CALL_REF yy) = (c.put below).before c.store.spec (valueCode arguments.reverse ++ [.REF_FUNC_ADDR a, .CALL_REF yy]) := by
  have same : valueCode c.frame.vals.reverse ++ .CALL_REF yy :: c.frame.code = valueCode below.reverse ++ ((valueCode arguments.reverse ++ [.REF_FUNC_ADDR a, .CALL_REF yy]) ++ c.frame.code) := by rw [e]; simp [valueCode, Val.toInstr]
  exact congrArg (fun l => inCallers c.store.spec c.frame.arity c.frame.spec c.callers (inBlocks c.frame.blocks l)) same

/-- spec 016 FR16: **a call**, as the rules for a function's address on the stack have it. -/
theorem does_calling {P : Choices} (fs : FunctionsIn c.store) {a : FuncAddr} {vals : List Val} {yy : TypeUse} (e : c.frame.vals = .REF_FUNC_ADDR a :: vals) : Does H P (c.taking (.CALL_REF yy)) (calling c a vals) := by
  -- Every rule is for so many values with the address on top of them.
  have shape {ws vs : List Val} {z' : State} {o : List Instr} (e' : c.frame.vals = vs.reverse ++ ws) (r : Redex H P c.state vs (.CALL_REF yy) z' o) : ∃ us, vs = us ++ [.REF_FUNC_ADDR a] ∧ vals = us.reverse ++ ws ∧ Call H c.store c.state a us yy z' o := by
    have found : ∃ us b, vs = us ++ [.REF_FUNC_ADDR b] := by
      rw [e] at e'
      cases r with
      | call_ref_null => cases e'
      | call_ref_func => exact ⟨_, _, rfl⟩
      | call_ref_hostfunc_res => exact ⟨_, _, rfl⟩
      | call_ref_hostfunc_div => exact ⟨_, _, rfl⟩
    obtain ⟨us, b, rfl⟩ := found
    rw [e, List.reverse_append] at e'
    obtain ⟨h₁, h₂⟩ := List.cons.inj e'
    cases h₁
    exact ⟨us, rfl, h₂, (call_iff fs).mp r⟩
  unfold calling
  cases g : c.store.funcs[a]? with
  | none =>
    refine does_nothing plain_call_ref fun ws vs z' o e' r => ?_
    obtain ⟨us, rfl, _, k⟩ := shape e' r
    cases k with
    | func g' => rw [g] at g'; cases g'
    | host g' => rw [g] at g'; cases g'
    | forever g' => rw [g] at g'; cases g'
  | some f =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases s : split f.params vals with
    | none =>
      refine does_nothing plain_call_ref fun ws vs z' o e' r => ?_
      obtain ⟨us, rfl, e'', k⟩ := shape e' r
      have l : us.length = f.params := by
        cases k with
        | func g' l => cases g.symm.trans g'; exact l
        | host g' l => cases g.symm.trans g'; exact l
        | forever g' l => cases g.symm.trans g'; exact l
      have := split_iff.mpr ⟨e'', show us.reverse.length = f.params by rw [List.length_reverse, l]⟩
      rw [s] at this; cases this
    | some q =>
      obtain ⟨arguments, below⟩ := q
      obtain ⟨rfl, l⟩ := split_iff.mp s
      have same {us ws : List Val} (e'' : arguments ++ below = us.reverse ++ ws) (l' : us.length = f.params) : us = arguments.reverse ∧ ws = below := by
        have := split_iff.mpr ⟨e'', show us.reverse.length = f.params by rw [List.length_reverse, l']⟩
        cases s.symm.trans this; exact ⟨List.reverse_reverse us |>.symm, rfl⟩
      simp only [Option.bind_some]
      cases code : f.code with
      | HOSTFUNC name =>
        simp only
        have first := before_call (c := c) (yy := yy) e
        refine ⟨a, yy, ?_, fun D => ?_⟩
        · rw [first]; exact .here
        · show Spec.Step H P ((c.put below).before c.store.spec _) D ↔ _
          rw [← first, taking_steps plain_call_ref]
          constructor
          · rintro ⟨ws, vs, z', o, e', r, rfl⟩
            obtain ⟨us, rfl, e'', k⟩ := shape e' r
            cases k with
            | func g' _ code' => cases g.symm.trans g'; rw [code] at code'; cases code'
            | host g' l' code' run =>
              cases g.symm.trans g'; rw [code] at code'; cases code'
              obtain ⟨rfl, rfl⟩ := same e'' l'
              exact .inl ⟨_, _, run, rfl⟩
            | forever g' l' code' run =>
              cases g.symm.trans g'; rw [code] at code'; cases code'
              obtain ⟨rfl, rfl⟩ := same e'' l'
              exact .inr ⟨run, rfl⟩
          · have l' : arguments.reverse.length = f.params := by rw [List.length_reverse, l]
            have e' : c.frame.vals = (arguments.reverse ++ [Val.REF_FUNC_ADDR a]).reverse ++ below := by rw [e]; simp
            rintro (⟨s', r, run, rfl⟩ | ⟨run, rfl⟩)
            · exact ⟨below, _, ⟨s', c.state.frame⟩, _, e', (call_iff fs).mpr (.host g l' code run), rfl⟩
            · exact ⟨below, _, c.state, _, e', (call_iff fs).mpr (.forever g l' code run), rfl⟩
      | FUNC x ls body =>
        obtain ⟨home, there⟩ := fs.home a f x ls body g code
        simp only [there, Option.bind_some]
        cases start : startLocals ls with
        | none =>
          refine does_nothing plain_call_ref fun ws vs z' o e' r => ?_
          obtain ⟨us, rfl, e'', k⟩ := shape e' r
          cases k with
          | func g' l' code' there' start' => cases g.symm.trans g'; rw [code] at code'; cases code'; rw [start] at start'; cases start'
          | host g' l' code' => cases g.symm.trans g'; rw [code] at code'; cases code'
          | forever g' l' code' => cases g.symm.trans g'; rw [code] at code'; cases code'
        | some more =>
          simp only [Option.bind_some]
          refine does_one plain_call_ref (ws := below) (vs := arguments.reverse ++ [.REF_FUNC_ADDR a]) (z' := c.state) (by rw [e]; simp) ((call_iff fs).mpr (.func g (by rw [List.length_reverse, l]) code there start)) (fun ws' vs' z'' o' e' r => ?_) ?_ trivial
          · obtain ⟨us, rfl, e'', k⟩ := shape e' r
            cases k with
            | func g' l' code' there' start' =>
              cases g.symm.trans g'; rw [code] at code'; cases code'
              cases start.symm.trans start'
              cases there.symm.trans there'
              obtain ⟨rfl, rfl⟩ := same e'' l'
              exact ⟨rfl, rfl, rfl⟩
            | host g' l' code' => cases g.symm.trans g'; rw [code] at code'; cases code'
            | forever g' l' code' => cases g.symm.trans g'; rw [code] at code'; cases code'
          · show Must H P _ _
            refine (congrArg (Must H P _) ?_).mp .here
            have frame : (⟨(arguments.reverse.toArray.map some ++ more.toArray).toList, home.spec⟩ : Wasm.Frame) = ⟨arguments.reverse.map some ++ more, home.spec⟩ := by simp
            show _ = inCallers c.store.spec c.frame.arity c.frame.spec c.callers (Frame.within { c.frame with vals := below } [.FRAME f.results ⟨(arguments.reverse.toArray.map some ++ more.toArray).toList, home.spec⟩ [.LABEL f.results [] (valueCode [] ++ body)]])
            rw [frame]; rfl

/-- An instruction that comes next, when a rule put values on the stack for it. -/
theorem next_instr {c : Config} {vals rs below : List Val} {i : Instr} {is code : List Instr} (e : vals = rs.reverse ++ below) :
    (c.with_ vals (is ++ code)).taking i = inCallers c.state.store c.frame.arity c.state.frame c.callers (inBlocks c.frame.blocks (valueCode below.reverse ++ ((valueCode rs ++ i :: is) ++ code))) := by
  have same : valueCode vals.reverse ++ i :: (is ++ code) = valueCode below.reverse ++ ((valueCode rs ++ i :: is) ++ code) := by rw [e]; simp [valueCode]
  exact congrArg (fun l => inCallers c.store.spec c.frame.arity c.frame.spec c.callers (inBlocks c.frame.blocks l)) same

/-- What the machine answers for a call is what one without a limit does, or that the function of that would be one frame too many. -/
theorem call_answer (a : FuncAddr) (vals : List Val) : call P c a vals false = calling c a vals ∨ ∃ c' most, calling c a vals = some (.step c') ∧ c'.store = c.store ∧ c'.callers.length = c.callers.length + 1 ∧
    P.frames = some most ∧ most < c.depth + 1 ∧ call P c a vals false = some (.done c.store (.exhausted .frames most)) := by
  unfold call calling startLocals
  simp only [Bool.false_eq_true, ite_false, Option.bind_eq_bind]
  cases c.store.funcs[a]? with
  | none => exact .inl rfl
  | some f =>
    simp only [Option.bind_some]
    cases split f.params vals with
    | none => exact .inl rfl
    | some q =>
      simp only [Option.bind_some]
      cases f.code with
      | HOSTFUNC name => exact .inl rfl
      | FUNC x ls body =>
        simp only
        cases c.store.instances[f.home]? with
        | none => exact .inl rfl
        | some home =>
          simp only [Option.bind_some]
          cases List.mapM (fun l => Spec.default_ l.valtype) ls with
          | none => exact .inl rfl
          | some more =>
            simp only [Option.bind_some]
            split
            · next most e =>
              obtain ⟨allowed, less⟩ := Option.filter_eq_some_iff.mp e
              exact .inr ⟨_, most, rfl, rfl, rfl, allowed, of_decide_eq_true less, rfl⟩
            · exact .inl rfl

theorem later_call (a : FuncAddr) (vals : List Val) : Later (call P c a vals false) := by
  rcases call_answer (P := P) (c := c) a vals with h | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [h]
  · exact calling_later _ _ _
  · trivial

/-- spec 016 FR16: a call, where the address of the function is on the stack. -/
theorem does_call_at (fs : FunctionsIn c.store) (deep : c.depth = c.callers.length) {a : FuncAddr} {vals : List Val} {yy : TypeUse} (e : c.frame.vals = .REF_FUNC_ADDR a :: vals) : Does H P.choices (c.taking (.CALL_REF yy)) (call P c a vals false) := by
  have does := does_calling (H := H) (P := P.choices) fs e (yy := yy)
  rcases call_answer (P := P) (c := c) a vals with h | ⟨c', most, h, same, more, _, less, h'⟩
  · rw [h]; exact does
  · rw [h'] 
    rw [h] at does
    have there := frames_there c'
    rw [more, ← deep, same] at there
    exact ⟨_, Gets.must does, (at_store _ _ _ _ _).trans (congrArg _ same), Nat.lt_of_lt_of_le less there⟩

/-- spec 016 FR16: `call_ref`. -/
theorem does_call_ref (fs : FunctionsIn c.store) (deep : c.depth = c.callers.length) {yy : TypeUse} : Does H P.choices (c.taking (.CALL_REF yy)) (exec P (.CALL_REF yy) c) := by
  have step : exec P (.CALL_REF yy) c = match c.frame.vals with | .REF_NULL_ADDR :: _ => c.trap .nullFunction | .REF_FUNC_ADDR a :: vs => call P c a vs false | _ => none := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    rcases va with _ | ⟨v, vs⟩
    · rfl
    · cases v <;> rfl
  rw [step]
  cases e : c.frame.vals with
  | nil =>
    refine does_nothing plain_call_ref fun ws vs z' o e' r => ?_
    rw [e] at e'
    cases r <;> simp at e'
  | cons v vs =>
    have nothing (no₁ : v ≠ .REF_NULL_ADDR) (no₂ : ∀ a, v ≠ .REF_FUNC_ADDR a) : Does H P.choices (c.taking (.CALL_REF yy)) none := by
      refine does_nothing plain_call_ref fun ws vs' z' o e' r => ?_
      rw [e] at e'
      cases r with
      | call_ref_null => cases e'; exact no₁ rfl
      | _ => rw [List.reverse_append] at e'; exact no₂ _ (List.cons.inj e').1
    cases v with
    | REF_NULL_ADDR =>
      refine does_one plain_call_ref (ws := vs) (vs := [.REF_NULL_ADDR]) (z' := c.state) (o := [.TRAP]) e .call_ref_null (fun ws' vs' z' o e' r => ?_) ?_ trivial
      · rw [e] at e'
        cases r with
        | call_ref_null => cases e'; exact ⟨rfl, rfl, rfl⟩
        | _ => rw [List.reverse_append] at e'; cases (List.cons.inj e').1
      · exact does_trap .nullFunction vs.reverse
    | REF_FUNC_ADDR a => exact does_call_at fs deep e
    | _ => exact nothing (by simp) (by simp)

/-- spec 016 FR16: `call`, which puts the address of the function on the stack. -/
theorem does_call (fs : FunctionsIn c.store) (deep : c.depth = c.callers.length) {x : Idx} : Does H P.choices (c.taking (.CALL x)) (exec P (.CALL x) c) := by
  have step : exec P (.CALL x) c = (c.frame.home.funcs[x.toNat]?).bind fun a => call P c a c.frame.vals false := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases va <;> rfl
  rw [step]
  have only {vs z' o} (r : Redex H P.choices c.state vs (.CALL x) z' o) : ∃ a f, vs = [] ∧ z' = c.state ∧ c.frame.home.funcs[x.toNat]? = some a ∧ c.store.funcs[a]? = some f ∧ o = [.REF_FUNC_ADDR a, .CALL_REF f.type.toTypeUse] := by
    cases r with
    | call addr same g =>
      subst same
      rw [funcs_eq] at g
      obtain ⟨f, there, rfl⟩ := Option.map_eq_some_iff.mp g
      exact ⟨_, f, rfl, rfl, by rw [← Array.getElem?_toList]; exact addr, there, rfl⟩
  cases addr : c.frame.home.funcs[x.toNat]? with
  | none =>
    refine does_nothing plain_call fun ws vs z' o e r => ?_
    obtain ⟨_, _, _, _, h, _⟩ := only r
    rw [addr] at h; cases h
  | some a =>
    simp only [Option.bind_some]
    cases g : c.store.funcs[a]? with
    | none =>
      have : call P c a c.frame.vals false = none := by unfold call; rw [g]; rfl
      rw [this]
      refine does_nothing plain_call fun ws vs z' o e r => ?_
      obtain ⟨_, _, _, _, h, g', _⟩ := only r
      cases addr.symm.trans h; rw [g] at g'; cases g'
    | some f =>
      refine does_one plain_call (ws := c.frame.vals) (vs := []) (z' := c.state) (o := [.REF_FUNC_ADDR a, .CALL_REF f.type.toTypeUse]) rfl (.call (funcinst := f.spec c.store.instances) (Array.getElem?_toList.trans addr) rfl (by rw [funcs_eq, g]; rfl)) (fun ws' vs' z' o e r => ?_) ?_ (later_call _ _)
      · obtain ⟨_, _, rfl, rfl, h, g', rfl⟩ := only r
        cases addr.symm.trans h; cases g.symm.trans g'; exact ⟨e.symm, rfl, rfl⟩
      · have := does_call_at (H := H) (P := P) (c := c.with_ (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.code) (vals := c.frame.vals) (yy := f.type.toTypeUse) fs deep rfl
        have same : call P (c.with_ (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.code) a c.frame.vals false = call P c a c.frame.vals false := rfl
        rw [same] at this
        exact Does.reaches <| (congrArg (fun C => Does H P.choices C (call P c a c.frame.vals false)) (next_instr (c := c) (vals := .REF_FUNC_ADDR a :: c.frame.vals) (rs := [.REF_FUNC_ADDR a]) (below := c.frame.vals) (is := []) (code := c.frame.code) rfl)).mp this

/-! ## A call in the place of the function that makes it -/

/-- All values of a function, with those below its blocks: what a tail call takes its function and its arguments from. -/
def tailing (c : Config) : List Val → Option Next
  | .REF_NULL_ADDR :: _ => if c.callers.isEmpty then none else c.trap .nullFunction
  | .REF_FUNC_ADDR a :: vals => match c.callers with
    | [] => none
    | g :: gs => (c.store.funcs[a]?).bind fun f => (split f.params vals).bind fun q =>
        calling { c with frame := g, callers := gs, depth := c.depth - 1 } a (q.1 ++ g.vals)
  | _ => none

theorem later_tail (c : Config) (vals : List Val) : Later (tailing c vals) := by
  unfold tailing
  split
  · split <;> trivial
  · split
    · trivial
    · exact later_bind fun _ _ => later_bind fun _ _ => calling_later _ _ _
  · trivial

theorem takes_iff (fs : FunctionsIn c.store) {a k : Nat} : Takes c.store.spec a k ↔ ∃ f, c.store.funcs[a]? = some f ∧ f.params = k := by
  constructor
  · rintro ⟨g, exp, l⟩
    obtain ⟨f, there, _, p, _⟩ := is_function fs (c := c) g exp
    exact ⟨f, there, p.symm.trans l⟩
  · rintro ⟨f, there, rfl⟩
    obtain ⟨ts, us, e, p, _⟩ := fs.shape a f there
    exact .mk (by have := funcs_eq (c := c) a; rw [there] at this; exact this) (expand_iff.mpr e) p

/-- spec 016 FR16: **a tail call**, from wherever it stands. -/
theorem does_tail {P : Choices} (fs : FunctionsIn c.store) {yy : TypeUse} {is : List Instr} : Does H P (c.at_ (valueCode c.frame.vals.reverse ++ .RETURN_CALL_REF yy :: is)) (tailing c (along c.frame.vals c.frame.blocks)) := by
  obtain ⟨is', g⟩ := all_pass (H := H) (P := P) (z := ⟨c.store.spec, c.frame.spec⟩) (passes_return_call yy) (fun _ _ => out_return_call) c.frame.blocks c.frame.vals is
  cases cs : c.callers with
  | nil =>
    have : tailing c (along c.frame.vals c.frame.blocks) = none := by
      unfold tailing; split
      · rw [cs]; rfl
      · rw [cs]
      · rfl
    rw [this]
    exact ends_outermost cs g rfl halts_return_call ⟨by simp, by simp⟩
  | cons f fs' =>
    have body : Goes H P ⟨⟨c.store.spec, c.frame.spec⟩, [.LABEL c.frame.arity [] (inBlocks c.frame.blocks (valueCode c.frame.vals.reverse ++ .RETURN_CALL_REF yy :: is))]⟩
        ⟨⟨c.store.spec, c.frame.spec⟩, valueCode (along c.frame.vals c.frame.blocks).reverse ++ [.RETURN_CALL_REF yy]⟩ := .trans (g.wrap (.label c.frame.arity []) [] []) (past_body (passes_return_call yy) (fun _ _ => out_return_call) rfl)
    -- Where no rule takes it out of the function.
    have stays (no : ∀ x, ¬ Leave c.store.spec c.frame.arity (valueCode (along c.frame.vals c.frame.blocks).reverse ++ [.RETURN_CALL_REF yy]) x) : Ends H P (c.at_ (valueCode c.frame.vals.reverse ++ .RETURN_CALL_REF yy :: is)) :=
      ends_in_caller (by rw [cs]; simp) g out_return_call (passes_return_call yy _ _ _ _) out_return_call no
    generalize all : along c.frame.vals c.frame.blocks = vals at body stays
    have leaves {x : List Instr} (l : Leave c.store.spec c.frame.arity (valueCode vals.reverse ++ [.RETURN_CALL_REF yy]) x) : (∃ rest, vals = .REF_NULL_ADDR :: rest) ∨ ∃ a k rest, vals = .REF_FUNC_ADDR a :: rest ∧ Takes c.store.spec a k ∧ k ≤ rest.length := by
      generalize m : valueCode vals.reverse ++ [.RETURN_CALL_REF yy] = v at l
      have turn {us : List Val} {w : Val} (e : vals.reverse = us ++ [w]) : vals = w :: us.reverse := by rw [← List.reverse_reverse vals, e]; simp
      cases l with
      | values => exact (values_ne rfl m.symm).elim
      | return_ => cases (first_unique rfl rfl m).2.1
      | call t le => exact .inr ⟨_, _, _, turn (first_unique rfl rfl m).1, t, by simpa using le⟩
      | null => exact .inl ⟨_, turn (first_unique rfl rfl m).1⟩
      | trap => cases (first_unique (vs := []) (js := []) (j := .TRAP) rfl rfl m).2.1
      | exception => cases (first_unique (vs := [.REF_EXN_ADDR _]) (js := []) (j := .THROW_REF) rfl rfl m).2.1
    have nothing (no₁ : ∀ rest, vals ≠ .REF_NULL_ADDR :: rest) (no₂ : ∀ a k rest, vals = .REF_FUNC_ADDR a :: rest → Takes c.store.spec a k → ¬ k ≤ rest.length) : Ends H P (c.at_ (valueCode c.frame.vals.reverse ++ .RETURN_CALL_REF yy :: is)) := by
      refine stays fun x l => ?_
      rcases leaves l with ⟨rest, e⟩ | ⟨a, k, rest, e, t, le⟩
      · exact no₁ rest e
      · exact no₂ a k rest e t le
    have here (x : List Instr) (l : Leave c.store.spec c.frame.arity (valueCode vals.reverse ++ [.RETURN_CALL_REF yy]) x) :
        Goes H P (c.at_ (valueCode c.frame.vals.reverse ++ .RETURN_CALL_REF yy :: is)) (inCallers c.store.spec f.arity f.spec fs' (inBlocks f.blocks (valueCode f.vals.reverse ++ (x ++ f.code)))) := by
      unfold Config.at_; rw [cs]
      exact goes_inCallers (gs := fs') (goes_inBlocks (bs := f.blocks) (.trans (goes_called (g := f.spec) body f.vals.reverse f.code) (back (out_return_call) l f.vals.reverse f.code)))
    let c' : Config := { c with frame := f, callers := fs', depth := c.depth - 1 }
    unfold tailing
    split
    · next rest =>
      rw [cs]
      have := here [.TRAP] (by rw [List.reverse_cons]; exact .null)
      obtain ⟨f', g'⟩ := config_traps (H := H) (P := P) c'
      exact ⟨f', (this.trans (.trans (goes_inCallers (goes_inBlocks (leaves_rest (.inl rfl) _ _))) g')).must⟩
    · next a rest =>
      rw [cs]
      simp only
      cases there : c.store.funcs[a]? with
      | none => exact nothing (by simp) fun b k rest' e t => by cases e; obtain ⟨_, h, _⟩ := (takes_iff fs).mp t; rw [there] at h; cases h
      | some fn =>
        simp only [Option.bind_some]
        cases s : split fn.params rest with
        | none =>
          refine nothing (by simp) fun b k rest' e t le => ?_
          cases e
          obtain ⟨_, h, rfl⟩ := (takes_iff fs).mp t
          cases there.symm.trans h
          have l : (rest.take fn.params).length = fn.params := by rw [List.length_take]; omega
          have := split_iff.mpr ⟨(List.take_append_drop fn.params rest).symm, l⟩
          rw [s] at this; cases this
        | some q =>
          obtain ⟨taken, below⟩ := q
          obtain ⟨rfl, l⟩ := split_iff.mp s
          simp only [Option.bind_some]
          have t : Takes c.store.spec a fn.params := (takes_iff fs).mpr ⟨fn, there, rfl⟩
          have out := here (valueCode taken.reverse ++ [.REF_FUNC_ADDR a, .CALL_REF yy]) (by
            have := Leave.call (s := c.store.spec) (n := c.frame.arity) (vs := (taken ++ below).reverse) (yy := yy) (is := []) t (by simp; omega)
            rw [reverse_last _ _ (by simp; omega), ← l, List.take_left] at this
            rw [List.reverse_cons]; exact this)
          have called := does_calling (H := H) (P := P) (c := c'.with_ (.REF_FUNC_ADDR a :: (taken ++ f.vals)) f.code) (yy := yy) fs rfl
          refine Does.after out ?_ (calling_later _ _ _)
          refine (congrArg (fun C => Does H P C _) ?_).mp called
          exact next_instr (c := c') (rs := taken.reverse ++ [.REF_FUNC_ADDR a]) (below := f.vals) (is := []) (code := f.code) (by simp) |>.trans (by simp [valueCode, Val.toInstr]; rfl)
    · next no₁ no₂ => exact nothing (fun rest e => no₁ rest e) fun a k rest e _ _ => no₂ a rest e

theorem split_more {n : Nat} {vals taken below : List Val} (h : split n vals = some (taken, below)) (more : List Val) : split n (vals ++ more) = some (taken, below ++ more) := by
  obtain ⟨rfl, l⟩ := split_iff.mp h
  exact split_iff.mpr ⟨by rw [List.append_assoc], l⟩

theorem taking_split (n : Nat) (vals : List Val) (left : List Block) : (taking n vals left).map (·.1) = (split n (along vals left)).map (·.1) := by
  unfold taking along
  cases h : split n vals with
  | none => rfl
  | some q => obtain ⟨taken, below⟩ := q; rw [split_more h]; rfl

/-- **The machine's tail call** is the one that the rules have, which is a call where the function was called. Its limit of calls isn't asked, since there is none more. -/
theorem tail_answer (deep : c.depth = c.callers.length) (a : FuncAddr) (vals : List Val) : call P c a vals true = tailing c (along (.REF_FUNC_ADDR a :: vals) c.frame.blocks) := by
  show _ = match c.callers with
    | [] => none
    | g :: gs => (c.store.funcs[a]?).bind fun f => (split f.params (along vals c.frame.blocks)).bind fun q => calling { c with frame := g, callers := gs, depth := c.depth - 1 } a (q.1 ++ g.vals)
  unfold call
  simp only [ite_true, Option.bind_eq_bind]
  cases cs : c.callers with
  | nil =>
    cases c.store.funcs[a]? with
    | none => rfl
    | some f =>
      simp only [Option.bind_some]
      cases taking f.params vals c.frame.blocks with
      | none => rfl
      | some q =>
        simp only [Option.bind_some]
        cases f.code with
        | HOSTFUNC name => rfl
        | FUNC x ls body =>
          simp only
          cases c.store.instances[f.home]? with
          | none => rfl
          | some home =>
            simp only [Option.bind_some]
            cases List.mapM (fun l => Spec.default_ l.valtype) ls with
            | none => rfl
            | some more => rfl
  | cons g gs =>
    cases there : c.store.funcs[a]? with
    | none => rfl
    | some f =>
      simp only [Option.bind_some]
      have both := taking_split f.params vals c.frame.blocks
      cases t : taking f.params vals c.frame.blocks with
      | none =>
        cases s : split f.params (along vals c.frame.blocks) with
        | none => rfl
        | some q => rw [t, s] at both; cases both
      | some p =>
        cases s : split f.params (along vals c.frame.blocks) with
        | none => rw [t, s] at both; cases both
        | some q =>
          rw [t, s] at both
          obtain ⟨taken, below⟩ := p
          obtain ⟨taken', below'⟩ := q
          cases both
          have l := (split_iff.mp s).2
          simp only [Option.bind_some]
          unfold calling
          have again : split f.params (taken ++ g.vals) = some (taken, g.vals) := split_iff.mpr ⟨rfl, l⟩
          simp only [there, again, Option.bind_eq_bind, Option.bind_some]
          cases f.code with
          | HOSTFUNC name => rfl
          | FUNC x ls body =>
            simp only
            cases c.store.instances[f.home]? with
            | none => rfl
            | some home =>
              simp only [Option.bind_some]
              unfold startLocals
              cases List.mapM (fun l => Spec.default_ l.valtype) ls with
              | none => rfl
              | some more =>
                have depth : c.depth - 1 + 1 = c.depth := by rw [deep, cs]; rfl
                show some (Next.step _) = some (Next.step _)
                rw [depth]

theorem tail_call (deep : c.depth = c.callers.length) (vals : List Val) (some_ : vals ≠ []) : tailCall P c vals = tailing c (along vals c.frame.blocks) := by
  cases vals with
  | nil => exact (some_ rfl).elim
  | cons v vs =>
    cases v with
    | REF_FUNC_ADDR a => exact tail_answer deep a vs
    | _ => rfl

/-- spec 016 FR16: `return_call_ref`. -/
theorem does_return_call_ref (fs : FunctionsIn c.store) (deep : c.depth = c.callers.length) {yy : TypeUse} : Does H P.choices (c.taking (.RETURN_CALL_REF yy)) (exec P (.RETURN_CALL_REF yy) c) := by
  have step : exec P (.RETURN_CALL_REF yy) c = tailing c (along c.frame.vals c.frame.blocks) := by
    have : exec P (.RETURN_CALL_REF yy) c = match c.frame.vals with | [] => tailCall P { c with frame := { c.frame with blocks := [] } } (c.frame.blocks.flatMap (·.below)) | vs => tailCall P c vs := by
      obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
    rw [this]
    cases e : c.frame.vals with
    | cons v vs => exact tail_call deep _ (by simp)
    | nil =>
      simp only
      show _ = tailing c (c.frame.blocks.flatMap (·.below))
      generalize c.frame.blocks.flatMap (·.below) = vals
      cases vals with
      | nil => rfl
      | cons v vs =>
        rw [tail_call (c := { c with frame := { c.frame with blocks := [] } }) deep _ (by simp)]
        show tailing _ (v :: vs ++ []) = _
        rw [List.append_nil]; rfl
  rw [step]
  exact does_tail fs (c := c) (yy := yy) (is := c.frame.code)

/-- spec 016 FR16: `return_call`. -/
theorem does_return_call (fs : FunctionsIn c.store) (deep : c.depth = c.callers.length) {x : Idx} : Does H P.choices (c.taking (.RETURN_CALL x)) (exec P (.RETURN_CALL x) c) := by
  have step : exec P (.RETURN_CALL x) c = (c.frame.home.funcs[x.toNat]?).bind fun a => tailing c (along (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.blocks) := by
    have : exec P (.RETURN_CALL x) c = (c.frame.home.funcs[x.toNat]?).bind fun a => call P c a c.frame.vals true := by obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
    rw [this]
    cases c.frame.home.funcs[x.toNat]? with
    | none => rfl
    | some a => exact tail_answer deep a c.frame.vals
  rw [step]
  have only {vs z' o} (r : Redex H P.choices c.state vs (.RETURN_CALL x) z' o) : ∃ a f, vs = [] ∧ z' = c.state ∧ c.frame.home.funcs[x.toNat]? = some a ∧ c.store.funcs[a]? = some f ∧ o = [.REF_FUNC_ADDR a, .RETURN_CALL_REF f.type.toTypeUse] := by
    cases r with
    | return_call addr same g =>
      subst same
      rw [funcs_eq] at g
      obtain ⟨f, there, rfl⟩ := Option.map_eq_some_iff.mp g
      exact ⟨_, f, rfl, rfl, by rw [← Array.getElem?_toList]; exact addr, there, rfl⟩
  cases addr : c.frame.home.funcs[x.toNat]? with
  | none =>
    refine does_nothing plain_return_call fun ws vs z' o e r => ?_
    obtain ⟨_, _, _, _, h, _⟩ := only r
    rw [addr] at h; cases h
  | some a =>
    simp only [Option.bind_some]
    cases g : c.store.funcs[a]? with
    | none =>
      have : tailing c (along (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.blocks) = none := by
        show (match c.callers with | [] => none | g :: gs => (c.store.funcs[a]?).bind _) = none
        cases c.callers with
        | nil => rfl
        | cons f fs => simp only [g, Option.bind_none]
      rw [this]
      refine does_nothing plain_return_call fun ws vs z' o e r => ?_
      obtain ⟨_, _, _, _, h, g', _⟩ := only r
      cases addr.symm.trans h; rw [g] at g'; cases g'
    | some f =>
      refine does_one plain_return_call (ws := c.frame.vals) (vs := []) (z' := c.state) (o := [.REF_FUNC_ADDR a, .RETURN_CALL_REF f.type.toTypeUse]) rfl (.return_call (funcinst := f.spec c.store.instances) (Array.getElem?_toList.trans addr) rfl (by rw [funcs_eq, g]; rfl)) (fun ws' vs' z' o e r => ?_) ?_ (later_tail _ _)
      · obtain ⟨_, _, rfl, rfl, h, g', rfl⟩ := only r
        cases addr.symm.trans h; cases g.symm.trans g'; exact ⟨e.symm, rfl, rfl⟩
      · have := does_tail (H := H) (P := P.choices) (c := c.with_ (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.code) fs (yy := f.type.toTypeUse) (is := c.frame.code)
        have same : tailing (c.with_ (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.code) (along (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.blocks) = tailing c (along (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.blocks) := rfl
        exact Does.reaches <| (congrArg (fun C => Does H P.choices C (tailing c (along (.REF_FUNC_ADDR a :: c.frame.vals) c.frame.blocks)))
          (next_instr (c := c) (vals := .REF_FUNC_ADDR a :: c.frame.vals) (rs := [.REF_FUNC_ADDR a]) (below := c.frame.vals) (is := []) (code := c.frame.code) rfl)).mp this

/-! ## Calls through a table -/

theorem plain_ref_cast {rt : RefType} : Plain (.REF_CAST rt) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-- **What a call through a table asks first**: the rules get the entry, and cast it to the type of the call. What comes then is the call `next` with the reference on the stack. -/
theorem does_entry (s : TypesIn c.store) (t : TypesOf c.frame.home) {i next : Instr} (p : Plain i) {x : Idx} {tu : TypeUse} (w : SyntaxOnly tu.toHeapType)
    (rule : ∀ vs z' o, Redex H P.choices c.state vs i z' o ↔ vs = [] ∧ z' = c.state ∧ o = [.TABLE_GET x, .REF_CAST (.REF (some .NULL) tu.toHeapType), next]) {answer : Option Next} (later : Later answer)
    (missing : (∀ (at_ : AddrType) (k : Num_ at_.toNumType) (vs : List Val), c.frame.vals ≠ .CONST at_.toNumType k :: vs) ∨ c.entries? x = none → answer = none)
    (over : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) (vs : List Val) a tb, c.frame.vals = .CONST at_.toNumType k :: vs → c.entries? x = some (a, tb) → tb.refs[place k]? = none → ∃ why, answer = c.trap why)
    (entry : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) (vs : List Val) a tb r, c.frame.vals = .CONST at_.toNumType k :: vs → c.entries? x = some (a, tb) → tb.refs[place k]? = some r →
      (c.isOf r (.REF (some .NULL) tu.toHeapType) = false → ∃ why, answer = c.trap why) ∧ (c.isOf r (.REF (some .NULL) tu.toHeapType) = true → Does H P.choices ((c.with_ (r.toVal :: vs) c.frame.code).taking next) answer)) :
    Does H P.choices (c.taking i) answer := by
  -- The instruction gives three, which are in the code then.
  have first : Must H P.choices (c.taking i) ((c.with_ c.frame.vals (.REF_CAST (.REF (some .NULL) tu.toHeapType) :: next :: c.frame.code)).taking (.TABLE_GET x)) := by
    have some_ : ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P.choices c.state vs i z' o := ⟨c.frame.vals, [], _, _, rfl, (rule _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩
    refine .on ⟨_, (taking_step p some_ _).mpr ⟨c.frame.vals, [], _, _, rfl, (rule _ _ _).mpr ⟨rfl, rfl, rfl⟩, rfl⟩⟩ fun D st => ?_
    obtain ⟨ws', vs', z'', o', e', r', rfl⟩ := (taking_step p some_ _).mp st
    obtain ⟨rfl, rfl, rfl⟩ := (rule _ _ _).mp r'
    obtain rfl : c.frame.vals = ws' := e'
    exact .here
  refine Does.behind first ?_ later
  let c₁ := c.with_ c.frame.vals (.REF_CAST (.REF (some .NULL) tu.toHeapType) :: next :: c.frame.code)
  have got := (right_table_get (H := H) (P := P) (c := c₁) (x := x)).does plain_table_get
  show Does H P.choices (c₁.taking (.TABLE_GET x)) answer
  -- Where the machine has nothing for the entry, the run is at its end.
  have none_answer (h : tables P (.TABLE_GET x) c₁ = none) (e : answer = none) : Does H P.choices (c₁.taking (.TABLE_GET x)) answer := by rw [h] at got; rw [e]; exact got
  generalize e : c.frame.vals = vals at missing over entry
  have e₁ : c₁.frame.vals = vals := e
  cases topAddr vals with
  | none_ no =>
    refine none_answer ?_ (missing (.inl no))
    unfold tables
    rw [e₁]
    rcases vals with _ | ⟨v, vs⟩
    · rfl
    · simp only [nat?_none no, Option.bind_eq_bind, Option.bind_none]
      cases c₁.table? x with
      | none => rfl
      | some p => simp only [Option.bind_some]; cases c₁.store.tables[p.1]? <;> rfl
  | addr at_ k vs =>
    cases g : c.entries? x with
    | none =>
      refine none_answer ?_ (missing (.inr g))
      unfold tables
      rw [e₁]
      simp only [nat?_addr, table?_eq, show c₁.entries? x = none from g, Option.map_none, Option.bind_eq_bind, Option.bind_none]
    | some q =>
      obtain ⟨a, tb⟩ := q
      have g₁ : c₁.entries? x = some (a, tb) := g
      have step : tables P (.TABLE_GET x) c₁ = match tb.refs[place k]? with | some r => some (.step (c₁.put (r.toVal :: vs))) | none => c₁.trap .tableBounds := by
        unfold tables
        rw [e₁]
        simp only [nat?_addr, table?_eq, g₁, Option.map_some, Option.bind_eq_bind, Option.bind_some, (entries?_some g₁).2]
        cases tb.refs[place k]? <;> rfl
      rw [step] at got
      cases r : tb.refs[place k]? with
      | none =>
        obtain ⟨why, rfl⟩ := over at_ k vs a tb rfl g r
        rw [r] at got; exact got
      | some ref =>
        rw [r] at got
        obtain ⟨no, yes⟩ := entry at_ k vs a tb ref rfl g r
        refine Does.behind (Gets.must got) ?_ later
        let c₂ := c.with_ (ref.toVal :: vs) (next :: c.frame.code)
        have cast_ := (right_ref_cast (H := H) (P := P) (c := c₂) (rt := .REF (some .NULL) tu.toHeapType) s t w).does plain_ref_cast
        have step : exec P (.REF_CAST (.REF (some .NULL) tu.toHeapType)) c₂ = if c.isOf ref (.REF (some .NULL) tu.toHeapType) then some (.step c₂) else c₂.trap .cast := by
          show (ref? ref.toVal).bind _ = _
          rw [ref?_toVal]; rfl
        rw [step] at cast_
        show Does H P.choices (c₂.taking (.REF_CAST (.REF (some .NULL) tu.toHeapType))) answer
        cases is : c.isOf ref (.REF (some .NULL) tu.toHeapType) with
        | false =>
          obtain ⟨why, rfl⟩ := no is
          rw [is] at cast_; exact cast_
        | true =>
          rw [is] at cast_
          exact Does.behind (Gets.must cast_) (yes is) later

/-- What the entry of a table says of a call. -/
theorem callee_eq {x : Idx} {tu : TypeUse} {at_ : AddrType} (k : Num_ at_.toNumType) {a : Nat} {tb : Table} (g : c.entries? x = some (a, tb)) : callee c x tu (.CONST at_.toNumType k) = match tb.refs[place k]? with
    | none => some (.error (.undefinedElement (place k)))
    | some .REF_NULL_ADDR => some (.error (.uninitializedElement (place k)))
    | some r => if c.isOf r (.REF (some .NULL) tu.toHeapType) then match r with | .REF_FUNC_ADDR a => some (.ok a) | _ => none else some (.error .signature) := by
  unfold callee
  simp only [table?_eq, g, nat?_addr, Option.map_some, Option.bind_eq_bind, Option.bind_some, (entries?_some g).2]; rfl

theorem callee_none {x : Idx} {tu : TypeUse} {v : Val} {vs : List Val} (h : (∀ (at_ : AddrType) (k : Num_ at_.toNumType) (ws : List Val), v :: vs ≠ .CONST at_.toNumType k :: ws) ∨ c.entries? x = none) : callee c x tu v = none := by
  unfold callee
  rcases h with no | g
  · simp only [nat?_none no, Option.bind_eq_bind, Option.bind_none]
    cases c.table? x <;> rfl
  · simp only [table?_eq, g, Option.map_none, Option.bind_eq_bind, Option.bind_none]

/-- spec 016 FR16: `call_indirect`, whose type is one that a module writes. -/
theorem does_call_indirect (fs : FunctionsIn c.store) (s : TypesIn c.store) (t : TypesOf c.frame.home) (deep : c.depth = c.callers.length) {x : Idx} {tu : TypeUse} (w : SyntaxOnly tu.toHeapType) : Does H P.choices (c.taking (.CALL_INDIRECT x tu)) (exec P (.CALL_INDIRECT x tu) c) := by
  let answer : List Val → Option Next := fun vals => match vals with
    | v :: vs => (callee c x tu v).bind fun r => match r with | .ok a => call P c a vs false | .error why => c.trap why
    | [] => none
  have step : exec P (.CALL_INDIRECT x tu) c = answer c.frame.vals := by obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
  rw [step]
  refine does_entry s t plain_call_indirect w (next := .CALL_REF tu) (fun vs z' o => ⟨fun r => by cases r; exact ⟨rfl, rfl, rfl⟩, by rintro ⟨rfl, rfl, rfl⟩; exact .call_indirect _⟩) ?_ (fun h => ?_) (fun at_ k vs a tb e g r => ?_) (fun at_ k vs a tb r e g there => ?_)
  · generalize c.frame.vals = vals
    cases vals with
    | nil => trivial
    | cons v vs => exact later_bind fun r _ => by cases r <;> first | trivial | exact later_call _ _
  · generalize c.frame.vals = vals at h
    cases vals with
    | nil => rfl
    | cons v vs => show (callee c x tu v).bind _ = none; rw [callee_none h]; rfl
  · rw [e]; show ∃ why, (callee c x tu _).bind _ = _; rw [callee_eq k g, r]; exact ⟨_, rfl⟩
  · rw [e]
    show (_ → ∃ why, (callee c x tu _).bind _ = _) ∧ (_ → Does H P.choices _ ((callee c x tu _).bind _))
    rw [callee_eq k g, there]
    cases r with
    | REF_NULL_ADDR =>
      refine ⟨fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
      have := does_call_ref (H := H) (P := P) (c := c.with_ (.REF_NULL_ADDR :: vs) c.frame.code) fs deep (yy := tu)
      exact this
    | REF_FUNC_ADDR b =>
      refine ⟨fun no => ?_, fun yes => ?_⟩
      · simp only [no]; exact ⟨_, rfl⟩
      · simp only [yes]
        exact does_call_at (H := H) (P := P) (c := c.with_ (.REF_FUNC_ADDR b :: vs) c.frame.code) (vals := vs) (yy := tu) fs deep rfl
    | _ =>
      refine ⟨fun no => ?_, fun yes => ?_⟩
      · simp only [no]; exact ⟨_, rfl⟩
      · simp only [yes]
        exact does_call_ref (H := H) (P := P) (c := c.with_ (_ :: vs) c.frame.code) fs deep (yy := tu)

/-- spec 016 FR16: `return_call_indirect`. -/
theorem does_return_call_indirect (fs : FunctionsIn c.store) (s : TypesIn c.store) (t : TypesOf c.frame.home) (deep : c.depth = c.callers.length) {x : Idx} {tu : TypeUse} (w : SyntaxOnly tu.toHeapType) :
    Does H P.choices (c.taking (.RETURN_CALL_INDIRECT x tu)) (exec P (.RETURN_CALL_INDIRECT x tu) c) := by
  let answer : List Val → Option Next := fun vals => match vals with
    | v :: vs => (callee c x tu v).bind fun r => match r with
      | .ok a => call P c a vs true
      | .error (.uninitializedElement i) => if c.callers.isEmpty && nullIs c tu then none else c.trap (.uninitializedElement i)
      | .error why => c.trap why
    | [] => none
  have step : exec P (.RETURN_CALL_INDIRECT x tu) c = answer c.frame.vals := by obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
  rw [step]
  refine does_entry s t plain_return_call_indirect w (next := .RETURN_CALL_REF tu) (fun vs z' o => ⟨fun r => by cases r; exact ⟨rfl, rfl, rfl⟩, by rintro ⟨rfl, rfl, rfl⟩; exact .return_call_indirect _⟩) ?_ (fun h => ?_) (fun at_ k vs a tb e g r => ?_) (fun at_ k vs a tb r e g there => ?_)
  · generalize c.frame.vals = vals
    cases vals with
    | nil => trivial
    | cons v vs =>
      refine later_bind fun r _ => ?_
      split
      · rw [tail_answer deep]; exact later_tail _ _
      · split <;> trivial
      · trivial
  · generalize c.frame.vals = vals at h
    cases vals with
    | nil => rfl
    | cons v vs => show (callee c x tu v).bind _ = none; rw [callee_none h]; rfl
  · rw [e]; show ∃ why, (callee c x tu _).bind _ = _; rw [callee_eq k g, r]; exact ⟨_, rfl⟩
  · rw [e]
    show (_ → ∃ why, (callee c x tu _).bind _ = _) ∧ (_ → Does H P.choices _ ((callee c x tu _).bind _))
    rw [callee_eq k g, there]
    have goes_on (v : Val) : Does H P.choices ((c.with_ (v :: vs) c.frame.code).taking (.RETURN_CALL_REF tu)) (tailing c (along (v :: vs) c.frame.blocks)) :=
      does_tail (H := H) (P := P.choices) (c := c.with_ (v :: vs) c.frame.code) fs (yy := tu) (is := c.frame.code)
    cases r with
    | REF_NULL_ADDR =>
      have null : nullIs c tu = c.isOf .REF_NULL_ADDR (.REF (some .NULL) tu.toHeapType) := rfl
      refine ⟨fun no => ⟨.uninitializedElement (place k), ?_⟩, fun yes => ?_⟩
      · show (if c.callers.isEmpty && nullIs c tu then none else c.trap _) = _
        rw [null, no, Bool.and_false]; rfl
      · show Does H P.choices _ (if c.callers.isEmpty && nullIs c tu then none else c.trap (.uninitializedElement (place k)))
        rw [null, yes, Bool.and_true]
        have := goes_on .REF_NULL_ADDR
        have e : tailing c (along (.REF_NULL_ADDR :: vs) c.frame.blocks) = if c.callers.isEmpty then none else c.trap .nullFunction := rfl
        rw [e] at this
        cases h : c.callers.isEmpty with
        | true => rw [h] at this; exact this
        | false => rw [h] at this; exact this
    | REF_FUNC_ADDR b =>
      refine ⟨fun no => ?_, fun yes => ?_⟩
      · simp only [no]; exact ⟨_, rfl⟩
      · simp only [yes]
        show Does H P.choices _ (call P c b vs true)
        rw [tail_answer deep]; exact goes_on _
    | _ =>
      refine ⟨fun no => ?_, fun yes => ?_⟩
      · simp only [no]; exact ⟨_, rfl⟩
      · simp only [yes]
        exact goes_on _

end Wasm.Machine
