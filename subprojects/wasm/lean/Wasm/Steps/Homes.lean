import Wasm.Steps.Instantiate
import Wasm.Steps.Limits

/-!
# What no step changes

An instance is at its place in the store for as long as the store is there, and a frame of the source keeps its module. So the instance that a module got is still that one when its segments and its start function are done, and it is the
one that `module_instantiate` of the embedding interface returns (spec 016 FR15).
-/

namespace Wasm.Machine

open Steps Types Validation

variable {H : Host} {P : Profile}

/-- Whatever comes next has these instances. -/
def SameHomes (homes : Array Instance) : Option Next → Prop
  | some (.step c) => c.store.instances = homes
  | some (.ask cs) => ∀ c, cs.Has c → c.store.instances = homes
  | some (.host _ _ c) | some (.wait _ _ _ _ _ c) | some (.notify _ _ _ c) => c.store.instances = homes
  | some (.done s _) => s.instances = homes
  | _ => True

variable {homes : Array Instance} {c : Config}

theorem homes_bind {α : Type} {o : Option α} {f : α → Option Next} (h : ∀ a, SameHomes homes (f a)) : SameHomes homes (o.bind f) := by
  cases o with
  | none => trivial
  | some a => exact h a

/-- Into what an answer is asked from, one layer. -/
macro "through" : tactic => `(tactic| first
  | exact trivial
  | assumption
  | (refine homes_bind fun _ => ?_)
  | split
  | dsimp only)

theorem homes_growth {at_ : AddrType} {old : Nat} {fits : Bool} {vs : List Val} {grown : Config → Config} (h : c.store.instances = homes) (g : (grown c).store.instances = homes) : SameHomes homes (growth at_ old fits c vs grown) := by
  unfold growth
  simp only
  split
  · rintro c' ⟨k, _, e⟩
    simp only [Option.some.injEq] at e
    subst e
    split
    · exact g
    · exact h
  · exact h

theorem homes_memory (i : Instr) (h : c.store.instances = homes) : SameHomes homes (memory P i c) := by
  unfold memory fillOne copyOne initOne
  repeat first | exact homes_growth h h | through

theorem homes_tables (i : Instr) (h : c.store.instances = homes) : SameHomes homes (tables P i c) := by
  unfold tables fillTableOne copyTableOne initTableOne
  repeat first | exact homes_growth h h | through

theorem homes_atomics (i : Instr) (h : c.store.instances = homes) : SameHomes homes (atomics i c) := by
  unfold atomics access
  repeat through

theorem homes_heap (i : Instr) (h : c.store.instances = homes) : SameHomes homes (heap i c) := by
  unfold heap structNew structNewDefault structGet structSet arrayNew arrayNewDefault arrayNewFixed arrayNewData arrayNewElem arrayGet arraySet arrayLen fillFieldsOne copyFieldsOne initElemOne initDataOne
  unfold Config.newStruct Config.newArray
  repeat through

theorem homes_compute (i : Instr) (h : c.store.instances = homes) : SameHomes homes (compute P i c) := by
  rw [compute_eq]
  refine homes_bind fun p => ?_
  cases p.1 with
  | error why => exact h
  | ok r =>
    simp only
    split
    · cases r.get 0 with
      | none => trivial
      | some v => exact h
    · intro c' has
      obtain ⟨v, _, rfl⟩ := Results.has_map.mp has
      exact h

theorem homes_goTo (h : c.store.instances = homes) (l : Nat) : SameHomes homes (goTo c l) := by
  unfold goTo leave
  repeat through

theorem homes_branch (h : c.store.instances = homes) (l : Nat) : SameHomes homes (branch P c l) := by
  unfold branch
  split
  · exact h
  · exact homes_goTo h l

theorem homes_throwing (h : c.store.instances = homes) (a : ExnAddr) : SameHomes homes (throwing c a) := by
  unfold throwing throwing.caughtBy throwing.out throwing.on
  repeat first | (apply homes_goTo; exact h) | through

theorem homes_call (h : c.store.instances = homes) (a : FuncAddr) (vals : List Val) (tail : Bool) : SameHomes homes (call P c a vals tail) := by
  unfold call
  repeat through

theorem homes_tailCall (h : c.store.instances = homes) (vals : List Val) : SameHomes homes (tailCall P c vals) := by
  unfold tailCall
  repeat first | exact homes_call h _ _ _ | through

theorem homes_exec (i : Instr) (h : c.store.instances = homes) : SameHomes homes (exec P i c) := by
  unfold exec enter leave
  repeat first
    | (apply homes_memory; exact h)
    | (apply homes_tables; exact h)
    | (apply homes_atomics; exact h)
    | (apply homes_heap; exact h)
    | (apply homes_compute; exact h)
    | (apply homes_throwing; exact h)
    | (apply homes_call; exact h)
    | (apply homes_tailCall; exact h)
    | (apply homes_branch; exact h)
    | through

/-- **No step takes an instance away or changes one**: only an instantiation brings one more. -/
theorem homes_advance (c : Config) : SameHomes c.store.instances (some (advance P c)) := by
  unfold advance leave
  dsimp only
  split
  · next i is code =>
    have := homes_exec (P := P) (homes := c.store.instances) (c := { c with frame := { c.frame with code := is } }) i rfl
    split
    · next n e => rw [e] at this; exact this
    · trivial
  · split
    · rfl
    · split
      · rfl
      · split
        · split
          · trivial
          · rfl
        · trivial

theorem homes_next (c : Config) : SameHomes c.store.instances (some (next P c)) := by
  unfold next
  split
  · rfl
  · exact homes_advance c

/-- What the host gives is answered in the store that it leaves. -/
theorem answers_store {c d : Config} {r : Result} (h : Answers c r d) : d.store = c.store := by cases h <;> rfl

/-- What the host leaves has the instances that were there, at their places. -/
def HostKeeps (H : Host) : Prop := ∀ (name : String) (s s' : Store) (args : List Val) (r : Result), H.hostcall (.HOSTFUNC name) s.spec args (.RES s'.spec r) → ∀ (a : Nat) (i : Instance), s.instances[a]? = some i → s'.instances[a]? = some i

/-- An instance stays at its place through a run. -/
theorem comes_keeps (good : HostKeeps H) {c : Config} {s : Store} {o : Outcome} (h : Comes H P c s o) {a : Nat} {i : Instance} (there : c.store.instances[a]? = some i) : s.instances[a]? = some i := by
  induction h with
  | @done c s o e => have := homes_next (P := P) c; rw [e] at this; rw [show s.instances = _ from this]; exact there
  | @step c c' s o e _ ih => have := homes_next (P := P) c; rw [e] at this; exact ih (by rw [show c'.store.instances = _ from this]; exact there)
  | @ask c c' cs s o e has _ ih => have := homes_next (P := P) c; rw [e] at this; exact ih (by rw [show c'.store.instances = _ from this c' has]; exact there)
  | @host c d d' name args s s' r o e called _ answers _ ih =>
    have := homes_next (P := P) c
    rw [e] at this
    refine ih ?_
    rw [show d'.store = s' from answers_store answers]
    exact good name d.store s' args r called a i (by rw [show d.store.instances = _ from this]; exact there)
  | @trap c d name args s' why e called _ =>
    have := homes_next (P := P) c
    rw [e] at this
    exact good name d.store s' args .TRAP called a i (by rw [show d.store.instances = _ from this]; exact there)

/-- The store at the end of a run is one that the theorems are about. -/
theorem comes_kept {H : Host} {c : Config} {s : Store} {o : Outcome} (h : Comes H P c s o) (k : Kept c) : StoreKept s := by
  induction h with
  | @done c s o e => have := next_keeps (P := P) k; rw [e] at this; exact this.1
  | @step c c' s o e _ ih => have := next_keeps (P := P) k; rw [e] at this; exact ih this
  | @ask c c' cs s o e has _ ih => have := next_keeps (P := P) k; rw [e] at this; exact ih (this c' has)
  | @host c d d' name args s s' r o e _ good answers _ ih => have := next_keeps (P := P) k; rw [e] at this; exact ih (answer_kept (Kept.withStore this good) answers)
  | trap _ _ good => exact good

/-- The instance that a module gets is in the store, at the place that is said. -/
theorem instance_there {s : Store} {m : Module} {imports : List ExternAddr} {i : Nat} {c : Config} (h : instantiate P s m imports = .ok (i, c)) : c.callers = [] ∧ c.store.instances[i]? = some c.frame.home := by
  unfold instantiate at h
  obtain ⟨⟨types, shapes⟩, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨⟨s₁, home, vals⟩, _, h⟩ := bind_ok.mp h
  obtain ⟨⟨s₂, refs⟩, _, h⟩ := bind_ok.mp h
  obtain ⟨⟨s₃, segments⟩, _, h⟩ := bind_ok.mp h
  obtain ⟨⟨s₄, own⟩, al, h⟩ := bind_ok.mp h
  obtain ⟨code, _, e⟩ := bind_ok.mp h
  cases e
  refine ⟨rfl, ?_⟩
  have al := given_ok.mp al
  unfold allocate at al
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at al
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩ := al
  cases e
  show (s₃.instances.push _)[s₃.instances.size]? = some _
  rw [Array.getElem?_push_size]

/-! ## The module of a frame -/

theorem with_local_module {z z' : State} {x : LocalIdx} {v : Val} (h : Spec.with_local z x v = some z') : z'.frame.MODULE = z.frame.MODULE := by
  unfold Spec.with_local at h; split at h <;> cases h; rfl

theorem of_bind {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b := Option.bind_eq_some_iff.mp h

/-- What changes the store leaves the frame as it is. -/
theorem with_global_frame {z z' : State} {x : GlobalIdx} {v : Val} (h : Spec.with_global z x v = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h; obtain ⟨_, _, h⟩ := of_bind h; cases h; rfl

theorem with_table_frame {z z' : State} {x : TableIdx} {i : Nat} {r : Ref} (h : Spec.with_table z x i r = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h; obtain ⟨_, _, h⟩ := of_bind h; split at h <;> cases h; rfl

theorem with_tableinst_frame {z z' : State} {x : TableIdx} {ti : TableInst} (h : Spec.with_tableinst z x ti = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h; split at h <;> cases h; rfl

theorem with_mem_frame {z z' : State} {x : MemIdx} {i j : Nat} {bs : List Byte} (h : Spec.with_mem z x i j bs = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h
  split at h
  · obtain ⟨_, _, h⟩ := of_bind h; obtain ⟨_, _, h⟩ := of_bind h; split at h <;> cases h; rfl
  · cases h

theorem with_meminst_frame {z z' : State} {x : MemIdx} {mi : MemInst} (h : Spec.with_meminst z x mi = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h; split at h <;> cases h; rfl

theorem with_elem_frame {z z' : State} {x : ElemIdx} {rs : List Ref} (h : Spec.with_elem z x rs = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h; obtain ⟨_, _, h⟩ := of_bind h; cases h; rfl

theorem with_data_frame {z z' : State} {x : DataIdx} {bs : List Byte} (h : Spec.with_data z x bs = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h; obtain ⟨_, _, h⟩ := of_bind h; cases h; rfl

theorem with_struct_frame {z z' : State} {a : StructAddr} {i : Nat} {fv : FieldVal} (h : Spec.with_struct z a i fv = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h; split at h <;> cases h; rfl

theorem with_array_frame {z z' : State} {a : ArrayAddr} {i : Nat} {fv : FieldVal} (h : Spec.with_array z a i fv = some z') : z'.frame = z.frame := by
  obtain ⟨_, _, h⟩ := of_bind h; split at h <;> cases h; rfl

/-- No step changes the module of a frame. -/
theorem step_module {P : Choices} {C D : Wasm.Config} (h : Spec.Step H P C D) : D.state.frame.MODULE = C.state.frame.MODULE := by
  induction h
  all_goals first
    | with_reducible assumption
    | with_reducible_and_instances rfl
    | (apply with_local_module; with_reducible assumption)
    | (apply congrArg; apply with_global_frame; with_reducible assumption)
    | (apply congrArg; apply with_table_frame; with_reducible assumption)
    | (apply congrArg; apply with_tableinst_frame; with_reducible assumption)
    | (apply congrArg; apply with_mem_frame; with_reducible assumption)
    | (apply congrArg; apply with_meminst_frame; with_reducible assumption)
    | (apply congrArg; apply with_elem_frame; with_reducible assumption)
    | (apply congrArg; apply with_data_frame; with_reducible assumption)
    | (apply congrArg; apply with_struct_frame; with_reducible assumption)
    | (apply congrArg; apply with_array_frame; with_reducible assumption)
    | exact (rfl : (Spec.add_exninst _ _).frame.MODULE = _)
    | exact (rfl : (Spec.add_structinst _ _).frame.MODULE = _)
    | exact (rfl : (Spec.add_arrayinst _ _).frame.MODULE = _)

theorem steps_module {P : Choices} {C D : Wasm.Config} (h : Spec.Steps H P C D) : D.state.frame.MODULE = C.state.frame.MODULE := by
  induction h with
  | refl => rfl
  | trans s _ ih => exact ih.trans (step_module s)

end Wasm.Machine
