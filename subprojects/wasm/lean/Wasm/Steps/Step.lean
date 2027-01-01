import Wasm.Steps.Atomics
import Wasm.Steps.BulkArrays
import Wasm.Steps.BulkTables
import Wasm.Steps.Conversions
import Wasm.Steps.Grow
import Wasm.Validation.Sequences

/-!
# One step of the machine

Every instruction of `exec`, by the theorem about it (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- What stands in the code of a function: instructions as a module has them, and values. -/
inductive InCode : Instr → Prop where
  | value (v : Val) : InCode v.toInstr
  | written {i : Instr} : Validation.Written i → InCode i
  /-- The call that `$invoke` begins with names the function's closed type. -/
  | invoked (dt : DefType) : InCode (.CALL_REF dt.toTypeUse)

/-- What the theorem about a step asks of a configuration. A valid module brings all of it about, and every step keeps it. -/
structure Sound (c : Config) : Prop where
  functions : FunctionsIn c.store
  types : TypesIn c.store
  alone : Alone c.store
  home : TypesOf c.frame.home
  blocks : GoodBlocks c
  deep : c.depth = c.callers.length

/-- For an instruction that is none of those that go somewhere, and no block that is open. -/
macro "by_rules " r:term : tactic => `(tactic| exact Right.does (by exact ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩) $r)

/-- spec 016 FR16: **one step of the machine** is what the rules for the instruction say, over all choices, and it is at least one of theirs: with every instruction that a module can have. A value in the code is none of them. -/
theorem exec_goes (s : Sound c) (room : P.pages = none ∧ P.entries = none) {i : Instr} (w : InCode i) (f : i ≠ .ATOMIC_FENCE) (none_ : value? i = none) : Does H P.choices (c.taking i) (exec P i c) := by
  obtain ⟨functions, types, alone, home, blocks, deep⟩ := s
  cases w with
  | value v => rw [value?_toInstr] at none_; cases none_
  | invoked dt => exact does_call_ref functions deep
  | written w =>
    cases i with
    | NOP => by_rules right_nop
    | UNREACHABLE => by_rules right_unreachable
    | DROP => by_rules right_drop
    | SELECT => by_rules right_select
    | BLOCK => exact does_block_ home
    | LOOP => exact does_loop home
    | IF_ELSE => exact does_if home
    | BR => exact does_branch blocks
    | BR_IF => exact does_br_if blocks
    | BR_TABLE => exact does_br_table blocks
    | BR_ON_NULL => exact does_br_on_null blocks
    | BR_ON_NON_NULL => exact does_br_on_non_null blocks
    | BR_ON_CAST l a b => exact does_br_on_cast blocks types home w.2.1
    | BR_ON_CAST_FAIL l a b => exact does_br_on_cast_fail blocks types home w.2.1
    | CALL => exact does_call functions deep
    | CALL_REF => exact does_call_ref functions deep
    | CALL_INDIRECT x tu => obtain ⟨y, rfl⟩ := w; exact does_call_indirect functions types home deep (.inr ⟨y, rfl⟩)
    | RETURN => exact does_return
    | RETURN_CALL => exact does_return_call functions deep
    | RETURN_CALL_REF => exact does_return_call_ref functions deep
    | RETURN_CALL_INDIRECT x tu => obtain ⟨y, rfl⟩ := w; exact does_return_call_indirect functions types home deep (.inr ⟨y, rfl⟩)
    | THROW => exact does_throw_tag blocks
    | THROW_REF => exact does_throw_ref blocks
    | TRY_TABLE => exact does_try_table home
    | TRY => exact does_try home
    | TRY_DELEGATE => exact does_try_delegate home
    | RETHROW => exact does_rethrow blocks
    | LOCAL_GET => by_rules right_local_get
    | LOCAL_SET => by_rules right_local_set
    | LOCAL_TEE => exact does_local_tee
    | GLOBAL_GET => by_rules right_global_get
    | GLOBAL_SET => by_rules right_global_set
    | TABLE_GET => by_rules right_table_get
    | TABLE_SET => by_rules right_table_set
    | TABLE_SIZE => by_rules right_table_size
    | TABLE_GROW => by_rules (right_table_grow room.2)
    | TABLE_FILL => exact does_table_fill
    | TABLE_COPY => exact does_table_copy
    | TABLE_INIT => exact does_table_init
    | ELEM_DROP => by_rules right_elem_drop
    | LOAD => by_rules (right_load_any alone)
    | STORE => by_rules (right_store_any alone)
    | VLOAD => by_rules (right_vload alone)
    | VLOAD_LANE => by_rules (right_vload_lane alone)
    | VSTORE => by_rules (right_vstore alone)
    | VSTORE_LANE => by_rules (right_vstore_lane alone)
    | MEMORY_SIZE => by_rules (right_memory_size alone)
    | MEMORY_GROW => by_rules (right_memory_grow alone room.1)
    | MEMORY_FILL => exact does_memory_fill alone
    | MEMORY_COPY => exact does_memory_copy alone
    | MEMORY_INIT => exact does_memory_init alone
    | ATOMIC_LOAD => by_rules (right_atomic_load alone)
    | ATOMIC_STORE => by_rules (right_atomic_store alone)
    | ATOMIC_RMW => by_rules (right_atomic_rmw alone)
    | ATOMIC_CMPXCHG => by_rules (right_atomic_cmpxchg alone)
    | MEMORY_NOTIFY => by_rules (right_memory_notify alone)
    | MEMORY_WAIT => by_rules (right_memory_wait alone)
    | ATOMIC_FENCE => exact (f rfl).elim
    | DATA_DROP => by_rules right_data_drop
    | REF_NULL => by_rules right_ref_null
    | REF_IS_NULL => by_rules right_ref_is_null
    | REF_AS_NON_NULL => by_rules right_ref_as_non_null
    | REF_EQ => by_rules right_ref_eq
    | REF_TEST => by_rules (right_ref_test types home w.1)
    | REF_CAST => by_rules (right_ref_cast types home w.1)
    | REF_FUNC => by_rules right_ref_func
    | REF_I31 => by_rules right_ref_i31
    | I31_GET => by_rules right_i31_get
    | STRUCT_NEW => by_rules (right_struct_new home)
    | STRUCT_NEW_DEFAULT => exact does_struct_new_default home
    | STRUCT_GET => by_rules (right_struct_get home)
    | STRUCT_SET => by_rules (right_struct_set home)
    | ARRAY_NEW => exact does_array_new home
    | ARRAY_NEW_DEFAULT => exact does_array_new_default home
    | ARRAY_NEW_FIXED => by_rules (right_array_new_fixed home)
    | ARRAY_NEW_DATA => exact does_array_new_data home
    | ARRAY_NEW_ELEM => exact does_array_new_elem home
    | ARRAY_GET => by_rules (right_array_get home)
    | ARRAY_SET => by_rules (right_array_set home)
    | ARRAY_LEN => by_rules right_array_len
    | ARRAY_FILL => exact does_array_fill home
    | ARRAY_COPY => exact does_array_copy home
    | ARRAY_INIT_DATA => exact does_array_init_data home
    | ARRAY_INIT_ELEM => exact does_array_init_elem home
    | EXTERN_CONVERT_ANY => by_rules right_extern_convert_any
    | ANY_CONVERT_EXTERN => by_rules right_any_convert_extern
    | CONST nt n => cases none_
    | UNOP => by_rules right_unop
    | BINOP => by_rules right_binop
    | TESTOP => by_rules right_testop
    | RELOP => by_rules right_relop
    | CVTOP => by_rules right_cvtop
    | WIDEOP => by_rules right_wideop
    | EXTWIDEOP => by_rules right_extwideop
    | VCONST vt n => cases none_
    | VVUNOP => by_rules right_vvunop
    | VVBINOP => by_rules right_vvbinop
    | VVTERNOP => by_rules right_vvternop
    | VVTESTOP => by_rules right_vvtestop
    | VUNOP => by_rules (right_vunop total_vunop)
    | VBINOP => by_rules (right_vbinop total_vbinop)
    | VTERNOP => by_rules (right_vternop total_vternop)
    | VTESTOP => by_rules right_vtestop
    | VRELOP => by_rules right_vrelop
    | VSHIFTOP => by_rules right_vshiftop
    | VBITMASK => by_rules right_vbitmask
    | VSWIZZLOP => by_rules right_vswizzlop
    | VSHUFFLE => by_rules right_vshuffle
    | VEXTUNOP => by_rules right_vextunop
    | VEXTBINOP => by_rules right_vextbinop
    | VEXTTERNOP => by_rules right_vextternop
    | VNARROW => by_rules right_vnarrow
    | VCVTOP => by_rules right_vcvtop
    | VSPLAT => by_rules right_vsplat
    | VEXTRACT_LANE => by_rules right_vextract_lane
    | VREPLACE_LANE => by_rules right_vreplace_lane
    | REF_I31_NUM | REF_NULL_ADDR | REF_STRUCT_ADDR | REF_ARRAY_ADDR | REF_FUNC_ADDR | REF_EXN_ADDR | REF_HOST_ADDR | REF_EXTERN => exact w.elim
    | LABEL | FRAME | HANDLER | LEGACY | DELEGATE | CAUGHT | DELEGATING | WAITX | PERFORM | HOSTE | TRAP => exact w.elim

/-- A value of the code is put on the stack. -/
theorem exec_value (v : Val) : exec P v.toInstr c = some (.step (c.put (v :: c.frame.vals))) := by cases v <;> rfl

theorem value?_some {i : Instr} {v : Val} (h : value? i = some v) : i = v.toInstr := by cases i <;> cases h <;> rfl

/-- And so each instruction does what the rules say. -/
theorem exec_spec (s : Sound c) (room : P.pages = none ∧ P.entries = none) {i : Instr} (w : InCode i) (f : i ≠ .ATOMIC_FENCE) : Reaches H P.choices (c.taking i) (exec P i c) := by
  cases h : value? i with
  | none => exact (exec_goes s room w f h).reaches
  | some v => rw [value?_some h, exec_value]; exact does_value v

/-! ## What comes next -/

/-- The values of a block that is done stand below it. -/
theorem goes_block {P : Choices} {b : Block} {bs : List Block} (e : c.frame.blocks = b :: bs) (done : c.frame.code = []) :
    Does H P c.spec (some (.step { c with frame := { c.frame with blocks := bs, vals := c.frame.vals ++ b.below, code := b.rest } })) := by
  show Gets H P _ _
  have here : c.spec = inCallers c.store.spec c.frame.arity c.frame.spec c.callers (inBlocks bs (b.within (valueCode c.frame.vals.reverse))) := by
    unfold Config.spec Config.at_ Frame.here; rw [e, done, List.append_nil]; rfl
  let f : Frame := { c.frame with blocks := bs, vals := c.frame.vals ++ b.below, code := b.rest }
  have there : Config.spec { c with frame := f } = _ := spec_step c f rfl rfl rfl
  rw [here, there]
  refine (goes_inCallers (goes_inBlocks (bs := bs) (values_leave c.frame.vals))).must.gets fun h => ?_
  obtain ⟨a, m, e'⟩ := within_wrap b (valueCode c.frame.vals.reverse)
  have h : b.within _ = f.here := inBlocks_inj bs (inCallers_inj c.callers h)
  rw [e'] at h
  exact code_ne (a.no_value m) h

/-- The next instruction does at least one step, but where a value of the code is put on the stack. -/
theorem advance_goes (s : Sound c) (room : P.pages = none ∧ P.entries = none) (w : ∀ i is, c.frame.code = i :: is → (InCode i ∧ i ≠ .ATOMIC_FENCE) ∧ value? i = none) : Does H P.choices c.spec (some (advance P c)) := by
  unfold advance
  simp only
  cases code : c.frame.code with
  | cons i is =>
    obtain ⟨⟨inside, no⟩, none_⟩ := w i is code
    let c' : Config := { c with frame := { c.frame with code := is } }
    have taken : c.spec = c'.taking i := by unfold Config.spec Config.taking Frame.here; rw [code]; rfl
    have := exec_goes (H := H) (P := P) (c := c') (i := i) ⟨s.functions, s.types, s.alone, s.home, s.blocks, s.deep⟩ room inside no none_
    simp only
    rw [taken]
    cases e : exec P i c' with
    | none => rw [e] at this; exact this
    | some n => rw [e] at this; exact this
  | nil =>
    simp only
    cases bs : c.frame.blocks with
    | cons b bs => exact goes_block bs code
    | nil =>
      simp only
      have here : c.spec = c.at_ (valueCode c.frame.vals.reverse) := by unfold Config.spec Frame.here; rw [code, List.append_nil]
      rw [here]
      cases cs : c.callers with
      | nil =>
        show (c.at_ (valueCode c.frame.vals.reverse)).state.store = c.store.spec ∧ (c.at_ (valueCode c.frame.vals.reverse)).instrs = valueCode c.frame.vals.reverse
        have same : c.at_ (valueCode c.frame.vals.reverse) = ⟨⟨c.store.spec, c.frame.spec⟩, valueCode c.frame.vals.reverse⟩ := by unfold Config.at_; rw [cs, bs]; rfl
        rw [same]; exact ⟨rfl, rfl⟩
      | cons g gs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
        split
        · next l =>
          have := does_end (H := H) (P := P.choices) (c := c) (by rw [cs]; simp) bs l
          have some_ : leave c c.frame.vals = some (.step { c with frame := { g with vals := c.frame.vals ++ g.vals }, callers := gs, depth := c.depth - 1 }) := by unfold leave; rw [cs]
          rw [some_] at this ⊢; exact this
        · next l => exact ends_end (by rw [cs]; simp) bs l

theorem advance_spec (s : Sound c) (room : P.pages = none ∧ P.entries = none) (w : ∀ i is, c.frame.code = i :: is → InCode i ∧ i ≠ .ATOMIC_FENCE) : Follows H P.choices c.spec (advance P c) := by
  by_cases h : ∀ i is, c.frame.code = i :: is → value? i = none
  · exact (advance_goes s room fun i is e => ⟨w i is e, h i is e⟩).reaches
  · obtain ⟨i, v, is, code, e⟩ : ∃ i v is, c.frame.code = i :: is ∧ value? i = some v := by
      cases code : c.frame.code with
      | nil => exact (h fun _ _ e => by rw [code] at e; cases e).elim
      | cons i is =>
        cases e : value? i with
        | some v => exact ⟨i, v, is, rfl, e⟩
        | none => exact (h fun j js e' => by rw [code] at e'; cases e'; exact e).elim
    obtain rfl := value?_some e
    let c' : Config := { c with frame := { c.frame with code := is } }
    have taken : c.spec = c'.taking v.toInstr := by unfold Config.spec Config.taking Frame.here; rw [code]; rfl
    have : advance P c = .step (c'.put (v :: c'.frame.vals)) := by
      unfold advance
      simp only
      rw [code]
      simp only
      rw [exec_value]
    rw [taken, this]
    exact does_value (H := H) (P := P.choices) (c := c') v

/-- spec 016 FR16: **a step of the machine is at least one of the rules**, but where a value of the code is put on the stack, which changes nothing for the source. So the machine gets on. -/
theorem step_goes (s : Sound c) (room : P.pages = none ∧ P.entries = none) (w : ∀ i is, c.frame.code = i :: is → (InCode i ∧ i ≠ .ATOMIC_FENCE) ∧ value? i = none) : Does H P.choices c.spec (some (next P c)) := by
  unfold next
  cases h : P.over c with
  | some over => exact ⟨_, .here, at_store _ _ _ _ _, (over_some h).2⟩
  | none => exact advance_goes s room w

/-- spec 016 FR13, FR16: **what the machine says comes next** is what the relation does, over all choices; and where a limit of the profile ends the run, the relation comes to a configuration that has more than that. -/
theorem step_spec (s : Sound c) (room : P.pages = none ∧ P.entries = none) (w : ∀ i is, c.frame.code = i :: is → InCode i ∧ i ≠ .ATOMIC_FENCE) : Follows H P.choices c.spec (next P c) := by
  unfold next
  cases h : P.over c with
  | some over => exact ⟨_, .here, at_store _ _ _ _ _, (over_some h).2⟩
  | none => exact advance_spec s room w

end Wasm.Machine
