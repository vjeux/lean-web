import Wasm.Limits.Modules
import Wasm.Soundness
import Wasm.Threads.Steps

/-!
# Valid configurations of several threads

What the threads proposal changes in the appendix on soundness (`core/appendix/properties`, Configuration Validity) and in the one on limits (`core/appendix/implementation`, Execution). Its
theorems are not proved yet, and neither are the core's.
-/

namespace Wasm.Threads

/-- Configuration Validity, 2 to 4: a thread has a result type, under the type that a `return` in it may have. That is none, outside of a call. -/
inductive Thread_ok (s : Store) (returns : Option ResultType) : Thread → ResultType → Prop where
  | mk {t : Thread} {C : Context} {ts : List ValType} : Spec.Frame_ok s t.frame C → Spec.Expr_ok2 s { C with RETURN := returns } t.instrs ts → Thread_ok s returns t ts

/-- Configurations, 1 to 5: the store is valid, and so is each thread. The type of a configuration is the list of their types. -/
structure Config_ok (c : Config) (tss : List ResultType) : Prop where
  store : Spec.Store_ok c.store
  count : c.threads.length = tss.length
  threads : ∀ t ts, (t, ts) ∈ List.zip c.threads tss → Thread_ok c.store none t ts

/-- The context of a frame allows no `return`. -/
theorem frame_returns_nothing {s : Store} {f : Frame} {C : Context} (h : Spec.Frame_ok s f C) : C.RETURN = none := by
  cases h with
  | mk m _ _ => cases m with
    | mk => rfl

/-- spec 016 FR7: a configuration of one thread is valid exactly when the core says so. -/
theorem one_thread {s : Store} {f : Frame} {is : List Instr} {h : Time} {ts : List ValType} : Config_ok ⟨s, [⟨f, is, h⟩]⟩ [ts] ↔ Spec.Config_ok ⟨⟨s, f⟩, is⟩ ts := by
  constructor
  · intro ⟨store, _, each⟩
    cases each _ _ (List.mem_cons_self ..) with
    | mk frame body => exact .mk (.mk store frame) (without_return frame ▸ body)
  · intro ok
    cases ok with
    | mk state body => cases state with
      | mk store frame =>
        refine ⟨store, rfl, fun t us mem => ?_⟩
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        exact .mk (C := _) frame ((without_return frame).symm ▸ body)
where
  without_return {s : Store} {f : Frame} {C : Context} (h : Spec.Frame_ok s f C) : { C with RETURN := none } = C := by
    rw [← frame_returns_nothing h]

/-- Host Function Instances: what a function of the host does are steps of its thread here (`Step.hostCall` and those after it), so nothing but its type is asked for. -/
def HostFunc_ok (dt : DefType) : Prop := Spec.Deftype_ok noContext dt ∧ ∃ t_1s t_2s, Spec.Expand dt (.FUNC t_1s t_2s)

/-- What limits can be about besides the dimensions of the core (Implementation Limitations, Execution). -/
inductive Dimension where
  /-- the threads of a configuration -/
  | threads
  /-- those of them that wait -/
  | suspended
deriving DecidableEq

/-- Whether a thread waits: the next instruction is the one that `memory.atomic.wait` leaves. -/
def Thread.isSuspended (t : Thread) : Bool := match Wasm.Limit.next t.instrs with
  | some (.WAITX _ _) => true
  | _ => false

/-- How much of a dimension a configuration has. -/
def Dimension.of (c : Config) : Dimension → Nat
  | .threads => c.threads.length
  | .suspended => c.threads.countP (·.isSuspended)

/-- Implementation Limitations, Execution: a program can end where a limit on one of these is exceeded, as it can for those of the core (`Limit.MayEnd`). -/
def MayEnd (limit : Dimension → Option Nat) (c : Config) (d : Dimension) : Prop := Limit.Exceeded limit (Dimension.of c) d

end Wasm.Threads
