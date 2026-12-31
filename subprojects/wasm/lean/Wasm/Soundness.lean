import Wasm.Gen.SoundnessConfigurations
import Wasm.Gen.ExecutionInstructions

/-!
# What the appendix on soundness writes itself

`appendix/properties.rst` has rules that the source does not: for results, and for the instances of host functions. They are here with its sentences (spec 016 FR1). Of the theorems of that
appendix only those about bounds of value types are proved yet (`Wasm.Lattice`).
-/

namespace Wasm

/-- The empty context. -/
def noContext : Context := ⟨[], [], [], [], [], [], [], [], [], [], none, [], [], []⟩

/-- `S ⊢ result : [t*]`: "Results can be classified by result types as follows." -/
inductive Result_ok (S : Store) : Result → List ValType → Prop where
  /-- "For each value `val_i`: the value is valid with some value type `t_i`. Then the result is valid with result type `[t*]`." -/
  | vals {vals : List Val} {ts : List ValType} : vals.length = ts.length → (∀ val t, (val, t) ∈ List.zip vals ts → Spec.Val_ok S val t) → Result_ok S (.VALS vals) ts
  /-- "The value `REF.EXN_ADDR a` must be valid. Then the result is valid with result type `[t*]`, for any valid closed result types." -/
  | exception {a : ExnAddr} {ts : List ValType} : Spec.Val_ok S (.REF_EXN_ADDR a) (.REF none .EXN) → Spec.Resulttype_ok noContext ts → Result_ok S (.REF_EXN_ADDR_THROW_REF a) ts
  /-- "The result is valid with result type `[t*]`, for any valid closed result types." -/
  | trap {ts : List ValType} : Spec.Resulttype_ok noContext ts → Result_ok S .TRAP ts

/-- `S ⊢ {TYPE deftype, HOSTFUNC hf} : deftype`, for what the host functions of `H` do. "This rule states that, if appropriate pre-conditions about store and arguments are satisfied, then executing the
host function must satisfy appropriate post-conditions about store and results." -/
structure HostFunc_ok (H : Host) (S : Store) (dt : DefType) (hf : HostFunc) : Prop where
  /-- "The defined type must be valid under an empty context." -/
  type : Spec.Deftype_ok noContext dt
  /-- "The expansion of defined type must be some function type `FUNC [t_1*] → [t_2*]`. For every valid store `S_1` extending `S` and every sequence of values whose types coincide with `t_1*`: executing
  `hf` in store `S_1` has a non-empty set of possible outcomes. For every element `R` of this set: either `R` must be ⊥ (i.e., divergence), or `R` consists of a valid store `S_2` extending `S_1`
  and a result whose type coincides with `[t_2*]`." -/
  outcomes : ∃ t_1s t_2s, Spec.Expand dt (.FUNC t_1s t_2s) ∧ ∀ S_1 vals, Spec.Store_ok S_1 → Spec.Extend_store S S_1 → Result_ok S_1 (.VALS vals) t_1s →
    (∃ R, H.hostcall hf S_1 vals R) ∧ ∀ R, H.hostcall hf S_1 vals R → R = .BOT ∨ ∃ S_2 r, Spec.Store_ok S_2 ∧ Spec.Extend_store S_1 S_2 ∧ Result_ok S_2 r t_2s ∧ R = .RES S_2 r

/-- "For a WebAssembly implementation to be sound in the presence of host functions, every host function instance must be valid" (`exec/instructions.rst`). -/
def Host.Valid (H : Host) (S : Store) : Prop := ∀ fi ∈ S.FUNCS, ∀ a, fi.CODE = .HOSTFUNC a → HostFunc_ok H S fi.TYPE ⟨a⟩

end Wasm
