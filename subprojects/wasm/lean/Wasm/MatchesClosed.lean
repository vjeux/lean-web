import Wasm.Embed
import Wasm.Embedding
import Wasm.Matches

/-!
# Matching of closed types

The types of instances are closed, so two of them are compared without a context, also when they come from two modules. `match_valtype` and `match_externtype` of the embedding interface do that, and answer what the
rules say in the empty context (`Embedding.match_valtype_iff`, `Embedding.match_externtype_iff`). Closing a type that matching can be asked about gives one of that kind (`Types.fit_closed`; spec 016 FR9, FR15).
-/

namespace Wasm

namespace Types

theorem valid_empty : ValidTypes Embed.empty := ⟨fun _ _ e => by simp [Embed.empty] at e, Embed.empty, ⟨rfl, rfl⟩, fun _ _ e => by simp [Embed.empty] at e⟩

theorem closures_empty : Closures Embed.empty [] := ⟨by simp, rfl, rfl⟩

theorem closing_nil : closing [] = TypeVar.toTypeUse := by funext tv; cases tv <;> simp [closing, TypeVar.toTypeUse]

variable {C : Context}

/-- A closed definition is unrolled in the empty context as in the one that it was closed in. -/
theorem unroll_closed {cs : List DefType} (k : Closures C cs) {a : HeapType} (n : ∀ i, a ≠ .REC i) : Spec.unrollht_ Embed.empty (closeAt cs a) = (Spec.unrollht_ C a).map (·.subst (closing cs)) := by
  rw [unroll_close k a n]
  cases h : closeAt cs a with
  | DEF rt i => rfl
  | IDX x => simp [Spec.unrollht_, Embed.empty]
  | REC i => simp [Spec.unrollht_, Embed.empty]
  | _ => rfl

theorem chained_closed {cs : List DefType} (k : Closures C cs) {a : HeapType} (c : Chained C a) : (∀ i, a ≠ .REC i) → Chained Embed.empty (closeAt cs a) := by
  induction c with
  | @mk a f tus ct un one supers same own ih =>
    intro n
    have apart (tu : TypeUse) (m : tu ∈ tus) : ∀ i, tu.toHeapType ≠ .REC i := fun i h => own n tu m i (use_rec h)
    have u := unroll_closed k n
    rw [un] at u
    simp only [Option.map_some, SubType.subst, usesSubst_eq] at u
    refine .mk u (by simpa using one) (fun tu m => ?_) (fun tu m => ?_) fun _ tu m j e => ?_ <;> obtain ⟨tu', m', rfl⟩ := List.mem_map.mp m
    · rw [← closeAt_use]; exact ih tu' m' (apart tu' m')
    · obtain ⟨g, us, ct', un', s⟩ := same tu' m'
      exact ⟨g, usesSubst us (closing cs), ct'.subst (closing cs), by rw [← closeAt_use, unroll_closed k (apart tu' m'), un']; simp only [Option.map_some, SubType.subst], by rw [shapeOf_subst, shapeOf_subst, s]⟩
    · obtain ⟨d, h⟩ := closed_def k (supers tu' m') (apart tu' m')
      rw [closeAt_use, e] at h
      obtain ⟨rt, i⟩ := d; cases h

theorem short_closed {cs : List DefType} (k : Closures C cs) : {n : Nat} → {a : HeapType} → Chained C a → (∀ i, a ≠ .REC i) → EndsWithin C n a → EndsWithin Embed.empty n (closeAt cs a)
  | 0, a, _, n, h => fun f tus ct u => by
    rw [unroll_closed k n] at u
    obtain ⟨⟨_, _, _⟩, un, e⟩ := Option.map_eq_some_iff.mp u
    cases h _ _ _ un
    cases e; rfl
  | l + 1, a, c, n, h => fun f tus ct u tu m => by
    rw [unroll_closed k n] at u
    obtain ⟨⟨_, _, _⟩, un, e⟩ := Option.map_eq_some_iff.mp u
    simp only [SubType.subst, usesSubst_eq] at e
    cases e
    obtain ⟨tu', m', rfl⟩ := List.mem_map.mp m
    obtain ⟨un', _, supers, _, own⟩ := c
    cases un.symm.trans un'
    rw [← closeAt_use]
    exact short_closed k (supers tu' m') (fun i h => own n tu' m' i (use_rec h)) (h _ _ _ un tu' m')

/-- spec 016 FR9: a type that matching can be asked about in some context is one in the empty context when it is closed. -/
theorem fit_closed {cs : List DefType} (k : Closures C cs) {a : HeapType} (h : Fit C a) : Fit Embed.empty (a.subst (closing cs)) := by
  rcases h.known with e | c
  · have : a.subst (closing cs) = a := (keys k).abstract_ a e
    rw [this]
    refine ⟨.inl e, h.apart, 0, Nat.zero_le _, fun f tus ct u => ?_⟩
    have none : Spec.unrollht_ Embed.empty a = none := by cases a <;> first | rfl | cases e
    rw [none] at u; cases u
  · obtain ⟨n, le, short⟩ := h.short
    refine ⟨.inr (chained_closed k c h.apart), fun i e => ?_, n, le, short_closed k c h.apart short⟩
    obtain ⟨⟨rt, j⟩, d⟩ := closed_def k c h.apart
    cases (show closeAt cs a = .REC i from e).symm.trans d

theorem fitVal_closed {cs : List DefType} (k : Closures C cs) {a : ValType} (h : FitVal C a) : FitVal Embed.empty (a.subst (closing cs)) := by
  cases a with
  | REF n ht => exact fit_closed k h
  | _ => trivial

theorem fitExtern_closed {cs : List DefType} (k : Closures C cs) {a : ExternType} (h : FitExtern C a) : FitExtern Embed.empty (a.subst (closing cs)) := by
  have use {tu : TypeUse} (h : ∃ d : DefType, tu = d.toTypeUse ∧ Fit C d.toHeapType) : ∃ d : DefType, tu.subst (closing cs) = d.toTypeUse ∧ Fit Embed.empty d.toHeapType := by
    obtain ⟨d, rfl, f⟩ := h
    refine ⟨d.subst (closing cs), by obtain ⟨⟩ := d; rfl, ?_⟩
    have := fit_closed k f
    rwa [show d.toHeapType.subst (closing cs) = (d.subst (closing cs)).toHeapType from closeAt_def cs d] at this
  cases a with
  | TAG _ => exact use h
  | FUNC _ => exact use h
  | GLOBAL gt => exact fitVal_closed k h
  | MEM _ => trivial
  | TABLE tt => exact fit_closed k h

theorem ExternType.subst_id (a : ExternType) : a.subst TypeVar.toTypeUse = a := by
  cases a with
  | TAG tu | FUNC tu => simp only [Wasm.ExternType.subst, TypeUse.subst_id]
  | GLOBAL gt => simp only [Wasm.ExternType.subst, ValType.subst_id]
  | MEM _ => rfl
  | TABLE tt => simp only [Wasm.ExternType.subst, HeapType.subst_id]

end Types

namespace Embedding

open Types

/-- spec 016 FR9, FR15: `match_valtype` as it runs answers what the document says of it, for closed types. -/
theorem match_valtype_iff {a b : ValType} (ha : FitVal Embed.empty a) (hb : FitVal Embed.empty b) : match_valtype a b = true ↔ Embed.match_valtype a b := by
  have := val_iff valid_empty.comparable closures_empty ha hb
  rwa [closing_nil, ValType.subst_id, ValType.subst_id] at this

/-- spec 016 FR9, FR15: `match_externtype` as it runs answers what the document says of it, for closed types. -/
theorem match_externtype_iff {a b : ExternType} (ha : FitExtern Embed.empty a) (hb : FitExtern Embed.empty b) : match_externtype a b = true ↔ Embed.match_externtype a b := by
  have := extern_iff valid_empty.comparable closures_empty ha hb
  rwa [closing_nil, Types.ExternType.subst_id, Types.ExternType.subst_id] at this

end Embedding

end Wasm
