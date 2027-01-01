import Wasm.ClosedOk
import Wasm.MatchesClosed
import Wasm.Lattice

/-!
# The closed types that validation compares

Validation closes each type that it reads, and compares closed types. In the context of the module a closed type is valid, it is the same as the type that was written for everything that the rules say of it, and two
of them match as it runs exactly if the one is a subtype of the other (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

/-- What validation asks of the types of a context: they are valid, each has its closure, no recursive type is around, and matching can be asked about every type that is written. -/
structure Ready (C : Wasm.Context) (cs : List DefType) : Prop where
  valid : ValidTypes C
  closed : Closures C cs
  alone : C.RECS = []
  fit : ∀ (y : Nat) (d : DefType), C.TYPES[y]? = some d → Fit C d.toHeapType

variable {C : Wasm.Context} {cs : List DefType}

theorem empty_extends (C : Wasm.Context) : Extends C Embed.empty := by
  intro ht st e
  cases ht with
  | DEF _ _ => exact e
  | IDX x => simp [Spec.unrollht_, Embed.empty] at e
  | REC i => simp [Spec.unrollht_, Embed.empty] at e
  | _ => cases e

/-- In the empty context only defined types have definitions, so that a chain there is the same one in every context. -/
theorem ends_within (C : Wasm.Context) : {n : Nat} → {a : HeapType} → Known Embed.empty a → EndsWithin Embed.empty n a → EndsWithin C n a := by
  have same {a : HeapType} (h : Known Embed.empty a) : Spec.unrollht_ C a = Spec.unrollht_ Embed.empty a := by
    rcases h with a' | ⟨un, _⟩
    · cases a <;> first | rfl | cases a'
    · rw [un, empty_extends C _ _ un]
  intro n
  induction n with
  | zero => intro a h e f tus ct u; exact e f tus ct (same h ▸ u)
  | succ n ih =>
    intro a h e f tus ct u tu m
    rw [same h] at u
    exact ih (.inr (by obtain ⟨un, _, supers, _⟩ := known_chained h u; cases un.symm.trans u; exact supers tu m)) (e f tus ct u tu m)

theorem fit_here {a : HeapType} (h : Fit Embed.empty a) : Fit C a := by
  obtain ⟨known, apart, n, le, short⟩ := h
  exact ⟨known.imp id fun c => c.mono (empty_extends C), apart, n, le, ends_within C known short⟩

/-- A heap type that validation has: closed, valid in the context of the module, and one that matching can be asked about. -/
structure Closed (C : Wasm.Context) (cs : List DefType) (a : HeapType) : Prop where
  stays : a.subst (closing cs) = a
  ok : Spec.Heaptype_ok C a
  fit : Fit C a

theorem heap_again (r : Ready C cs) (a : HeapType) : (a.subst (closing cs)).subst (closing cs) = a.subst (closing cs) := by
  have := closing_twice (rest := []) r.valid (by simpa using r.closed)
  rw [HeapType.subst_subst a (closing_apart cs)]
  simpa using congrArg (a.subst ·) this

/-- The closure of a valid type that matching can be asked about is such a type. -/
theorem closed_of (r : Ready C cs) {a : HeapType} (ok : Spec.Heaptype_ok C a) (f : Fit C a) : Closed C cs (a.subst (closing cs)) :=
  ⟨heap_again r a, heaptype_closed_ok r.valid r.closed r.alone ok, fit_here (fit_closed r.closed f)⟩

theorem closed_abstract {a : HeapType} (h : isAbstract a = true) : Closed C cs a := by
  have stays : a.subst (closing cs) = a := by cases a <;> first | rfl | cases h
  have apart : ∀ i, a ≠ .REC i := fun i e => by rw [e] at h; cases h
  refine ⟨stays, abstract_ok h, .inl h, apart, 0, Nat.zero_le _, fun f tus ct u => ?_⟩
  cases a <;> first | cases u | cases h

/-- A type and its closure are below each other. -/
theorem sub_closed (r : Ready C cs) {a : HeapType} (f : Fit C a) (ok : Spec.Heaptype_ok C a) : Spec.Heaptype_sub C a (a.subst (closing cs)) ∧ Spec.Heaptype_sub C (a.subst (closing cs)) a := by
  have c := closed_of r ok f
  have same : closeAt cs (a.subst (closing cs)) = closeAt cs a := heap_again r a
  exact ⟨sub_of_key (K := keys r.closed) same.symm f.known c.fit.known, sub_of_key (K := keys r.closed) same c.fit.known f.known⟩

/-! ## Value types -/

/-- Each heap type in a value type is closed. -/
abbrev ClosedVal (C : Wasm.Context) (cs : List DefType) (t : ValType) : Prop := t.Every (Closed C cs)

theorem ClosedVal.ok {t : ValType} (h : ClosedVal C cs t) : Spec.Valtype_ok C t := valtype_of_every (h.imp fun _ c => c.ok)

theorem ClosedVal.stays {t : ValType} (h : ClosedVal C cs t) : t.subst (closing cs) = t := by
  cases t with
  | REF n ht => simp only [ValType.subst, Closed.stays h]
  | _ => rfl

theorem ClosedVal.fit {t : ValType} (h : ClosedVal C cs t) : FitVal C t := by
  cases t with
  | REF n ht => exact Closed.fit h
  | _ => trivial

/-- Matching as it runs, of two closed types. -/
theorem matches_iff (r : Ready C cs) {a b : ValType} (ha : ClosedVal C cs a) (hb : ClosedVal C cs b) : matchesVal a b = true ↔ Spec.Valtype_sub C a b := by
  have := val_iff r.valid r.closed ha.fit hb.fit
  rwa [ha.stays, hb.stays] at this

theorem matchesAll_iff (r : Ready C cs) {as bs : List ValType} (ha : ∀ t ∈ as, ClosedVal C cs t) (hb : ∀ t ∈ bs, ClosedVal C cs t) : matchesAll as bs = true ↔ Spec.Resulttype_sub C as bs := by
  have := all_iff r.valid r.closed (fun t m => (ha t m).fit) fun t m => (hb t m).fit
  have same {ts : List ValType} (h : ∀ t ∈ ts, ClosedVal C cs t) : valuesSubst ts (closing cs) = ts := by
    rw [valuesSubst_each (fun t => t) ts fun t m => (h t m).stays, List.map_id']
  rwa [same ha, same hb] at this

theorem matchesRef_iff (r : Ready C cs) {n n' : Option Null} {a b : HeapType} (ha : Closed C cs a) (hb : Closed C cs b) : matchesRef (.REF n a) (.REF n' b) = true ↔ Spec.Reftype_sub C (.REF n a) (.REF n' b) := by
  have := ref_iff r.valid r.closed (n := n) (n' := n') ha.fit hb.fit
  rwa [ha.stays, hb.stays] at this

/-- Subtypes of subtypes: the type between has to be valid. -/
theorem val_trans {a b c : ValType} (ok : Spec.Valtype_ok C b) (h : Spec.Valtype_sub C a b) (k : Spec.Valtype_sub C b c) : Spec.Valtype_sub C a c := by
  rcases val_cases.mp h with rfl | ⟨rfl, _⟩ | ⟨n, x, m, y, rfl, rfl, e, s⟩
  · exact .bot
  · exact k
  · obtain ⟨l, z, rfl, e', s'⟩ := above_ref k
    refine val_cases.mpr (.inr (.inr ⟨n, x, l, z, rfl, rfl, ?_, .trans (ref_ok.mp ok) s s'⟩))
    rcases e with rfl | e
    · exact .inl rfl
    · rcases e' with rfl | e'
      · exact absurd rfl e
      · exact .inr e'

/-- The closure of a value type and the type itself. -/
theorem val_closed (r : Ready C cs) {t : ValType} (ok : Spec.Valtype_ok C t) (f : FitVal C t) :
    ClosedVal C cs (t.subst (closing cs)) ∧ Spec.Valtype_sub C t (t.subst (closing cs)) ∧ Spec.Valtype_sub C (t.subst (closing cs)) t := by
  cases t with
  | REF n ht =>
    have ok := ref_ok.mp ok
    have s := sub_closed r f ok
    have null (n : Option Null) : n = none ∨ n ≠ none := by cases n <;> simp
    exact ⟨closed_of r ok f, val_cases.mpr (.inr (.inr ⟨n, _, n, _, rfl, rfl, null n, s.1⟩)), val_cases.mpr (.inr (.inr ⟨n, _, n, _, rfl, rfl, null n, s.2⟩))⟩
  | _ => exact ⟨trivial, val_refl, val_refl⟩

end Wasm.Validation
