import Wasm.Chains

/-!
# What validity depends on

Of a context the rules for types only read its types and the recursive type that is around (`Spec.Context.TYPES`, `RECS`). So a type that is valid in one context is valid in every other one with the same of
both, and what matches there matches here (spec 016 FR9).
-/

namespace Wasm.Types


theorem SameTypes.unroll {C C' : Context} (h : SameTypes C' C) (ht : HeapType) : Spec.unrollht_ C' ht = Spec.unrollht_ C ht := by
  cases ht <;> simp [Spec.unrollht_, h.1, h.2]

theorem SameTypes.clos {C C' : Context} (h : SameTypes C' C) (d : DefType) : Spec.clos_deftype C' d = Spec.clos_deftype C d := by simp only [Spec.clos_deftype, h.1]

/-- The induction over the rules of all 19 relations at once, by the recursor of the one that it is wanted for. -/
local macro "by_all_rules" recursor:ident h:ident : tactic => `(tactic| (
  apply $recursor:ident (motive_1 := fun C x _ => ∀ C', SameTypes C' C → Spec.Heaptype_ok C' x) (motive_2 := fun C x _ => ∀ C', SameTypes C' C → Spec.Reftype_ok C' x)
    (motive_3 := fun C x _ => ∀ C', SameTypes C' C → Spec.Valtype_ok C' x) (motive_4 := fun C x _ => ∀ C', SameTypes C' C → Spec.Typeuse_ok C' x)
    (motive_5 := fun C x _ => ∀ C', SameTypes C' C → Spec.Resulttype_ok C' x) (motive_6 := fun C x _ => ∀ C', SameTypes C' C → Spec.Fieldtype_ok C' x)
    (motive_7 := fun C x _ => ∀ C', SameTypes C' C → Spec.Storagetype_ok C' x) (motive_8 := fun C x _ => ∀ C', SameTypes C' C → Spec.Comptype_ok C' x)
    (motive_9 := fun C x k _ => ∀ C', SameTypes C' C → Spec.Subtype_ok2 C' x k) (motive_10 := fun C x k _ => ∀ C', SameTypes C' C → Spec.Rectype_ok2 C' x k)
    (motive_11 := fun C x _ => ∀ C', SameTypes C' C → Spec.Deftype_ok C' x) (motive_12 := fun C x y _ => ∀ C', SameTypes C' C → Spec.Comptype_sub C' x y)
    (motive_13 := fun C x y _ => ∀ C', SameTypes C' C → Spec.Deftype_sub C' x y) (motive_14 := fun C x y _ => ∀ C', SameTypes C' C → Spec.Heaptype_sub C' x y)
    (motive_15 := fun C x y _ => ∀ C', SameTypes C' C → Spec.Reftype_sub C' x y) (motive_16 := fun C x y _ => ∀ C', SameTypes C' C → Spec.Valtype_sub C' x y)
    (motive_17 := fun C x y _ => ∀ C', SameTypes C' C → Spec.Resulttype_sub C' x y) (motive_18 := fun C x y _ => ∀ C', SameTypes C' C → Spec.Storagetype_sub C' x y)
    (motive_19 := fun C x y _ => ∀ C', SameTypes C' C → Spec.Fieldtype_sub C' x y) (t := $h:ident)
  -- Heaptype_ok, Reftype_ok, Valtype_ok
  · intro C a C' _; exact .abs
  · intro C tu _ ih C' s; exact .typeuse (ih C' s)
  · intro C C' _; exact .bot
  · intro C ht null? _ ih C' s; exact .mk (ih C' s)
  · intro C nt _ C' _; exact .num .mk
  · intro C vt _ C' _; exact .vec .mk
  · intro C rt _ ih C' s; exact .ref (ih C' s)
  · intro C C' _; exact .bot
  -- Typeuse_ok, Resulttype_ok, Fieldtype_ok, Storagetype_ok
  · intro C x d e C' s; exact .typeidx (by rw [s.1]; exact e)
  · intro C i st e C' s; exact .rec_ (by rw [s.2]; exact e)
  · intro C d _ ih C' s; exact .deftype (ih C' s)
  · intro C ts _ ih C' s; exact .mk fun t m => ih t m C' s
  · intro C zt mut? _ ih C' s; exact .mk (ih C' s)
  · intro C t _ ih C' s; exact .val (ih C' s)
  · intro C pt _ C' _; exact .pack .mk
  -- Comptype_ok, Subtype_ok2, Rectype_ok2, Deftype_ok
  · intro C fts _ ih C' s; exact .struct fun ft m => ih ft m C' s
  · intro C ft _ ih C' s; exact .array (ih C' s)
  · intro C ts us _ _ ih₁ ih₂ C' s; exact .func (ih₁ C' s) (ih₂ C' s)
  · intro C tus ct i cts uss f one _ before len len' un _ _ ih₁ ih₂ ih₃ C' s
    exact .mk one (fun tu m => ih₁ tu m C' s) before len len' (fun ct' tu us m => (s.unroll _).trans (un ct' tu us m)) (ih₂ C' s) fun ct' m => ih₃ ct' m C' s
  · intro C i C' _; exact .empty
  · intro C st sts i _ _ ih₁ ih₂ C' s; exact .cons (ih₁ C' s) (ih₂ C' s)
  · intro C rt i n sts len _ e lt ih C' s; exact .mk len (ih _ ⟨s.1, by simp only [s.2]⟩) e lt
  -- Comptype_sub, Deftype_sub
  · intro C as as' bs len _ ih C' s; exact .struct len fun a b m => ih a b m C' s
  · intro C a b _ ih C' s; exact .array (ih C' s)
  · intro C as bs as' bs' _ _ ih₁ ih₂ C' s; exact .func (ih₁ C' s) (ih₂ C' s)
  · intro C a b c e₁ e₂ C' s; exact .refl ((s.clos _).trans e₁) ((s.clos _).trans e₂)
  · intro C a b f tus ct i tu un e _ ih C' s; exact .super un e (ih C' s)
  -- Heaptype_sub
  · intro C a C' _; exact .refl
  · intro C a b m _ _ _ ih ih₁ ih₂ C' s; exact .trans (ih C' s) (ih₁ C' s) (ih₂ C' s)
  · intro C C' _; exact .eq_any
  · intro C C' _; exact .i31_eq
  · intro C C' _; exact .struct_eq
  · intro C C' _; exact .array_eq
  · intro C d fts e C' _; exact .struct e
  · intro C d ft e C' _; exact .array e
  · intro C d ts us e C' _; exact .func e
  · intro C a b _ ih C' s; exact .def_ (ih C' s)
  · intro C x b d e _ ih C' s; exact .typeidx_l (by rw [s.1]; exact e) (ih C' s)
  · intro C a x d e _ ih C' s; exact .typeidx_r (by rw [s.1]; exact e) (ih C' s)
  · intro C i f fts e C' s; exact .rec_struct (by rw [s.2]; exact e)
  · intro C i f ft e C' s; exact .rec_array (by rw [s.2]; exact e)
  · intro C i f ts us e C' s; exact .rec_func (by rw [s.2]; exact e)
  · intro C i tus j f ct tu e₁ e₂ C' s; exact .rec_sub e₁ (by rw [s.2]; exact e₂)
  · intro C a _ n ih C' s; exact .none (ih C' s) n
  · intro C a _ n ih C' s; exact .nofunc (ih C' s) n
  · intro C a _ n ih C' s; exact .noexn (ih C' s) n
  · intro C a _ n ih C' s; exact .noextern (ih C' s) n
  · intro C a C' _; exact .bot
  -- Reftype_sub, Valtype_sub, Resulttype_sub, Storagetype_sub, Fieldtype_sub
  · intro C a b _ ih C' s; exact .nonnull (ih C' s)
  · intro C a b null? _ ih C' s; exact .null (ih C' s)
  · intro C a b e C' _; cases e; exact .num .mk
  · intro C a b e C' _; cases e; exact .vec .mk
  · intro C a b _ ih C' s; exact .ref (ih C' s)
  · intro C a C' _; exact .bot
  · intro C as bs len _ ih C' s; exact .mk len fun a b m => ih a b m C' s
  · intro C a b _ ih C' s; exact .val (ih C' s)
  · intro C a b e C' _; cases e; exact .pack .mk
  · intro C a b _ ih C' s; exact .const (ih C' s)
  · intro C a b _ _ ih₁ ih₂ C' s; exact .var (ih₁ C' s) (ih₂ C' s)
  ))

variable {C : Context}

/-- spec 016 FR9: a valid type use is valid in every context with the same types. -/
theorem typeuse_ok_congr {tu : TypeUse} (h : Spec.Typeuse_ok C tu) : ∀ C', SameTypes C' C → Spec.Typeuse_ok C' tu := by by_all_rules Spec.Typeuse_ok.rec h

theorem comptype_ok_congr {ct : CompType} (h : Spec.Comptype_ok C ct) : ∀ C', SameTypes C' C → Spec.Comptype_ok C' ct := by by_all_rules Spec.Comptype_ok.rec h

theorem subtype_ok_congr {st : SubType} {k : OkTypeNat} (h : Spec.Subtype_ok2 C st k) : ∀ C', SameTypes C' C → Spec.Subtype_ok2 C' st k := by by_all_rules Spec.Subtype_ok2.rec h

theorem comptype_sub_congr {a b : CompType} (h : Spec.Comptype_sub C a b) : ∀ C', SameTypes C' C → Spec.Comptype_sub C' a b := by by_all_rules Spec.Comptype_sub.rec h

end Wasm.Types
