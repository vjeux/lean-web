import Wasm.Closed
import Wasm.ModuleTypes

/-!
# Closing a valid type gives a valid type

The specification closes the types of imports, tags and instances, and its rules ask of them that they are valid in the context of the module. That closing keeps a type valid is said nowhere. Here it is shown, for
every rule about types at once (`heaptype_closing`, `deftype_closing`, `comptype_closing`), and with it for the types that a module can name (`heaptype_closed_ok`; spec 016 FR16).
-/

namespace Wasm.Types

/-! ## Closed types stay as they are -/

/-- Substitutions that leave recursive indices. -/
def Subst.Stays (τ : Subst) : Prop := ∀ j, τ (.REC j) = .REC j

/-- The closures of a context's types have no index any more, so that no substitution changes them. -/
theorem closure_stays {C : Context} {cs : List DefType} (v : ValidTypes C) (k : Closures C cs) {τ : Subst} (stays : Subst.Stays τ) (x : Nat) : ∀ c, cs[x]? = some c → c.subst τ = c := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro c e
    rw [k.each, List.getElem?_map] at e
    obtain ⟨d, td, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [show (d.subst (closing cs)).subst τ = d.subst ((closing cs).andThen τ) by
      obtain ⟨rt, i⟩ := d; simp only [DefType.subst, RecType.subst_subst rt (closing_apart cs)]]
    refine names_before v x d td _ _ ⟨fun y l => ?_, fun j => ?_⟩
    · simp only [Subst.andThen, closing]
      cases t : cs[y.toNat]? with
      | none =>
        have l' := (List.getElem?_eq_some_iff.mp td).1
        have : cs.length = C.TYPES.length := by rw [k.each]; simp
        rw [List.getElem?_eq_none_iff] at t; omega
      | some c =>
        have := ih y.toNat l c t
        obtain ⟨rt, i⟩ := c
        simp only [DefType.subst, DefType.DEF.injEq, and_true] at this
        simp only [Option.map_some, Option.getD_some, DefType.toTypeUse, TypeUse.subst, this]
    · simp only [Subst.andThen, closing, TypeUse.subst]; exact stays j

theorem closing_stays (cs : List DefType) : Subst.Stays (closing cs) := fun _ => rfl

/-- What is put in the place of an index that the context has. -/
theorem closing_index {C : Context} {cs : List DefType} (k : Closures C cs) {x : TypeIdx} {d : DefType} (e : C.TYPES[x.toNat]? = some d) : closing cs (.IDX x) = (d.subst (closing cs)).toTypeUse := by
  simp only [closing, k.index e, Option.map_some, Option.getD_some]

/-! ## The first types of a context -/

theorem clos_prefix (a : List DefType) {es : List DefType} : (n : Nat) → (b : List DefType) → b.length = n → Spec.clos_deftypes (a ++ b) = some es → ∃ cs more, Spec.clos_deftypes a = some cs ∧ es = cs ++ more := by
  intro n
  induction n generalizing es with
  | zero => intro b l h; obtain rfl := List.length_eq_zero_iff.mp l; exact ⟨es, [], by simpa using h, by simp⟩
  | succ n ih =>
    intro b l h
    obtain ⟨init, d, rfl⟩ : ∃ xs x, b = xs ++ [x] := by
      rcases List.eq_nil_or_concat b with rfl | ⟨xs, x, h⟩
      · simp at l
      · exact ⟨xs, x, by simpa using h⟩
    have h' : (Spec.clos_deftypes (a ++ init)).bind (fun ds => (Spec.subst_all_deftype d (ds.map DefType.toTypeUse)).bind fun d => some (ds ++ [d])) = some es := by
      rw [← h]; unfold Spec.clos_deftypes
      simp only [← List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Spec.clos_deftypes_rev, Option.bind_eq_bind]
    obtain ⟨ds, e, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨d', _, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨cs, more, c, rfl⟩ := ih init (by simpa using l) e
    exact ⟨cs, more ++ [d'], c, by rw [← Option.some.inj h']; simp⟩

/-- The first types of a context have the first closures. -/
theorem closures_prefix {C E : Context} {es : List DefType} (v : ValidTypes E) (k : Closures E es) {more : List DefType} (p : E.TYPES = C.TYPES ++ more) : ∃ cs rest, Closures C cs ∧ es = cs ++ rest := by
  obtain ⟨cs, rest, c, rfl⟩ := clos_prefix C.TYPES _ more rfl (p ▸ k.clos)
  have len : C.TYPES.length ≤ 2 ^ 32 := by
    have := k.small; rw [k.each, List.length_map, p, List.length_append] at this; omega
  obtain ⟨cs', c', each⟩ := closing_types C.TYPES len fun i d e => names_before v i d (by rw [p, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e)
  obtain rfl := Option.some.inj (c.symm.trans c')
  exact ⟨cs, rest, ⟨by rw [each]; simpa using len, c, each⟩, rfl⟩

/-- To close with the first closures and then with all is to close with all. -/
theorem closing_twice {E : Context} {cs rest : List DefType} (v : ValidTypes E) (k : Closures E (cs ++ rest)) : (closing cs).andThen (closing (cs ++ rest)) = closing (cs ++ rest) := by
  funext tv
  cases tv with
  | REC j => rfl
  | IDX x =>
    simp only [Subst.andThen, closing]
    cases e : cs[x.toNat]? with
    | none => rfl
    | some c =>
      have e' : (cs ++ rest)[x.toNat]? = some c := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
      have := closure_stays v k (closing_stays (cs ++ rest)) _ c e'
      obtain ⟨rt, i⟩ := c
      simp only [DefType.subst, DefType.DEF.injEq, and_true] at this
      simp only [Option.map_some, Option.getD_some, DefType.toTypeUse, TypeUse.subst, this, e']

theorem subst_twice {E : Context} {cs rest : List DefType} (v : ValidTypes E) (k : Closures E (cs ++ rest)) (d : DefType) : (d.subst (closing cs)).subst (closing (cs ++ rest)) = d.subst (closing (cs ++ rest)) := by
  obtain ⟨rt, i⟩ := d
  simp only [DefType.subst, RecType.subst_subst rt (closing_apart cs), closing_twice v k]

/-- A closed type is closed already. -/
theorem subst_again {E : Context} {es : List DefType} (v : ValidTypes E) (k : Closures E es) (d : DefType) : (d.subst (closing es)).subst (closing es) = d.subst (closing es) := by
  have := subst_twice (cs := es) (rest := []) v (by simpa using k) d
  simpa using this

/-- What is valid with the first types of a context is valid with all. -/
theorem grows_prefix {C E : Context} {es : List DefType} (v : ValidTypes E) (k : Closures E es) {more : List DefType} (p : E.TYPES = C.TYPES ++ more) (r : C.RECS = []) : Grows E C where
  types x d e := by rw [p, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
  recs i st e := by rw [r] at e; simp at e
  clos a b c ha hb := by
    obtain ⟨cs, rest, kc, rfl⟩ := closures_prefix v k p
    rw [kc.clos_deftype] at ha hb
    refine ⟨_, k.clos_deftype a, ?_⟩
    rw [k.clos_deftype, ← subst_twice v k a, ← subst_twice v k b, Option.some.inj ha, Option.some.inj hb]

/-! ## Closing keeps what the rules derive -/

/-- What a substitution needs, so that what the rules derive in `C` they derive of the substituted types in `D`. -/
structure Closes (σ : Subst) (C D : Context) : Prop where
  apart : σ.IsApart
  stays : Subst.Stays σ
  types : ∀ (x : TypeIdx) (d : DefType), C.TYPES[x.toNat]? = some d → σ (.IDX x) = (d.subst σ).toTypeUse ∧ Spec.Deftype_ok { D with RECS := [] } (d.subst σ)
  recs : ∀ (i : Nat) (st : SubType), C.RECS[i]? = some st → D.RECS[i]? = some (st.subst σ)
  clos : ∀ a b c : DefType, Spec.clos_deftype C a = some c → Spec.clos_deftype C b = some c → ∃ c', Spec.clos_deftype D (a.subst σ) = some c' ∧ Spec.clos_deftype D (b.subst σ) = some c'

theorem Closes.inner_eq {σ : Subst} {C D : Context} (s : Closes σ C D) : σ.inner = σ := by funext tv; cases tv with | IDX => rfl | REC j => exact (s.stays j).symm

theorem Closes.inner {σ : Subst} {C D : Context} (s : Closes σ C D) (sts : List SubType) : Closes σ { C with RECS := sts ++ C.RECS } { D with RECS := sts.map (·.subst σ) ++ D.RECS } where
  apart := s.apart
  stays := s.stays
  types := s.types
  recs i st e := by
    by_cases l : i < sts.length
    · rw [List.getElem?_append_left l] at e; rw [List.getElem?_append_left (by simpa using l), List.getElem?_map, e]; rfl
    · rw [List.getElem?_append_right (by omega)] at e; rw [List.getElem?_append_right (by simpa using l), List.length_map]; exact s.recs _ _ e
  clos := s.clos

theorem def_subst (d : DefType) (σ : Subst) : d.toHeapType.subst σ = (d.subst σ).toHeapType := by obtain ⟨⟩ := d; rfl

theorem def_use_subst (d : DefType) (σ : Subst) : d.toTypeUse.subst σ = (d.subst σ).toTypeUse := by obtain ⟨⟩ := d; rfl

theorem use_heap (d : DefType) : d.toTypeUse.toHeapType = d.toHeapType := by obtain ⟨⟩ := d; rfl

theorem Closes.index {σ : Subst} {C D : Context} (s : Closes σ C D) {x : TypeIdx} {d : DefType} (e : C.TYPES[x.toNat]? = some d) : (HeapType.IDX x).subst σ = (d.subst σ).toHeapType := by
  simp only [HeapType.subst, (s.types x d e).1, use_heap]

theorem Closes.recursive {σ : Subst} {C D : Context} (s : Closes σ C D) (i : Nat) : (HeapType.REC i).subst σ = .REC i := by simp only [HeapType.subst, s.stays i, TypeUse.toHeapType]

theorem expand_subst {σ : Subst} {C D : Context} (s : Closes σ C D) {d : DefType} {ct : CompType} (h : Spec.Expand d ct) : Spec.Expand (d.subst σ) (ct.subst σ) := by
  cases h with
  | mk e => exact .mk (final? := _) (typeuses := _) (by rw [unrolldt_subst d s.apart s.stays, e]; rfl)

theorem Closes.unroll {σ : Subst} {C D : Context} (s : Closes σ C D) {ht : HeapType} {st : SubType} (e : Spec.unrollht_ C ht = some st) : Spec.unrollht_ D (ht.subst σ) = some (st.subst σ) := by
  have own (d : DefType) (u : Spec.unrolldt d = some st) : Spec.unrollht_ D (d.subst σ).toHeapType = some (st.subst σ) := by
    have : Spec.unrollht_ D (d.subst σ).toHeapType = Spec.unrolldt (d.subst σ) := by obtain ⟨⟩ := d; rfl
    rw [this, unrolldt_subst d s.apart s.stays, u]; rfl
  cases ht with
  | IDX x =>
    simp only [Spec.unrollht_, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨d, t, u⟩ := e
    rw [s.index t]; exact own d u
  | REC i => rw [s.recursive]; exact s.recs _ _ e
  | DEF rt i => exact own ⟨rt, i⟩ e
  | _ => cases e

theorem not_bot {ht : HeapType} (n : ht ≠ .BOT) (σ : Subst) : ht.subst σ ≠ .BOT := by
  cases ht with
  | IDX x => simp only [HeapType.subst]; cases σ (.IDX x) <;> exact fun h => by cases h
  | REC x => simp only [HeapType.subst]; cases σ (.REC x) <;> exact fun h => by cases h
  | BOT => exact absurd rfl n
  | _ => exact fun h => by cases h

theorem num_subst (nt : NumType) (σ : Subst) : nt.toValType.subst σ = nt.toValType := by cases nt <;> rfl

theorem vec_subst (vt : VecType) (σ : Subst) : vt.toValType.subst σ = vt.toValType := by cases vt; rfl

/-- Without a recursive type around a context has less. -/
theorem grows_alone (D : Context) : Grows D { D with RECS := [] } := ⟨fun _ _ e => e, fun _ _ e => by simp at e, fun a b c ha hb => ⟨c, ha, hb⟩⟩

theorem before_subst {σ : Subst} {C D : Context} (s : Closes σ C D) {tu : TypeUse} {i : Nat} (h : Spec.before tu i = true) : Spec.before (tu.subst σ) i = true := by
  cases tu with
  | IDX x => simp only [TypeUse.subst]; cases e : σ (.IDX x) with
    | REC j => exact absurd e (s.apart x j)
    | _ => rfl
  | REC j => simp only [TypeUse.subst, s.stays j]; exact h
  | DEF => rfl

/-- The induction over the rules of all 19 relations at once: what each says of types it says of the types that a substitution gives, in the context where these are to be valid. -/
local macro "each_closes" recursor:ident h:ident : tactic => `(tactic| (
  apply $recursor:ident (motive_1 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Heaptype_ok D (x.subst σ))
    (motive_2 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Reftype_ok D (.REF x.null? (x.heaptype.subst σ)))
    (motive_3 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Valtype_ok D (x.subst σ)) (motive_4 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Typeuse_ok D (x.subst σ))
    (motive_5 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Resulttype_ok D (x.map (·.subst σ))) (motive_6 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Fieldtype_ok D (x.subst σ))
    (motive_7 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Storagetype_ok D (x.subst σ)) (motive_8 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Comptype_ok D (x.subst σ))
    (motive_9 := fun C x k _ => ∀ σ D, Closes σ C D → Spec.Subtype_ok2 D (x.subst σ) k)
    (motive_10 := fun C x k _ => ∀ σ D, Closes σ C D → ∀ sts, x = .REC sts → Spec.Rectype_ok2 D (.REC (sts.map (·.subst σ))) k)
    (motive_11 := fun C x _ => ∀ σ D, Closes σ C D → Spec.Deftype_ok D (x.subst σ)) (motive_12 := fun C x y _ => ∀ σ D, Closes σ C D → Spec.Comptype_sub D (x.subst σ) (y.subst σ))
    (motive_13 := fun C x y _ => ∀ σ D, Closes σ C D → Spec.Deftype_sub D (x.subst σ) (y.subst σ)) (motive_14 := fun C x y _ => ∀ σ D, Closes σ C D → Spec.Heaptype_sub D (x.subst σ) (y.subst σ))
    (motive_15 := fun C x y _ => ∀ σ D, Closes σ C D → Spec.Reftype_sub D (.REF x.null? (x.heaptype.subst σ)) (.REF y.null? (y.heaptype.subst σ)))
    (motive_16 := fun C x y _ => ∀ σ D, Closes σ C D → Spec.Valtype_sub D (x.subst σ) (y.subst σ))
    (motive_17 := fun C x y _ => ∀ σ D, Closes σ C D → Spec.Resulttype_sub D (x.map (·.subst σ)) (y.map (·.subst σ)))
    (motive_18 := fun C x y _ => ∀ σ D, Closes σ C D → Spec.Storagetype_sub D (x.subst σ) (y.subst σ)) (motive_19 := fun C x y _ => ∀ σ D, Closes σ C D → Spec.Fieldtype_sub D (x.subst σ) (y.subst σ)) (t := $h:ident)
  -- Heaptype_ok, Reftype_ok, Valtype_ok
  · intro C a σ D _; cases a <;> exact abstract_ok rfl
  · intro C tu _ ih σ D s; rw [TypeUse.toHeapType_subst]; exact .typeuse (ih σ D s)
  · intro C σ D _; exact .bot
  · intro C ht null? _ ih σ D s; exact .mk (ih σ D s)
  · intro C nt _ σ D _; rw [num_subst]; exact .num .mk
  · intro C vt _ σ D _; rw [vec_subst]; exact .vec .mk
  · intro C rt _ ih σ D s; obtain ⟨n, ht⟩ := rt; exact .ref (reftype := .REF n (ht.subst σ)) (ih σ D s)
  · intro C σ D _; exact .bot
  -- Typeuse_ok, Resulttype_ok, Fieldtype_ok, Storagetype_ok
  · intro C x d e σ D s
    obtain ⟨t, ok⟩ := s.types x d e
    simp only [TypeUse.subst, t]; exact .deftype (deftype_ok_grows ok D (grows_alone D))
  · intro C i st e σ D s; simp only [TypeUse.subst, s.stays i]; exact .rec_ (s.recs _ _ e)
  · intro C d _ ih σ D s; rw [def_use_subst]; exact .deftype (ih σ D s)
  · intro C ts _ ih σ D s; refine .mk fun t m => ?_; obtain ⟨t', m', e'⟩ := List.mem_map.mp m; exact e' ▸ ih t' m' σ D s
  · intro C zt mut? _ ih σ D s; exact .mk (ih σ D s)
  · intro C t _ ih σ D s; rw [toStorageType_subst]; exact .val (ih σ D s)
  · intro C pt _ σ D _; rw [packed_subst]; exact .pack .mk
  -- Comptype_ok, Subtype_ok2, Rectype_ok2, Deftype_ok
  · intro C fts _ ih σ D s; simp only [CompType.subst, fieldsSubst_eq]; refine .struct fun ft m => ?_; obtain ⟨t', m', e'⟩ := List.mem_map.mp m; exact e' ▸ ih t' m' σ D s
  · intro C ft _ ih σ D s; exact .array (ih σ D s)
  · intro C ts us _ _ ih₁ ih₂ σ D s; simp only [CompType.subst, valuesSubst_eq]; exact .func (ih₁ σ D s) (ih₂ σ D s)
  · intro C tus ct i cts uss f one _ before len len' un _ _ ih₁ ih₂ ih₃ σ D s
    simp only [SubType.subst, usesSubst_eq]
    refine .mk (comptype's := cts.map (·.subst σ)) (typeuse'ss := uss.map (·.map (·.subst σ))) (by simpa using one) (fun tu m => ?_) (fun tu m => ?_) (by simpa using len) (by simpa using len') (fun ct' tu us m => ?_) (ih₂ σ D s)
      fun ct' m => ?_
    · obtain ⟨tu', m', e'⟩ := List.mem_map.mp m; exact e' ▸ ih₁ tu' m' σ D s
    · obtain ⟨tu', m', e'⟩ := List.mem_map.mp m; exact e' ▸ before_subst s (before tu' m')
    · rw [List.zip_map, List.zip_map] at m
      obtain ⟨⟨ct₁, tu₁, us₁⟩, m', e⟩ := List.mem_map.mp m
      cases e
      have := s.unroll (un ct₁ tu₁ us₁ m')
      rw [TypeUse.toHeapType_subst] at this
      simp only [SubType.subst, usesSubst_eq] at this
      exact this
    · obtain ⟨ct₁, m', e'⟩ := List.mem_map.mp m; exact e' ▸ ih₃ ct₁ m' σ D s
  · intro C i σ D _ sts e; cases e; exact .empty
  · intro C st sts i _ _ ih₁ ih₂ σ D s all e; cases e; exact .cons (ih₁ σ D s) (ih₂ σ D s sts rfl)
  · intro C rt i n sts len _ e lt ih σ D s
    subst e
    simp only [DefType.subst, RecType.subst, subtypesSubst_eq, s.inner_eq]
    exact .mk (subtypes := sts.map (·.subst σ)) (by simpa using len) (ih σ _ (s.inner sts) sts rfl) rfl lt
  -- Comptype_sub, Deftype_sub
  · intro C as as' bs len _ ih σ D s
    simp only [CompType.subst, fieldsSubst_eq, List.map_append]
    refine .struct (by simpa using len) fun a b m => ?_
    obtain ⟨a', b', m', ea, eb⟩ := mem_zip_map _ _ m; subst ea; subst eb; exact ih a' b' m' σ D s
  · intro C a b _ ih σ D s; exact .array (ih σ D s)
  · intro C as bs as' bs' _ _ ih₁ ih₂ σ D s; simp only [CompType.subst, valuesSubst_eq]; exact .func (ih₁ σ D s) (ih₂ σ D s)
  · intro C a b c e₁ e₂ σ D s; obtain ⟨c', h₁, h₂⟩ := s.clos _ _ _ e₁ e₂; exact .refl h₁ h₂
  · intro C a b f tus ct i tu un e _ ih σ D s
    have u : Spec.unrolldt (a.subst σ) = some (.SUB f (usesSubst tus σ) (ct.subst σ)) := by rw [unrolldt_subst a s.apart s.stays, un]; rfl
    refine .super (typeuse := tu.subst σ) (i := i) u (by rw [usesSubst_eq, List.getElem?_map, e]; rfl) ?_
    rw [← TypeUse.toHeapType_subst, ← def_subst]; exact ih σ D s
  -- Heaptype_sub
  · intro C a σ D _; exact .refl
  · intro C a b m _ _ _ ih ih₁ ih₂ σ D s; exact .trans (ih σ D s) (ih₁ σ D s) (ih₂ σ D s)
  · intro C σ D _; exact .eq_any
  · intro C σ D _; exact .i31_eq
  · intro C σ D _; exact .struct_eq
  · intro C σ D _; exact .array_eq
  · intro C d fts e σ D s; rw [def_subst]; exact .struct (fieldtypes := _) (expand_subst s e)
  · intro C d ft e σ D s; rw [def_subst]; exact .array (fieldtype := _) (expand_subst s e)
  · intro C d ts us e σ D s; rw [def_subst]; exact .func (t_1s := _) (t_2s := _) (expand_subst s e)
  · intro C a b _ ih σ D s; rw [def_subst, def_subst]; exact .def_ (ih σ D s)
  · intro C x b d e _ ih σ D s; rw [s.index e, ← def_subst]; exact ih σ D s
  · intro C a x d e _ ih σ D s; rw [s.index e, ← def_subst]; exact ih σ D s
  · intro C i f fts e σ D s; rw [s.recursive]; exact .rec_struct (final? := f) (fieldtypes := _) (s.recs _ _ e)
  · intro C i f ft e σ D s; rw [s.recursive]; exact .rec_array (final? := f) (fieldtype := _) (s.recs _ _ e)
  · intro C i f ts us e σ D s; rw [s.recursive]; exact .rec_func (final? := f) (t_1s := _) (t_2s := _) (s.recs _ _ e)
  · intro C i tus j f ct tu e₁ e₂ σ D s
    rw [s.recursive, TypeUse.toHeapType_subst]
    exact .rec_sub (typeuses := usesSubst tus σ) (j := j) (final? := f) (ct := ct.subst σ) (by rw [usesSubst_eq, List.getElem?_map, e₁]; rfl) (s.recs _ _ e₂)
  · intro C a _ n ih σ D s; exact .none (ih σ D s) (not_bot n σ)
  · intro C a _ n ih σ D s; exact .nofunc (ih σ D s) (not_bot n σ)
  · intro C a _ n ih σ D s; exact .noexn (ih σ D s) (not_bot n σ)
  · intro C a _ n ih σ D s; exact .noextern (ih σ D s) (not_bot n σ)
  · intro C a σ D _; exact .bot
  -- Reftype_sub, Valtype_sub, Resulttype_sub, Storagetype_sub, Fieldtype_sub
  · intro C a b _ ih σ D s; exact .nonnull (ih σ D s)
  · intro C a b null? _ ih σ D s; exact .null (ih σ D s)
  · intro C a b e σ D _; cases e; rw [num_subst]; exact .num .mk
  · intro C a b e σ D _; cases e; rw [vec_subst]; exact .vec .mk
  · intro C a b _ ih σ D s; obtain ⟨n, a⟩ := a; obtain ⟨m, b⟩ := b; exact .ref (reftype_1 := .REF n (a.subst σ)) (reftype_2 := .REF m (b.subst σ)) (ih σ D s)
  · intro C a σ D _; exact .bot
  · intro C as bs len _ ih σ D s; refine .mk (by simpa using len) fun a b m => ?_; obtain ⟨a', b', m', ea, eb⟩ := mem_zip_map _ _ m; subst ea; subst eb; exact ih a' b' m' σ D s
  · intro C a b _ ih σ D s; rw [toStorageType_subst, toStorageType_subst]; exact .val (ih σ D s)
  · intro C a b e σ D _; cases e; rw [packed_subst]; exact .pack .mk
  · intro C a b _ ih σ D s; exact .const (ih σ D s)
  · intro C a b _ _ ih₁ ih₂ σ D s; exact .var (ih₁ σ D s) (ih₂ σ D s)
  ))

variable {C D : Context} {σ : Subst}

/-- spec 016 FR16: what a valid type becomes when the closures of a context's types are put in the place of their indices is valid. -/
theorem heaptype_closing {ht : HeapType} (h : Spec.Heaptype_ok C ht) : ∀ σ D, Closes σ C D → Spec.Heaptype_ok D (ht.subst σ) := by each_closes Spec.Heaptype_ok.rec h

theorem deftype_closing {d : DefType} (h : Spec.Deftype_ok C d) : ∀ σ D, Closes σ C D → Spec.Deftype_ok D (d.subst σ) := by each_closes Spec.Deftype_ok.rec h

theorem comptype_closing {ct : CompType} (h : Spec.Comptype_ok C ct) : ∀ σ D, Closes σ C D → Spec.Comptype_ok D (ct.subst σ) := by each_closes Spec.Comptype_ok.rec h

/-! ## The closures of a context's types -/

/-- The closures of valid types are such a substitution: each is valid, with the closures of the types before it. -/
theorem closes {E : Context} {es : List DefType} (v : ValidTypes E) (k : Closures E es) (alone : E.RECS = []) : Closes (closing es) E E := by
  have at_ (x : TypeIdx) (d : DefType) (e : E.TYPES[x.toNat]? = some d) : closing es (.IDX x) = (d.subst (closing es)).toTypeUse := closing_index k e
  have clos (a b c : DefType) (ha : Spec.clos_deftype E a = some c) (hb : Spec.clos_deftype E b = some c) :
      ∃ c', Spec.clos_deftype E (a.subst (closing es)) = some c' ∧ Spec.clos_deftype E (b.subst (closing es)) = some c' := by
    rw [k.clos_deftype] at ha hb
    exact ⟨_, k.clos_deftype _, by rw [k.clos_deftype, Option.some.inj ha, Option.some.inj hb]⟩
  suffices ok : ∀ (n : Nat) (d : DefType), E.TYPES[n]? = some d → Spec.Deftype_ok { E with RECS := [] } (d.subst (closing es)) from
    ⟨closing_apart es, closing_stays es, fun x d e => ⟨at_ x d e, ok _ d e⟩, fun i st e => by rw [alone] at e; simp at e, clos⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d e
    obtain ⟨C, m, le, t, r, ok⟩ := v.types n d e
    refine deftype_closing ok _ _ ⟨closing_apart es, closing_stays es, fun x d' e' => ?_, fun i st e' => by rw [r] at e'; simp at e', fun a b c ha hb => ?_⟩
    · rw [t] at e'
      have l : x.toNat < m := by have := (List.getElem?_eq_some_iff.mp e').1; rw [List.length_take] at this; omega
      rw [List.getElem?_take_of_lt l] at e'
      exact ⟨at_ x d' e', ih _ (by omega) d' e'⟩
    · have g : Grows E C := grows_prefix v k (more := E.TYPES.drop m) (by rw [t, List.take_append_drop]) r
      obtain ⟨c', ha', hb'⟩ := g.clos a b c ha hb
      exact clos a b c' ha' hb'

/-- spec 016 FR16: the closure of a valid heap type is valid in the same context. -/
theorem heaptype_closed_ok {E : Context} {es : List DefType} (v : ValidTypes E) (k : Closures E es) (alone : E.RECS = []) {ht : HeapType} (h : Spec.Heaptype_ok E ht) : Spec.Heaptype_ok E (ht.subst (closing es)) :=
  heaptype_closing h _ _ (closes v k alone)

theorem valtype_closed_ok {E : Context} {es : List DefType} (v : ValidTypes E) (k : Closures E es) (alone : E.RECS = []) {t : ValType} (h : Spec.Valtype_ok E t) : Spec.Valtype_ok E (t.subst (closing es)) :=
  valtype_of_every (ValType.Every.of_subst ((valtype_every h).imp fun _ => heaptype_closed_ok v k alone))

/-! ## Closures are closed

"A type of any form is *closed* when it does not contain a heap type that is a type index or a recursive type index without a surrounding recursive type" (`valid/conventions.rst`). -/

/-- Something else for every index, and no index. -/
def noIndex : Subst
  | .IDX _ => .DEF (.REC []) 0
  | .REC j => .REC j

theorem noIndex_inner : noIndex.inner = noIndex := by funext tv; cases tv <;> rfl

mutual
/-- What does not change when every index is something else has none. -/
theorem use_closed : (t : TypeUse) → t.subst noIndex = t → t.ClosedIn true
  | .IDX _, h => by cases h
  | .REC _, _ => rfl
  | .DEF t _, h => rec_closed t (by simpa only [TypeUse.subst, noIndex_inner, TypeUse.DEF.injEq, and_true] using h)
theorem heap_closed : (t : HeapType) → t.subst noIndex = t → t.ClosedIn true
  | .IDX _, h => by cases h
  | .REC _, _ => rfl
  | .DEF t _, h => rec_closed t (by simpa only [HeapType.subst, noIndex_inner, HeapType.DEF.injEq, and_true] using h)
  | .ANY, _ | .EQ, _ | .I31, _ | .STRUCT, _ | .ARRAY, _ | .NONE, _ | .FUNC, _ | .NOFUNC, _ | .EXN, _ | .NOEXN, _ | .EXTERN, _ | .NOEXTERN, _ | .BOT, _ => trivial
theorem val_closed' : (t : ValType) → t.subst noIndex = t → t.ClosedIn true
  | .REF _ t, h => heap_closed t (by simpa only [ValType.subst, ValType.REF.injEq, true_and] using h)
  | .I32, _ | .I64, _ | .F32, _ | .F64, _ | .V128, _ | .BOT, _ => trivial
theorem storage_closed : (t : StorageType) → t.subst noIndex = t → t.ClosedIn true
  | .REF _ t, h => heap_closed t (by simpa only [StorageType.subst, StorageType.REF.injEq, true_and] using h)
  | .I32, _ | .I64, _ | .F32, _ | .F64, _ | .V128, _ | .BOT, _ | .I8, _ | .I16, _ => trivial
theorem field_closed : (t : FieldType) → t.subst noIndex = t → t.ClosedIn true
  | .mk _ t, h => storage_closed t (by simpa only [FieldType.subst, FieldType.mk.injEq, true_and] using h)
theorem comp_closed : (t : CompType) → t.subst noIndex = t → t.ClosedIn true
  | .STRUCT ts, h => fields_closed ts (by simpa only [CompType.subst, CompType.STRUCT.injEq] using h)
  | .ARRAY t, h => field_closed t (by simpa only [CompType.subst, CompType.ARRAY.injEq] using h)
  | .FUNC ts us, h => have h : valuesSubst ts noIndex = ts ∧ valuesSubst us noIndex = us := by simpa only [CompType.subst, CompType.FUNC.injEq] using h
    ⟨values_closed ts h.1, values_closed us h.2⟩
theorem sub_closed' : (t : SubType) → t.subst noIndex = t → t.ClosedIn true
  | .SUB _ us t, h => have h : usesSubst us noIndex = us ∧ t.subst noIndex = t := by simpa only [SubType.subst, SubType.SUB.injEq, true_and] using h
    ⟨uses_closed us h.1, comp_closed t h.2⟩
theorem rec_closed : (t : RecType) → t.subst noIndex = t → t.Closed
  | .REC ts, h => subs_closed ts (by simpa only [RecType.subst, noIndex_inner, RecType.REC.injEq] using h)
theorem fields_closed : (ts : List FieldType) → fieldsSubst ts noIndex = ts → fieldsClosed true ts
  | [], _ => trivial
  | t :: ts, h => have h : t.subst noIndex = t ∧ fieldsSubst ts noIndex = ts := by simpa only [fieldsSubst, List.cons.injEq] using h
    ⟨field_closed t h.1, fields_closed ts h.2⟩
theorem values_closed : (ts : List ValType) → valuesSubst ts noIndex = ts → valuesClosed true ts
  | [], _ => trivial
  | t :: ts, h => have h : t.subst noIndex = t ∧ valuesSubst ts noIndex = ts := by simpa only [valuesSubst, List.cons.injEq] using h
    ⟨val_closed' t h.1, values_closed ts h.2⟩
theorem uses_closed : (ts : List TypeUse) → usesSubst ts noIndex = ts → usesClosed true ts
  | [], _ => trivial
  | t :: ts, h => have h : t.subst noIndex = t ∧ usesSubst ts noIndex = ts := by simpa only [usesSubst, List.cons.injEq] using h
    ⟨use_closed t h.1, uses_closed ts h.2⟩
theorem subs_closed : (ts : List SubType) → subtypesSubst ts noIndex = ts → subtypesClosed ts
  | [], _ => trivial
  | t :: ts, h => have h : t.subst noIndex = t ∧ subtypesSubst ts noIndex = ts := by simpa only [subtypesSubst, List.cons.injEq] using h
    ⟨sub_closed' t h.1, subs_closed ts h.2⟩
end

/-- spec 016 FR16: the closure of each type of a module, which is what validation and execution have of it, is closed as the document says. -/
theorem closures_closed {C : Context} {cs : List DefType} (v : ValidTypes C) (k : Closures C cs) : ∀ d ∈ cs, d.Closed := by
  intro d m
  obtain ⟨x, e⟩ := List.getElem?_of_mem m
  obtain ⟨⟨ts⟩, i⟩ := d
  have h := closure_stays v k (τ := noIndex) (fun _ => rfl) x _ e
  exact rec_closed (.REC ts) (congrArg DefType.rectype h)

/-- spec 016 FR16: a valid value type whose indices are replaced by the closures of a module's types is closed: "all type indices have been substituted with their defined type and all free recursive type indices have been
unrolled". The algorithm's representation is of such types, "all types have been closed by substituting all type indices". -/
theorem valtype_closed {C : Context} {cs : List DefType} (v : ValidTypes C) (k : Closures C cs) (alone : C.RECS = []) {t : ValType} (h : Spec.Valtype_ok C t) : (t.subst (closing cs)).Closed := by
  have defined {d : DefType} (h : d.Closed) : d.toHeapType.ClosedIn false := by obtain ⟨⟩ := d; exact h
  have heap {ht : HeapType} (h : Spec.Heaptype_ok C ht) : (ht.subst (closing cs)).ClosedIn false := by
    cases h with
    | abs => rename_i a; cases a <;> trivial
    | bot => trivial
    | typeuse h =>
      cases h with
      | typeidx e =>
        rename_i x d
        show ((closing cs (.IDX x)).toHeapType).ClosedIn false
        rw [closing_index k e, use_heap]
        exact defined (closures_closed v k _ (List.mem_of_getElem? (k.index e)))
      | rec_ e => rw [alone] at e; simp at e
      | deftype h =>
        -- Each index in it is one of the context, so it is another closure.
        rename_i d
        rw [use_heap, def_subst]
        refine defined ?_
        have again : (d.subst (closing cs)).subst noIndex = d.subst (closing cs) := by
          rw [show (d.subst (closing cs)).subst noIndex = d.subst ((closing cs).andThen noIndex) by
            obtain ⟨rt, i⟩ := d; simp only [DefType.subst, RecType.subst_subst rt (closing_apart cs)]]
          refine agree_of_valid h _ _ ⟨fun x l => ?_, fun _ => rfl⟩
          obtain ⟨d', e⟩ : ∃ d', C.TYPES[x.toNat]? = some d' := ⟨_, List.getElem?_eq_getElem l⟩
          have same := closure_stays v k (τ := noIndex) (fun _ => rfl) x.toNat _ (k.index e)
          show (closing cs (.IDX x)).subst noIndex = closing cs (.IDX x)
          rw [closing_index k e, def_use_subst, same]
        obtain ⟨rt, i⟩ := d
        exact rec_closed _ (congrArg DefType.rectype again)
  cases h with
  | num => rename_i n _; cases n <;> trivial
  | vec => rename_i n _; cases n; trivial
  | bot => trivial
  | ref h => cases h with | mk h => exact heap h

end Wasm.Types
