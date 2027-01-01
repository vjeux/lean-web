import Wasm.Forms
import Wasm.Keys
import Wasm.Matching

/-!
# Matching decides the relations

What runs compares closed types (`Wasm.Matching`), and the specification derives by rules (`Heaptype_sub` and those around it). Both say the same of the types that a context has, if its types are valid: `heap_iff` of
heap types, `matches_spec` of value types, `comp_iff` of composite types, and `matches_extern_spec` of external types (spec 016 FR9). The closures that they are compared by are given here (`Closures`). That a valid
module has such a context, and that `addType` makes its closures, is in `Wasm.ModuleTypes`.

The functions follow at most `longest` supertypes, 2^32 of them, so the theorems ask that a chain is no longer (`EndsWithin`). Where the types of a context stand as those of a module do, none is (`short_chains`).
-/

namespace Wasm

namespace Types

variable {C : Context}

-- 2^32 stays a number with a name: nothing here may count to it.
attribute [local irreducible] longest

/-! ## Definitions -/

/-- The chain of supertypes of a heap type has at most so many steps. -/
def EndsWithin (C : Context) : Nat → HeapType → Prop
  | 0, a => ∀ f tus ct, Spec.unrollht_ C a = some (.SUB f tus ct) → tus = []
  | n + 1, a => ∀ f tus ct, Spec.unrollht_ C a = some (.SUB f tus ct) → ∀ tu ∈ tus, EndsWithin C n tu.toHeapType

theorem EndsWithin.mono : {n m : Nat} → {a : HeapType} → EndsWithin C n a → n ≤ m → EndsWithin C m a
  | 0, 0, _, h, _ => h
  | 0, _ + 1, _, h, _ => fun f tus ct e tu m => by rw [h f tus ct e] at m; cases m
  | _ + 1, 0, _, _, l => absurd l (by omega)
  | _ + 1, _ + 1, _, h, l => fun f tus ct e tu m => (h f tus ct e tu m).mono (by omega)

theorem EndsWithin.congr {a b : HeapType} (e : Spec.unrollht_ C a = Spec.unrollht_ C b) : {n : Nat} → EndsWithin C n a → EndsWithin C n b
  | 0, h => fun f tus ct u => h f tus ct (e ▸ u)
  | _ + 1, h => fun f tus ct u => h f tus ct (e ▸ u)

/-- A heap type that matching can be asked about: the context has it, it is no index of a recursive type that is around, and its chain is not too long. -/
structure Fit (C : Context) (a : HeapType) : Prop where
  known : Known C a
  apart : ∀ i, a ≠ .REC i
  short : ∃ n ≤ longest, EndsWithin C n a

/-- A chain is the same one in a context that has more. -/
theorem EndsWithin.more {C' : Context} (e : Extends C' C) {n : Nat} : ∀ {a : HeapType}, Known C a → EndsWithin C n a → EndsWithin C' n a := by
  have same {a : HeapType} (h : Known C a) : Spec.unrollht_ C' a = Spec.unrollht_ C a := by
    rcases h with a' | ⟨un, _⟩
    · cases a <;> first | rfl | cases a'
    · rw [un, e _ _ un]
  induction n with
  | zero => intro a h w f tus ct u; exact w f tus ct (same h ▸ u)
  | succ n ih =>
    intro a h w f tus ct u tu m
    rw [same h] at u
    exact ih (.inr (by obtain ⟨un, _, supers, _⟩ := known_chained h u; cases un.symm.trans u; exact supers tu m)) (w f tus ct u tu m)

theorem closed_def {cs : List DefType} (k : Closures C cs) {a : HeapType} (c : Chained C a) (n : ∀ i, a ≠ .REC i) : ∃ d : DefType, closeAt cs a = d.toHeapType := by
  obtain ⟨un, _⟩ := c
  cases a with
  | DEF rt i => exact ⟨_, closeAt_def cs ⟨rt, i⟩⟩
  | REC i => exact absurd rfl (n i)
  | IDX x =>
    obtain ⟨d, td, _⟩ := Option.bind_eq_some_iff.mp (show C.TYPES[x.toNat]?.bind Spec.unrolldt = _ from un)
    exact ⟨_, ((keys k).index x d td).trans (closeAt_def cs d)⟩
  | _ => cases un

theorem unroll_def {cs : List DefType} (k : Closures C cs) {a : HeapType} (n : ∀ i, a ≠ .REC i) {d : DefType} (e : closeAt cs a = d.toHeapType) :
    Spec.unrolldt d = (Spec.unrollht_ C a).map (·.subst (closing cs)) := by
  rw [unroll_close k a n, e]; obtain ⟨rt, i⟩ := d; rfl

theorem defined_iff (u : TypeUse) (s : DefType) : (match u with | .DEF rt i => some (⟨rt, i⟩ : DefType) | _ => none) = some s ↔ u.toHeapType = s.toHeapType := by
  obtain ⟨rt, i⟩ := s
  cases u <;> simp [TypeUse.toHeapType, DefType.toHeapType]

/-- The supertypes of a closed definition are the closures of those that the definition names. -/
theorem mem_supers {cs : List DefType} (k : Closures C cs) {a : HeapType} (n : ∀ i, a ≠ .REC i) {d : DefType} (e : closeAt cs a = d.toHeapType) {f : Option Final} {tus : List TypeUse} {ct : CompType}
    (un : Spec.unrollht_ C a = some (.SUB f tus ct)) (s : DefType) : s ∈ supers d ↔ ∃ tu ∈ tus, closeAt cs tu.toHeapType = s.toHeapType := by
  have u := unroll_def k n e
  rw [un] at u
  simp only [supers, u, Option.map_some, SubType.subst, usesSubst_eq, List.mem_filterMap, List.mem_map, closeAt_use]
  constructor
  · rintro ⟨_, ⟨tu, m, rfl⟩, h⟩; exact ⟨tu, m, (defined_iff _ _).mp h⟩
  · rintro ⟨tu, m, h⟩; exact ⟨_, ⟨tu, m, rfl⟩, (defined_iff _ _).mpr h⟩

theorem matchesDefIn_iff {cs : List DefType} (k : Closures C cs) {b : HeapType} {d' : DefType} (e' : closeAt cs b = d'.toHeapType) : (n : Nat) → {a : HeapType} → {d : DefType} → Chained C a →
    (∀ i, a ≠ .REC i) → EndsWithin C n a → closeAt cs a = d.toHeapType → (matchesDefIn n d d' = true ↔ Reaches (keys k) a b)
  | 0, a, d, c, n, short, e => by
    simp only [matchesDefIn, beq_iff_eq]
    constructor
    · rintro rfl; exact .same (e.trans e'.symm)
    · intro r
      cases r with
      | same h => exact toHeapType_inj (e.symm.trans ((show closeAt cs a = closeAt cs b from h).trans e'))
      | step un m _ => rw [short _ _ _ un] at m; cases m
  | l + 1, a, d, c, n, short, e => by
    have next {f : Option Final} {tus : List TypeUse} {ct : CompType} {tu : TypeUse} {s : DefType} (un : Spec.unrollht_ C a = some (.SUB f tus ct)) (m : tu ∈ tus)
        (es : closeAt cs tu.toHeapType = s.toHeapType) : matchesDefIn l s d' = true ↔ Reaches (keys k) tu.toHeapType b := by
      obtain ⟨un', _, sup, _, own⟩ := c
      cases un.symm.trans un'
      exact matchesDefIn_iff k e' l (sup tu m) (fun i h => own n tu m i (use_rec h)) (short _ _ _ un tu m) es
    simp only [matchesDefIn, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · rintro (rfl | ⟨s, m, h⟩)
      · exact .same (e.trans e'.symm)
      · obtain ⟨un, _⟩ := id c
        obtain ⟨tu, m', es⟩ := (mem_supers k n e un s).mp m
        exact .step un m' ((next un m' es).mp h)
    · intro r
      cases r with
      | same h => exact .inl (toHeapType_inj (e.symm.trans ((show closeAt cs a = closeAt cs b from h).trans e')))
      | step un m r =>
        obtain ⟨un', _, sup, _, own⟩ := id c
        cases un.symm.trans un'
        obtain ⟨s, es⟩ := closed_def k (sup _ m) fun i h => own n _ m i (use_rec h)
        exact .inr ⟨s, (mem_supers k n e un s).mpr ⟨_, m, es⟩, (next un m es).mpr r⟩

/-! ## Heap types -/

theorem shape_of_reaches {K : Keys C} {a b : HeapType} (r : Reaches K a b) : Chained C a → ∀ s, shape? C a = some s → shape? C b = some s := by
  induction r with
  | same h => exact fun _ s e => shape_of_key h.symm e
  | step un m _ ih =>
    rintro ⟨un', _, sup, same, _⟩ s e
    cases un.symm.trans un'
    obtain ⟨_, _, _, un'', s'⟩ := same _ m
    exact ih (sup _ m) s (by rw [shape_of un'', s', ← shape_of un, e])

theorem shape_of_expand_closed {cs : List DefType} (k : Closures C cs) {a : HeapType} (n : ∀ i, a ≠ .REC i) {d : DefType} (e : closeAt cs a = d.toHeapType) {s : Shape} (h : shape? C a = some s) :
    ∃ ct, expand d = some ct ∧ shapeOf ct = s := by
  obtain ⟨⟨f, tus, ct⟩, un, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ct.subst (closing cs), by simp only [expand, unroll_def k n e, un, Option.map_some, SubType.subst], shapeOf_subst _ _⟩

/-- A heap type is abstract and its own closure, or its closure is a definition of its shape. -/
theorem Fit.split {cs : List DefType} (k : Closures C cs) {a : HeapType} (h : Fit C a) : (isAbstract a = true ∧ closeAt cs a = a) ∨
    ∃ (d : DefType) (s : Shape), Chained C a ∧ closeAt cs a = d.toHeapType ∧ shape? C a = some s ∧ ∃ ct, expand d = some ct ∧ shapeOf ct = s := by
  rcases h.known with e | c
  · exact .inl ⟨e, (keys k).abstract_ a e⟩
  · obtain ⟨d, e⟩ := closed_def k c h.apart
    obtain ⟨un, _⟩ := id c
    exact .inr ⟨d, _, c, e, shape_of un, shape_of_expand_closed k h.apart e (shape_of un)⟩

theorem matches_abstract {a b : HeapType} (ha : isAbstract a = true) (hb : isAbstract b = true) : matchesHeap a b = true ↔ a = .BOT ∨ absBelow a b = true := by
  cases a <;> first | exact absurd ha Bool.false_ne_true | (cases b <;> first | exact absurd hb Bool.false_ne_true | decide)

theorem matches_below {a : HeapType} (ha : isAbstract a = true) {d : DefType} {ct : CompType} (e : expand d = some ct) : matchesHeap a d.toHeapType = true ↔ a = .BOT ∨ a = (shapeOf ct).bottom := by
  obtain ⟨rt, i⟩ := d
  cases a <;> first | exact absurd ha Bool.false_ne_true | (cases ct <;> simp [matchesHeap, isAny, isFunc, DefType.toHeapType, e, shapeOf, Shape.bottom])

theorem matches_above {b : HeapType} (hb : isAbstract b = true) {d : DefType} {ct : CompType} (e : expand d = some ct) : matchesHeap d.toHeapType b = true ↔ absBelow (shapeOf ct).top b = true := by
  obtain ⟨rt, i⟩ := d
  cases b <;> first | exact absurd hb Bool.false_ne_true | (cases ct <;> simp [matchesHeap, DefType.toHeapType, e, shapeOf, Shape.top, absBelow])

/-- spec 016 FR9: `matchesHeap` answers `Below` on closures. -/
theorem matchesHeap_iff {cs : List DefType} (k : Closures C cs) {a b : HeapType} (ha : Fit C a) (hb : Fit C b) : matchesHeap (closeAt cs a) (closeAt cs b) = true ↔ Below (keys k) a b := by
  rcases ha.split k with ⟨aa, ea⟩ | ⟨d, s, ca, ea, sa, ct, xa, rfl⟩ <;> rcases hb.split k with ⟨ab, eb⟩ | ⟨d', s', cb, eb, sb, ct', xb, rfl⟩ <;> rw [ea, eb]
  · rw [matches_abstract aa ab]
    constructor
    · rintro (rfl | h)
      · exact .bot
      · exact .abstract_ h
    · intro h
      cases h with
      | bot => exact .inl rfl
      | abstract_ h => exact .inr h
      | up e _ | reaches e _ _ => exact (no_shape aa e).elim
      | down e _ => exact (no_shape ab e).elim
  · rw [matches_below aa xb]
    constructor
    · rintro (rfl | h)
      · exact .bot
      · exact .down sb h
    · intro h
      cases h with
      | bot => exact .inl rfl
      | abstract_ h => exact (no_shape (abstract_right h) sb).elim
      | up e _ | reaches e _ _ => exact (no_shape aa e).elim
      | down e h => cases sb.symm.trans e; exact .inr h
  · rw [matches_above ab xa]
    constructor
    · exact .up sa
    · intro h
      cases h with
      | bot => cases sa
      | abstract_ h => exact (no_shape (abstract_left h) sa).elim
      | up e h => cases sa.symm.trans e; exact h
      | down e _ | reaches _ e _ => exact (no_shape ab e).elim
  · have own : matchesHeap d.toHeapType d'.toHeapType = matchesDefIn longest d d' := by obtain ⟨⟩ := d; obtain ⟨⟩ := d'; simp only [DefType.toHeapType, matchesHeap, matchesDef]
    obtain ⟨n, le, short⟩ := ha.short
    rw [own, matchesDefIn_iff k eb longest ca ha.apart (short.mono le) ea]
    constructor
    · exact fun r => .reaches sa (shape_of_reaches r ca _ sa) r
    · intro h
      cases h with
      | bot => cases sa
      | abstract_ h => exact (no_shape (abstract_left h) sa).elim
      | up _ h => exact (no_shape (abstract_right h) sb).elim
      | down _ h => subst h; exact (no_shape_bottom sa).elim
      | reaches _ _ r => exact r

/-- What matching asks of a context: chains of supertypes that end, of one shape each. Valid types are so; a group that is being checked has to be so before it is known to be valid. -/
structure Comparable (C : Context) : Prop where
  chained : ChainedContext C
  recs : GoodRecs C

theorem ValidTypes.comparable (v : ValidTypes C) : Comparable C := ⟨chainedContext v, goodRecs v⟩

theorem heap_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {a b : HeapType} (ha : Fit C a) (hb : Fit C b) :
    matchesHeap (a.subst (closing cs)) (b.subst (closing cs)) = true ↔ Spec.Heaptype_sub C a b :=
  (matchesHeap_iff k ha hb).trans
    ⟨fun h => sub_of_below v.chained v.recs h ha.known hb.known, fun h => below_of_sub h _ v.chained ha.known hb.known⟩

/-! ## Types made of heap types -/

theorem numtype_sub_iff (a b : NumType) : Spec.Numtype_sub C a b ↔ a = b := ⟨fun h => by cases h; rfl, fun h => h ▸ .mk⟩

theorem ref_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {n n' : Option Null} {a b : HeapType} (ha : Fit C a) (hb : Fit C b) :
    matchesRef (.REF n (a.subst (closing cs))) (.REF n' (b.subst (closing cs))) = true ↔ Spec.Reftype_sub C (.REF n a) (.REF n' b) := by
  simp only [matchesRef, Bool.and_eq_true, heap_iff v k ha hb]
  constructor
  · rintro ⟨h, s⟩
    cases n' with
    | none => cases n with
      | none => exact .nonnull s
      | some _ => cases h
    | some _ => exact .null s
  · intro h
    cases h with
    | nonnull s => exact ⟨rfl, s⟩
    | null s => exact ⟨by cases n <;> rfl, s⟩

/-- A type whose heap types matching can be asked about. -/
def FitVal (C : Context) : ValType → Prop
  | .REF _ ht => Fit C ht
  | _ => True

def FitStorage (C : Context) : StorageType → Prop
  | .REF _ ht => Fit C ht
  | _ => True

def FitField (C : Context) : FieldType → Prop
  | .mk _ zt => FitStorage C zt

def FitComp (C : Context) : CompType → Prop
  | .STRUCT fts => ∀ ft ∈ fts, FitField C ft
  | .ARRAY ft => FitField C ft
  | .FUNC ts us => (∀ t ∈ ts, FitVal C t) ∧ ∀ t ∈ us, FitVal C t

theorem val_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {a b : ValType} (ha : FitVal C a) (hb : FitVal C b) :
    matchesVal (a.subst (closing cs)) (b.subst (closing cs)) = true ↔ Spec.Valtype_sub C a b := by
  -- the rules give three kinds of pairs, and `BOT` below everything
  have refs {n ht t} (h : Spec.Valtype_sub C (.REF n ht) t) : ∃ n' ht', t = .REF n' ht' ∧ Spec.Reftype_sub C (.REF n ht) (.REF n' ht') := by
    generalize e : ValType.REF n ht = s at h
    cases h with
    | num => rename_i a _ _; cases a <;> cases e
    | vec => rename_i a _ _; cases a; cases e
    | ref r => rename_i a b; obtain ⟨⟩ := a; obtain ⟨⟩ := b; cases e; exact ⟨_, _, rfl, r⟩
    | bot => cases e
  have others {s t} (n : ∀ n ht, s ≠ .REF n ht) (nb : s ≠ .BOT) (h : Spec.Valtype_sub C s t) : s = t := by
    cases h with
    | num h => cases h; rfl
    | vec h => cases h; rfl
    | ref => rename_i a _ _; obtain ⟨⟩ := a; exact absurd rfl (n _ _)
    | bot => exact absurd rfl nb
  have same {s : ValType} (n : ∀ n ht, s ≠ .REF n ht) : Spec.Valtype_sub C s s := by
    cases s with
    | I32 => exact .num (numtype_1 := .I32) .mk
    | I64 => exact .num (numtype_1 := .I64) .mk
    | F32 => exact .num (numtype_1 := .F32) .mk
    | F64 => exact .num (numtype_1 := .F64) .mk
    | V128 => exact .vec (vectype_1 := .V128) .mk
    | BOT => exact .bot
    | REF n' ht => exact absurd rfl (n n' ht)
  cases a with
  | REF n ht => cases b with
    | REF n' ht' =>
      exact (ref_iff v k ha hb).trans ⟨.ref (reftype_1 := .REF n ht) (reftype_2 := .REF n' ht'), fun h => by obtain ⟨_, _, e, r⟩ := refs h; cases e; exact r⟩
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by obtain ⟨_, _, e, _⟩ := refs h; cases e⟩
  | BOT => exact ⟨fun _ => .bot, fun _ => by cases b <;> rfl⟩
  | _ =>
    constructor
    · intro h; cases b <;> first | exact same (by simp) | exact absurd h Bool.false_ne_true
    · intro h; cases others (by simp) (by simp) h; rfl

/-- Two lists compared pair by pair. -/
theorem zip_all_iff {α : Type} {f : α → α} {q : α × α → Bool} {R : α → α → Prop} : (as bs : List α) → (∀ a ∈ as, ∀ b ∈ bs, q (f a, f b) = true ↔ R a b) →
    (((as.map f).zip (bs.map f)).all q = true ↔ ∀ a b, (a, b) ∈ as.zip bs → R a b)
  | [], _, _ | _ :: _, [], _ => by simp
  | a :: as, b :: bs, h => by
    have rest := zip_all_iff as bs fun a m b m' => h a (by simp [m]) b (by simp [m'])
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, h a (by simp) b (by simp), rest, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨h, r⟩ a' b' (⟨rfl, rfl⟩ | m)
      · exact h
      · exact r a' b' m
    · exact fun h => ⟨h a b (.inl ⟨rfl, rfl⟩), fun a' b' m => h a' b' (.inr m)⟩

theorem all_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {as bs : List ValType} (ha : ∀ t ∈ as, FitVal C t) (hb : ∀ t ∈ bs, FitVal C t) :
    matchesAll (valuesSubst as (closing cs)) (valuesSubst bs (closing cs)) = true ↔ Spec.Resulttype_sub C as bs := by
  have zip := zip_all_iff (f := fun t : ValType => t.subst (closing cs)) (q := fun (a, b) => matchesVal a b) as bs fun a m b m' => val_iff v k (ha a m) (hb b m')
  simp only [matchesAll, valuesSubst_eq, Bool.and_eq_true, beq_iff_eq, List.length_map, zip]
  exact ⟨fun ⟨l, h⟩ => .mk l h, fun h => by cases h with | mk l h => exact ⟨l, h⟩⟩

theorem storage_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {a b : StorageType} (ha : FitStorage C a) (hb : FitStorage C b) :
    matchesStorage (a.subst (closing cs)) (b.subst (closing cs)) = true ↔ Spec.Storagetype_sub C a b := by
  -- a packed type is related to itself alone, and the others are value types
  have value (t : StorageType) (h : FitStorage C t) : (∃ u : ValType, t = u.toStorageType ∧ FitVal C u) ∨ t = .I8 ∨ t = .I16 := by
    cases t with
    | I8 => exact .inr (.inl rfl)
    | I16 => exact .inr (.inr rfl)
    | I32 => exact .inl ⟨.I32, rfl, trivial⟩
    | I64 => exact .inl ⟨.I64, rfl, trivial⟩
    | F32 => exact .inl ⟨.F32, rfl, trivial⟩
    | F64 => exact .inl ⟨.F64, rfl, trivial⟩
    | V128 => exact .inl ⟨.V128, rfl, trivial⟩
    | REF n ht => exact .inl ⟨.REF n ht, rfl, h⟩
    | BOT => exact .inl ⟨.BOT, rfl, trivial⟩
  have closed (t : ValType) : (t.toStorageType).subst (closing cs) = (t.subst (closing cs)).toStorageType := by cases t <;> rfl
  have same (a b : ValType) : matchesStorage a.toStorageType b.toStorageType = matchesVal a b := by cases a <;> cases b <;> rfl
  have inj {a b : ValType} (h : a.toStorageType = b.toStorageType) : a = b := by cases a <;> cases b <;> cases h <;> rfl
  have ofVal (a b : ValType) : Spec.Storagetype_sub C a.toStorageType b.toStorageType ↔ Spec.Valtype_sub C a b := by
    constructor
    · intro h
      generalize e : a.toStorageType = s at h
      generalize e' : b.toStorageType = t at h
      cases h with
      | val h => rw [inj e, inj e']; exact h
      | pack => rename_i p _ _; cases p <;> cases a <;> cases e
    · exact .val
  have packed (p : PackType) (t : StorageType) : (Spec.Storagetype_sub C p.toStorageType t ↔ t = p.toStorageType) ∧ (Spec.Storagetype_sub C t p.toStorageType ↔ t = p.toStorageType) := by
    refine ⟨⟨fun h => ?_, fun h => by subst h; exact .pack .mk⟩, ⟨fun h => ?_, fun h => by subst h; exact .pack .mk⟩⟩ <;> generalize e : p.toStorageType = s at h <;> cases h with
    | val => rename_i a b _; cases p <;> first | cases a <;> cases e | cases b <;> cases e
    | pack h => cases h; exact e ▸ rfl
  rcases value a ha with ⟨a, rfl, fa⟩ | rfl | rfl <;> rcases value b hb with ⟨b, rfl, fb⟩ | rfl | rfl
  · rw [closed, closed, same, ofVal, val_iff v k fa fb]
  · exact Iff.trans (by cases a <;> simp [ValType.toStorageType, StorageType.subst, matchesStorage, PackType.toStorageType]) (packed .I8 _).2.symm
  · exact Iff.trans (by cases a <;> simp [ValType.toStorageType, StorageType.subst, matchesStorage, PackType.toStorageType]) (packed .I16 _).2.symm
  · exact Iff.trans (by cases b <;> simp [ValType.toStorageType, StorageType.subst, matchesStorage, PackType.toStorageType]) (packed .I8 _).1.symm
  · exact ⟨fun _ => .pack (packtype_1 := .I8) .mk, fun _ => rfl⟩
  · exact Iff.trans (by simp [StorageType.subst, matchesStorage, PackType.toStorageType]) (packed .I8 _).1.symm
  · exact Iff.trans (by cases b <;> simp [ValType.toStorageType, StorageType.subst, matchesStorage, PackType.toStorageType]) (packed .I16 _).1.symm
  · exact Iff.trans (by simp [StorageType.subst, matchesStorage, PackType.toStorageType]) (packed .I16 _).1.symm
  · exact ⟨fun _ => .pack (packtype_1 := .I16) .mk, fun _ => rfl⟩

theorem field_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {a b : FieldType} (ha : FitField C a) (hb : FitField C b) :
    matchesField (a.subst (closing cs)) (b.subst (closing cs)) = true ↔ Spec.Fieldtype_sub C a b := by
  obtain ⟨m, a⟩ := a
  obtain ⟨m', b⟩ := b
  have ha : FitStorage C a := ha
  have hb : FitStorage C b := hb
  cases m <;> cases m' <;> simp only [FieldType.subst, matchesField, Bool.and_eq_true, storage_iff v k ha hb, storage_iff v k hb ha]
  · exact ⟨.const, fun h => by cases h with | const h => exact h⟩
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  · exact ⟨fun ⟨h, h'⟩ => .var h h', fun h => by cases h with | var h h' => exact ⟨h, h'⟩⟩

/-- spec 016 FR9: matching of composite types answers what the rules say, of closures. -/
theorem comp_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {a b : CompType} (ha : FitComp C a) (hb : FitComp C b) :
    matchesComp (a.subst (closing cs)) (b.subst (closing cs)) = true ↔ Spec.Comptype_sub C a b := by
  cases a with
  | STRUCT as => cases b with
    | STRUCT bs =>
      have zip := zip_all_iff (f := fun t : FieldType => t.subst (closing cs)) (q := fun (a, b) => matchesField a b) as bs fun a m b m' => field_iff v k (ha a m) (hb b m')
      simp only [CompType.subst, matchesComp, fieldsSubst_eq, Bool.and_eq_true, decide_eq_true_eq, List.length_map, zip]
      constructor
      · rintro ⟨l, h⟩
        have e : as.take bs.length ++ as.drop bs.length = as := List.take_append_drop _ _
        rw [← e]
        refine .struct (by simp [l]) fun a b m => h a b ?_
        have : (as.take bs.length ++ as.drop bs.length).zip (bs ++ []) = (as.take bs.length).zip bs ++ (as.drop bs.length).zip [] := List.zip_append (by simp [l])
        rw [e, List.append_nil] at this
        rw [this]
        simp [m]
      · intro h
        cases h with
        | struct l h =>
          rename_i as' more
          refine ⟨by simp [l], fun a b m => h a b ?_⟩
          have : bs = bs ++ [] := by simp
          rw [this, List.zip_append l] at m
          simpa using m
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  | ARRAY a => cases b with
    | ARRAY b => exact (field_iff v k ha hb).trans ⟨.array, fun h => by cases h with | array h => exact h⟩
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  | FUNC as as' => cases b with
    | FUNC bs bs' =>
      simp only [CompType.subst, matchesComp, Bool.and_eq_true, all_iff v k hb.1 ha.1, all_iff v k ha.2 hb.2]
      exact ⟨fun ⟨h, h'⟩ => .func h h', fun h => by cases h with | func h h' => exact ⟨h, h'⟩⟩
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩

/-! ## External types -/

theorem limits_iff (a b : Limits) : matchesLimits a b = true ↔ Spec.Limits_sub C a b := by
  obtain ⟨n, m?⟩ := a
  obtain ⟨n', m'?⟩ := b
  constructor
  · intro h
    simp only [matchesLimits, Bool.and_eq_true, decide_eq_true_eq] at h
    cases m? with
    | none => cases m'? with
      | none => exact .eps h.1
      | some _ => exact absurd h.2 Bool.false_ne_true
    | some m => cases m'? with
      | none => exact .max (m_2? := none) rfl h.1 (by simp)
      | some m' => exact .max (m_2? := some m'.toNat) (by simp [uN.mk?, m'.isLt]) h.1 (by simpa using h.2)
  · intro h
    cases h with
    | eps l => simp [matchesLimits, l]
    | @max _ m _ m₂? _ e l all =>
      cases m₂? with
      | none => cases e; simp [matchesLimits, l]
      | some m₂ =>
        simp only [Option.mapM_some, uN.mk?] at e
        split at e
        · rename_i small
          cases e
          have : m.toNat ≤ m₂ := all m₂ rfl
          simp only [matchesLimits, l, decide_true, Bool.true_and, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
          exact this
        · cases e

/-- Two defined types by the rule for them alone: `Heaptype_sub` says no more of them. -/
theorem def_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {a b : DefType} (ha : Fit C a.toHeapType) (hb : Fit C b.toHeapType) :
    matchesDef (a.subst (closing cs)) (b.subst (closing cs)) = true ↔ Spec.Deftype_sub C a b := by
  have own : matchesDef (a.subst (closing cs)) (b.subst (closing cs)) = matchesHeap (a.toHeapType.subst (closing cs)) (b.toHeapType.subst (closing cs)) := by
    obtain ⟨⟩ := a; obtain ⟨⟩ := b; simp only [DefType.toHeapType, HeapType.subst, DefType.subst, matchesHeap]
  rw [own, heap_iff v k ha hb]
  refine ⟨fun h => ?_, .def_⟩
  have below := below_of_sub h (keys k) (v.chained) ha.known hb.known
  have chained (d : DefType) (h : Known C d.toHeapType) : ∃ s, shape? C d.toHeapType = some s := by obtain ⟨un, _⟩ := known_def h; exact ⟨_, shape_of un⟩
  obtain ⟨s, sa⟩ := chained a ha.known
  obtain ⟨s', sb⟩ := chained b hb.known
  cases below with
  | abstract_ h => exact (no_shape (abstract_left h) sa).elim
  | up _ h => exact (no_shape (abstract_right h) sb).elim
  | down _ h => rw [h] at sa; exact (no_shape_bottom sa).elim
  | reaches _ _ r => cases r with
    | same h =>
      have e : a.subst (closing cs) = b.subst (closing cs) := toHeapType_inj (by rw [← closeAt_def, ← closeAt_def]; exact h)
      exact .refl (k.clos_deftype b) (by rw [k.clos_deftype, e])
    | step un m r =>
      obtain ⟨un', _, sup, _, _⟩ := known_def ha.known
      cases un.symm.trans un'
      obtain ⟨j, get⟩ := List.getElem?_of_mem m
      exact .super un get (sub_of_reaches_def (v.recs) r hb.known (.inr (sup _ m)))

/-- An external type that matching can be asked about: the types of functions and tags are defined types, as they are in a module type. -/
def FitExtern (C : Context) : ExternType → Prop
  | .TAG tu | .FUNC tu => ∃ d : DefType, tu = d.toTypeUse ∧ Fit C d.toHeapType
  | .GLOBAL gt => FitVal C gt.valtype
  | .MEM _ => True
  | .TABLE tt => Fit C tt.reftype.heaptype

theorem as_deftype_subst (d : DefType) (σ : Subst) : Spec.as_deftype (d.toTypeUse.subst σ) = some (d.subst σ) := by obtain ⟨rt, i⟩ := d; rfl

/-- spec 016 FR9: matching of external types answers what the rules say, of closures. -/
theorem extern_iff (v : Comparable C) {cs : List DefType} (k : Closures C cs) {a b : ExternType} (ha : FitExtern C a) (hb : FitExtern C b) :
    matchesExtern (a.subst (closing cs)) (b.subst (closing cs)) = true ↔ Spec.Externtype_sub C a b := by
  have use {a b : DefType} (h : a.toTypeUse = b.toTypeUse) : a = b := by obtain ⟨⟩ := a; obtain ⟨⟩ := b; cases h; rfl
  cases a with
  | TAG _ => cases b with
    | TAG _ =>
      obtain ⟨a, rfl, fa⟩ := ha
      obtain ⟨b, rfl, fb⟩ := hb
      simp only [ExternType.subst, matchesExtern, as_deftype_subst, Bool.and_eq_true, def_iff v k fa fb, def_iff v k fb fa]
      constructor
      · exact fun ⟨h, h'⟩ => .tag (.mk h h')
      · intro h
        cases h with
        | tag h =>
          generalize e : a.toTypeUse = s at h
          generalize e' : b.toTypeUse = t at h
          cases h with
          | mk h h' => cases use e; cases use e'; exact ⟨h, h'⟩
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  | FUNC _ => cases b with
    | FUNC _ =>
      obtain ⟨a, rfl, fa⟩ := ha
      obtain ⟨b, rfl, fb⟩ := hb
      simp only [ExternType.subst, matchesExtern, as_deftype_subst, def_iff v k fa fb]
      constructor
      · exact .func
      · intro h
        generalize e : ExternType.FUNC a.toTypeUse = s at h
        generalize e' : ExternType.FUNC b.toTypeUse = t at h
        cases h with
        | func h => cases use (ExternType.FUNC.inj e); cases use (ExternType.FUNC.inj e'); exact h
        | _ => cases e
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  | GLOBAL a => cases b with
    | GLOBAL b =>
      obtain ⟨m, a⟩ := a
      obtain ⟨m', b⟩ := b
      cases m <;> cases m' <;> simp only [ExternType.subst, matchesExtern, matchesGlobal, Bool.and_eq_true, val_iff v k ha hb, val_iff v k hb ha]
      · exact ⟨fun h => .global_ (.const h), fun h => by cases h with | global_ h => cases h with | const h => exact h⟩
      · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h with | global_ h => cases h⟩
      · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h with | global_ h => cases h⟩
      · exact ⟨fun ⟨h, h'⟩ => .global_ (.var h h'), fun h => by cases h with | global_ h => cases h with | var h h' => exact ⟨h, h'⟩⟩
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  | MEM a => cases b with
    | MEM b =>
      obtain ⟨t, l, s⟩ := a
      obtain ⟨t', l', s'⟩ := b
      simp only [ExternType.subst, matchesExtern, Bool.and_eq_true, beq_iff_eq, limits_iff (C := C)]
      exact ⟨fun ⟨⟨e, h⟩, e'⟩ => by subst e; subst e'; exact .mem (.mk h), fun h => by cases h with | mem h => cases h with | mk h => exact ⟨⟨rfl, h⟩, rfl⟩⟩
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  | TABLE a => cases b with
    | TABLE b =>
      obtain ⟨t, l, ⟨n, r⟩⟩ := a
      obtain ⟨t', l', ⟨n', r'⟩⟩ := b
      simp only [ExternType.subst, matchesExtern, Bool.and_eq_true, beq_iff_eq, limits_iff (C := C), ref_iff v k ha hb, ref_iff v k hb ha]
      exact ⟨fun ⟨⟨⟨e, h⟩, r⟩, r'⟩ => by subst e; exact .table (.mk h r r'), fun h => by cases h with | table h => cases h with | mk h r r' => exact ⟨⟨⟨rfl, h⟩, r⟩, r'⟩⟩
    | _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩

/-! ## Chains of a module's types -/

/-- What a heap type in a rolled group of `n` definitions is, where `x` types stand before the group: abstract, an index of a type before, or the recursive index of one of its own. -/
def IsRolled (x n : Nat) (ht : HeapType) : Prop := isAbstract ht = true ∨ (∃ y : TypeIdx, ht = .IDX y ∧ y.toNat < x) ∨ ∃ j, ht = .REC j ∧ j < n

/-- How the types of a module stand in its context: the definitions of a group one behind the other, and each names only types before the group and the group's own. -/
def AsInAModule (C : Context) : Prop := ∀ (y : Nat) (d : DefType), C.TYPES[y]? = some d → ∃ x sts i, d = ⟨.REC sts, i⟩ ∧ y = x + i ∧ i < sts.length ∧
  (∀ j, j < sts.length → C.TYPES[x + j]? = some ⟨.REC sts, j⟩) ∧
    ∀ f tus ct, SubType.SUB f tus ct ∈ sts → (∀ tu ∈ tus, IsRolled x sts.length tu.toHeapType) ∧ ct.Every (IsRolled x sts.length)

/-- spec 016 FR9: the chain of the `x`th type of a module has `x` steps at most, so no chain of a module is too long for `matchesDef`. -/
theorem short_chains (v : ValidTypes C) (own : AsInAModule C) (x : Nat) : ∀ d, C.TYPES[x]? = some d → EndsWithin C x d.toHeapType := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro d e
    obtain ⟨C', m, less, t, _, ok⟩ := v.types x d e
    obtain ⟨x₀, sts, i, rfl, here, _, group, names⟩ := own x d e
    -- the supertypes: a recursive index stands before in the group, and an index before in the context
    have before (f : Option Final) (tus : List TypeUse) (ct : CompType) (u : Spec.unrollht_ C (DefType.toHeapType ⟨.REC sts, i⟩) = some (.SUB f tus ct)) : ∀ tu ∈ tus, ∃ y < x, EndsWithin C y tu.toHeapType := by
      cases ok with
      | mk len ok e' lt =>
        cases e'
        obtain ⟨⟨f', tus', ct'⟩, get⟩ : ∃ st, sts[i]? = some st := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨_, _, un⟩ := unrolldt_of_get get
        have u : Spec.unrolldt ⟨.REC sts, i⟩ = some (.SUB f tus ct) := u
        cases u.symm.trans un
        have valid := group_ok ok i _ get
        rw [Nat.zero_add] at valid
        obtain ⟨_, good⟩ := hasGoodSupers valid
        intro tu m
        obtain ⟨tu₀, m₀, rfl⟩ := List.mem_map.mp m
        obtain ⟨first, us, ct₂, un₂, _⟩ := good tu₀ m₀
        cases tu₀ with
        | DEF rt k => rcases (names _ _ _ (List.mem_of_getElem? get)).1 _ m₀ with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
        | REC j =>
          have l : j < i := by simpa [Spec.before] using first
          rw [unrolledUse, ite_eq_left (by omega)]
          exact ⟨x₀ + j, by omega, ih _ (by omega) _ (group j (by omega))⟩
        | IDX y =>
          obtain ⟨d', td, _⟩ := Option.bind_eq_some_iff.mp (show C'.TYPES[y.toNat]?.bind Spec.unrolldt = _ from un₂)
          rw [t, List.getElem?_take] at td
          split at td
          · exact ⟨y.toNat, by omega, (ih _ (by omega) _ td).congr (by simp [Spec.unrollht_, DefType.toHeapType, unrolledUse, TypeUse.toHeapType, td])⟩
          · cases td
    cases x with
    | zero => intro f tus ct u; exact List.eq_nil_iff_forall_not_mem.mpr fun tu m => by obtain ⟨y, l, _⟩ := before f tus ct u tu m; omega
    | succ x => intro f tus ct u tu m; obtain ⟨y, l, h⟩ := before f tus ct u tu m; exact h.mono (by omega)

/-! ## What runs -/

/-- The array of closures that whoever checks or runs a module has (`addType`): those of the specification, in their order. -/
theorem closeHeap_eq {cs : List DefType} (h : cs.length ≤ 2 ^ 32) {a : HeapType} (c : Known C a) (k : Closures C cs) : closeHeap cs.toArray a = some (a.subst (closing cs)) := by
  cases a with
  | IDX x =>
    obtain ⟨un, _⟩ := c.resolve_left Bool.false_ne_true
    obtain ⟨d, td, _⟩ := Option.bind_eq_some_iff.mp (show C.TYPES[x.toNat]?.bind Spec.unrolldt = _ from un)
    have := k.index td
    simp only [closeHeap, List.getElem?_toArray, this, Option.map_some, HeapType.subst, closing, Option.getD_some]
    obtain ⟨rt, i⟩ := d; rfl
  | DEF rt i => simp only [closeHeap, subst_all_deftype_eq _ h, Option.map_some]; rfl
  | _ => rfl

theorem closeVal_eq {cs : List DefType} (k : Closures C cs) {a : ValType} (h : FitVal C a) : closeVal cs.toArray a = some (a.subst (closing cs)) := by
  cases a with
  | REF n ht => simp only [closeVal, closeHeap_eq k.small (Fit.known h) k, Option.map_some, ValType.subst]
  | _ => rfl

theorem closeExtern_eq {cs : List DefType} (k : Closures C cs) {a : ExternType} (h : FitExtern C a) : closeExtern cs.toArray a = some (a.subst (closing cs)) := by
  have use (d : DefType) : (closeUse cs.toArray d.toTypeUse) = some (d.subst (closing cs)) := by
    obtain ⟨rt, i⟩ := d; simp only [DefType.toTypeUse, closeUse, subst_all_deftype_eq _ k.small]
  have back (d : DefType) : (d.subst (closing cs)).toTypeUse = d.toTypeUse.subst (closing cs) := by obtain ⟨rt, i⟩ := d; rfl
  cases a with
  | TAG _ => obtain ⟨d, rfl, _⟩ := h; simp only [closeExtern, use, Option.map_some, ExternType.subst, back]
  | FUNC _ => obtain ⟨d, rfl, _⟩ := h; simp only [closeExtern, use, Option.map_some, ExternType.subst, back]
  | GLOBAL gt => simp only [closeExtern, closeGlobal, closeVal_eq k h, Option.map_some, ExternType.subst]
  | MEM _ => rfl
  | TABLE tt =>
    have h : Fit C tt.reftype.heaptype := h
    simp only [closeExtern, closeTable, closeRef, closeHeap_eq k.small h.known k, Option.map_some, ExternType.subst]

end Types

open Types

/-- spec 016 FR9: matching of value types, as it runs, answers what the rules say: for a context whose types are valid, and the array of their closures, two value types that the context has match when they are
closed exactly if the one is a subtype of the other there. -/
theorem matches_spec {C : Context} (v : ValidTypes C) {cs : List DefType} (k : Closures C cs) {a b : ValType} (ha : FitVal C a) (hb : FitVal C b) :
    (∃ a' b', closeVal cs.toArray a = some a' ∧ closeVal cs.toArray b = some b' ∧ matchesVal a' b' = true) ↔ Spec.Valtype_sub C a b := by
  rw [← val_iff v.comparable k ha hb, closeVal_eq k ha, closeVal_eq k hb]
  exact ⟨fun ⟨_, _, e, e', h⟩ => by cases e; cases e'; exact h, fun h => ⟨_, _, rfl, rfl, h⟩⟩

/-- spec 016 FR9: the same of external types, by which imports are linked. -/
theorem matches_extern_spec {C : Context} (v : ValidTypes C) {cs : List DefType} (k : Closures C cs) {a b : ExternType} (ha : FitExtern C a) (hb : FitExtern C b) :
    (∃ a' b', closeExtern cs.toArray a = some a' ∧ closeExtern cs.toArray b = some b' ∧ matchesExtern a' b' = true) ↔ Spec.Externtype_sub C a b := by
  rw [← extern_iff v.comparable k ha hb, closeExtern_eq k ha, closeExtern_eq k hb]
  exact ⟨fun ⟨_, _, e, e', h⟩ => by cases e; cases e'; exact h, fun h => ⟨_, _, rfl, rfl, h⟩⟩

end Wasm
