import Wasm.Forms
import Wasm.Keys
import Wasm.Principal

/-!
# Bounds of value types

The appendix of the specification says of value types that any two have a greatest lower bound, that any two with a common supertype have a least upper bound, that they form a lattice with a top type added, and
that those of two hierarchies have nothing in common but `BOT` (`appendix/properties`, Type Lattice). Here are the proofs, of the statements as `Wasm.Principal` has them (spec 016 FR9, FR16).

All comes from the shape of the order of heap types (`Below`). What is above a type that is no bottom is a chain (`below_linear`), since a definition has one supertype at most. So two types that are not related have
only the bottoms below them, and of those above both there is a first one.
-/

namespace Wasm

namespace Types

variable {C : Context} {K : Keys C}

/-! ## Keys of every context -/

theorem clos_length : (ds cs : List DefType) → Spec.clos_deftypes_rev ds = some cs → cs.length = ds.length
  | [], _, h => by cases h; rfl
  | d :: ds, cs, h => by
    simp only [Spec.clos_deftypes_rev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨cs', h', c, _, rfl⟩ := h
    simp [clos_length ds cs' h']

/-- With more types than an index can count nothing has a closure. -/
theorem clos_none (h : ¬C.TYPES.length ≤ 2 ^ 32) (d : DefType) : Spec.clos_deftype C d = none := by
  simp only [Spec.clos_deftype, Option.bind_eq_bind]
  cases e : Spec.clos_deftypes C.TYPES with
  | none => rfl
  | some cs =>
    have l : cs.length = C.TYPES.length := by simpa using clos_length _ _ e
    rw [Option.bind_some, Spec.subst_all_deftype, mapM_none (x := 2 ^ 32) (by simp [uN.mk?]) _ (by simp; omega)]; rfl

/-- The keys of such a context: a definition is itself, and an index is its definition. -/
def plainKeys (h : ∀ d, Spec.clos_deftype C d = none) : Keys C :=
  let key : HeapType → HeapType := fun
    | .IDX x => (C.TYPES[x.toNat]?.map DefType.toHeapType).getD (.IDX x)
    | a => a
  have own (d : DefType) : key d.toHeapType = d.toHeapType := by obtain ⟨⟩ := d; rfl
  have unroll (a : HeapType) : Spec.unrollht_ C (key a) = Spec.unrollht_ C a := by
    cases a with
    | IDX x => cases e : C.TYPES[x.toNat]? with
      | none => simp [key, e]
      | some d => obtain ⟨⟩ := d; simp [key, e, DefType.toHeapType, Spec.unrollht_]
    | _ => rfl
  { key
    abstract_ := fun a e => by cases a <;> first | rfl | cases e
    recursive := fun _ => rfl
    index := fun x d e => by rw [own]; simp [key, e]
    unknown := fun x e => by simp [key, e]
    defined := fun d => ⟨d, own d⟩
    above := fun a b f tus ct k e => ⟨f, tus, ct, by rw [← unroll a, k, unroll b, e], rfl, fun tu m => ⟨tu, m, rfl⟩⟩
    closed := fun a b c ha => by rw [h] at ha; cases ha
    equal := fun a b k => by rw [own, own] at k; exact toHeapType_inj k ▸ .refl }

theorem exists_keys (v : ValidTypes C) : Nonempty (Keys C) := by
  by_cases h : C.TYPES.length ≤ 2 ^ 32
  · obtain ⟨_, k⟩ := closures v h; exact ⟨keys k⟩
  · exact ⟨plainKeys (clos_none h)⟩

theorem sub_iff (v : ValidTypes C) (K : Keys C) {a b : HeapType} (ha : Spec.Heaptype_ok C a) (hb : Spec.Heaptype_ok C b) : Spec.Heaptype_sub C a b ↔ Below K a b :=
  have c := chainedContext v
  ⟨fun s => below_of_sub s K c (chained_of_ok c ha) (chained_of_ok c hb), fun s => sub_of_below c (goodRecs v) s (chained_of_ok c ha) (chained_of_ok c hb)⟩

/-! ## Hierarchies -/

/-- "Value types can be partitioned into multiple disjoint hierarchies": of heap types there are these four. -/
inductive Hierarchy where
  | any | func | exn | extern
deriving DecidableEq

def Hierarchy.top : Hierarchy → HeapType
  | .any => .ANY
  | .func => .FUNC
  | .exn => .EXN
  | .extern => .EXTERN

def Hierarchy.bottom : Hierarchy → HeapType
  | .any => .NONE
  | .func => .NOFUNC
  | .exn => .NOEXN
  | .extern => .NOEXTERN

def Shape.hierarchy : Shape → Hierarchy
  | .func => .func
  | _ => .any

/-- The hierarchy that a heap type is in. `BOT` is in none, for it is below all. -/
def hierarchy? (C : Context) : HeapType → Option Hierarchy
  | .ANY | .EQ | .I31 | .STRUCT | .ARRAY | .NONE => some .any
  | .FUNC | .NOFUNC => some .func
  | .EXN | .NOEXN => some .exn
  | .EXTERN | .NOEXTERN => some .extern
  | .BOT => none
  | .IDX x => (shape? C (.IDX x)).map Shape.hierarchy
  | .REC i => (shape? C (.REC i)).map Shape.hierarchy
  | .DEF rt i => (shape? C (.DEF rt i)).map Shape.hierarchy

theorem hierarchy_of_shape {a : HeapType} {s : Shape} (e : shape? C a = some s) : hierarchy? C a = some s.hierarchy := by
  cases a <;> first | (simp only [hierarchy?, e, Option.map_some]; done) | cases e

theorem hierarchy_of_below {a b : HeapType} (h : Below K a b) (n : a ≠ .BOT) : ∃ t, hierarchy? C a = some t ∧ hierarchy? C b = some t := by
  cases h with
  | bot => exact absurd rfl n
  | abstract_ h => cases a <;> cases b <;> first | exact absurd h Bool.false_ne_true | exact ⟨_, rfl, rfl⟩
  | up e h => rename_i s; exact ⟨_, hierarchy_of_shape e, by cases s <;> cases b <;> first | exact absurd h Bool.false_ne_true | rfl⟩
  | down e h => rename_i s; subst h; exact ⟨_, by cases s <;> rfl, hierarchy_of_shape e⟩
  | reaches e e' _ => exact ⟨_, hierarchy_of_shape e, hierarchy_of_shape e'⟩

/-- A heap type that a context has is `BOT`, or it is between the ends of its hierarchy. -/
theorem in_hierarchy (K : Keys C) {a : HeapType} (h : Known C a) (n : a ≠ .BOT) : ∃ t, hierarchy? C a = some t ∧ Below K a t.top ∧ Below K t.bottom a := by
  rcases h with h | ⟨un, _⟩
  · cases a <;> first | exact absurd rfl n | exact ⟨_, rfl, .abstract_ rfl, .abstract_ rfl⟩ | cases h
  · exact ⟨_, hierarchy_of_shape (shape_of un), .up (shape_of un) (by cases shapeOf _ <;> rfl), .down (shape_of un) (by cases shapeOf _ <;> rfl)⟩

theorem hierarchy_bottom (t : Hierarchy) : hierarchy? C t.bottom = some t := by cases t <;> rfl

theorem below_bot {a : HeapType} (h : Below K a .BOT) : a = .BOT := by
  cases h with
  | bot => rfl
  | abstract_ h | up _ h => exact (not_below_bot h).elim
  | down e _ | reaches _ e _ => cases e

theorem bottom_ne (t : Hierarchy) : t.bottom ≠ .BOT := by cases t <;> exact fun h => by cases h

theorem ok_bottom (t : Hierarchy) : Spec.Heaptype_ok C t.bottom := by
  cases t
  · exact .abs (absheaptype := .NONE)
  · exact .abs (absheaptype := .NOFUNC)
  · exact .abs (absheaptype := .NOEXN)
  · exact .abs (absheaptype := .NOEXTERN)

/-! ## What is above a type is a chain -/

theorem abstract_linear {a b c : HeapType} (n : ∀ t : Hierarchy, c ≠ t.bottom) (h : absBelow c a = true) (k : absBelow c b = true) : absBelow a b = true ∨ absBelow b a = true := by
  cases c <;> first
    | exact absurd rfl (n .any)
    | exact absurd rfl (n .func)
    | exact absurd rfl (n .exn)
    | exact absurd rfl (n .extern)
    | (cases a <;> first | exact absurd h Bool.false_ne_true | (cases b <;> first | exact absurd k Bool.false_ne_true | exact .inl rfl | exact .inr rfl))

theorem top_no_bottom (s : Shape) (t : Hierarchy) : s.top ≠ t.bottom := by cases s <;> cases t <;> exact fun h => by cases h

theorem one_member {tus : List TypeUse} (one : tus.length ≤ 1) {x y : TypeUse} (m : x ∈ tus) (m' : y ∈ tus) : x = y := by
  rcases tus with _ | ⟨z, _ | ⟨_, _⟩⟩
  · cases m
  · rw [List.mem_singleton] at m m'; rw [m, m']
  · simp at one

theorem reaches_linear {a b c : HeapType} (r : Reaches K c a) : Chained C c → Reaches K c b → Reaches K a b ∨ Reaches K b a := by
  induction r with
  | same h => exact fun _ r => .inl (r.of_same _ h.symm)
  | step e m r ih =>
    rintro ⟨un, one, supers, _, _⟩ r'
    cases e.symm.trans un
    cases r' with
    | same h => exact .inr ((Reaches.step e m r).of_same _ h.symm)
    | step e' m' r' =>
      cases e'.symm.trans un
      cases one_member one m m'
      exact ih (supers _ m) r'

theorem below_linear {a b c : HeapType} (hc : Known C c) (n : c ≠ .BOT) (n' : ∀ t : Hierarchy, c ≠ t.bottom) (h : Below K c a) (k : Below K c b) : Below K a b ∨ Below K b a := by
  have down {s : Shape} (e : c = s.bottom) : False := by cases s <;> first | exact n' .any e | exact n' .func e
  cases h with
  | bot => exact absurd rfl n
  | abstract_ h => cases k with
    | bot => exact absurd rfl n
    | abstract_ k => exact (abstract_linear n' h k).imp .abstract_ .abstract_
    | up e _ | reaches e _ _ => exact (no_shape (abstract_left h) e).elim
    | down _ e => exact (down e).elim
  | up e h => cases k with
    | bot => exact absurd rfl n
    | abstract_ k => exact (no_shape (abstract_left k) e).elim
    | up e' k => cases e.symm.trans e'; exact (abstract_linear (top_no_bottom _) h k).imp .abstract_ .abstract_
    | down _ e => exact (down e).elim
    | reaches e' e'' _ => cases e.symm.trans e'; exact .inr (.up e'' h)
  | down _ e => exact (down e).elim
  | reaches e e' r => cases k with
    | bot => exact absurd rfl n
    | abstract_ k => exact (no_shape (abstract_left k) e).elim
    | up e'' k => cases e.symm.trans e''; exact .inl (.up e' k)
    | down _ e => exact (down e).elim
    | reaches e'' e''' r' =>
      cases e.symm.trans e''
      exact (reaches_linear r (hc.resolve_left fun h => no_shape h e) r').imp (.reaches e' e''') (.reaches e''' e')

/-! ## Greatest lower bounds of heap types -/

theorem heap_glb (K : Keys C) {a b : HeapType} (ha : Known C a) (hb : Known C b) : ∃ c, (c = a ∨ c = b ∨ c = .BOT ∨ ∃ t : Hierarchy, c = t.bottom) ∧ Below K c a ∧ Below K c b ∧
    ∀ d, Known C d → Below K d a → Below K d b → Below K d c := by
  by_cases h : Below K a b
  · exact ⟨a, .inl rfl, .refl ha, h, fun _ _ k _ => k⟩
  by_cases h' : Below K b a
  · exact ⟨b, .inr (.inl rfl), h', .refl hb, fun _ _ _ k => k⟩
  have na : a ≠ .BOT := fun e => h (e ▸ .bot)
  have nb : b ≠ .BOT := fun e => h' (e ▸ .bot)
  obtain ⟨t, ta, _, la⟩ := in_hierarchy K ha na
  obtain ⟨t', tb, _, lb⟩ := in_hierarchy K hb nb
  by_cases e : t = t'
  · subst e
    refine ⟨t.bottom, .inr (.inr (.inr ⟨t, rfl⟩)), la, lb, fun d hd k k' => ?_⟩
    by_cases n : d = .BOT
    · subst n; exact .bot
    by_cases n' : ∀ t : Hierarchy, d ≠ t.bottom
    · exact ((below_linear hd n n' k k').elim h h').elim
    · obtain ⟨u, rfl⟩ : ∃ u : Hierarchy, d = u.bottom := Classical.byContradiction fun c => n' fun u e => c ⟨u, e⟩
      obtain ⟨w, w₁, w₂⟩ := hierarchy_of_below k n
      cases w₁.symm.trans (hierarchy_bottom u)
      cases w₂.symm.trans ta
      exact .refl hd
  · refine ⟨.BOT, .inr (.inr (.inl rfl)), .bot, .bot, fun d _ k k' => ?_⟩
    by_cases n : d = .BOT
    · subst n; exact .bot
    · obtain ⟨w, w₁, w₂⟩ := hierarchy_of_below k n
      obtain ⟨w', w₁', w₂'⟩ := hierarchy_of_below k' n
      cases w₁.symm.trans w₁'
      cases w₂.symm.trans ta
      cases w₂'.symm.trans tb
      exact absurd rfl e

/-! ## Least upper bounds of heap types -/

/-- Of the members of a list that have a property there is a least one, if any two of them are related. -/
theorem least_of_list {α : Type} {R : α → α → Prop} (trans : ∀ x y z, R x y → R y z → R x z) {P : α → Prop} (total : ∀ x y, P x → P y → R x y ∨ R y x) : (l : List α) → (∃ x ∈ l, P x) →
    ∃ m, P m ∧ ∀ x ∈ l, P x → R m x
  | [], h => by obtain ⟨_, m, _⟩ := h; cases m
  | x :: xs, h => by
    by_cases t : ∃ y ∈ xs, P y
    · obtain ⟨m, pm, all⟩ := least_of_list trans total xs t
      by_cases px : P x
      · rcases total m x pm px with r | r
        · refine ⟨m, pm, fun y hy py => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact r
          · exact all y hy py
        · refine ⟨x, px, fun y hy py => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact (total _ _ px px).elim id id
          · exact trans _ _ _ r (all y hy py)
      · refine ⟨m, pm, fun y hy py => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd py px
        · exact all y hy py
    · have only : ∀ y ∈ x :: xs, P y → y = x := fun y hy py => (List.mem_cons.mp hy).resolve_right fun hy => t ⟨y, hy, py⟩
      obtain ⟨y, hy, py⟩ := h
      cases only y hy py
      exact ⟨x, py, fun z hz pz => by cases only z hz pz; exact (total _ _ py py).elim id id⟩

theorem least_abstract {S : HeapType → Prop} {a : HeapType} (n : ∀ t : Hierarchy, a ≠ t.bottom) (h : ∃ c, S c ∧ absBelow a c = true) :
    ∃ l, S l ∧ absBelow a l = true ∧ ∀ c, S c → absBelow a c = true → absBelow l c = true := by
  let all : List HeapType := [.ANY, .EQ, .I31, .STRUCT, .ARRAY, .NONE, .FUNC, .NOFUNC, .EXN, .NOEXN, .EXTERN, .NOEXTERN, .BOT]
  have mem (c : HeapType) (h : absBelow a c = true) : c ∈ all := by have := abstract_right h; cases c <;> first | exact absurd this Bool.false_ne_true | decide
  obtain ⟨c, sc, hc⟩ := h
  obtain ⟨m, ⟨sm, hm⟩, least⟩ := least_of_list (R := fun x y => absBelow x y = true) (P := fun x => S x ∧ absBelow a x = true) (fun _ _ _ => absBelow_trans)
    (fun _ _ p q => abstract_linear n p.2 q.2) all ⟨c, mem c hc, sc, hc⟩
  exact ⟨m, sm, hm, fun c sc hc => least c (mem c hc) ⟨sc, hc⟩⟩

/-- Of what is above a concrete type and has a property there is a least one: the first in its chain of supertypes, or behind that. -/
theorem least_concrete {S : HeapType → Prop} {a : HeapType} (c : Chained C a) : (∃ c, S c ∧ Below K a c) → ∃ l, S l ∧ Below K a l ∧ ∀ c, S c → Below K a c → Below K l c := by
  induction c with
  | @mk ht f tus ct un one supers same own ih =>
    rintro ⟨w, sw, hw⟩
    by_cases k : ∃ c, S c ∧ K.key ht = K.key c
    · obtain ⟨c, sc, kc⟩ := k
      exact ⟨c, sc, .same (shape_of_key kc.symm (shape_of un)) kc, fun d _ hd => (Below.same (shape_of un) kc.symm).trans hd⟩
    · rcases tus with _ | ⟨tu, _ | ⟨_, _⟩⟩
      · have only (d : HeapType) (sd : S d) (hd : Below K ht d) : absBelow (shapeOf ct).top d = true := by
          cases hd with
          | bot => cases un
          | abstract_ h => exact (no_shape (abstract_left h) (shape_of un)).elim
          | up e h => cases e.symm.trans (shape_of un); exact h
          | down _ h => subst h; exact (no_shape_bottom (shape_of un)).elim
          | reaches _ _ r => cases r with
            | same h => exact (k ⟨d, sd, h⟩).elim
            | step e m _ => cases e.symm.trans un; cases m
        obtain ⟨l, sl, hl, least⟩ := least_abstract (top_no_bottom _) ⟨w, sw, only w sw hw⟩
        exact ⟨l, sl, .up (shape_of un) hl, fun d sd hd => .abstract_ (least d sd (only d sd hd))⟩
      · obtain ⟨_, _, ct', un', s⟩ := same tu (by simp)
        have shape : shape? C tu.toHeapType = some (shapeOf ct) := s ▸ shape_of un'
        have up (d : HeapType) (sd : S d) (hd : Below K ht d) : Below K tu.toHeapType d := by
          cases hd with
          | bot => cases un
          | abstract_ h => exact (no_shape (abstract_left h) (shape_of un)).elim
          | up e h => cases e.symm.trans (shape_of un); exact .up shape h
          | down _ h => subst h; exact (no_shape_bottom (shape_of un)).elim
          | reaches e e' r =>
            cases e.symm.trans (shape_of un)
            cases r with
            | same h => exact (k ⟨d, sd, h⟩).elim
            | step e₁ m r =>
              cases e₁.symm.trans un
              cases List.mem_singleton.mp m
              exact .reaches shape e' r
        obtain ⟨l, sl, hl, least⟩ := ih tu (by simp) ⟨w, sw, up w sw hw⟩
        exact ⟨l, sl, (below_super (.mk un one supers same own) un (by simp)).trans hl, fun d sd hd => least d sd (up d sd hd)⟩
      · simp at one

/-- Two heap types with a common supertype among some have a least one there. -/
theorem heap_lub {S : HeapType → Prop} {a b : HeapType} (ha : Known C a) (hb : Known C b) (sa : S a) (sb : S b) (u : ∃ c, S c ∧ Below K a c ∧ Below K b c) :
    ∃ l, S l ∧ Below K a l ∧ Below K b l ∧ ∀ c, S c → Below K a c → Below K b c → Below K l c := by
  by_cases h : Below K a b
  · exact ⟨b, sb, h, .refl hb, fun _ _ _ k => k⟩
  by_cases h' : Below K b a
  · exact ⟨a, sa, .refl ha, h', fun _ _ k _ => k⟩
  obtain ⟨w, sw, wa, wb⟩ := u
  have na : a ≠ .BOT := fun e => h (e ▸ .bot)
  have nb : b ≠ .BOT := fun e => h' (e ▸ .bot)
  have n (t : Hierarchy) : a ≠ t.bottom := by
    rintro rfl
    obtain ⟨x, x₁, x₂⟩ := hierarchy_of_below wa na
    obtain ⟨y, y₁, y₂⟩ := hierarchy_of_below wb nb
    obtain ⟨z, z₁, _, z₂⟩ := in_hierarchy K hb nb
    cases x₁.symm.trans (hierarchy_bottom t)
    cases x₂.symm.trans y₂
    cases y₁.symm.trans z₁
    exact h z₂
  rcases ha with e | c
  · have only (d : HeapType) (hd : Below K a d) : absBelow a d = true := by
      cases hd with
      | bot => exact absurd rfl na
      | abstract_ h => exact h
      | up e' _ | reaches e' _ _ => exact (no_shape e e').elim
      | @down _ _ s _ h => cases s <;> first | exact absurd h (n .any) | exact absurd h (n .func)
    obtain ⟨l, ⟨sl, bl⟩, hl, least⟩ := least_abstract (S := fun c => S c ∧ Below K b c) n ⟨w, ⟨sw, wb⟩, only w wa⟩
    exact ⟨l, sl, .abstract_ hl, bl, fun c sc ac bc => .abstract_ (least c ⟨sc, bc⟩ (only c ac))⟩
  · obtain ⟨l, ⟨sl, bl⟩, hl, least⟩ := least_concrete (K := K) (S := fun c => S c ∧ Below K b c) c ⟨w, ⟨sw, wb⟩, wa⟩
    exact ⟨l, sl, hl, bl, fun c sc ac bc => least c ⟨sc, bc⟩ ac⟩

/-! ## Value types -/

theorem val_refl {a : ValType} : Spec.Valtype_sub C a a := by
  cases a with
  | REF n h => exact val_cases.mpr (.inr (.inr ⟨n, h, n, h, rfl, rfl, by cases n <;> simp, .refl⟩))
  | BOT => exact .bot
  | _ => exact val_cases.mpr (.inr (.inl ⟨rfl, fun _ _ h => by cases h⟩))

/-- Below a number or vector type there is itself and `BOT`, and above it nothing else. -/
theorem below_plain {a b : ValType} (h : Spec.Valtype_sub C a b) (n : ∀ m ht, b ≠ .REF m ht) : a = .BOT ∨ a = b := by
  rcases val_cases.mp h with h | ⟨h, _⟩ | ⟨_, _, _, _, _, rfl, _⟩
  · exact .inl h
  · exact .inr h
  · exact absurd rfl (n _ _)

theorem above_plain {a b : ValType} (h : Spec.Valtype_sub C a b) (n : ∀ m ht, a ≠ .REF m ht) (n' : a ≠ .BOT) : a = b := by
  rcases val_cases.mp h with h | ⟨h, _⟩ | ⟨_, _, _, _, rfl, _⟩
  · exact absurd h n'
  · exact h
  · exact absurd rfl (n _ _)

theorem below_ref {a : ValType} {n : Option Null} {h : HeapType} (s : Spec.Valtype_sub C a (.REF n h)) : a = .BOT ∨ ∃ m k, a = .REF m k ∧ (m = none ∨ n ≠ none) ∧ Spec.Heaptype_sub C k h := by
  rcases val_cases.mp s with h | ⟨rfl, k⟩ | ⟨_, _, _, _, rfl, e, l, s⟩
  · exact .inl h
  · exact absurd rfl (k _ _)
  · cases e; exact .inr ⟨_, _, rfl, l, s⟩

theorem above_ref {b : ValType} {n : Option Null} {h : HeapType} (s : Spec.Valtype_sub C (.REF n h) b) : ∃ m k, b = .REF m k ∧ (n = none ∨ m ≠ none) ∧ Spec.Heaptype_sub C h k := by
  rcases val_cases.mp s with h | ⟨_, k⟩ | ⟨_, _, _, _, e, rfl, l, s⟩
  · cases h
  · exact absurd rfl (k _ _)
  · cases e; exact ⟨_, _, rfl, l, s⟩

theorem is_ref (t : ValType) : (∃ n h, t = .REF n h) ∨ ∀ n h, t ≠ .REF n h := by
  cases t <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr fun _ _ h => by cases h

end Types

namespace Principal

open Types

variable {C : Context}

/-- The greatest lower bound of two reference types: that of their heap types, and it can be null when both can. -/
theorem glb_ref (v : ValidTypes C) (K : Keys C) {n n' : Option Null} {a b : HeapType} (ha : Spec.Heaptype_ok C a) (hb : Spec.Heaptype_ok C b) :
    ∃ m c, GreatestLowerBound C (.REF n a) (.REF n' b) (.REF m c) ∧ Below K c a ∧ Below K c b ∧ ∀ d, Known C d → Below K d a → Below K d b → Below K d c := by
  have c := chainedContext v
  obtain ⟨l, made, la, lb, most⟩ := heap_glb K (chained_of_ok c ha) (chained_of_ok c hb)
  have ok : Spec.Heaptype_ok C l := by
    rcases made with rfl | rfl | rfl | ⟨t, rfl⟩
    · exact ha
    · exact hb
    · exact .bot
    · exact ok_bottom t
  let m : Option Null := if n = none ∨ n' = none then none else some .NULL
  have low (x : Option Null) (h : x = n ∨ x = n') : m = none ∨ x ≠ none := by
    by_cases e : n = none ∨ n' = none
    · exact .inl (by simp [m, e])
    · exact .inr (by rcases h with rfl | rfl <;> intro z <;> simp [z] at e)
  refine ⟨m, l, ⟨ref_ok.mpr ok, val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, low n (.inl rfl), (sub_iff v K ok ha).mpr la⟩)),
    val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, low n' (.inr rfl), (sub_iff v K ok hb).mpr lb⟩)), fun t ot ta tb => ?_⟩, la, lb, most⟩
  rcases below_ref ta with rfl | ⟨x, d, rfl, e, s⟩
  · exact .bot
  · rcases below_ref tb with h | ⟨_, _, h, e', s'⟩
    · cases h
    · cases h
      have od := ref_ok.mp ot
      refine val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, ?_, (sub_iff v K od ok).mpr (most d (chained_of_ok c od) ((sub_iff v K od ha).mp s) ((sub_iff v K od hb).mp s'))⟩))
      by_cases z : x = none
      · exact .inl z
      · right; simp [m, e.resolve_left z, e'.resolve_left z]

/-- Any two valid value types have a greatest lower bound, where the types of the context are valid. -/
theorem greatest_lower_bound (v : ValidTypes C) {a b : ValType} (ha : Spec.Valtype_ok C a) (hb : Spec.Valtype_ok C b) : ∃ t, GreatestLowerBound C a b t := by
  obtain ⟨K⟩ := exists_keys v
  rcases is_ref a with ⟨n, h, rfl⟩ | na <;> rcases is_ref b with ⟨n', h', rfl⟩ | nb
  · obtain ⟨m, c, g, _⟩ := glb_ref v K (ref_ok.mp ha) (ref_ok.mp hb); exact ⟨_, g⟩
  · refine ⟨.BOT, .bot, .bot, .bot, fun t _ ta tb => ?_⟩
    rcases below_plain tb nb with rfl | rfl
    · exact .bot
    · rcases below_ref ta with rfl | ⟨_, _, rfl, _⟩
      · exact .bot
      · exact absurd rfl (nb _ _)
  · refine ⟨.BOT, .bot, .bot, .bot, fun t _ ta tb => ?_⟩
    rcases below_plain ta na with rfl | rfl
    · exact .bot
    · rcases below_ref tb with rfl | ⟨_, _, rfl, _⟩
      · exact .bot
      · exact absurd rfl (na _ _)
  · by_cases e : a = b
    · subst e; exact ⟨a, ha, val_refl, val_refl, fun _ _ h _ => h⟩
    · refine ⟨.BOT, .bot, .bot, .bot, fun t _ ta tb => ?_⟩
      rcases below_plain ta na with rfl | rfl
      · exact .bot
      · rcases below_plain tb nb with rfl | rfl
        · exact .bot
        · exact absurd rfl e

/-- Two valid value types with a common supertype have a least upper bound, where the types of the context are valid. -/
theorem least_upper_bound (v : ValidTypes C) {a b : ValType} (ha : Spec.Valtype_ok C a) (hb : Spec.Valtype_ok C b) (u : ∃ t, Spec.Valtype_ok C t ∧ Spec.Valtype_sub C a t ∧ Spec.Valtype_sub C b t) :
    ∃ t, LeastUpperBound C a b t := by
  obtain ⟨K⟩ := exists_keys v
  have c := chainedContext v
  obtain ⟨t, ot, sa, sb⟩ := u
  by_cases za : a = .BOT
  · subst za; exact ⟨b, hb, .bot, val_refl, fun _ _ _ h => h⟩
  by_cases zb : b = .BOT
  · subst zb; exact ⟨a, ha, val_refl, .bot, fun _ _ h _ => h⟩
  rcases is_ref a with ⟨n, h, rfl⟩ | na
  · obtain ⟨m, k, rfl, e, s⟩ := above_ref sa
    rcases below_ref sb with rfl | ⟨n', h', rfl, e', s'⟩
    · exact absurd rfl zb
    have oa := ref_ok.mp ha
    have ob := ref_ok.mp hb
    have ok := ref_ok.mp ot
    obtain ⟨l, ol, la, lb, least⟩ := heap_lub (K := K) (S := Spec.Heaptype_ok C) (chained_of_ok c oa) (chained_of_ok c ob) oa ob ⟨k, ok, (sub_iff v K oa ok).mp s, (sub_iff v K ob ok).mp s'⟩
    let x : Option Null := if n = none ∧ n' = none then none else some .NULL
    have up (y : Option Null) (h : y = n ∨ y = n') : y = none ∨ x ≠ none := by
      by_cases z : n = none ∧ n' = none
      · exact .inl (by rcases h with rfl | rfl; exact z.1; exact z.2)
      · exact .inr (by simp only [x, z, ite_false]; simp)
    refine ⟨.REF x l, ref_ok.mpr ol, val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, up n (.inl rfl), (sub_iff v K oa ol).mpr la⟩)),
      val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, up n' (.inr rfl), (sub_iff v K ob ol).mpr lb⟩)), fun t' ot' ta tb => ?_⟩
    obtain ⟨m', k', rfl, e₁, s₁⟩ := above_ref ta
    obtain ⟨_, _, q, e₂, s₂⟩ := above_ref tb
    cases q
    have ok' := ref_ok.mp ot'
    refine val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, ?_, (sub_iff v K ol ok').mpr (least k' ok' ((sub_iff v K oa ok').mp s₁) ((sub_iff v K ob ok').mp s₂))⟩))
    by_cases z : n = none ∧ n' = none
    · exact .inl (by simp [x, z])
    · right
      rcases Classical.not_and_iff_not_or_not.mp z with z | z
      · exact e₁.resolve_left z
      · exact e₂.resolve_left z
  · cases above_plain sa na za
    rcases below_plain sb na with h | h
    · exact absurd h zb
    · subst h; exact ⟨b, ha, val_refl, val_refl, fun _ _ h _ => h⟩

/-- spec 016 FR16: "**Theorem (Greatest Lower Bounds for Value Types).** For any two value types … there exists a valid value type … that is a subtype of both … such that *every* valid value type … that also is a subtype of both … is a subtype of …"
(`appendix/properties`) -/
theorem greatestLowerBounds : GreatestLowerBounds := fun _ _ _ ok => greatest_lower_bound (validTypes ok)

/-- spec 016 FR16: "**Theorem (Conditional Least Upper Bounds for Value Types).** Any two value types … either have no common supertype, or there exists a valid value type … that is a supertype of both … such that *every* valid value type … that also is
a supertype of both … is a supertype of …" (`appendix/properties`) -/
theorem conditionalLeastUpperBounds : ConditionalLeastUpperBounds := fun _ _ _ ok ha hb =>
  (Classical.em _).symm.imp id (least_upper_bound (validTypes ok) ha hb)

/-- A valid type between two can be left out. -/
theorem val_trans {a b c : ValType} (ok : Spec.Valtype_ok C b) (h : Spec.Valtype_sub C a b) (k : Spec.Valtype_sub C b c) : Spec.Valtype_sub C a c := by
  rcases val_cases.mp h with rfl | ⟨rfl, _⟩ | ⟨n, x, n', y, rfl, rfl, l, s⟩
  · exact .bot
  · exact k
  · obtain ⟨m, z, rfl, l', s'⟩ := above_ref k
    exact val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, by rcases l with l | l; exact .inl l; exact .inr (l'.resolve_left l), .trans (ref_ok.mp ok) s s'⟩))

theorem below_top {a : Option ValType} : BelowWithTop C a none := nofun
theorem below_some {a b : ValType} : BelowWithTop C (some a) (some b) ↔ Spec.Valtype_sub C a b := ⟨fun h => by obtain ⟨_, e, h⟩ := h b rfl; cases e; exact h, fun h _ e => by cases e; exact ⟨a, rfl, h⟩⟩
theorem top_below {b : ValType} : ¬BelowWithTop C none (some b) := fun h => by obtain ⟨_, e, _⟩ := h b rfl; cases e
theorem below_refl {a : Option ValType} : BelowWithTop C a a := fun t e => ⟨t, e, val_refl⟩

/-- spec 016 FR16: "**Corollary (Type Lattice).** Assuming the addition of a provisional top type, … form a lattice with respect to their …" subtype relation (`appendix/properties`). -/
theorem typeLattice : TypeLattice := fun C ok Ok hOk => by
  subst hOk
  refine ⟨fun a _ => below_refl, fun a b c _ hb _ h k => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · intro t e
    obtain ⟨u, eu, k⟩ := k t e
    obtain ⟨v, ev, h⟩ := h u eu
    exact ⟨v, ev, val_trans (hb u eu) h k⟩
  · -- The top is above all, so the other one is the bound.
    cases a with
    | none => exact ⟨b, hb, below_top, below_refl, fun _ _ _ h => h⟩
    | some a => cases b with
      | none => exact ⟨some a, ha, below_refl, below_top, fun _ _ h _ => h⟩
      | some b =>
        obtain ⟨t, o, l, l', most⟩ := greatestLowerBounds C a b ok (ha a rfl) (hb b rfl)
        refine ⟨some t, fun _ e => by cases e; exact o, below_some.mpr l, below_some.mpr l', fun d hd h h' => ?_⟩
        cases d with
        | none => exact absurd h top_below
        | some d => exact below_some.mpr (most d (hd d rfl) (below_some.mp h) (below_some.mp h'))
  · cases a with
    | none => exact ⟨none, nofun, below_top, below_top, fun _ _ h _ => h⟩
    | some a => cases b with
      | none => exact ⟨none, nofun, below_top, below_top, fun _ _ _ h => h⟩
      | some b =>
        rcases conditionalLeastUpperBounds C a b ok (ha a rfl) (hb b rfl) with h | ⟨t, o, l, l', least⟩
        · refine ⟨none, nofun, below_top, below_top, fun d hd k k' => ?_⟩
          cases d with
          | none => exact below_top
          | some d => exact absurd ⟨d, hd d rfl, below_some.mp k, below_some.mp k'⟩ h
        · refine ⟨some t, fun _ e => by cases e; exact o, below_some.mpr l, below_some.mpr l', fun d hd k k' => ?_⟩
          cases d with
          | none => exact below_top
          | some d => exact below_some.mpr (least d (hd d rfl) (below_some.mp k) (below_some.mp k'))

/-- A type below one that is a bottom is one. -/
theorem bottom_down {a b : ValType} (h : Spec.Valtype_sub C a b) (n : IsBottom b) (v : ValidTypes C) (ha : Spec.Valtype_ok C a) : IsBottom a := by
  obtain ⟨K⟩ := exists_keys v
  rcases n with rfl | ⟨m, rfl⟩
  · rcases below_plain h (fun _ _ h => by cases h) with e | e <;> exact .inl e
  · rcases below_ref h with e | ⟨x, d, rfl, _, s⟩
    · exact .inl e
    · exact .inr ⟨x, by rw [below_bot ((sub_iff v K (ref_ok.mp ha) .bot).mp s)]⟩

/-- Two types have a common supertype exactly if there is one below both that is neither `BOT` nor `REF BOT`. -/
theorem common_iff (v : ValidTypes C) {a b : ValType} (ha : Spec.Valtype_ok C a) (hb : Spec.Valtype_ok C b) (na : ¬IsBottom a) (nb : ¬IsBottom b) :
    (∃ t, Spec.Valtype_ok C t ∧ Spec.Valtype_sub C a t ∧ Spec.Valtype_sub C b t) ↔ ∃ t, Spec.Valtype_ok C t ∧ ¬IsBottom t ∧ Spec.Valtype_sub C t a ∧ Spec.Valtype_sub C t b := by
  obtain ⟨K⟩ := exists_keys v
  have c := chainedContext v
  have za : a ≠ .BOT := fun e => na (.inl e)
  have zb : b ≠ .BOT := fun e => nb (.inl e)
  -- two reference types have either exactly if their heap types are in one hierarchy
  have refs {n n' : Option Null} {h h' : HeapType} (ha : Spec.Heaptype_ok C h) (hb : Spec.Heaptype_ok C h') (na : h ≠ .BOT) (nb : h' ≠ .BOT) :
      ((∃ t, Spec.Valtype_ok C t ∧ Spec.Valtype_sub C (.REF n h) t ∧ Spec.Valtype_sub C (.REF n' h') t) ↔ hierarchy? C h = hierarchy? C h') ∧
      ((∃ t, Spec.Valtype_ok C t ∧ ¬IsBottom t ∧ Spec.Valtype_sub C t (.REF n h) ∧ Spec.Valtype_sub C t (.REF n' h')) ↔ hierarchy? C h = hierarchy? C h') := by
    obtain ⟨u, u₁, u₂, u₃⟩ := in_hierarchy K (chained_of_ok c ha) na
    obtain ⟨w, w₁, w₂, w₃⟩ := in_hierarchy K (chained_of_ok c hb) nb
    have okTop (t : Hierarchy) : Spec.Heaptype_ok C t.top := by
      cases t
      · exact .abs (absheaptype := .ANY)
      · exact .abs (absheaptype := .FUNC)
      · exact .abs (absheaptype := .EXN)
      · exact .abs (absheaptype := .EXTERN)
    constructor <;> constructor
    · rintro ⟨t, ot, s, s'⟩
      obtain ⟨m, k, rfl, _, s⟩ := above_ref s
      obtain ⟨_, _, e, _, s'⟩ := above_ref s'
      cases e
      obtain ⟨x, x₁, x₂⟩ := hierarchy_of_below ((sub_iff v K ha (ref_ok.mp ot)).mp s) na
      obtain ⟨y, y₁, y₂⟩ := hierarchy_of_below ((sub_iff v K hb (ref_ok.mp ot)).mp s') nb
      rw [x₁, y₁, ← x₂, ← y₂]
    · intro e
      rw [u₁, w₁] at e
      cases e
      exact ⟨.REF (some .NULL) u.top, ref_ok.mpr (okTop u), val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, .inr (by simp), (sub_iff v K ha (okTop u)).mpr u₂⟩)),
        val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, .inr (by simp), (sub_iff v K hb (okTop u)).mpr w₂⟩))⟩
    · rintro ⟨t, ot, nt, s, s'⟩
      rcases below_ref s with rfl | ⟨m, k, rfl, _, s⟩
      · exact absurd (.inl rfl) nt
      rcases below_ref s' with e | ⟨_, _, e, _, s'⟩
      · cases e
      cases e
      have nk : k ≠ .BOT := fun e => nt (.inr ⟨m, by rw [e]⟩)
      obtain ⟨x, x₁, x₂⟩ := hierarchy_of_below ((sub_iff v K (ref_ok.mp ot) ha).mp s) nk
      obtain ⟨y, y₁, y₂⟩ := hierarchy_of_below ((sub_iff v K (ref_ok.mp ot) hb).mp s') nk
      rw [x₂, y₂, ← x₁, ← y₁]
    · intro e
      rw [u₁, w₁] at e
      cases e
      refine ⟨.REF none u.bottom, ref_ok.mpr (ok_bottom u), ?_, val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, .inl rfl, (sub_iff v K (ok_bottom u) ha).mpr u₃⟩)),
        val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, .inl rfl, (sub_iff v K (ok_bottom u) hb).mpr w₃⟩))⟩
      rintro (e | ⟨_, e⟩)
      · cases e
      · exact bottom_ne u (ValType.REF.inj e).2
  rcases is_ref a with ⟨n, h, rfl⟩ | ra <;> rcases is_ref b with ⟨n', h', rfl⟩ | rb
  · have both := refs (n := n) (n' := n') (ref_ok.mp ha) (ref_ok.mp hb) (fun e => na (.inr ⟨n, by rw [e]⟩)) fun e => nb (.inr ⟨n', by rw [e]⟩)
    exact both.1.trans both.2.symm
  · constructor
    · rintro ⟨t, _, s, s'⟩
      cases above_plain s' rb zb
      obtain ⟨_, _, e, _⟩ := above_ref s
      exact absurd e (rb _ _)
    · rintro ⟨t, _, nt, s, s'⟩
      rcases below_plain s' rb with rfl | rfl
      · exact absurd (.inl rfl) nt
      · rcases below_ref s with e | ⟨_, _, e, _⟩
        · exact absurd e zb
        · exact absurd e (rb _ _)
  · constructor
    · rintro ⟨t, _, s, s'⟩
      cases above_plain s ra za
      obtain ⟨_, _, e, _⟩ := above_ref s'
      exact absurd e (ra _ _)
    · rintro ⟨t, _, nt, s, s'⟩
      rcases below_plain s ra with rfl | rfl
      · exact absurd (.inl rfl) nt
      · rcases below_ref s' with e | ⟨_, _, e, _⟩
        · exact absurd e za
        · exact absurd e (ra _ _)
  · constructor
    · rintro ⟨t, _, s, s'⟩
      cases above_plain s ra za
      cases above_plain s' rb zb
      exact ⟨a, ha, na, val_refl, val_refl⟩
    · rintro ⟨t, _, nt, s, s'⟩
      rcases below_plain s ra with rfl | rfl
      · exact absurd (.inl rfl) nt
      · rcases below_plain s' rb with e | rfl
        · exact absurd e za
        · exact ⟨t, ha, val_refl, val_refl⟩

/-- The greatest lower bound of two valid value types that are no bottoms is one exactly if they have no least upper bound, where the types of the context are valid. -/
theorem disjoint_hierarchies (v : ValidTypes C) {a b : ValType} (ha : Spec.Valtype_ok C a) (hb : Spec.Valtype_ok C b) (na : ¬IsBottom a) (nb : ¬IsBottom b) :
    (∃ null?, GreatestLowerBound C a b (.REF null? .BOT)) ∨ GreatestLowerBound C a b .BOT ↔ ¬∃ t, LeastUpperBound C a b t := by
  have upper : (∃ t, LeastUpperBound C a b t) ↔ ∃ t, Spec.Valtype_ok C t ∧ Spec.Valtype_sub C a t ∧ Spec.Valtype_sub C b t :=
    ⟨fun ⟨t, h⟩ => ⟨t, h.1, h.2.1, h.2.2.1⟩, least_upper_bound v ha hb⟩
  rw [upper, common_iff v ha hb na nb]
  constructor
  · intro h
    obtain ⟨g, bottom, low⟩ : ∃ g, IsBottom g ∧ GreatestLowerBound C a b g := h.elim (fun ⟨n, g⟩ => ⟨_, .inr ⟨n, rfl⟩, g⟩) fun g => ⟨_, .inl rfl, g⟩
    rintro ⟨t, ot, nt, s, s'⟩
    exact nt (bottom_down (low.2.2.2 t ot s s') bottom v ot)
  · intro h
    obtain ⟨g, low⟩ := greatest_lower_bound v ha hb
    have : IsBottom g := Classical.byContradiction fun n => h ⟨g, low.1, n, low.2.1, low.2.2.1⟩
    rcases this with rfl | ⟨n, rfl⟩
    · exact .inr low
    · exact .inl ⟨n, low⟩

/-- spec 016 FR16: "**Theorem (Disjoint Subtype Hierarchies).** The greatest lower bound of two … is … or … if and only if they do not have a least upper bound", of types that are none of these two, `BOT` and `REF BOT`,
themselves (`appendix/properties`, and `docs/spec-issues/wasm-words-beside-rules.md`). -/
theorem disjointHierarchies : DisjointHierarchies := fun _ _ _ ok => disjoint_hierarchies (validTypes ok)

end Principal

end Wasm
