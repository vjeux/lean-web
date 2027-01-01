import Wasm.Steps.Kept

/-!
# The types of a module on their own

What a module has of its types when it runs are their closures, in the store beside those of other modules. So they have to be valid where nothing is defined, and matching has to be one that can be asked there
(spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types Validation

variable {C : Wasm.Context} {cs : List DefType}

/-- The closures of a module's types are valid where nothing is defined. -/
theorem closes_empty (v : ValidTypes C) (k : Closures C cs) (alone : C.RECS = []) : Closes (closing cs) C Embed.empty := by
  have clos (a b c : DefType) (ha : Spec.clos_deftype C a = some c) (hb : Spec.clos_deftype C b = some c) :
      ∃ c', Spec.clos_deftype Embed.empty (a.subst (closing cs)) = some c' ∧ Spec.clos_deftype Embed.empty (b.subst (closing cs)) = some c' := by
    rw [k.clos_deftype] at ha hb
    exact ⟨_, closures_empty.clos_deftype _, by rw [closures_empty.clos_deftype, Option.some.inj ha, Option.some.inj hb]⟩
  suffices ok : ∀ (n : Nat) (d : DefType), C.TYPES[n]? = some d → Spec.Deftype_ok Embed.empty (d.subst (closing cs)) from
    ⟨closing_apart cs, closing_stays cs, fun x d e => ⟨closing_index k e, ok _ d e⟩, fun i st e => by rw [alone] at e; simp at e, clos⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d e
    obtain ⟨C', m, le, t, r, ok⟩ := v.types n d e
    refine deftype_closing ok _ _ ⟨closing_apart cs, closing_stays cs, fun x d' e' => ?_, fun i st e' => by rw [r] at e'; simp at e', fun a b c ha hb => ?_⟩
    · rw [t] at e'
      have l : x.toNat < m := by have := (List.getElem?_eq_some_iff.mp e').1; rw [List.length_take] at this; omega
      rw [List.getElem?_take_of_lt l] at e'
      exact ⟨closing_index k e', ih _ (by omega) d' e'⟩
    · have g : Grows C C' := grows_prefix v k (more := C.TYPES.drop m) (by rw [t, List.take_append_drop]) r
      obtain ⟨c', ha', hb'⟩ := g.clos a b c ha hb
      exact clos a b c' ha' hb'

theorem heap_alone (a : HeapType) : a.subst (closing []) = a := by rw [closing_nil, HeapType.subst_id]

/-- spec 016 FR16: a heap type of a module, closed, is valid on its own. -/
theorem closed_alone (r : Ready C cs) {a : HeapType} (ok : Spec.Heaptype_ok C a) (f : Fit C a) : ClosedHeap (a.subst (closing cs)) :=
  ⟨heap_alone _, heaptype_closing ok _ _ (closes_empty r.valid r.closed r.alone), fit_closed r.closed f⟩

/-! ## Above an external type

The rule for what is less lets any valid type stand between two others. So what is above a type is said without `Deftype_sub`, which has no rule for three types in a row, and with `Heaptype_sub`, which has one. -/

/-- One external type is below another, in a form that goes through a third one. -/
def Under (C : Wasm.Context) : ExternType → ExternType → Prop
  | .TAG a, .TAG b => Spec.Heaptype_sub C a.toHeapType b.toHeapType ∧ Spec.Heaptype_sub C b.toHeapType a.toHeapType
  | .FUNC a, .FUNC b => Spec.Heaptype_sub C a.toHeapType b.toHeapType
  | .GLOBAL a, .GLOBAL b => Spec.Globaltype_sub C a b
  | .MEM a, .MEM b => Spec.Memtype_sub C a b
  | .TABLE a, .TABLE b => Spec.Tabletype_sub C a b
  | _, _ => False

theorem under_refl (a : ExternType) : Under C a a := by
  have lim (l : Limits) : Spec.Limits_sub C l l := by
    obtain ⟨n, m?⟩ := l
    cases m? with
    | none => exact .eps (Nat.le_refl _)
    | some m => exact .max (m_2? := some m.toNat) (by simp [uN.mk?_eq_some.mpr rfl]) (Nat.le_refl _) fun _ h => by cases h; exact Nat.le_refl _
  cases a with
  | TAG tu => exact ⟨.refl, .refl⟩
  | FUNC tu => exact .refl
  | GLOBAL gt => obtain ⟨m, t⟩ := gt; cases m with
    | none => exact .const val_refl
    | some m => cases m; exact .var val_refl val_refl
  | MEM mt => obtain ⟨a, l, s⟩ := mt; exact .mk (lim l)
  | TABLE tt => obtain ⟨a, l, rt⟩ := tt; exact .mk (lim l) (reftype_refl _) (reftype_refl _)

theorem limits_trans {a b c : Limits} (h : Spec.Limits_sub C a b) (k : Spec.Limits_sub C b c) : Spec.Limits_sub C a c := by
  rw [← limits_iff] at h k ⊢
  obtain ⟨n₁, m₁⟩ := a; obtain ⟨n₂, m₂⟩ := b; obtain ⟨n₃, m₃⟩ := c
  cases m₁ <;> cases m₂ <;> cases m₃ <;> simp only [matchesLimits, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, and_false, and_true] at h k ⊢ <;> omega

/-- What is above something above is above, if the type between is valid. -/
theorem under_trans {a b c : ExternType} (ok : Spec.Externtype_ok C b) (h : Under C a b) (k : Spec.Externtype_sub C b c) : Under C a c := by
  cases k with
  | tag k =>
    cases k with
    | @mk b _ k k' =>
      cases a with
      | TAG a =>
        have d : Spec.Heaptype_ok C b.toTypeUse.toHeapType := by cases ok with | tag ok => cases ok with | mk ok _ => exact .typeuse ok
        refine ⟨.trans d h.1 ?_, .trans d ?_ h.2⟩
        · rw [use_heap, use_heap]; exact .def_ k
        · rw [use_heap, use_heap]; exact .def_ k'
      | _ => exact h.elim
  | @func b _ k =>
    cases a with
    | FUNC a =>
      have d : Spec.Heaptype_ok C b.toTypeUse.toHeapType := by cases ok with | func ok _ => exact .typeuse ok
      refine .trans d h ?_
      rw [use_heap, use_heap]; exact .def_ k
    | _ => exact h.elim
  | global_ k =>
    cases a with
    | GLOBAL a =>
      have h : Spec.Globaltype_sub C _ _ := h
      cases ok with
      | global_ ok => cases ok with
        | mk ok => cases k with
          | const k => cases h with | const h => exact .const (val_trans ok h k)
          | var k k' => cases h with | var h h' => exact .var (val_trans ok h k) (val_trans ok k' h')
    | _ => exact h.elim
  | mem k =>
    cases a with
    | MEM a =>
      have h : Spec.Memtype_sub C _ _ := h
      cases k with
      | mk k => cases h with
        | mk l => exact .mk (limits_trans l k)
    | _ => exact h.elim
  | table k =>
    cases a with
    | TABLE a =>
      have h : Spec.Tabletype_sub C _ _ := h
      cases ok with
      | table ok => cases ok with
        | mk _ _ ok => cases k with
          | mk k₁ k₂ k₃ => cases h with | mk h₁ h₂ h₃ => exact .mk (limits_trans h₁ k₁) (reftype_trans ok h₂ k₂) (reftype_trans ok k₃ h₃)
    | _ => exact h.elim

/-! ## What is at an external address -/

/-- The external types that a module can ask for, closed. -/
def ClosedExtern : ExternType → Prop
  | .TAG tu | .FUNC tu => ∃ d : DefType, tu = d.toTypeUse ∧ ClosedHeap d.toHeapType
  | .GLOBAL gt => gt.valtype.Every ClosedHeap
  | .MEM _ => True
  | .TABLE tt => ClosedHeap tt.reftype.heaptype

theorem ClosedExtern.fit {xt : ExternType} (h : ClosedExtern xt) : FitExtern Embed.empty xt := by
  cases xt with
  | TAG tu | FUNC tu => obtain ⟨d, rfl, c⟩ := h; exact ⟨d, rfl, c.fit⟩
  | GLOBAL gt => exact ClosedVal.fit (C := Embed.empty) (cs := []) h
  | MEM mt => trivial
  | TABLE tt => exact Closed.fit h

theorem under_of_sub {a b : ExternType} (h : Spec.Externtype_sub C a b) : Under C a b := by
  cases h with
  | tag h => cases h with | mk h h' => exact ⟨by rw [use_heap, use_heap]; exact .def_ h, by rw [use_heap, use_heap]; exact .def_ h'⟩
  | func h => show Spec.Heaptype_sub C _ _; rw [use_heap, use_heap]; exact .def_ h
  | global_ h => exact h
  | mem h => exact h
  | table h => exact h

/-- What the store has at these places, beside what the source has there. -/
theorem tag_there (s : Store) (a : Nat) : s.spec.TAGS[a]? = s.tags[a]?.map fun d => ⟨d.toTypeUse⟩ := by show (s.tags.toList.map _)[a]? = _; rw [List.getElem?_map, Array.getElem?_toList]
theorem global_there (s : Store) (a : Nat) : s.spec.GLOBALS[a]? = s.globals[a]? := by show s.globals.toList[a]? = _; rw [Array.getElem?_toList]
theorem mem_there (s : Store) (a : Nat) : s.spec.MEMS[a]? = s.mems[a]?.map Memory.spec := by show (s.mems.toList.map _)[a]? = _; rw [List.getElem?_map, Array.getElem?_toList]
theorem table_there (s : Store) (a : Nat) : s.spec.TABLES[a]? = s.tables[a]?.map Table.spec := by show (s.tables.toList.map _)[a]? = _; rw [List.getElem?_map, Array.getElem?_toList]
theorem func_there (s : Store) (a : Nat) : s.spec.FUNCS[a]? = s.funcs[a]?.map (Function.spec s.instances) := by show (s.funcs.toList.map _)[a]? = _; rw [List.getElem?_map, Array.getElem?_toList]

/-- Every rule about an external address says of its type that it is the type of what is there, or valid and above that. -/
theorem at_under {s : Store} {x : ExternAddr} {xt : ExternType} (h : Spec.Externaddr_ok s.spec x xt) : ∃ a, typeOfExtern s x = some a ∧ (xt = a ∨ (Spec.Externtype_ok Embed.empty xt ∧ Under Embed.empty a xt)) := by
  generalize eS : s.spec = S at h
  induction h generalizing s with
  | tag e =>
    subst eS
    rw [tag_there] at e
    obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨_, by simp only [typeOfExtern, e', Option.map_some], .inl rfl⟩
  | global_ e =>
    subst eS
    rw [global_there] at e
    exact ⟨_, by simp only [typeOfExtern, e, Option.map_some], .inl rfl⟩
  | mem e t =>
    subst eS
    rw [mem_there] at e
    obtain ⟨m, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨_, by simp only [typeOfExtern, e', Option.map_some]; rfl, .inl (by rw [← t]; rfl)⟩
  | table e =>
    subst eS
    rw [table_there] at e
    obtain ⟨t, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨_, by simp only [typeOfExtern, e', Option.map_some]; rfl, .inl rfl⟩
  | func e =>
    subst eS
    rw [func_there] at e
    obtain ⟨f, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨_, by simp only [typeOfExtern, e', Option.map_some]; rfl, .inl rfl⟩
  | sub _ ok sub ih =>
    obtain ⟨a, e, u⟩ := ih eS
    refine ⟨a, e, .inr ⟨ok, ?_⟩⟩
    rcases u with rfl | ⟨ok', u⟩
    · exact under_of_sub sub
    · exact under_trans ok' u sub

/-- An index is below nothing but itself where no type is defined. -/
theorem index_stays {a b : HeapType} (h : Spec.Heaptype_sub C a b) : C.TYPES = [] → ∀ x, a = .IDX x → b = .IDX x := by
  apply Spec.Heaptype_sub.rec (motive_1 := fun _ _ _ => True) (motive_2 := fun _ _ _ => True) (motive_3 := fun _ _ _ => True) (motive_4 := fun _ _ _ => True) (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ => True) (motive_7 := fun _ _ _ => True) (motive_8 := fun _ _ _ => True) (motive_9 := fun _ _ _ _ => True) (motive_10 := fun _ _ _ _ => True) (motive_11 := fun _ _ _ => True)
    (motive_12 := fun _ _ _ _ => True) (motive_13 := fun _ _ _ _ => True)
    (motive_14 := fun C a b _ => C.TYPES = [] → ∀ x, a = .IDX x → b = .IDX x)
    (motive_15 := fun _ _ _ _ => True) (motive_16 := fun _ _ _ _ => True) (motive_17 := fun _ _ _ _ => True) (motive_18 := fun _ _ _ _ => True) (motive_19 := fun _ _ _ _ => True) (t := h)
  all_goals first | (intros; exact True.intro) | skip
  · intro C a _ x e; exact e
  · intro C a b m ok _ _ _ ih₁ ih₂ n x e
    have m' := ih₁ n x e
    subst m'
    have : Spec.Typeuse_ok C (.IDX x) := use_of_heap (tu := .IDX x) ok
    cases this with | typeidx e => rw [n] at e; simp at e
  · intro C _ x e; cases e
  · intro C _ x e; cases e
  · intro C _ x e; cases e
  · intro C _ x e; cases e
  · intro C d fts _ _ x e; cases d; cases e
  · intro C d ft _ _ x e; cases d; cases e
  · intro C d ts us _ _ x e; cases d; cases e
  · intro C a b _ _ _ x e; cases a; cases e
  · intro C y b d e _ _ n x _; rw [n] at e; simp at e
  · intro C a y d e _ _ n x _; rw [n] at e; simp at e
  · intro C i f fts _ _ x e; cases e
  · intro C i f ft _ _ x e; cases e
  · intro C i f ts us _ _ x e; cases e
  · intro C i tus j f ct tu _ _ _ x e; cases e
  · intro C b _ _ _ _ x e; cases e
  · intro C b _ _ _ _ x e; cases e
  · intro C b _ _ _ _ x e; cases e
  · intro C b _ _ _ _ x e; cases e
  · intro C b _ x e; cases e

/-- A global's type in the store that is below a closed type is a closed one: an index that isn't closed yet is below nothing else, for the rules and as it runs. -/
theorem named_closed {t u : ValType} (h : t.Every Named) (c : u.Every ClosedHeap) (s : matchesVal t u = true ∨ Spec.Valtype_sub Embed.empty t u) : t.Every ClosedHeap := by
  cases t with
  | REF n a =>
    refine h.resolve_right fun ⟨x, e⟩ => ?_
    subst e
    have valid {b : HeapType} (c : ClosedHeap b) (e : b = .IDX x) : False := by
      subst e
      have ok : Spec.Typeuse_ok Embed.empty (.IDX x) := use_of_heap (tu := .IDX x) c.ok
      cases ok with | typeidx e => simp [Embed.empty] at e
    rcases s with s | s
    · cases u with
      | REF m b =>
        have s : matchesRef (.REF n (.IDX x)) (.REF m b) = true := s
        simp only [matchesRef, Bool.and_eq_true] at s
        have s : (HeapType.IDX x == b) = true := s.2
        exact valid c (beq_iff_eq.mp s).symm
      | _ => exact absurd s (by simp [matchesVal])
    · obtain ⟨m, b, rfl, _, s⟩ := above_ref s
      exact valid c (index_stays s rfl x rfl)
  | _ => trivial

/-- The type of what the store has at an address is one that an import can be compared with. -/
theorem there_fit {s : Store} (t : TypesIn s) (e : ExternsIn s) {x : ExternAddr} {a b : ExternType} (h : typeOfExtern s x = some a) (c : ClosedExtern b) (under : matchesExtern a b = true ∨ Under Embed.empty a b) : FitExtern Embed.empty a := by
  cases x with
  | TAG i => obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨d, rfl, (e.tags _ _ e').fit⟩
  | FUNC i => obtain ⟨f, e', rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨f.type, rfl, (t.funcs _ _ e').1.fit⟩
  | MEM i => obtain ⟨m, e', rfl⟩ := Option.map_eq_some_iff.mp h; trivial
  | TABLE i => obtain ⟨t', e', rfl⟩ := Option.map_eq_some_iff.mp h; exact (e.tables _ _ e').fit
  | GLOBAL i =>
    obtain ⟨g, e', rfl⟩ := Option.map_eq_some_iff.mp h
    have named := e.globals _ _ e'
    cases b with
    | GLOBAL gt =>
      refine ClosedVal.fit (C := Embed.empty) (cs := []) (named_closed named c ?_)
      rcases under with under | under
      · refine .inl ?_
        have under : matchesGlobal g.TYPE gt = true := under
        unfold matchesGlobal at under
        split at under
        · exact under
        · exact (Bool.and_eq_true _ _ ▸ under).1
        · cases under
      · refine .inr ?_
        have under : Spec.Globaltype_sub Embed.empty g.TYPE gt := under
        revert under
        generalize g.TYPE = t
        intro under
        cases under with
        | const h => exact h
        | var h _ => exact h
    | _ => rcases under with under | under <;> cases under

theorem under_iff {a b : ExternType} (ha : FitExtern Embed.empty a) (hb : FitExtern Embed.empty b) : Under Embed.empty a b ↔ matchesExtern a b = true := by
  have all := extern_iff valid_empty.comparable closures_empty ha hb
  rw [closing_nil, Types.ExternType.subst_id, Types.ExternType.subst_id] at all
  refine ⟨fun h => ?_, fun h => under_of_sub (all.mp h)⟩
  have defs {a b : DefType} (fa : Fit Embed.empty a.toHeapType) (fb : Fit Embed.empty b.toHeapType) (h : Spec.Heaptype_sub Embed.empty a.toTypeUse.toHeapType b.toTypeUse.toHeapType) : Spec.Deftype_sub Embed.empty a b := by
    rw [use_heap, use_heap] at h
    have h := (heap_iff valid_empty.comparable closures_empty fa fb).mpr h
    refine (def_iff valid_empty.comparable closures_empty fa fb).mp ?_
    obtain ⟨⟩ := a; obtain ⟨⟩ := b
    simpa only [DefType.toHeapType, HeapType.subst, DefType.subst, matchesHeap] using h
  refine all.mpr ?_
  cases a with
  | TAG _ => cases b with
    | TAG _ => obtain ⟨a, rfl, fa⟩ := ha; obtain ⟨b, rfl, fb⟩ := hb; exact .tag (.mk (defs fa fb h.1) (defs fb fa h.2))
    | _ => exact h.elim
  | FUNC _ => cases b with
    | FUNC _ => obtain ⟨a, rfl, fa⟩ := ha; obtain ⟨b, rfl, fb⟩ := hb; exact .func (defs fa fb h)
    | _ => exact h.elim
  | GLOBAL _ => cases b with | GLOBAL _ => exact .global_ h | _ => exact h.elim
  | MEM _ => cases b with | MEM _ => exact .mem h | _ => exact h.elim
  | TABLE _ => cases b with | TABLE _ => exact .table h | _ => exact h.elim

/-- spec 016 FR16: **whether an external address has the type of an import** is decided as the rules say, in a store without shared memories. -/
theorem linked_iff {s : Store} (t : TypesIn s) (e : ExternsIn s) (alone : Alone s) {x : ExternAddr} {b : ExternType} (c : ClosedExtern b) (ok : Spec.Externtype_ok Embed.empty b) :
    Spec.Externaddr_ok s.spec x b ↔ ∃ a, typeOfExtern s x = some a ∧ matchesExtern a b = true := by
  constructor
  · intro h
    obtain ⟨a, e', u⟩ := at_under h
    have u : Under Embed.empty a b := by
      rcases u with rfl | ⟨_, u⟩
      · exact under_refl _
      · exact u
    exact ⟨a, e', (under_iff (there_fit t e e' c (.inr u)) c.fit).mp u⟩
  · rintro ⟨a, e', h⟩
    have fa := there_fit t e e' c (.inl h)
    have all := extern_iff valid_empty.comparable closures_empty fa c.fit
    rw [closing_nil, Types.ExternType.subst_id, Types.ExternType.subst_id] at all
    refine .sub (xt' := a) ?_ ok (all.mp h)
    have e₀ := e'
    clear e'
    cases x with
    | TAG i => obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.mp e₀; exact .tag (taginst := ⟨d.toTypeUse⟩) (by rw [tag_there, e']; rfl)
    | GLOBAL i => obtain ⟨g, e', rfl⟩ := Option.map_eq_some_iff.mp e₀; exact .global_ (by rw [global_there, e'])
    | TABLE i => obtain ⟨t', e', rfl⟩ := Option.map_eq_some_iff.mp e₀; exact .table (tableinst := t'.spec) (by rw [table_there, e']; rfl)
    | FUNC i => obtain ⟨f, e', rfl⟩ := Option.map_eq_some_iff.mp e₀; exact .func (funcinst := f.spec s.instances) (by rw [func_there, e']; rfl)
    | MEM i =>
      obtain ⟨m, e', rfl⟩ := Option.map_eq_some_iff.mp e₀
      have no := alone _ _ e'
      obtain ⟨⟨at_, lim, share?⟩, bytes⟩ := m
      obtain rfl : share? = none := no
      exact .mem (meminst := Memory.spec ⟨⟨at_, lim, none⟩, bytes⟩) (by rw [mem_there, e']; rfl) rfl

/-- Without shared memories nothing is done for an import. -/
theorem act_iff {s : Store} (alone : Alone s) {acts : List Act} {x : ExternAddr} {xt : ExternType} : Spec.Externaddr_act s.spec acts x xt ↔ acts = [] ∧ Spec.Externaddr_ok s.spec x xt := by
  constructor
  · intro h
    generalize eS : s.spec = S at h
    induction h generalizing s with
    | unshared h => exact ⟨rfl, h⟩
    | shared e t _ =>
      subst eS
      rw [mem_there] at e
      obtain ⟨m, e', rfl⟩ := Option.map_eq_some_iff.mp e
      have no := alone _ _ e'
      have t : m.type = _ := t
      rw [t] at no; cases no
    | sub _ ok sub ih => obtain ⟨rfl, h⟩ := ih alone eS; exact ⟨rfl, .sub h ok sub⟩
  · rintro ⟨rfl, h⟩; exact .unshared h

end Wasm.Machine
