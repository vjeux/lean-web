import Wasm.SameTypes

/-!
# Heap types below each other, without a rule for transitivity

The specification gives `Heaptype_sub` by its generators, with transitivity among the rules. `Below` says the same without that rule: a heap type is below another one if it is `BOT`, if both are abstract and
stand so in their hierarchy, if the shape of a concrete one says so, or if the chain of supertypes of a concrete one comes to the other. For the types that are valid in a context the two are the same
(`heaptype_sub_iff`; spec 016 FR9).
-/

namespace Wasm.Types

/-! ## Abstract types -/

/-- A heap type that names no definition. -/
def isAbstract : HeapType → Bool
  | .IDX _ | .REC _ | .DEF _ _ => false
  | _ => true

/-- The order of the abstract heap types, but for `BOT`. -/
def absBelow : HeapType → HeapType → Bool
  | .ANY, .ANY => true
  | .EQ, .EQ | .EQ, .ANY => true
  | .I31, .I31 | .I31, .EQ | .I31, .ANY => true
  | .STRUCT, .STRUCT | .STRUCT, .EQ | .STRUCT, .ANY => true
  | .ARRAY, .ARRAY | .ARRAY, .EQ | .ARRAY, .ANY => true
  | .NONE, .NONE | .NONE, .I31 | .NONE, .STRUCT | .NONE, .ARRAY | .NONE, .EQ | .NONE, .ANY => true
  | .FUNC, .FUNC | .NOFUNC, .NOFUNC | .NOFUNC, .FUNC => true
  | .EXN, .EXN | .NOEXN, .NOEXN | .NOEXN, .EXN => true
  | .EXTERN, .EXTERN | .NOEXTERN, .NOEXTERN | .NOEXTERN, .EXTERN => true
  | _, _ => false

theorem absBelow_trans {a b c : HeapType} (h : absBelow a b = true) (k : absBelow b c = true) : absBelow a c = true := by
  cases a <;> cases b <;> first | exact absurd h Bool.false_ne_true | (cases c <;> first | exact absurd k Bool.false_ne_true | rfl)

theorem abstract_left {a b : HeapType} (h : absBelow a b = true) : isAbstract a = true := by
  cases a <;> first | rfl | (cases b <;> exact absurd h Bool.false_ne_true)

theorem abstract_right {a b : HeapType} (h : absBelow a b = true) : isAbstract b = true := by
  cases b <;> first | rfl | (cases a <;> exact absurd h Bool.false_ne_true)

theorem not_below_bot {a : HeapType} (h : absBelow a .BOT = true) : False := by cases a <;> exact absurd h Bool.false_ne_true

/-- The abstract type of a shape, and the bottom of its hierarchy. -/
def Shape.top : Shape → HeapType
  | .struct => .STRUCT
  | .array => .ARRAY
  | .func => .FUNC

def Shape.bottom : Shape → HeapType
  | .func => .NOFUNC
  | _ => .NONE

theorem bottom_below (s : Shape) {b : HeapType} (h : absBelow s.top b = true) : absBelow s.bottom b = true := by
  cases s <;> cases b <;> first | exact absurd h Bool.false_ne_true | rfl

theorem below_bottom (s : Shape) {a : HeapType} (h : absBelow a s.bottom = true) : a = s.bottom := by
  cases s <;> cases a <;> first | exact absurd h Bool.false_ne_true | rfl

theorem top_not_below_bottom (s t : Shape) (h : absBelow s.top t.bottom = true) : False := by cases s <;> cases t <;> exact absurd h Bool.false_ne_true

/-! ## Concrete types -/

/-- The shape of the definition that a concrete heap type stands for. -/
def shape? (C : Context) (a : HeapType) : Option Shape := (Spec.unrollht_ C a).map fun | .SUB _ _ ct => shapeOf ct

theorem shape_of {C : Context} {a : HeapType} {f : Option Final} {tus : List TypeUse} {ct : CompType} (e : Spec.unrollht_ C a = some (.SUB f tus ct)) : shape? C a = some (shapeOf ct) := by
  simp only [shape?, e, Option.map_some]

theorem no_shape {C : Context} {a : HeapType} {s : Shape} (h : isAbstract a = true) (e : shape? C a = some s) : False := by
  cases a <;> first | cases e | cases h

theorem no_shape_bottom {C : Context} {s t : Shape} (e : shape? C s.bottom = some t) : False := by cases s <;> cases e

/-- What tells the definitions of a context apart: two heap types have one key when the rules take them for the same definition. -/
structure Keys (C : Context) where
  key : HeapType → HeapType
  abstract_ : ∀ a, isAbstract a = true → key a = a
  recursive : ∀ i, key (.REC i) = .REC i
  index : ∀ (x : TypeIdx) (d : DefType), C.TYPES[x.toNat]? = some d → key (.IDX x) = key d.toHeapType
  unknown : ∀ x : TypeIdx, C.TYPES[x.toNat]? = none → key (.IDX x) = .IDX x
  defined : ∀ d : DefType, ∃ d' : DefType, key d.toHeapType = d'.toHeapType
  /-- Two of one key have the same shape, and supertypes of the same keys. -/
  above : ∀ a b f tus ct, key a = key b → Spec.unrollht_ C b = some (.SUB f tus ct) →
    ∃ f' tus' ct', Spec.unrollht_ C a = some (.SUB f' tus' ct') ∧ shapeOf ct' = shapeOf ct ∧ ∀ tu ∈ tus, ∃ tu' ∈ tus', key tu'.toHeapType = key tu.toHeapType
  closed : ∀ a b c, Spec.clos_deftype C a = some c → Spec.clos_deftype C b = some c → key a.toHeapType = key b.toHeapType
  equal : ∀ a b : DefType, key a.toHeapType = key b.toHeapType → Spec.Heaptype_sub C a.toHeapType b.toHeapType

variable {C : Context} {K : Keys C}

/-- The chain of supertypes from one heap type to another one. -/
inductive Reaches (K : Keys C) : HeapType → HeapType → Prop where
  | same {a b : HeapType} (h : K.key a = K.key b) : Reaches K a b
  | step {a b : HeapType} {f : Option Final} {tus : List TypeUse} {ct : CompType} {tu : TypeUse} (e : Spec.unrollht_ C a = some (.SUB f tus ct)) (m : tu ∈ tus) (r : Reaches K tu.toHeapType b) :
      Reaches K a b

theorem Reaches.of_same {m b : HeapType} (r : Reaches K m b) : ∀ a, K.key a = K.key m → Reaches K a b := by
  induction r with
  | same h => exact fun a k => .same (k.trans h)
  | step e m _ ih =>
    intro a k
    obtain ⟨_, _, _, e', _, all⟩ := K.above _ _ _ _ _ k e
    obtain ⟨tu', m', k'⟩ := all _ m
    exact .step e' m' (ih _ k')

theorem Reaches.trans {a m b : HeapType} (r : Reaches K a m) (r' : Reaches K m b) : Reaches K a b := by
  induction r with
  | same h => exact r'.of_same _ h
  | step e m _ ih => exact .step e m (ih r')

theorem shape_of_key {a b : HeapType} {s : Shape} (k : K.key a = K.key b) (e : shape? C b = some s) : shape? C a = some s := by
  obtain ⟨⟨f, tus, ct⟩, un, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨_, _, ct', un', same, _⟩ := K.above _ _ _ _ _ k un
  rw [shape_of un', same]

/-! ## Below -/

inductive Below (K : Keys C) : HeapType → HeapType → Prop where
  | bot {b : HeapType} : Below K .BOT b
  | abstract_ {a b : HeapType} (h : absBelow a b = true) : Below K a b
  | up {a b : HeapType} {s : Shape} (e : shape? C a = some s) (h : absBelow s.top b = true) : Below K a b
  | down {a b : HeapType} {s : Shape} (e : shape? C b = some s) (h : a = s.bottom) : Below K a b
  | reaches {a b : HeapType} {s : Shape} (e : shape? C a = some s) (e' : shape? C b = some s) (r : Reaches K a b) : Below K a b

/-- spec 016 FR9: the relation is transitive, of whatever types. -/
theorem Below.trans {a m b : HeapType} (h : Below K a m) (k : Below K m b) : Below K a b := by
  cases h with
  | bot => exact .bot
  | abstract_ h => cases k with
    | bot => exact (not_below_bot h).elim
    | abstract_ k => exact .abstract_ (absBelow_trans h k)
    | up e _ | reaches e _ _ => exact (no_shape (abstract_right h) e).elim
    | down e k => subst k; exact .down e (below_bottom _ h)
  | up e h => cases k with
    | bot => exact (not_below_bot h).elim
    | abstract_ k => exact .up e (absBelow_trans h k)
    | up e' _ | reaches e' _ _ => exact (no_shape (abstract_right h) e').elim
    | down _ k => subst k; exact (top_not_below_bottom _ _ h).elim
  | down e h => cases k with
    | bot => cases e
    | abstract_ k => exact (no_shape (abstract_left k) e).elim
    | up e' k => obtain rfl := Option.some.inj (e.symm.trans e'); exact .abstract_ (h ▸ bottom_below _ k)
    | down _ k => subst k; exact (no_shape_bottom e).elim
    | reaches e' e'' _ => obtain rfl := Option.some.inj (e.symm.trans e'); exact .down e'' h
  | reaches e e' r => cases k with
    | bot => cases e'
    | abstract_ k => exact (no_shape (abstract_left k) e').elim
    | up e'' k => obtain rfl := Option.some.inj (e'.symm.trans e''); exact .up e k
    | down _ k => subst k; exact (no_shape_bottom e').elim
    | reaches e'' e''' r' => obtain rfl := Option.some.inj (e'.symm.trans e''); exact .reaches e e''' (r.trans r')

/-! ## What the rules derive is below -/

/-- A concrete type that a context has, or an abstract one: what the rules can speak of. -/
def Known (C : Context) (a : HeapType) : Prop := isAbstract a = true ∨ Chained C a

theorem Below.refl {a : HeapType} (h : Known C a) : Below K a a := by
  rcases h with h | ⟨un, _, _, _, _⟩
  · cases a <;> first | exact .bot | exact .abstract_ rfl | cases h
  · exact .reaches (shape_of un) (shape_of un) (.same rfl)

theorem Below.same {a b : HeapType} {s : Shape} (e : shape? C b = some s) (k : K.key a = K.key b) : Below K a b := .reaches (shape_of_key k e) e (.same k)

/-- The rules for the bottoms: `NONE` is below what is below `ANY`, and so on. -/
theorem below_of_bottom {a b t : HeapType} (h : Below K b t) (n : b ≠ .BOT) (all : ∀ c, absBelow c t = true → absBelow a c = true) (of : ∀ s : Shape, absBelow s.top t = true → a = s.bottom)
    (abstr : isAbstract t = true) : Below K a b := by
  cases h with
  | bot => exact absurd rfl n
  | abstract_ h => exact .abstract_ (all _ h)
  | up e h => exact .down e (of _ h)
  | down e _ => exact (no_shape abstr e).elim
  | reaches _ e _ => exact (no_shape abstr e).elim

theorem shape_of_expand {d : DefType} {ct : CompType} (h : Spec.Expand d ct) : shape? C d.toHeapType = some (shapeOf ct) := by
  cases h with
  | mk e => exact shape_of (C := C) (a := d.toHeapType) e

/-- A supertype of a chained type is below it. -/
theorem below_super {a : HeapType} (c : Chained C a) {f : Option Final} {tus : List TypeUse} {ct : CompType} (e : Spec.unrollht_ C a = some (.SUB f tus ct)) {tu : TypeUse} (m : tu ∈ tus) :
    Below K a tu.toHeapType := by
  obtain ⟨un, _, _, same, _⟩ := c
  cases e.symm.trans un
  obtain ⟨_, _, _, un', s⟩ := same tu m
  exact .reaches (shape_of un) (s ▸ shape_of un') (.step un m (.same rfl))

theorem chained_of_ok (c : ChainedContext C) {a : HeapType} (h : Spec.Heaptype_ok C a) : Known C a := by
  cases h with
  | @abs _ a => left; cases a <;> rfl
  | bot => exact .inl rfl
  | typeuse h =>
    right
    cases h with
    | typeidx e => exact chained_congr (a := DefType.toHeapType _) (by simp [Spec.unrollht_, DefType.toHeapType, TypeUse.toHeapType, e]) (fun _ h => by cases h) (c.types _ _ e)
    | rec_ e => exact c.recs _ _ e
    | @deftype _ d h => 
      have := isChained h C (fun _ _ m => m) c.types
      cases d; exact this

/-- One that a context has is chained: an index, a recursive one, or a defined type that is valid in it. -/
theorem shape_index {x : TypeIdx} {d : DefType} (e : C.TYPES[x.toNat]? = some d) : Spec.unrollht_ C (.IDX x) = Spec.unrolldt d := by simp [Spec.unrollht_, e]

/-- An index and its definition are the same below others. -/
theorem below_index_left {x : TypeIdx} {d : DefType} {b : HeapType} (e : C.TYPES[x.toNat]? = some d) (h : Below K d.toHeapType b) : Below K (.IDX x) b := by
  have k : K.key (.IDX x) = K.key d.toHeapType := K.index x d e
  cases h with
  | abstract_ h => exact absurd (abstract_left h) Bool.false_ne_true
  | up e h => exact .up (shape_of_key k e) h
  | down e h => rename_i s; cases s <;> cases h
  | reaches e e' r => exact .reaches (shape_of_key k e) e' (r.of_same _ k)

theorem below_index_right {x : TypeIdx} {d : DefType} {a : HeapType} (e : C.TYPES[x.toNat]? = some d) (h : Below K a d.toHeapType) : Below K a (.IDX x) := by
  have k : K.key (.IDX x) = K.key d.toHeapType := K.index x d e
  cases h with
  | bot => exact .bot
  | abstract_ h => exact absurd (abstract_right h) Bool.false_ne_true
  | up e h => exact absurd (abstract_right h) Bool.false_ne_true
  | down e h => exact .down (shape_of_key k e) h
  | reaches e e' r => exact .reaches e (shape_of_key k e') (r.trans (.same k.symm))

/-- What the rule about supertypes gives for two defined types. -/
theorem below_super_of {a b : DefType} (c : Chained C a.toHeapType) {f : Option Final} {tus : List TypeUse} {ct : CompType} {i : Nat} {tu : TypeUse} (un : Spec.unrolldt a = some (.SUB f tus ct))
    (e : tus[i]? = some tu) (h : Below K tu.toHeapType b.toHeapType) : Below K a.toHeapType b.toHeapType :=
  (below_super c (show Spec.unrollht_ C a.toHeapType = _ from un) (List.mem_of_getElem? e)).trans h

theorem known_def {d : DefType} (h : Known C d.toHeapType) : Chained C d.toHeapType := by
  rcases h with h | h
  · cases d; cases h
  · exact h

theorem known_index {x : TypeIdx} {d : DefType} (e : C.TYPES[x.toNat]? = some d) (h : Known C (.IDX x)) : Known C d.toHeapType := by
  rcases h with h | h
  · cases h
  · exact .inr (chained_congr (a := .IDX x) (b := d.toHeapType) (shape_index e) (fun _ h => by cases h) h)

/-- spec 016 FR9: what the rules derive of types that a context has is `Below`. -/
theorem below_of_sub {a b : HeapType} (h : Spec.Heaptype_sub C a b) : ∀ K : Keys C, ChainedContext C → Known C a → Known C b → Below K a b := by
  apply Spec.Heaptype_sub.rec (motive_1 := fun _ _ _ => True) (motive_2 := fun _ _ _ => True) (motive_3 := fun _ _ _ => True) (motive_4 := fun _ _ _ => True) (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ => True) (motive_7 := fun _ _ _ => True) (motive_8 := fun _ _ _ => True) (motive_9 := fun _ _ _ _ => True) (motive_10 := fun _ _ _ _ => True) (motive_11 := fun _ _ _ => True)
    (motive_12 := fun _ _ _ _ => True)
    (motive_13 := fun C a b _ => ∀ K : Keys C, ChainedContext C → Known C a.toHeapType → Known C b.toHeapType → Below K a.toHeapType b.toHeapType)
    (motive_14 := fun C a b _ => ∀ K : Keys C, ChainedContext C → Known C a → Known C b → Below K a b)
    (motive_15 := fun _ _ _ _ => True) (motive_16 := fun _ _ _ _ => True) (motive_17 := fun _ _ _ _ => True) (motive_18 := fun _ _ _ _ => True) (motive_19 := fun _ _ _ _ => True) (t := h)
  all_goals first | (intros; exact True.intro) | skip
  · intro C a b c e₁ e₂ K _ _ hb
    obtain ⟨un, _, _, _, _⟩ := known_def hb
    exact .same (shape_of un) (K.closed _ _ _ e₂ e₁)
  · intro C a b f tus ct i tu un e _ ih K c ha hb
    have own := known_def ha
    refine below_super_of own un e (ih K c (.inr ?_) hb)
    obtain ⟨un', _, supers, _, _⟩ := own
    cases un.symm.trans (show Spec.unrolldt a = _ from un')
    exact supers tu (List.mem_of_getElem? e)
  · intro C a K _ ha _; exact .refl ha
  · intro C a b m ok _ _ _ ih₁ ih₂ K c ha hb
    have := chained_of_ok c ok
    exact (ih₁ K c ha this).trans (ih₂ K c this hb)
  · intro C K _ _ _; exact .abstract_ rfl
  · intro C K _ _ _; exact .abstract_ rfl
  · intro C K _ _ _; exact .abstract_ rfl
  · intro C K _ _ _; exact .abstract_ rfl
  · intro C d fts e K _ _ _; exact .up (shape_of_expand e) rfl
  · intro C d ft e K _ _ _; exact .up (shape_of_expand e) rfl
  · intro C d ts us e K _ _ _; exact .up (shape_of_expand e) rfl
  · intro C a b _ ih K c ha hb; exact ih K c ha hb
  · intro C x b d e _ ih K c ha hb; exact below_index_left e (ih K c (known_index e ha) hb)
  · intro C a x d e _ ih K c ha hb; exact below_index_right e (ih K c ha (known_index e hb))
  · intro C i f fts e K _ _ _; exact .up (shape_of (a := .REC i) e) rfl
  · intro C i f ft e K _ _ _; exact .up (shape_of (a := .REC i) e) rfl
  · intro C i f ts us e K _ _ _; exact .up (shape_of (a := .REC i) e) rfl
  · intro C i tus j f ct tu e₁ e₂ K c _ _; exact below_super (c.recs _ _ e₂) (a := .REC i) e₂ (List.mem_of_getElem? e₁)
  · intro C b _ n ih K c _ hb
    exact below_of_bottom (ih K c hb (.inl rfl)) n (fun c h => by cases c <;> first | rfl | exact absurd h Bool.false_ne_true) (fun s h => by cases s <;> first | rfl | exact absurd h Bool.false_ne_true) rfl
  · intro C b _ n ih K c _ hb
    exact below_of_bottom (ih K c hb (.inl rfl)) n (fun c h => by cases c <;> first | rfl | exact absurd h Bool.false_ne_true) (fun s h => by cases s <;> first | rfl | exact absurd h Bool.false_ne_true) rfl
  · intro C b _ n ih K c _ hb
    exact below_of_bottom (ih K c hb (.inl rfl)) n (fun c h => by cases c <;> first | rfl | exact absurd h Bool.false_ne_true) (fun s h => by cases s <;> exact absurd h Bool.false_ne_true) rfl
  · intro C b _ n ih K c _ hb
    exact below_of_bottom (ih K c hb (.inl rfl)) n (fun c h => by cases c <;> first | rfl | exact absurd h Bool.false_ne_true) (fun s h => by cases s <;> exact absurd h Bool.false_ne_true) rfl
  · intro C b K _ _ _; exact .bot

/-! ## What is below the rules derive -/

theorem sub_of_abs {a b : HeapType} (h : absBelow a b = true) : Spec.Heaptype_sub C a b := by
  have eq : Spec.Heaptype_ok C .EQ := .abs (absheaptype := .EQ)
  have eqAny : Spec.Heaptype_sub C .EQ .ANY := .eq_any
  have i31Any : Spec.Heaptype_sub C .I31 .ANY := .trans eq .i31_eq eqAny
  have structAny : Spec.Heaptype_sub C .STRUCT .ANY := .trans eq .struct_eq eqAny
  have arrayAny : Spec.Heaptype_sub C .ARRAY .ANY := .trans eq .array_eq eqAny
  cases a <;> cases b <;> first
    | exact absurd h Bool.false_ne_true
    | exact .refl
    | exact eqAny
    | exact .i31_eq
    | exact .struct_eq
    | exact .array_eq
    | exact i31Any
    | exact structAny
    | exact arrayAny
    | exact .none .refl (by simp)
    | exact .none eqAny (by simp)
    | exact .none i31Any (by simp)
    | exact .none structAny (by simp)
    | exact .none arrayAny (by simp)
    | exact .nofunc .refl (by simp)
    | exact .noexn .refl (by simp)
    | exact .noextern .refl (by simp)

/-- Every concrete type is below the abstract type of its shape: at the end of its chain by the rule for that shape. -/
theorem sub_top {a : HeapType} (n : ∀ i, a ≠ .REC i) {s : Shape}
    (e : shape? C a = some s) : Spec.Heaptype_sub C a s.top := by
  obtain ⟨⟨f, tus, ct⟩, un, rfl⟩ := Option.map_eq_some_iff.mp e
  have own (d : DefType) (u : Spec.unrolldt d = some (.SUB f tus ct)) : Spec.Heaptype_sub C d.toHeapType (shapeOf ct).top := by
    cases ct with
    | STRUCT _ => exact .struct (.mk u)
    | ARRAY _ => exact .array (.mk u)
    | FUNC _ _ => exact .func (.mk u)
  cases a with
  | IDX x =>
    obtain ⟨d, td, u⟩ := Option.bind_eq_some_iff.mp (show C.TYPES[x.toNat]?.bind Spec.unrolldt = _ from un)
    exact .typeidx_l td (own d u)
  | DEF rt i => exact own ⟨rt, i⟩ un
  | REC i => exact absurd rfl (n i)
  | _ => cases un

/-- A recursive index is below the abstract type of its shape: by the rule for one without a supertype, and else through its supertype. -/
theorem sub_top_rec (c : ChainedContext C) (ok : ∀ (i : Nat) (f : Option Final) (tus : List TypeUse) (ct : CompType), C.RECS[i]? = some (.SUB f tus ct) → ∀ tu ∈ tus, Spec.Typeuse_ok C tu)
    (before : ∀ (i : Nat) (f : Option Final) (tus : List TypeUse) (ct : CompType), C.RECS[i]? = some (.SUB f tus ct) → ∀ tu ∈ tus, Spec.before tu i = true) (i : Nat) :
    ∀ s, shape? C (.REC i) = some s → Spec.Heaptype_sub C (.REC i) s.top := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s e
    obtain ⟨⟨f, tus, ct⟩, un, rfl⟩ := Option.map_eq_some_iff.mp e
    have un : C.RECS[i]? = some (.SUB f tus ct) := un
    obtain ⟨un', one, _, same, _⟩ := c.recs _ _ un
    cases (show C.RECS[i]? = _ from un').symm.trans un
    rcases tus with _ | ⟨tu, _ | ⟨_, _⟩⟩
    · cases ct with
      | STRUCT _ => exact .rec_struct un
      | ARRAY _ => exact .rec_array un
      | FUNC _ _ => exact .rec_func un
    · obtain ⟨g, us, ct', un'', s'⟩ := same tu (by simp)
      have valid := ok i _ _ _ un tu (by simp)
      refine .trans (.typeuse valid) (.rec_sub (j := 0) rfl un) ?_
      show Spec.Heaptype_sub C tu.toHeapType (shapeOf ct).top
      rw [← s']
      cases tu with
      | REC j => exact ih j (by simpa [Spec.before] using before i _ _ _ un (.REC j) (by simp)) _ (shape_of un'')
      | IDX x => exact sub_top (fun _ h => by cases h) (shape_of un'')
      | DEF rt j => exact sub_top (fun _ h => by cases h) (shape_of un'')
    · simp at one

/-- What a valid context says of the recursive type around it: the supertypes there are valid, and a recursive index is one before. -/
structure GoodRecs (C : Context) : Prop where
  ok : ∀ (i : Nat) (f : Option Final) (tus : List TypeUse) (ct : CompType), C.RECS[i]? = some (.SUB f tus ct) → ∀ tu ∈ tus, Spec.Typeuse_ok C tu
  before : ∀ (i : Nat) (f : Option Final) (tus : List TypeUse) (ct : CompType), C.RECS[i]? = some (.SUB f tus ct) → ∀ tu ∈ tus, Spec.before tu i = true

theorem goodRecs (h : ValidTypes C) : GoodRecs C := by
  obtain ⟨_, same, ok⟩ := h.recs
  constructor <;> intro i f tus ct m tu mem <;> cases ok i _ m with
  | mk _ all before => first | exact typeuse_ok_congr (all tu mem) C ⟨same.1.symm, same.2.symm⟩ | exact before tu mem

theorem sub_top_of (c : ChainedContext C) (g : GoodRecs C) {a : HeapType} {s : Shape} (e : shape? C a = some s) : Spec.Heaptype_sub C a s.top := by
  by_cases h : ∃ i, a = .REC i
  · obtain ⟨i, rfl⟩ := h; exact sub_top_rec c g.ok g.before i s e
  · exact sub_top (fun i k => h ⟨i, k⟩) e

/-- An abstract type is valid in every context. -/
theorem abstract_ok {ht : HeapType} (h : isAbstract ht = true) : Spec.Heaptype_ok C ht := by
  cases ht with
  | IDX _ | REC _ | DEF _ _ => cases h
  | BOT => exact .bot
  | ANY => exact .abs (absheaptype := .ANY)
  | EQ => exact .abs (absheaptype := .EQ)
  | I31 => exact .abs (absheaptype := .I31)
  | STRUCT => exact .abs (absheaptype := .STRUCT)
  | ARRAY => exact .abs (absheaptype := .ARRAY)
  | NONE => exact .abs (absheaptype := .NONE)
  | FUNC => exact .abs (absheaptype := .FUNC)
  | NOFUNC => exact .abs (absheaptype := .NOFUNC)
  | EXN => exact .abs (absheaptype := .EXN)
  | NOEXN => exact .abs (absheaptype := .NOEXN)
  | EXTERN => exact .abs (absheaptype := .EXTERN)
  | NOEXTERN => exact .abs (absheaptype := .NOEXTERN)

theorem ok_top (s : Shape) : Spec.Heaptype_ok C s.top := abstract_ok (by cases s <;> rfl)

/-- A type use is valid if the heap type that it is is valid. -/
theorem use_of_heap {tu : TypeUse} (h : Spec.Heaptype_ok C tu.toHeapType) : Spec.Typeuse_ok C tu := by
  generalize e : tu.toHeapType = ht at h
  cases h with
  | abs => rename_i a; cases a <;> cases tu <;> cases e
  | bot => cases tu <;> cases e
  | typeuse u => rename_i tu'; obtain rfl : tu = tu' := by cases tu <;> cases tu' <;> cases e <;> rfl
                 exact u

/-- The key of a type that is no index: its own, or that of a definition. -/
theorem sub_of_key {a b : HeapType} (k : K.key a = K.key b) (ha : Known C a) (hb : Known C b) : Spec.Heaptype_sub C a b := by
  -- each is an index, a definition, or its own key
  have cases_ (x : HeapType) (h : Known C x) : (∃ d : DefType, K.key x = K.key d.toHeapType ∧ (∀ y, Spec.Heaptype_sub C d.toHeapType y → Spec.Heaptype_sub C x y) ∧
      ∀ y, Spec.Heaptype_sub C y d.toHeapType → Spec.Heaptype_sub C y x) ∨ (K.key x = x ∧ ∀ d : DefType, K.key d.toHeapType ≠ x) := by
    cases x with
    | IDX i =>
      obtain ⟨un, _⟩ := h.resolve_left Bool.false_ne_true
      obtain ⟨d, td, _⟩ := Option.bind_eq_some_iff.mp (show C.TYPES[i.toNat]?.bind Spec.unrolldt = _ from un)
      exact .inl ⟨d, K.index i d td, fun _ h => .typeidx_l td h, fun _ h => .typeidx_r td h⟩
    | DEF rt i => exact .inl ⟨⟨rt, i⟩, rfl, fun _ h => h, fun _ h => h⟩
    | REC i => exact .inr ⟨K.recursive i, fun d e => by obtain ⟨d', e'⟩ := K.defined d; rw [e'] at e; cases d'; cases e⟩
    | _ => exact .inr ⟨K.abstract_ _ rfl, fun d e => by obtain ⟨d', e'⟩ := K.defined d; rw [e'] at e; cases d'; cases e⟩
  rcases cases_ a ha with ⟨d, ka, la, _⟩ | ⟨ka, na⟩ <;> rcases cases_ b hb with ⟨d', kb, _, rb⟩ | ⟨kb, nb⟩
  · exact rb _ (la _ (K.equal d d' (ka.symm.trans (k.trans kb))))
  · exact absurd (ka.symm.trans (k.trans kb)) (nb d)
  · exact absurd (kb.symm.trans (k.symm.trans ka)) (na d')
  · obtain rfl : a = b := ka.symm.trans (k.trans kb)
    exact .refl

theorem use_rec {tu : TypeUse} {i : Nat} (h : tu.toHeapType = .REC i) : tu = .REC i := by cases tu <;> cases h; rfl

theorem known_chained {a : HeapType} {st : SubType} (h : Known C a) (e : Spec.unrollht_ C a = some st) : Chained C a :=
  h.resolve_left fun h => by cases a <;> first | cases e | cases h

/-- A chain that begins at no recursive index never comes to one. -/
theorem no_rec {a b : HeapType} (r : Reaches K a b) : Chained C a → (∀ i, a ≠ .REC i) → ∀ j, b ≠ .REC j := by
  induction r with
  | @same a b k =>
    rintro ⟨un, _⟩ n j rfl
    rw [K.recursive] at k
    cases a with
    | REC i => exact n i rfl
    | DEF rt i => obtain ⟨⟨_, _⟩, e⟩ := K.defined ⟨rt, i⟩; cases e.symm.trans k
    | IDX x =>
      cases td : C.TYPES[x.toNat]? with
      | none => rw [K.unknown x td] at k; cases k
      | some d => obtain ⟨⟨_, _⟩, e⟩ := K.defined d; rw [K.index x d td, e] at k; cases k
    | _ => cases un
  | @step a b f tus ct tu e m _ ih =>
    rintro ⟨un, _, supers, _, own⟩ n
    cases e.symm.trans un
    exact ih (supers _ m) fun i h => own n _ m i (use_rec h)

/-- The rules derive a chain of supertypes that ends at a defined type. The supertypes on the way need not be valid by themselves: a definition inside of a recursive type can name that type by an index, and
does not once it is unrolled. The rule for definitions does not ask for it, and those of the recursive type that a context has around it are valid. -/
theorem sub_of_reaches_def (g : GoodRecs C) {a : HeapType} {b : DefType} (r : Reaches K a b.toHeapType) (hb : Known C b.toHeapType) : Known C a → Spec.Heaptype_sub C a b.toHeapType := by
  generalize e' : b.toHeapType = b' at r
  induction r with
  | same k => subst e'; exact fun ha => sub_of_key k ha hb
  | @step a _ f tus ct tu e m _ ih =>
    intro ha
    obtain ⟨un, _, supers, _, _⟩ := known_chained ha e
    cases e.symm.trans un
    have next := ih e' (.inr (supers tu m))
    subst e'
    obtain ⟨j, get⟩ := List.getElem?_of_mem m
    cases a with
    | REC i => exact .trans (.typeuse (g.ok i _ _ _ e tu m)) (.rec_sub get e) next
    | DEF rt i => exact .def_ (deftype_1 := ⟨rt, i⟩) (.super e get next)
    | IDX x =>
      obtain ⟨d, td, u⟩ := Option.bind_eq_some_iff.mp (show C.TYPES[x.toNat]?.bind Spec.unrolldt = _ from e)
      exact .typeidx_l td (.def_ (.super u get next))
    | _ => cases e

theorem sub_of_reaches_rec (g : GoodRecs C) {a : HeapType} {j : Nat} (r : Reaches K a (.REC j)) (hb : Known C (.REC j)) : Known C a → Spec.Heaptype_sub C a (.REC j) := by
  generalize e' : HeapType.REC j = b' at r
  induction r with
  | same k => subst e'; exact fun ha => sub_of_key k ha hb
  | @step a _ f tus ct tu e m r ih =>
    intro ha
    have own := known_chained ha e
    have none (n : ∀ i, a ≠ .REC i) : False := no_rec (.step e m r) own n j e'.symm
    obtain ⟨un, _, supers, _, _⟩ := own
    cases e.symm.trans un
    have next := ih e' (.inr (supers tu m))
    obtain ⟨k, get⟩ := List.getElem?_of_mem m
    cases a with
    | REC i => exact .trans (.typeuse (g.ok i _ _ _ e tu m)) (.rec_sub get e) next
    | _ => exact (none fun _ h => by cases h).elim

theorem sub_of_reaches (g : GoodRecs C) {a b : HeapType} {s : Shape} (e : shape? C b = some s) (r : Reaches K a b) (ha : Known C a) (hb : Known C b) : Spec.Heaptype_sub C a b := by
  cases b with
  | DEF rt i => exact sub_of_reaches_def g (b := ⟨rt, i⟩) r hb ha
  | REC j => exact sub_of_reaches_rec g r hb ha
  | IDX x =>
    obtain ⟨un, _⟩ := hb.resolve_left Bool.false_ne_true
    obtain ⟨d, td, _⟩ := Option.bind_eq_some_iff.mp (show C.TYPES[x.toNat]?.bind Spec.unrolldt = _ from un)
    exact .typeidx_r td (sub_of_reaches_def g (r.trans (.same (K.index x d td))) (known_index td hb) ha)
  | _ => cases e

/-- spec 016 FR9: what is `Below` another type the rules derive, for all types that a context has. -/
theorem sub_of_below (c : ChainedContext C) (g : GoodRecs C) {a b : HeapType} (h : Below K a b) (ha : Known C a) (hb : Known C b) : Spec.Heaptype_sub C a b := by
  cases h with
  | bot => exact .bot
  | abstract_ h => exact sub_of_abs h
  | up e h => exact .trans (ok_top _) (sub_top_of c g e) (sub_of_abs h)
  | down e h =>
    rename_i s
    subst h
    have top := sub_top_of c g e
    have n : b ≠ .BOT := by rintro rfl; cases e
    have any (s : Shape) (t : Spec.Heaptype_sub C b s.top) (h : absBelow s.top .ANY = true) : Spec.Heaptype_sub C .NONE b := .none (.trans (ok_top s) t (sub_of_abs h)) n
    cases s with
    | struct => exact any .struct top rfl
    | array => exact any .array top rfl
    | func => exact .nofunc top n
  | reaches _ e r => exact sub_of_reaches g e r ha hb

end Wasm.Types

