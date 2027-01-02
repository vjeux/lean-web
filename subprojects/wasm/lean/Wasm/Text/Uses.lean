import Wasm.Text.Definitions

/-!
# Type uses are read as the grammar has them

The reader looks a type up that a use names, and holds the parameters and results beside it against that type. Without an index it takes the first type that is the same. So what it answers is held against the grammar in a context with the
same types (spec 016 FR2).
-/

namespace Wasm.Text

variable {α β : Type}

/-! ## Names that are there once -/

theorem twice_iff {names : List (Option Name)} : twice names = none ↔ Once names := by
  rw [← once_iff]
  induction names with
  | nil => simp [twice, Spec.concatopt_, Spec.disjoint_]
  | cons x names ih =>
    rw [concatopt_cons]
    cases x with
    | none => exact ih
    | some x =>
      refine Iff.trans ?_ (disjoint_cons (x := x) (xs := Spec.concatopt_ names)).symm
      rw [← ih, mem_concatopt]
      show (if names.contains (some x) then some x else twice names) = none ↔ _
      by_cases h : some x ∈ names <;> simp [h]

theorem reads_unique {what : String} {names : List (Option Name)} {source : List Char} {u : Unit} : Reads (unique what names source) u ↔ Once names := by
  rw [← twice_iff]
  unfold unique
  split
  · next h => rw [h]; exact ⟨fun r => absurd r reads_fail, nofun⟩
  · next h => rw [h]; exact ⟨fun _ => rfl, fun _ => reads_pure.mpr rfl⟩

/-! ## The types of a module -/

/-- That each type is there with the group that it is of. -/
def Scope.Whole (s : Scope) : Prop := ∀ (x : Nat) (d : Option DefType), s.defs.toList[x]? = some d → ∃ sts i st, d = some (.DEF (.REC sts) i) ∧ sts[i]? = some st

theorem functionAt_some {s : Scope} {x : Idx} {t_1s t_2s : List ValType} : s.functionAt x = some (t_1s, t_2s) ↔ ∃ sts i final? yys, s.defs.toList[x.toNat]? = some (some (.DEF (.REC sts) i)) ∧ sts[i]? = some (.SUB final? yys (.FUNC t_1s t_2s)) := by
  rw [Array.getElem?_toList]
  constructor
  · intro h
    unfold Scope.functionAt at h
    split at h
    · next sts i e =>
      split at h
      · next final? yys a b e' => cases h; exact ⟨sts, i, _, _, e, e'⟩
      · cases h
    · cases h
  · rintro ⟨sts, i, final?, yys, e, e'⟩
    unfold Scope.functionAt; simp only [e, e']

/-! ## Type uses -/

/-- spec 016 FR2: a type use without an index has "the smallest existing type index whose recursive type definition parses into a singular, final function type with the same parameters and results". -/
theorem implicit_iff {s : Scope} {t_1s t_2s : List ValType} {x : Idx} : Reads (implicit s t_1s t_2s) x ↔ s.defs.toList[x.toNat]? = some (some (alone t_1s t_2s)) ∧ ∀ i < x.toNat, ∃ d ∈ s.defs.toList[i]?, d ≠ some (alone t_1s t_2s) := by
  constructor
  · intro h
    unfold implicit at h
    split at h
    · next i hi =>
      split at h
      · next small =>
        obtain rfl := reads_pure.mp h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
        rw [Array.findIdx?_eq_some_iff_getElem] at hi
        obtain ⟨lt, e, no⟩ := hi
        refine ⟨by rw [Array.getElem?_toList, Array.getElem?_eq_getElem lt]; simpa using e, fun j hj => ?_⟩
        exact ⟨s.defs[j]'(by omega), by rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]; rfl, by simpa using no j hj⟩
      · exact absurd h reads_fail
    · exact absurd h reads_fail
  · rintro ⟨there, no⟩
    have found : s.defs.findIdx? (· == some (alone t_1s t_2s)) = some x.toNat := by
      rw [Array.findIdx?_eq_some_iff_getElem]
      rw [Array.getElem?_toList] at there
      obtain ⟨lt, e⟩ := Array.getElem?_eq_some_iff.mp there
      refine ⟨lt, by simp [e], fun j hj => ?_⟩
      obtain ⟨d, hd, ne⟩ := no j hj
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at hd
      cases hd; simpa using ne
    have small : x.toNat < 2 ^ 32 := x.isLt
    unfold implicit
    simp only [found]
    rw [ite_eq_left small]
    exact reads_pure.mpr (by simp)

/-! ## Groups have one reading -/

/-- What can stand in one group: a name and one thing, or any number of things. -/
def InGroup (G : List String → β → Prop) (inner : List String) (qs : List (β × Option Name)) : Prop :=
  (∃ id nm us b, inner = id :: us ∧ Spec.Tid id.toList nm ∧ G us b ∧ qs = [(b, some nm)]) ∨ ∃ uss bs, inner = uss.flatten ∧ uss.length = bs.length ∧ (∀ us b, (us, b) ∈ List.zip uss bs → G us b) ∧ qs = bs.map (·, none)

theorem InGroup.balanced {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) {inner : List String} {qs : List (β × Option Name)} (h : InGroup G inner qs) : Balanced inner := by
  rcases h with ⟨id, nm, us, b, rfl, hid, g, _⟩ | ⟨uss, bs, rfl, same, each, _⟩
  · exact (balanced_word (id_word hid)).append (one g).balanced
  · exact flatten_balanced (all_whole one same each)

theorem InGroup.unique {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) (noId : ∀ {t : String} {nm : Name} {b : β}, Spec.Tid t.toList nm → ¬G [t] b) (same_ : ∀ {us : List String} {b b' : β}, G us b → G us b' → b = b')
    {inner : List String} {qs qs' : List (β × Option Name)} (h : InGroup G inner qs) (h' : InGroup G inner qs') : qs = qs' := by
  have mixed {id : String} {nm : Name} {us : List String} {uss : List (List String)} {bs : List β} (hid : Spec.Tid id.toList nm) (e : id :: us = uss.flatten) (same : uss.length = bs.length) (each : ∀ us b, (us, b) ∈ List.zip uss bs → G us b) : False := by
    cases uss with
    | nil => cases e
    | cons u uss =>
      cases bs with
      | nil => cases same
      | cons b bs =>
        have g := each u b (by simp)
        obtain ⟨e', _⟩ := whole_cut (a := [id]) (x := us) (b := u) (y := uss.flatten) (.inl ⟨id, rfl, id_word hid⟩) (one g) (by simpa using e)
        exact noId hid (e' ▸ g)
  rcases h with ⟨id, nm, us, b, rfl, hid, g, rfl⟩ | ⟨uss, bs, rfl, same, each, rfl⟩ <;> rcases h' with ⟨id', nm', us', b', e, hid', g', rfl⟩ | ⟨uss', bs', e, same', each', rfl⟩
  · cases e; rw [id_unique hid hid', same_ g g']
  · exact (mixed hid e same' each').elim
  · exact (mixed hid' e.symm same each).elim
  · obtain rfl := wholes_unique (all_whole one same each) (all_whole one same' each') e
    have : bs = bs' := by
      refine List.ext_getElem (by omega) fun i hi hi' => ?_
      exact same_ (each uss[i] _ (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by simp⟩)) (each' uss[i] _ (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by simp⟩))
    rw [this]

/-- Groups are none, or a first one and others. -/
theorem grouped_cases {word : String} {G : List String → β → Prop} {us : List String} {ps : List (β × Option Name)} (h : Grouped word G us ps) :
    us = [] ∧ ps = [] ∨ ∃ inner qs us₂ ps₂, us = "(" :: word :: (inner ++ ")" :: us₂) ∧ ps = qs ++ ps₂ ∧ InGroup G inner qs ∧ Grouped word G us₂ ps₂ := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | named hid g h => exact .inr ⟨_ :: _, [_], _, _, by simp, rfl, .inl ⟨_, _, _, _, rfl, hid, g, rfl⟩, h⟩
  | plain same each h => exact .inr ⟨_, _, _, _, by simp, rfl, .inr ⟨_, _, rfl, same, each, rfl⟩, h⟩

theorem grouped_unique {word : String} {G : List String → β → Prop} (one : ∀ {us : List String} {b : β}, G us b → Whole us) (noId : ∀ {t : String} {nm : Name} {b : β}, Spec.Tid t.toList nm → ¬G [t] b) (same_ : ∀ {us : List String} {b b' : β}, G us b → G us b' → b = b')
    {us us' r r' : List String} {ps ps' : List (β × Option Name)} (h : Grouped word G us ps) (h' : Grouped word G us' ps') (e : us ++ r = us' ++ r') (no : ¬["(", word] <+: r) (no' : ¬["(", word] <+: r') : us = us' ∧ ps = ps' ∧ r = r' := by
  induction n : us.length using Nat.strongRecOn generalizing us us' ps ps' with
  | ind n ih =>
    rcases grouped_cases h with ⟨rfl, rfl⟩ | ⟨inner, qs, us₂, ps₂, rfl, rfl, i, h₂⟩ <;> rcases grouped_cases h' with ⟨rfl, rfl⟩ | ⟨inner', qs', us₂', ps₂', rfl, rfl, i', h₂'⟩
    · exact ⟨rfl, rfl, by simpa using e⟩
    · exact absurd ⟨_, e.symm⟩ no
    · exact absurd ⟨_, e⟩ no'
    · have e : inner ++ ")" :: (us₂ ++ r) = inner' ++ ")" :: (us₂' ++ r') := by simpa using e
      obtain ⟨rfl, e₂⟩ := bracket_cut (i.balanced one) (i'.balanced one) e
      obtain rfl := i.unique one noId same_ i'
      obtain ⟨rfl, rfl, rfl⟩ := ih us₂.length (by subst n; simp; omega) h₂ h₂' e₂ rfl
      exact ⟨rfl, rfl, rfl⟩

/-! ## What a type use is by its words -/

/-- A context with these locals only. -/
def withLocals (names : List (Option Name)) : IdCtxt := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := names, LABELS := [], FIELDS := [], TYPEDEFS := [] }

/-- The reader knows the names and the types of this context. -/
structure Knows (s : Scope) (I : IdCtxt) : Prop where
  types : s.types = I.TYPES
  once : Once I.TYPES
  defs : s.defs.toList = I.TYPEDEFS
  whole : s.Whole

/-- The words of a type use, with its index and the names of its parameters: an index beside which nothing is declared, one with the parameters and results of its type, or these alone. -/
inductive Used (I : IdCtxt) (s : Scope) : List String → Idx → List (Option Name) → Prop where
  | index {w : String} {x : Idx} {us vs : List String} : Spec.Tidx_ I.TYPES [w] x → Spec.Tparam_.many I us [] → Spec.Tresult_.many I vs [] → Used I s (["(", "type", w, ")"] ++ us ++ vs) x (List.replicate (((s.functionAt x).map (·.1.length)).getD 0) none)
  | both {w : String} {x : Idx} {us vs : List String} {ps : List (ValType × Option Name)} {ts : List ValType} : Spec.Tidx_ I.TYPES [w] x → Spec.Tparam_.many I us ps → Spec.Tresult_.many I vs ts → ¬(ps = [] ∧ ts = []) →
      s.functionAt x = some (ps.map (·.1), ts) → Used I s (["(", "type", w, ")"] ++ us ++ vs) x (ps.map (·.2))
  | inline {x : Idx} {us vs : List String} {ps : List (ValType × Option Name)} {ts : List ValType} : Spec.Tparam_.many I us ps → Spec.Tresult_.many I vs ts → Reads (implicit s (ps.map (·.1)) ts) x → Used I s (us ++ vs) x (ps.map (·.2))

theorem locals_ok {names : List (Option Name)} : Spec.Idctxt_ok (withLocals names) ↔ Once names := by
  rw [← once_iff]
  constructor
  · intro h; cases h with | mk _ _ _ _ _ _ _ _ h => exact h
  · intro h; exact .mk rfl rfl rfl rfl rfl rfl rfl rfl h rfl (by simp [withLocals]) rfl

theorem names_zip {ids : List (Option Name)} {ts : List ValType} (same : ids.length = ts.length) :
    ((List.zip ids ts).map fun (id?, t_1) => (t_1, id?)).map (·.1) = ts ∧ ((List.zip ids ts).map fun (id?, t_1) => (t_1, id?)).map (·.2) = ids := by
  constructor
  · rw [List.map_map, show ((·.1) ∘ fun (p : Option Name × ValType) => (p.2, p.1)) = Prod.snd from rfl, List.map_snd_zip (by omega)]
  · rw [List.map_map, show ((·.2) ∘ fun (p : Option Name × ValType) => (p.2, p.1)) = Prod.fst from rfl, List.map_fst_zip (by omega)]

theorem zip_names (ps : List (ValType × Option Name)) : (List.zip (ps.map (·.2)) (ps.map (·.1))).map (fun (id?, t_1) => (t_1, id?)) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa using ih

theorem once_none (n : Nat) : Once (List.replicate n none) := fun i j x hi _ => by rw [List.getElem?_replicate] at hi; split at hi <;> cases hi

/-- Parameters and results have one reading, and nothing of them is in front of the other. -/
theorem signature_unique {I : IdCtxt} (once : Once I.TYPES) {us us' vs vs' : List String} {ps ps' : List (ValType × Option Name)} {ts ts' : List ValType} (g : Spec.Tparam_.many I us ps) (h : Spec.Tresult_.many I vs ts)
    (g' : Spec.Tparam_.many I us' ps') (h' : Spec.Tresult_.many I vs' ts') (e : us ++ vs = us' ++ vs') : us = us' ∧ vs = vs' ∧ ps = ps' ∧ ts = ts' := by
  have noParam {vs : List String} {ts : List ValType} (h : Spec.Tresult_.many I vs ts) : ¬["(", "param"] <+: vs := by
    rintro ⟨r, rfl⟩
    rcases grouped_cases ((result_grouped once).mp h) with ⟨e, _⟩ | ⟨inner, qs, us₂, ps₂, e, _⟩ <;> simp at e
  have none_ : ¬["(", "result"] <+: ([] : List String) := by rintro ⟨_, e⟩; cases e
  obtain ⟨rfl, rfl, rfl⟩ := grouped_unique value_whole value_no_id (value_unique once) ((param_grouped once).mp g) ((param_grouped once).mp g') e (noParam h) (noParam h')
  obtain ⟨_, e, _⟩ := grouped_unique value_whole value_no_id (value_unique once) ((result_grouped once).mp h) ((result_grouped once).mp h') (r := []) (r' := []) rfl none_ none_
  have := congrArg (List.map (·.1)) e
  rw [List.map_map, List.map_map, show ((·.1) ∘ fun t : ValType => (t, (none : Option Name))) = id from rfl, List.map_id, List.map_id] at this
  exact ⟨rfl, rfl, rfl, this⟩

theorem param_nil {I : IdCtxt} (once : Once I.TYPES) {ps : List (ValType × Option Name)} (g : Spec.Tparam_.many I [] ps) : ps = [] := by
  rcases grouped_cases ((param_grouped once).mp g) with ⟨_, e⟩ | ⟨_, _, _, _, e, _⟩
  · exact e
  · cases e
theorem result_nil {I : IdCtxt} (once : Once I.TYPES) {ts : List ValType} (g : Spec.Tresult_.many I [] ts) : ts = [] := by
  rcases grouped_cases ((result_grouped once).mp g) with ⟨_, e⟩ | ⟨_, _, _, _, e, _⟩
  · simpa using e
  · cases e

/-- No parameter and no result begins as a type does. -/
theorem signature_no_type {I : IdCtxt} (once : Once I.TYPES) {us vs : List String} {ps : List (ValType × Option Name)} {ts : List ValType} (g : Spec.Tparam_.many I us ps) (h : Spec.Tresult_.many I vs ts) {r : List String} : us ++ vs ≠ "(" :: "type" :: r := by
  intro e
  rcases grouped_cases ((param_grouped once).mp g) with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
  · rcases grouped_cases ((result_grouped once).mp h) with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> simp at e
  · simp at e

/-- spec 016 FR2: what the grammar derives a type use from is one of these three. -/
theorem used_of_grammar {s : Scope} {I : IdCtxt} (k : Knows s I) {us : List String} {v : TypeIdx × IdCtxt} (g : Spec.Ttypeuse_ I us v) : ∃ names, Used I s us v.1 names ∧ v.2 = withLocals names := by
  have function {x : Idx} {sts : List SubType} {i : Nat} {final? : Option Final} {yys : List TypeUse} {t_1s t_2s : List ValType} (h : I.TYPEDEFS[x.toNat]? = some (some (.DEF (.REC sts) i))) (e : sts[i]? = some (.SUB final? yys (.FUNC t_1s t_2s))) :
      s.functionAt x = some (t_1s, t_2s) := functionAt_some.mpr ⟨_, _, _, _, by rw [k.defs]; exact h, e⟩
  have other {x : Idx} {bs bs_1 bs_2 : List String} (h : s.functionAt x = none) (g : Spec.Ttypeidx_ I bs x) (hp : Spec.Tparam_.many I bs_1 []) (hr : Spec.Tresult_.many I bs_2 []) :
      ∃ names, Used I s (["(", "type"] ++ bs ++ [")"] ++ bs_1 ++ bs_2) x names ∧ withLocals [] = withLocals names := by
    obtain ⟨g⟩ := g
    obtain ⟨w, rfl, _⟩ := index_words g
    have := Used.index (s := s) g hp hr
    rw [h] at this
    exact ⟨_, this, rfl⟩
  induction g with
  | result g hp hr h e e' =>
    subst e'
    obtain ⟨g⟩ := g
    obtain ⟨w, rfl, _⟩ := index_words g
    have := Used.index (s := s) g hp hr
    rw [function h e] at this
    exact ⟨_, this, rfl⟩
  | @result_2 x I' ids t_1s t_2s sts i final? yys bs bs_1 bs_2 g same hp hr h e e' =>
    subst e'
    obtain ⟨g⟩ := g
    obtain ⟨w, rfl, _⟩ := index_words g
    have f := function h e
    obtain ⟨z₁, z₂⟩ := names_zip same
    generalize (List.zip ids t_1s).map (fun (id?, t_1) => (t_1, id?)) = ps at hp z₁ z₂
    subst z₁ z₂
    by_cases some_ : ps = [] ∧ t_2s = []
    · obtain ⟨rfl, rfl⟩ := some_
      have := Used.index (s := s) g hp hr
      rw [f] at this
      exact ⟨_, by simpa using this, rfl⟩
    · exact ⟨_, by simpa using Used.both g hp hr some_ f, rfl⟩
  | result_3 g hp hr far =>
    refine other ?_ g hp hr
    unfold Scope.functionAt
    rw [← Array.getElem?_toList, k.defs, List.getElem?_eq_none far]
  | result_4 g hp hr h e => refine other ?_ g hp hr; unfold Scope.functionAt; rw [← Array.getElem?_toList, k.defs, h]; simp only [e]
  | result_5 g hp hr h e => refine other ?_ g hp hr; unfold Scope.functionAt; rw [← Array.getElem?_toList, k.defs, h]; simp only [e]
  | @abbrev_param ids t_1s t_2s x bs bs_1 bs_2 v same hp hr h first g _ ih =>
    obtain ⟨names, u, e⟩ := ih
    obtain ⟨g⟩ := g
    obtain ⟨w, rfl, _⟩ := index_words g
    obtain ⟨z₁, z₂⟩ := names_zip same
    generalize (List.zip ids t_1s).map (fun (id?, t_1) => (t_1, id?)) = ps at hp z₁ z₂
    subst z₁ z₂
    have found : Reads (implicit s (ps.map (·.1)) t_2s) x := implicit_iff.mpr (by rw [k.defs]; exact ⟨h, first⟩)
    have f : s.functionAt x = some (ps.map (·.1), t_2s) := functionAt_some.mpr ⟨_, _, _, _, by rw [k.defs]; exact h, rfl⟩
    refine ⟨names, ?_, e⟩
    generalize ew : ["(", "type"] ++ [w] ++ [")"] ++ bs ++ bs_1 = all at u
    generalize hx : v.1 = x' at u
    cases u with
    | @index w' _ us vs g' hp' hr' =>
      obtain ⟨rfl, ew'⟩ : w = w' ∧ bs ++ bs_1 = us ++ vs := by simpa using ew
      obtain rfl := index_unique k.once g g'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := signature_unique k.once hp hr hp' hr' ew'
      rw [f]
      exact Used.inline hp hr found
    | @both w' _ us vs ps' ts' g' hp' hr' some_ f' =>
      obtain ⟨rfl, ew'⟩ : w = w' ∧ bs ++ bs_1 = us ++ vs := by simpa using ew
      obtain rfl := index_unique k.once g g'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := signature_unique k.once hp hr hp' hr' ew'
      exact .inline hp hr found
    | inline hp' hr' _ => exact absurd ew.symm (signature_no_type k.once hp' hr')

/-! ## Every number is written somehow -/

/-- The decimal digits of a number. -/
theorem digits_of (n : Nat) : ∃ cs, Spec.Tnum cs n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have digit {d : Nat} (h : d < 10) : ∃ c, Spec.Tdigit [c] d := by
      refine ⟨Char.ofNat (0x30 + d), digit_iff.mpr ⟨_, rfl, ?_⟩⟩
      match d, h with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
    by_cases small : n < 10
    · obtain ⟨c, g⟩ := digit small; exact ⟨_, .digit g⟩
    · obtain ⟨cs, g⟩ := ih (n / 10) (by omega)
      obtain ⟨c, g'⟩ := digit (Nat.mod_lt n (by decide))
      have := Spec.Tnum.digit_2 (k := 0) g (by decide) g'
      rw [show 10 * (n / 10) + n % 10 = n by omega] at this
      exact ⟨_, this⟩

/-- spec 016 FR2: each number of a type has a token that stands for it, and so has each index. -/
theorem number_written {N : Nat} (c : uN N) : ∃ w : String, w ≠ "" ∧ Spec.TuN N w.toList c := by
  obtain ⟨cs, g⟩ := digits_of c.toNat
  have g : Spec.TuN N cs c := uN_iff.mpr (nat_iff.mpr (.inl g))
  refine ⟨String.ofList cs, ?_, by simpa using g⟩
  intro e
  have e : cs = [] := by have := congrArg String.toList e; simpa using this
  obtain ⟨_, _, e', _⟩ := uN_head g
  rw [e] at e'; cases e'

theorem index_written (names : List (Option Name)) (x : Idx) : ∃ w, Spec.Tidx_ names [w] x := by
  obtain ⟨w, some_, g⟩ := number_written x
  exact ⟨w, .u32 (.token some_ (.mk g))⟩

/-- spec 016 FR2: each of the three forms of a type use has a derivation. -/
theorem grammar_of_used {s : Scope} {I : IdCtxt} (k : Knows s I) {us : List String} {x : Idx} {names : List (Option Name)} (u : Used I s us x names) : Spec.Ttypeuse_ I us (x, withLocals names) := by
  have both {w : String} {x : Idx} {us vs : List String} {ps : List (ValType × Option Name)} {ts : List ValType} (g : Spec.Tidx_ I.TYPES [w] x) (hp : Spec.Tparam_.many I us ps) (hr : Spec.Tresult_.many I vs ts)
      (f : s.functionAt x = some (ps.map (·.1), ts)) : Spec.Ttypeuse_ I (["(", "type", w, ")"] ++ us ++ vs) (x, withLocals (ps.map (·.2))) := by
    obtain ⟨sts, i, final?, yys, h, e⟩ := functionAt_some.mp f
    rw [k.defs] at h
    have := Spec.Ttypeuse_.result_2 (I := I) (I' := withLocals (ps.map (·.2))) (id?s := ps.map (·.2)) (t_1s := ps.map (·.1)) (.mk g) (by simp) (by rw [zip_names]; exact hp) hr h e rfl
    simpa using this
  cases u with
  | @index w x us vs g hp hr =>
    cases f : s.functionAt x with
    | some p =>
      obtain ⟨t_1s, t_2s⟩ := p
      obtain ⟨sts, i, final?, yys, h, e⟩ := functionAt_some.mp f
      rw [k.defs] at h
      have := Spec.Ttypeuse_.result (I := I) (.mk g) hp hr h e rfl
      simpa [withLocals] using this
    | none =>
      -- A type that is there is a structure or an array, for none of a module is open.
      cases h : s.defs.toList[x.toNat]? with
      | none =>
        have := Spec.Ttypeuse_.result_3 (I := I) (.mk g) hp hr (by rw [← k.defs]; exact List.getElem?_eq_none_iff.mp h)
        simpa [withLocals] using this
      | some d =>
        obtain ⟨sts, i, ⟨final?, yys, ct⟩, rfl, e⟩ := k.whole _ _ h
        have h' := h
        rw [k.defs] at h'
        cases ct with
        | STRUCT fts => simpa [withLocals] using Spec.Ttypeuse_.result_4 (I := I) (.mk g) hp hr h' e
        | ARRAY ft => simpa [withLocals] using Spec.Ttypeuse_.result_5 (I := I) (.mk g) hp hr h' e
        | FUNC t_1s t_2s => rw [functionAt_some.mpr ⟨_, _, _, _, h, e⟩] at f; cases f
  | both g hp hr _ f => exact both g hp hr f
  | @inline x us vs ps ts hp hr found =>
    obtain ⟨there, first⟩ := implicit_iff.mp found
    have f := functionAt_some.mpr ⟨_, _, _, _, there, rfl⟩
    obtain ⟨w, g⟩ := index_written I.TYPES x
    rw [k.defs] at there first
    have := Spec.Ttypeuse_.abbrev_param (I := I) (id?s := ps.map (·.2)) (bs_2 := [w]) (by simp) (by rw [zip_names]; exact hp) hr there first (.mk g) (by simpa using both g hp hr f)
    simpa using this

/-- spec 016 FR2: the grammar derives a type use exactly where its words have one of these three forms. -/
theorem typeuse_words {s : Scope} {I : IdCtxt} (k : Knows s I) {us : List String} {x : Idx} {I' : IdCtxt} : Spec.Ttypeuse_ I us (x, I') ↔ ∃ names, Used I s us x names ∧ I' = withLocals names :=
  ⟨fun g => used_of_grammar k g, by rintro ⟨names, u, rfl⟩; exact grammar_of_used k u⟩

/-! ## The reader of type uses -/

theorem typeuse_eq {s : Scope} {ns : List Node} : typeuse s ns = match group? "type" ns with
    | some (inside, rest) => index "type" s.types inside >>= fun p => done p.2 >>= fun _ => signature s rest >>= fun q =>
      if q.1.isEmpty ∧ q.2.1.isEmpty then pure (p.1, List.replicate (((s.functionAt p.1).map (·.1.length)).getD 0) none, q.2.2)
      else if s.defs.size ≤ p.1.toNat then fail (.unknown "type" (toString p.1.toNat)) ((ns.head?.map Node.source).getD [])
      else if s.functionAt p.1 = some (q.1.map (·.1), q.2.1) then pure (p.1, q.1.map (·.2), q.2.2) else fail .inlineType ((ns.head?.map Node.source).getD [])
    | none => signature s ns >>= fun q => implicit s (q.1.map (·.1)) q.2.1 >>= fun x => pure (x, q.1.map (·.2), q.2.2) := rfl

theorem group_none {word : String} {ns : List Node} (ok : OkAll ns) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : group? word ns = none ↔ ¬["(", word] <+: wordsOf ns := by
  constructor
  · rintro h ⟨r, e⟩
    cases ns with
    | nil => cases e
    | cons n ns =>
      cases n with
      | atom t => have : "(" = t.text := by have := congrArg List.head? e; simpa [wordsOf, Node.words] using this
                  exact ok.1.2.1 this.symm
      | list source inside =>
        have e : word :: r = wordsOf inside ++ (")" :: wordsOf ns) := by simpa [wordsOf, Node.words] using e
        cases inside with
        | nil => have : word = ")" := (List.cons.inj e).1
                 subst this; exact absurd letter (by decide)
        | cons m inside =>
          cases m with
          | atom t =>
            have : word = t.text := by have := congrArg List.head? e; simpa [wordsOf, Node.words] using this
            simp [group?, this] at h
          | list source' ms => have : word = "(" := by have := congrArg List.head? e; simpa [wordsOf, Node.words] using this
                               subst this; exact absurd letter (by decide)
  · intro h
    cases e : group? word ns with
    | none => rfl
    | some p =>
      obtain ⟨n, rfl, words, _⟩ := group_some e
      exact absurd ⟨wordsOf p.1 ++ ")" :: wordsOf p.2, by simp [wordsOf, words]⟩ h

/-- spec 016 FR2: a type use is read exactly as the grammar has it, up to where no parameter and no result follows. -/
theorem typeuse_spec {s : Scope} {I : IdCtxt} (k : Knows s I) {ns rest : List Node} (ok : OkAll ns) {x : Idx} {names : List (Option Name)} :
    Reads (typeuse s ns) (x, names, rest) ↔ ∃ ms, ns = ms ++ rest ∧ Spec.Ttypeuse_ I (wordsOf ms) (x, withLocals names) ∧ group? "param" rest = none ∧ group? "result" rest = none ∧ (ms = [] → group? "type" rest = none) := by
  have once' : Once s.types := k.types ▸ k.once
  rw [typeuse_eq]
  constructor
  · intro h
    split at h
    · next inside rest₀ found =>
      obtain ⟨n, rfl, words, ok'⟩ := group_some found
      obtain ⟨oki, okr⟩ := ok' ok
      obtain ⟨⟨x', r⟩, h₁, ha⟩ := reads_bind.mp h
      obtain ⟨_, h₂, hb⟩ := reads_bind.mp ha
      obtain rfl : r = [] := reads_done.mp h₂
      obtain ⟨t, rfl, g⟩ := (index_iff oki once').mp h₁
      rw [k.types] at g
      obtain ⟨⟨ps, ts, r⟩, h₃, hc⟩ := reads_bind.mp hb
      clear h ha hb
      replace h := hc
      obtain ⟨ms, ms', rfl, hp, hr, no, no'⟩ := (signature_iff k.types k.once okr).mp h₃
      have words : wordsOf (n :: (ms ++ ms')) = ["(", "type", t.text, ")"] ++ wordsOf ms ++ wordsOf ms' := by simp [wordsOf, words, wordsOf_append, Node.words]
      split at h
      · next none_ =>
        obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ _ = names ∧ r = rest := by simpa using reads_pure.mp h
        refine ⟨n :: (ms ++ ms'), by simp, ?_, no, no', nofun⟩
        obtain ⟨rfl, rfl⟩ : ps = [] ∧ ts = [] := by simpa using none_
        rw [words]
        exact grammar_of_used k (.index g hp hr)
      · next some_ =>
        split at h
        · exact absurd h reads_fail
        · split at h
          · next f =>
            obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ _ = names ∧ r = rest := by simpa using reads_pure.mp h
            refine ⟨n :: (ms ++ ms'), by simp, ?_, no, no', nofun⟩
            rw [words]
            exact grammar_of_used k (.both g hp hr (fun e => some_ (by simp [e.1, e.2])) f)
          · exact absurd h reads_fail
    · next noType =>
      obtain ⟨⟨ps, ts, r⟩, h₃, h⟩ := reads_bind.mp h
      obtain ⟨x', h₅, h⟩ := reads_bind.mp h
      obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ ps.map (·.2) = names ∧ r = rest := by simpa using reads_pure.mp h
      obtain ⟨ms, ms', rfl, hp, hr, no, no'⟩ := (signature_iff k.types k.once ok).mp h₃
      refine ⟨ms ++ ms', rfl, ?_, no, no', fun e => by rw [e] at noType; exact noType⟩
      rw [wordsOf_append]
      exact grammar_of_used k (.inline hp hr h₅)
  · rintro ⟨ms, rfl, g, no, no', noType⟩
    obtain ⟨names', u, e⟩ := used_of_grammar k g
    obtain rfl : names = names' := by have := congrArg IdCtxt.LOCALS e; simpa [withLocals] using this
    obtain ⟨okm, okr⟩ := okAll_append.mp ok
    -- `(type x)`, which is one node.
    have typed {ms rest : List Node} {w : String} {x : Idx} (ok : OkAll ms) (e : wordsOf ms = ["(", "type", w, ")"]) (g : Spec.Tidx_ I.TYPES [w] x) :
        ∃ inside, group? "type" (ms ++ rest) = some (inside, rest) ∧ Reads (index "type" s.types inside) (x, []) := by
      obtain ⟨_, ew, hw⟩ := index_words g
      obtain rfl := (List.cons.inj ew).1
      obtain ⟨inside, found, ei, oki⟩ := group_found (word := "type") (rest := rest) ok (by decide) (balanced_word hw) e
      obtain ⟨t, rfl, rfl, _⟩ := atom_of oki ei
      exact ⟨_, found, (index_iff oki once').mpr ⟨t, rfl, by rw [k.types]; exact g⟩⟩
    -- It and the groups behind it.
    have begins {w : String} {x : Idx} {us vs : List String} {ps : List (ValType × Option Name)} {ts : List ValType} (ew : wordsOf ms = ["(", "type", w, ")"] ++ us ++ vs) (gx : Spec.Tidx_ I.TYPES [w] x)
        (hp : Spec.Tparam_.many I us ps) (hr : Spec.Tresult_.many I vs ts) : ∃ inside rest₀, group? "type" (ms ++ rest) = some (inside, rest₀) ∧ Reads (index "type" s.types inside) (x, []) ∧ Reads (signature s rest₀) (ps, ts, rest) := by
      have bal : Balanced ["(", "type", w, ")"] := by
        obtain ⟨_, ew, hw⟩ := index_words gx
        obtain rfl := (List.cons.inj ew).1
        have := balanced_group ((balanced_word (t := "type") (by decide)).append (balanced_word hw)); simpa using this
      obtain ⟨m₀, m₁, rfl, e₀, e₁⟩ := nodes_cut okm bal (by rw [List.append_assoc] at ew; exact ew)
      obtain ⟨ok₀, ok₁⟩ := okAll_append.mp okm
      obtain ⟨a, b, rfl, rfl, rfl⟩ := nodes_cut ok₁ (param_balanced k.once hp) e₁
      obtain ⟨inside, found, h₁⟩ := typed (rest := a ++ b ++ rest) ok₀ e₀ gx
      exact ⟨inside, a ++ b ++ rest, by rw [List.append_assoc]; exact found, h₁, (signature_iff k.types k.once (okAll_append.mpr ⟨ok₁, okr⟩)).mpr ⟨a, b, rfl, hp, hr, no, no'⟩⟩
    replace u : Used I s (wordsOf ms) x names := u
    clear g e
    generalize ew : wordsOf ms = us at u
    cases u with
    | @index w _ us vs g hp hr =>
      obtain ⟨inside, rest₀, found, h₁, h₂⟩ := begins ew g hp hr
      rw [found]
      refine reads_bind.mpr ⟨_, h₁, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_bind.mpr ⟨_, h₂, ?_⟩⟩⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact reads_pure.mpr rfl
    | @both w _ us vs ps ts g hp hr some_ f =>
      obtain ⟨inside, rest₀, found, h₁, h₂⟩ := begins ew g hp hr
      rw [found]
      refine reads_bind.mpr ⟨_, h₁, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_bind.mpr ⟨_, h₂, ?_⟩⟩⟩
      have there : ¬s.defs.size ≤ x.toNat := by
        obtain ⟨_, _, _, _, h, _⟩ := functionAt_some.mp f
        have := (List.getElem?_eq_some_iff.mp h).1
        rw [Array.length_toList] at this; omega
      rw [ite_eq_right (fun e => some_ (by simpa using e)), ite_eq_right there, ite_eq_left f]
      exact reads_pure.mpr rfl
    | @inline _ us vs ps ts hp hr found =>
      have none_ : group? "type" (ms ++ rest) = none := by
        cases h : group? "type" (ms ++ rest) with
        | none => rfl
        | some p =>
          cases ms with
          | nil => rw [List.nil_append, noType rfl] at h; cases h
          | cons m ms =>
            obtain ⟨n, e, words, _⟩ := group_some h
            obtain rfl : m = n := (List.cons.inj e).1
            exact absurd (show us ++ vs = "(" :: "type" :: (wordsOf p.1 ++ [")"] ++ wordsOf ms) by rw [← ew]; simp [wordsOf, words]) (signature_no_type k.once hp hr)
      rw [none_]
      obtain ⟨a, b, rfl, rfl, rfl⟩ := nodes_cut okm (param_balanced k.once hp) ew
      exact reads_bind.mpr ⟨(ps, ts, rest), (signature_iff k.types k.once ok).mpr ⟨a, b, rfl, hp, hr, no, no'⟩, reads_bind.mpr ⟨x, found, reads_pure.mpr rfl⟩⟩

end Wasm.Text
