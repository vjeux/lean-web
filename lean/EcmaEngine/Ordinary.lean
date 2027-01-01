import Ecma.InvariantsCorrect
import EcmaEngine.Calls

/-!
# Ordinary objects keep the invariants of the essential internal methods (§6.1.7.3, §10.1)

An object whose essential internal methods are those of ordinary objects tells the truth (`Ecma.Invariants.Truth`): what its calls return is in the store, and what the invariants fix of it stays there.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Invariants EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' : M.Store}

/-! ## Keys and values as the rules compare them -/

/-- Two property keys are the same when the model says so. -/
instance : BEq (Key M.toSorts) := ⟨M.keyIs⟩

instance : LawfulBEq (Key M.toSorts) where
  eq_of_beq h := key_eq h
  rfl {k} := key_refl k

/-- Two values are the same by SameValue (§7.2.9). -/
instance : BEq (LanguageValue M.toSorts) := ⟨fun v w => compared .value v.val w.val⟩

instance : EquivBEq (LanguageValue M.toSorts) where
  symm h := Same.symm h
  trans h h' := Same.trans h h'
  rfl := Same.refl _

/-! ## Ordinary objects -/

/-- An object whose essential internal methods are those of ordinary objects (§10.1), which its slots don't replace. Only its [[SetPrototypeOf]] can be that of an immutable prototype exotic object
(§10.4.7), which `Object.prototype` is. -/
structure IsOrdinary (σ : M.Store) (o : Ref) : Prop where
  object : IsObject σ o
  methods : ∀ m ∈ [n%"GetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"GetOwnProperty", n%"DefineOwnProperty", n%"HasProperty", n%"Get", n%"Set", n%"Delete", n%"OwnPropertyKeys"],
    M.field σ o m = .absent
  setPrototype : M.field σ o n%"SetPrototypeOf" = .absent ∨ M.field σ o n%"SetPrototypeOf" = .alg n%"immutable prototype exotic object.[[SetPrototypeOf]]"
  /-- "Every ordinary object has … a corresponding internal slot named [[Extensible]]" (§10.1), which is a Boolean. -/
  extensible : ∃ b, M.field σ o n%"Extensible" = .bool b

theorem IsOrdinary.plain {o : Ref} (h : IsOrdinary σ o) : IsPlain σ o := ⟨h.methods _ (by decide), h.methods _ (by decide), h.extensible⟩

/-- An ordinary object stays one, whatever runs. -/
theorem IsOrdinary.stays {o : Ref} (h : IsOrdinary σ o) (hs : Stays σ σ') : IsOrdinary σ' o where
  object := hs.object h.object
  methods m hm := by
    have hg : isGuarded m = true ∧ m ≠ n%"Extensible" ∧ m ≠ n%"Prototype" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
    exact (hs.method o m h.object hg.1 hg.2.1 hg.2.2).trans (h.methods m hm)
  setPrototype := by rw [hs.method o n%"SetPrototypeOf" h.object (by decide) (by decide) (by decide)]; exact h.setPrototype
  extensible := (hs.plain h.object h.plain).slot

/-- What [[GetPrototypeOf]] returns, and [[SetPrototypeOf]] gets: an object, or `none` for *null*. -/
def prototypeOf (v : Value M) : Option (LanguageValue M.toSorts) :=
  match v with
  | .null => none
  | v => if h : v.isLanguageValue = true then some ⟨v, h⟩ else none

/-- So two of them are the same when the values are. -/
theorem prototypeOf_same {v w : Value M} (h : Same v w) : (prototypeOf v == prototypeOf w) = true := by
  rcases same_cases h with rfl | ⟨x, y, rfl, rfl, _⟩ | ⟨x, y, rfl, rfl, _⟩
  · exact option_refl _
  · exact h
  · exact h

/-- A property as [[GetOwnProperty]] describes it. -/
def described : Property M.toSorts → Described (LanguageValue M.toSorts)
  | .data v w e c => .data v w e c
  | .accessor g s e c => .accessor g s e c

theorem described_fixed {p : Property M.toSorts} : (described p).configurable = !isFixed p := by cases p <;> (unfold described isFixed Described.configurable; simp)

theorem described_still {p p' : Property M.toSorts} (h : IsStill p p') : Becomes (described p) (described p') := by
  cases p <;> cases p' <;> first | exact h.elim | skip
  · exact ⟨h.1, h.2.1, fun hw => h.2.2 hw⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- What is so of an ordinary object in the stores of a run. -/
def truth (M : Model) (o : Ref) : Truth { σ : M.Store // IsOrdinary σ o ∧ (M.propKeys σ o).Nodup } (Key M.toSorts) (LanguageValue M.toSorts) where
  later σ σ' := Stays σ.1 σ'.1
  trans := .trans
  closed σ := IsClosed σ.1 o
  prototype σ := prototypeOf (inner (M.field σ.1 o n%"Prototype"))
  own σ k := (M.prop σ.1 o k).map described
  closed_later {σ _} h hc := h.closed o σ.2.1.object hc
  prototype_later {σ _} h hc := by rw [h.prototype o σ.2.1.object hc]; exact option_refl _
  absent_later {σ _ k} h hc hn := by
    have hn : M.prop σ.1 o k = none := Option.map_eq_none_iff.1 hn
    rw [h.absent o k σ.2.1.object σ.2.1.plain hc hn]; rfl
  fixed_later {σ _ k d} h hd hf := by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hd
    rw [described_fixed, Bool.not_eq_false'] at hf
    obtain ⟨p', hp', hs⟩ := h.fixed o k p σ.2.1.object σ.2.1.plain hp hf
    exact ⟨described p', by rw [hp']; rfl, described_still hs⟩

/-! ## Calls as observations -/

/-- The field of a Record as a language value, if it has the field. -/
def given (σ : M.Store) (d : Ref) (f : Name) : Option (LanguageValue M.toSorts) := let v := M.field σ d f; if h : v.isLanguageValue = true then some ⟨v, h⟩ else none

/-- The field of a Record as a truth value, if it has the field. -/
def givenFlag (σ : M.Store) (d : Ref) (f : Name) : Option Bool := match M.field σ d f with | .bool b => some b | _ => none

/-- A Property Descriptor as [[DefineOwnProperty]] gets it. -/
def askedFor (σ : M.Store) (d : Ref) : Desc (LanguageValue M.toSorts) where
  value := given σ d n%"Value"
  writable := givenFlag σ d n%"Writable"
  get := given σ d n%"Get"
  set := given σ d n%"Set"
  enumerable := givenFlag σ d n%"Enumerable"
  configurable := givenFlag σ d n%"Configurable"

/-- What a description of a property says of it, when its fields are those of one kind. -/
def toldOf (σ : M.Store) (c : Ref) : Option (Described (LanguageValue M.toSorts)) :=
  match M.field σ c n%"Enumerable", M.field σ c n%"Configurable" with
  | .bool e, .bool f => match given σ c n%"Value", M.field σ c n%"Writable" with
    | some v, .bool w => some (.data v w e f)
    | _, _ => match given σ c n%"Get", given σ c n%"Set" with
      | some g, some s => some (.accessor g s e f)
      | _, _ => none
  | _, _ => none

/-- A call of an essential internal method of the object `o` that returned normally, as an observation of the object (`Ecma.Invariants.Observation`): which method, with what, and what it returned. `σ` is the store
in which the call began, and `σ'` that in which it ended. -/
inductive Observes (o : Ref) (σ σ' : M.Store) : (m : Name) → (args : List (Value M)) → (v : Value M) → Observation (Key M.toSorts) (LanguageValue M.toSorts) → Prop where
  | getPrototypeOf {v} : Observes o σ σ' n%"GetPrototypeOf" [] v (.getPrototypeOf (prototypeOf v))
  | setPrototypeOf {w r} : Observes o σ σ' n%"SetPrototypeOf" [w] (.bool r) (.setPrototypeOf (prototypeOf w) r)
  | isExtensible {r} : Observes o σ σ' n%"IsExtensible" [] (.bool r) (.isExtensible r)
  | preventExtensions {r} : Observes o σ σ' n%"PreventExtensions" [] (.bool r) (.preventExtensions r)
  | noProperty {k : Key M.toSorts} : Observes o σ σ' n%"GetOwnProperty" [k.val] .undefined (.getOwnProperty k none)
  | property {k : Key M.toSorts} {c d} (h : toldOf σ' c = some d) : Observes o σ σ' n%"GetOwnProperty" [k.val] (.record c) (.getOwnProperty k (some d))
  | defineOwnProperty {k : Key M.toSorts} {d r} : Observes o σ σ' n%"DefineOwnProperty" [k.val, .record d] (.bool r) (.defineOwnProperty k (askedFor σ d) r)
  | hasProperty {k : Key M.toSorts} {r} : Observes o σ σ' n%"HasProperty" [k.val] (.bool r) (.hasProperty k r)
  | get {k : Key M.toSorts} {receiver} {v : LanguageValue M.toSorts} : Observes o σ σ' n%"Get" [k.val, receiver] v.val (.get k v)
  | set {k : Key M.toSorts} {receiver} {w : LanguageValue M.toSorts} {r} : Observes o σ σ' n%"Set" [k.val, w.val, receiver] (.bool r) (.set k w r)
  | delete {k : Key M.toSorts} {r} : Observes o σ σ' n%"Delete" [k.val] (.bool r) (.delete k r)
  | ownPropertyKeys {l} {ks : List (Key M.toSorts)} (h : M.elems σ' l = ks.map Key.val) : Observes o σ σ' n%"OwnPropertyKeys" [] (.list l) (.ownPropertyKeys ks)


/-- The value of a normal completion, which a call of an internal method returns. -/
abbrev normal (v : Value M) : Value M := .completion n%"normal" v (.enum n%"empty")

/-! ## What the store says, in the words of the rules -/

theorem closed_bool {o : Ref} {b : Bool} (h : M.field σ o n%"Extensible" = .bool b) : IsClosed σ o ↔ b = false := by
  unfold IsClosed; rw [h]; exact ⟨fun e => by injection e, fun e => by rw [e]⟩

/-- What is given is what the field has. -/
theorem given_ok {d : Ref} {f : Name} {v : LanguageValue M.toSorts} (h : given σ d f = some v) : M.field σ d f = v.val := by
  unfold given at h
  simp only at h
  split at h
  · cases h; rfl
  · cases h

theorem givenFlag_ok {d : Ref} {f : Name} {b : Bool} (h : givenFlag σ d f = some b) : M.field σ d f = .bool b := by
  unfold givenFlag at h
  split at h
  · next he => cases h; exact he
  · cases h

theorem given_eq {d : Ref} {f : Name} {v : LanguageValue M.toSorts} (h : M.field σ d f = v.val) : given σ d f = some v := by
  unfold given; simp only [h, v.isLanguageValue, dite_true]

theorem given_none {d : Ref} {f : Name} (h : M.field σ d f = .absent) : given σ d f = none := by
  unfold given; simp only [h]; rfl

/-- What [[GetOwnProperty]] makes of a property is what the property is. -/
theorem toldOf_eq {c : Ref} {p : Property M.toSorts} (h : Describes σ c p) : toldOf σ c = some (described p) := by
  cases p with
  | data v w e f =>
    unfold toldOf
    rw [show M.field σ c n%"Enumerable" = .bool e from h.at n%"Enumerable", show M.field σ c n%"Configurable" = .bool f from h.at n%"Configurable", show M.field σ c n%"Writable" = .bool w from h.at n%"Writable",
      given_eq (show M.field σ c n%"Value" = v.val from h.at n%"Value")]
    rfl
  | accessor g s e f =>
    unfold toldOf
    rw [show M.field σ c n%"Enumerable" = .bool e from h.at n%"Enumerable", show M.field σ c n%"Configurable" = .bool f from h.at n%"Configurable",
      given_none (show M.field σ c n%"Value" = .absent from h.at n%"Value"), given_eq (show M.field σ c n%"Get" = g.val from h.at n%"Get"), given_eq (show M.field σ c n%"Set" = s.val from h.at n%"Set")]
    rfl

theorem all_given {d : Ref} {f : Name} {q : LanguageValue M.toSorts → Bool} (h : ∀ v, M.field σ d f = v.val → q v = true) : (given σ d f).all q = true := by
  cases hg : given σ d f with
  | none => rfl
  | some v => exact h v (given_ok hg)

theorem all_flags {d : Ref} {f : Name} {q : Bool → Bool} (h : ∀ b, M.field σ d f = .bool b → q b = true) : (givenFlag σ d f).all q = true := by
  cases hg : givenFlag σ d f with
  | none => rfl
  | some b => exact h b (givenFlag_ok hg)

/-- A descriptor that asks for nothing else of a property that is fixed says the same as the property. -/
theorem obeys_allows {d : Ref} {p : Property M.toSorts} (h : Obeys σ d p) (hf : isFixed p = true) : Allows (fun _ => false) (askedFor σ d) (described p) := by
  have off' {f : Name} (ha : ¬Has σ d f) : (given σ d f).isNone = true := by rw [given_none (Classical.not_not.1 ha)]; rfl
  have offFlag {f : Name} (ha : ¬Has σ d f) : (givenFlag σ d f).isNone = true := by unfold givenFlag; rw [Classical.not_not.1 ha]; rfl
  have whole (w : Option (LanguageValue M.toSorts)) : w.filter (fun _ => !false) = w := by cases w <;> rfl
  have flag {f : Name} {b : Bool} (ha : M.field σ d f = .absent ∨ some (M.field σ d f) = some (.bool b)) : (givenFlag σ d f).all (· == b) = true := all_flags fun c hc => by
    rcases ha with ha | ha
    · rw [ha] at hc; cases hc
    · rw [hc] at ha; injection ha with ha; injection ha with ha; rw [ha]; exact beq_self_eq_true b
  have value {f : Name} {v : LanguageValue M.toSorts} (ha : M.field σ d f = .absent ∨ Same (M.field σ d f) v.val) : (given σ d f).all (· == v) = true := all_given fun u hu => by
    rcases ha with ha | ha
    · exact absurd (hu.symm.trans ha) (value_there u)
    · rw [hu] at ha; exact ha
  have configurable : (givenFlag σ d n%"Configurable").all (· == false) = true := all_flags fun c hc => by
    cases c with
    | false => rfl
    | true => exact absurd hc h.configurable
  cases p with
  | data v w e f =>
    obtain rfl : f = false := by simpa [isFixed] using hf
    cases w with
    | true => exact trivial
    | false =>
      obtain ⟨hn, hw⟩ := h.rest
      obtain ⟨hw, hv⟩ := hw rfl
      have hw : (givenFlag σ d n%"Writable").all (· == false) = true := all_flags fun c hc => by
        cases c with
        | false => rfl
        | true => exact absurd hc hw
      show Desc.isSame _ _ = true
      simp only [Desc.isSame, askedFor, whole, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨value hv, hw⟩, off' fun hg => hn (.inl hg)⟩, off' fun hg => hn (.inr hg)⟩, flag h.enumerable⟩, configurable⟩
  | accessor g s e f =>
    obtain rfl : f = false := by simpa [isFixed] using hf
    obtain ⟨hn, hg, hs⟩ := h.rest
    show Desc.isSame _ _ = true
    simp only [Desc.isSame, askedFor, whole, described, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨off' fun hg => hn (.inl hg), offFlag fun hg => hn (.inr hg)⟩, value hg⟩, value hs⟩, flag h.enumerable⟩, configurable⟩

/-! ## What a call returns is so -/

/-- The algorithm that an essential internal method of an ordinary object is. -/
noncomputable def algorithmOf (σ : M.Store) (o : Ref) (m : Name) : Option AlgId :=
  match M.field σ o m with
  | .alg g => some g
  | _ => (Es2026.objects.find? n%"ordinary object").bind (find? m)

theorem owned_own {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} {σ : { σ : M.Store // IsOrdinary σ o ∧ (M.propKeys σ o).Nodup }} (hp : M.prop σ.1 o k = some p) : (truth M o).own σ k = some (described p) := by
  show (M.prop σ.1 o k).map described = _; rw [hp]; rfl

theorem own_owned {o : Ref} {k : Key M.toSorts} {d : Described (LanguageValue M.toSorts)} {σ : { σ : M.Store // IsOrdinary σ o ∧ (M.propKeys σ o).Nodup }} (h : (truth M o).own σ k = some d) :
    ∃ p, M.prop σ.1 o k = some p ∧ d = described p := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨p, hp, rfl⟩

theorem fixed_described {p : Property M.toSorts} (h : (described p).configurable = false) : isFixed p = true := by rw [described_fixed] at h; simpa using h

/-- The keys are the same when their values are. -/
theorem perm_keys {ks ks' : List (Key M.toSorts)} (h : (ks.map Key.val).Perm (ks'.map Key.val)) : ks.Perm ks' := by
  have h := h.filterMap Val.key?
  have back : ∀ ks : List (Key M.toSorts), (ks.map Key.val).filterMap Val.key? = ks := fun ks => by
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons, List.filterMap_cons, key_key, ih]
  rwa [back, back] at h

/-- A call of an internal method of an ordinary object that returned normally tells the truth about it, with the stores in which it began and ended. -/
theorem tells {o : Ref} {b e : { σ : M.Store // IsOrdinary σ o ∧ (M.propKeys σ o).Nodup }} {m : Name} {g : AlgId} {args : List (Value M)} {v : Value M} {obs : Observation (Key M.toSorts) (LanguageValue M.toSorts)}
    (hg : algorithmOf b.1 o m = some g) (h : says g (.obj o :: args) b.1 (normal v) e.1) (hobs : Observes o b.1 e.1 m args v obs) : (truth M o).Tells .undefined (fun _ _ => false) b e obs := by
  have hb := b.2.1
  have plain {m : Name} (hm : m ∈ [n%"GetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"GetOwnProperty", n%"DefineOwnProperty", n%"HasProperty", n%"Get", n%"Set", n%"Delete", n%"OwnPropertyKeys"])
      (hg : algorithmOf b.1 o m = some g) : (Es2026.objects.find? n%"ordinary object").bind (find? m) = some g := by
    unfold algorithmOf at hg; rw [hb.methods m hm] at hg; exact hg
  obtain ⟨x, hx⟩ := hb.extensible
  cases hobs with
  | getPrototypeOf =>
    cases plain (by decide) hg
    obtain ⟨hs, hv⟩ : showsPrototype [.obj o] b.1 v e.1 := h _ _ rfl
    intro _
    show (prototypeOf (inner (M.field e.1 o n%"Prototype")) == prototypeOf v) = true
    rw [hv o rfl, hs]; exact option_refl _
  | @setPrototypeOf w r =>
    intro hr hc
    subst hr
    have same : Same w (inner (M.field b.1 o n%"Prototype")) := by
      rcases hb.setPrototype with hm | hm
      · have hg : (Es2026.objects.find? n%"ordinary object").bind (find? n%"SetPrototypeOf") = some g := by unfold algorithmOf at hg; rw [hm] at hg; exact hg
        cases hg
        have := (show setsPrototype [.obj o, w] b.1 (.bool true) e.1 from h _ _ rfl).2 o w rfl rfl hc
        cases hp : M.field b.1 o n%"Prototype" with
        | completion t u x =>
          -- a Completion Record is the same as nothing
          rw [hp] at this
          rcases same_cases this with rfl | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> first | cases h | exact nomatch (show false = true from this)
        | _ => rw [hp] at this; exact this
      · have hg : some n%"immutable prototype exotic object.[[SetPrototypeOf]]" = some g := by unfold algorithmOf at hg; rw [hm] at hg; exact hg
        cases hg
        exact ((show keepsPrototype [.obj o, w] b.1 (.bool true) e.1 from h _ _ rfl) o w rfl (hb.methods _ (by decide))).2 rfl
    exact prototypeOf_same same.symm
  | @isExtensible r =>
    cases plain (by decide) hg
    obtain ⟨hs, hv⟩ := h _ _ rfl
    have hr : r = x := by have := hv o x rfl hx; injection this
    subst hr
    have hs : e.1 = b.1 := hs
    refine ⟨fun hr => ?_, fun hr hc => ?_⟩
    · show IsClosed e.1 o
      rw [hs]; exact (closed_bool hx).2 hr
    · rw [(closed_bool hx).1 hc] at hr; cases hr
  | @preventExtensions r =>
    cases plain (by decide) hg
    intro hr
    subst hr
    exact (show prevents [.obj o] b.1 (.bool true) e.1 from h _ _ rfl).2 o rfl rfl
  | @noProperty k =>
    cases plain (by decide) hg
    have ht : tellsOwn b.1 o k .undefined e.1 := h _ _ rfl o k rfl
    have hn : M.prop b.1 o k = none := by
      rcases ht.2.1 with ⟨hn, _⟩ | ⟨_, _, _, e', _⟩
      · exact (Properties.kept_prop ht.1.keeps hb.object.there k).symm.trans hn
      · cases e'
    refine ⟨⟨nofun, fun _ _ => ?_⟩, fun p hp => ?_, fun _ _ => rfl⟩
    · show (M.prop e.1 o k).map described = none
      rw [ht.2.2 hn, hn]; rfl
    · obtain ⟨_, hp, _⟩ := own_owned hp; rw [hn] at hp; cases hp
  | @property k c d hd =>
    cases plain (by decide) hg
    have ht : tellsOwn b.1 o k (.record c) e.1 := h _ _ rfl o k rfl
    obtain ⟨p, c', hp, e', hc⟩ := ht.2.1.resolve_left fun h => nomatch h.2
    cases e'
    rw [toldOf_eq hc] at hd; cases hd
    have hp' : M.prop b.1 o k = some p := (Properties.kept_prop ht.1.keeps hb.object.there k).symm.trans hp
    refine ⟨⟨fun d₀ e₀ hf => ?_, nofun⟩, fun p₀ hp₀ hf => ?_, fun _ hn => ?_⟩
    · cases e₀
      exact ⟨_, owned_own hp, described_still (.refl (fixed_described hf))⟩
    · rw [owned_own hp'] at hp₀; cases hp₀
      exact ⟨_, rfl, described_still (.refl (fixed_described hf))⟩
    · rw [owned_own hp'] at hn; cases hn
  | @defineOwnProperty k d r =>
    cases plain (by decide) hg
    intro hr
    subst hr
    obtain ⟨h₁, h₂⟩ := (show defines [.obj o, k.val, .record d] b.1 (.bool true) e.1 from h _ _ rfl).2 o k d rfl hb.object hb.plain rfl
    refine ⟨fun hc hn => h₁ hc (Option.map_eq_none_iff.1 hn), fun p₀ hp₀ hf => ?_⟩
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    exact obeys_allows (h₂ p hp (fixed_described hf)) (fixed_described hf)
  | @hasProperty k r =>
    cases plain (by decide) hg
    intro hr p₀ hp₀
    subst hr
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    have := (show finds [.obj o, k.val] b.1 (.bool false) e.1 from h _ _ rfl) o k p rfl (hb.methods _ (by decide)) hp
    cases this
  | @get k receiver w =>
    cases plain (by decide) hg
    intro p₀ hp₀ _
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    have hr := (show reads [.obj o, k.val, receiver] b.1 w.val e.1 from h _ _ rfl) o k receiver p rfl (hb.methods _ (by decide)) hp
    cases p with
    | data u wr _ _ => cases wr with
      | true => exact trivial
      | false => show compared .value u.val w.val = true; rw [show w.val = u.val from hr]; exact Same.refl _
    | accessor g' _ _ _ =>
      intro hu
      have hu : g'.val = .undefined := by rcases same_cases (show Same g'.val .undefined from hu) with h | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> first | exact h | cases h
      show compared .value w.val .undefined = true
      rw [show w.val = .undefined from hr hu]; rfl
  | @set k receiver w r =>
    cases plain (by decide) hg
    intro hr p₀ hp₀ _
    subst hr
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    have hr := (show writes [.obj o, k.val, w.val, receiver] b.1 (.bool true) e.1 from h _ _ rfl) o k w.val receiver p rfl (hb.methods _ (by decide)) hp
    cases p with
    | data u wr _ _ => cases wr with
      | true => exact trivial
      | false => cases hr rfl
    | accessor _ t _ _ =>
      show (compared .value t.val .undefined) = false
      cases hu : compared .value t.val .undefined with
      | false => rfl
      | true =>
        have hu : t.val = .undefined := by rcases same_cases (show Same t.val .undefined from hu) with h | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> first | exact h | cases h
        cases hr hu
  | @delete k r =>
    cases plain (by decide) hg
    intro hr p₀ hp₀
    subst hr
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    have := (show deletes [.obj o, k.val] b.1 (.bool true) e.1 from h _ _ rfl).2 o k p rfl hb.object hb.plain rfl hp
    rw [described_fixed, this]; rfl
  | @ownPropertyKeys l ks hl =>
    cases plain (by decide) hg
    obtain ⟨l', e', hperm, _⟩ := (show lists [.obj o] b.1 (.list l) e.1 from h _ _ rfl) o rfl hb.object.there
    cases e'
    rw [hl] at hperm
    have hperm : ks.Perm (M.propKeys b.1 o) := perm_keys hperm
    have mem (k : Key M.toSorts) : k ∈ ks ↔ M.prop b.1 o k ≠ none := by
      rw [hperm.mem_iff, ← Option.isSome_iff_ne_none, M.laws.prop_isSome, List.any_eq_true]
      exact ⟨fun h => ⟨k, h, key_refl k⟩, fun ⟨k', h, e⟩ => key_eq e ▸ h⟩
    refine ⟨hperm.nodup_iff.2 b.2.2, fun k p hp _ => ?_, fun _ k hk hn => (mem k).1 hk (Option.map_eq_none_iff.1 hn)⟩
    obtain ⟨_, hp, _⟩ := own_owned hp
    exact (mem k).2 (by rw [hp]; exact nofun)

/-! ## Histories -/

/-- A call of an essential internal method of the object `o` in a run, as §6.1.7.3 speaks of it: it has returned normally, and this is what was seen. -/
structure Seen (P : Machine.Program) (at_ : Nat → Config M H) (o : Ref) where
  begins : Nat
  ends : Nat
  method : Name
  args : List (Value M)
  value : Value M
  call : Call P at_ (.internalMethod method) (.obj o :: args) (normal value) begins ends
  observation : Observation (Key M.toSorts) (LanguageValue M.toSorts)
  observes : Observes o (at_ (begins + 1)).store (at_ ends).store method args value observation

/-- The history of an object: its calls in the order in which they returned, each with how many of them had returned when it began. A call begins in the step after `begins`, and the one that ended in the
step before that configuration had returned by then. -/
def history {at_ : Nat → Config M H} {o : Ref} (calls : List (Seen P at_ o)) : List (Returned (Key M.toSorts) (LanguageValue M.toSorts)) :=
  calls.map fun c => ⟨(calls.filter fun c' => Nat.ble c'.ends c.begins).length, c.observation⟩

/-! ### Which algorithm a call runs -/

section
variable (s : Setting M P H) {at_ : Nat → Config M H} {last : Nat} {o : Ref} {c₀ : M.Store}
include s

/-- What is known of a call that was seen, by the algorithm that the object's method is: `says`, between two stores in which control changed hands. The first of them has what there was when the call was
performed. -/
theorem Setting.seen_says (hr : IsRun P H at_ last) (h₀ : Sound P H (specs P) nobody c₀ (at_ 0)) (c : Seen P at_ o) (hj : c.ends ≤ last) (ho : IsOrdinary (at_ c.begins).store o) :
    Grows (at_ c.begins).store (at_ (c.begins + 1)).store ∧ c.begins + 1 < c.ends ∧ Settled P at_ (c.begins + 1) ∧ Settled P at_ c.ends ∧
      ∃ g, algorithmOf (at_ (c.begins + 1)).store o c.method = some g ∧ says g (.obj o :: c.args) (at_ (c.begins + 1)).store (normal c.value) (at_ c.ends).store := by
  obtain ⟨i, j, m, args, v, hc, obs, hobs⟩ := c
  have hj : j ≤ last := hj
  have ho : IsOrdinary (at_ i).store o := ho
  -- with the algorithm that the method is
  have by_ {g : AlgId} {q : Proc} (hm : M.field (at_ i).store o m = .absent ∧ (Es2026.objects.find? n%"ordinary object").bind (find? m) = some g ∨ M.field (at_ i).store o m = .alg g)
      (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hp : q.params.all (· == .required) = true) (hl : (.obj o :: args : List (Value M)).length = q.params.length) :
      Grows (at_ i).store (at_ (i + 1)).store ∧ i + 1 < j ∧ Settled P at_ (i + 1) ∧ Settled P at_ j ∧
        ∃ g, algorithmOf (at_ (i + 1)).store o m = some g ∧ says g (.obj o :: args) (at_ (i + 1)).store (normal v) (at_ j).store := by
    have found : ∀ (E : Env M) σ, E.prog = P → M.field σ o m = M.field (at_ i).store o m → internalMethodOf E σ o m = .alg g := fun E σ hE hf => by
      rcases hm with ⟨hm, he⟩ | hm
      · exact s.has.method hE (hf.trans hm) he
      · unfold internalMethodOf; rw [hf, hm]
    rcases s.called_method hr h₀ hj hc found hg hq hp hl ho.object with h | ⟨hgr, h, hij, h₁, h₂⟩
    · exact absurd rfl (not_limit h)
    · refine ⟨hgr, hij, h₁, h₂, g, ?_, h⟩
      unfold algorithmOf
      rw [Properties.kept_field hgr.keeps ho.object.there m]
      rcases hm with ⟨hm, he⟩ | hm
      · rw [hm]; exact he
      · rw [hm]
  cases hobs with
  | getPrototypeOf => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | setPrototypeOf => exact ho.setPrototype.elim (fun h => by_ (.inl ⟨h, rfl⟩) (by decide) rfl rfl rfl) fun h => by_ (.inr h) (by decide) rfl rfl rfl
  | isExtensible => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | preventExtensions => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | noProperty => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | property => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | defineOwnProperty => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | hasProperty => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | get => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | set => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | delete => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl
  | ownPropertyKeys => exact by_ (.inl ⟨ho.methods _ (by decide), rfl⟩) (by decide) rfl rfl rfl

omit s in
/-- One of them begins first. -/
theorem first_begins (c : Seen P at_ o) : ∀ calls : List (Seen P at_ o), c ∈ calls → ∃ c₁ ∈ calls, ∀ c' ∈ calls, c₁.begins ≤ c'.begins
  | [], h => by cases h
  | [a], _ => ⟨a, .head _, fun c' h => by rcases List.mem_singleton.1 h with rfl; exact Nat.le_refl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨c₁, h₁, h₂⟩ := first_begins b (b :: rest) (.head _)
    by_cases h : a.begins ≤ c₁.begins
    · exact ⟨a, .head _, fun c' hc => (List.mem_cons.1 hc).elim (fun e => e ▸ Nat.le_refl _) fun hc => Nat.le_trans h (h₂ c' hc)⟩
    · exact ⟨c₁, .tail _ h₁, fun c' hc => (List.mem_cons.1 hc).elim (fun e => e ▸ Nat.le_of_lt (Nat.lt_of_not_le h)) (h₂ c')⟩

/-- spec 010 FR12 (§6.1.7.3): **the calls of an ordinary object keep every rule.** `calls` are any calls of its essential internal methods in a run, in the order in which they returned. The object is an
ordinary one when the first of them begins, and has no key twice then. What runs before, between and during the calls is any program. -/
theorem Setting.history_keeps (hr : IsRun P H at_ last) (h₀ : Sound P H (specs P) nobody c₀ (at_ 0)) (calls : List (Seen P at_ o)) (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last)
    (ordinary : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsOrdinary (at_ c.begins).store o ∧ (M.propKeys (at_ c.begins).store o).Nodup) :
    ∀ r ∈ rules .undefined (fun _ _ => false), keeps r (history calls) = true := by
  -- the object is an ordinary one where each of them begins
  have all : ∀ c ∈ calls, IsOrdinary (at_ c.begins).store o ∧ (M.propKeys (at_ c.begins).store o).Nodup := by
    intro c hc
    obtain ⟨c₁, h₁, hmin⟩ := first_begins c calls hc
    obtain ⟨ho, hk⟩ := ordinary c₁ h₁ hmin
    by_cases e : c₁.begins = c.begins
    · rw [← e]; exact ⟨ho, hk⟩
    · obtain ⟨hg, _, hset, _⟩ := s.seen_says hr h₀ c₁ (hlast c₁ h₁) ho
      have hle := hmin c hc
      have hs := (Stays.of_grows hg).trans (s.stays hr hset (m := c.begins) (by omega) (Nat.le_trans (Nat.le_of_lt c.call.before) (hlast c hc)))
      exact ⟨ho.stays hs, hs.keys o hk⟩
  -- the stores in which each of them begins and ends
  have begins (c : Seen P at_ o) (hc : c ∈ calls) : IsOrdinary (at_ (c.begins + 1)).store o ∧ (M.propKeys (at_ (c.begins + 1)).store o).Nodup := by
    obtain ⟨hg, _⟩ := s.seen_says hr h₀ c (hlast c hc) (all c hc).1
    have hs := Stays.of_grows hg
    exact ⟨(all c hc).1.stays hs, hs.keys o (all c hc).2⟩
  have ends (c : Seen P at_ o) (hc : c ∈ calls) : IsOrdinary (at_ c.ends).store o ∧ (M.propKeys (at_ c.ends).store o).Nodup := by
    obtain ⟨_, hij, h₁, _⟩ := s.seen_says hr h₀ c (hlast c hc) (all c hc).1
    have hs := s.stays hr h₁ (Nat.le_of_lt hij) (hlast c hc)
    exact ⟨(begins c hc).1.stays hs, hs.keys o (begins c hc).2⟩
  have h := (truth M o).keeps_in_time (undefined := .undefined) (converts := fun _ _ => false) (C := { c // c ∈ calls }) (fun c => c.1.begins) (fun c => c.1.ends) (fun c => ⟨_, begins c.1 c.2⟩)
    (fun c => ⟨_, ends c.1 c.2⟩) (fun c => c.1.observation) (cs := calls.attach) (by rw [show calls.attach.map (fun c => c.1.ends) = calls.map (·.ends) from List.attach_map_val ..]; exact order)
    (fun c _ => c.1.call.before) (fun c _ c' _ h => ?_) (fun c _ => ?_) (fun c _ c' _ h => ?_) fun c _ => ?_
  · intro r hr'
    have h := h r hr'
    have same : (calls.attach.map fun c => (⟨(calls.attach.filter fun c' => Nat.ble c'.1.ends c.1.begins).length, c.1.observation⟩ : Returned _ _)) = history calls := by
      unfold history
      have len (b : Nat) : (calls.attach.filter fun c' => Nat.ble c'.1.ends b).length = (calls.filter fun c' => Nat.ble c'.ends b).length := by
        conv => rhs; rw [← List.attach_map_subtype_val calls, List.filter_map, List.length_map]
        rfl
      conv => rhs; rw [← List.attach_map_subtype_val calls, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp]
      rw [len, List.attach_map_subtype_val]
    rwa [same] at h
  · obtain ⟨_, _, _, h₂, _⟩ := s.seen_says hr h₀ c.1 (hlast _ c.2) (all _ c.2).1
    exact s.stays hr h₂ (Nat.le_succ_of_le h) (Nat.le_trans c'.1.call.before (hlast _ c'.2))
  · obtain ⟨_, hij, h₁, _⟩ := s.seen_says hr h₀ c.1 (hlast _ c.2) (all _ c.2).1
    exact s.stays hr h₁ (Nat.le_of_lt hij) (hlast _ c.2)
  · obtain ⟨_, _, _, h₂, _⟩ := s.seen_says hr h₀ c.1 (hlast _ c.2) (all _ c.2).1
    exact s.stays hr h₂ (Nat.le_of_lt h) (hlast _ c'.2)
  · obtain ⟨_, _, _, _, g, hg, hsays⟩ := s.seen_says hr h₀ c.1 (hlast _ c.2) (all _ c.2).1
    exact tells (b := ⟨_, begins c.1 c.2⟩) (e := ⟨_, ends c.1 c.2⟩) hg hsays c.1.observes

/-- spec 010 FR12 (§6.1.7.3): **in every run of a program, the calls of an ordinary object keep the rules for the essential internal methods.** The run starts with a main algorithm and nothing in the store.
`calls` are any calls of internal methods of the object that returned normally, in the order in which they returned, and the object is an ordinary one when the first of them begins. -/
theorem Setting.program_keeps {main : AlgId} {args : List (Value M)} {h : H.State} (hs : start P H main args h = .ok (at_ 0)) (hn : isOnlyNamed main = false) (hr : IsRun P H at_ last) (calls : List (Seen P at_ o))
    (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last) (ordinary : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsOrdinary (at_ c.begins).store o) :
    ∀ r ∈ rules .undefined (fun _ _ => false), keeps r (history calls) = true := by
  have h₀ := Setting.start_sound hs hn
  refine s.history_keeps hr h₀ calls order hlast fun c hc hmin => ⟨ordinary c hc hmin, ?_⟩
  exact (s.stays hr h₀ (Nat.zero_le _) (Nat.le_trans (Nat.le_of_lt c.call.before) (hlast c hc))).keys o (start_keys hs o)

end

end EcmaEngine.Invariants
