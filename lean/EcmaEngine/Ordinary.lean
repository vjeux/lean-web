import Ecma.InvariantsCorrect
import EcmaEngine.Calls

/-!
# Objects that keep the invariants of the essential internal methods (§6.1.7.3)

An object is faithful (`IsFaithful`) when each of its essential internal methods is an algorithm that serves as it (`Serves`): what its calls return is so of the properties that it has (`own`), and
what the invariants fix of these stays (`Stays`), so the object tells the truth (`Ecma.Invariants.Truth`) and its calls keep every rule in every run (`Setting.program_keeps`). Ordinary objects are
faithful (§10.1, `IsOrdinary.faithful`), String objects are in a program that reads and writes indices as Numbers (§10.4.3, `IsStringObject.faithful`), and so are arrays (§10.4.2, `IsArray.faithful`),
which make a Number of what they get for `length` (`lengthAsNumber`), and TypedArrays (§10.4.5, `IsTypedArray.faithful`), whose elements can go at any time, and can come as long as the object can be
extended.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Invariants EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' : M.Store} {conv : Key M.toSorts → LanguageValue M.toSorts → Bool}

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

/-! ## Objects that tell the truth -/

/-- The essential internal methods (§6.1.7.2, Table 4), and how many arguments each has. -/
def essential : List (Name × Nat) := [(n%"GetPrototypeOf", 0), (n%"SetPrototypeOf", 1), (n%"IsExtensible", 0), (n%"PreventExtensions", 0), (n%"GetOwnProperty", 1), (n%"DefineOwnProperty", 2), (n%"HasProperty", 1), (n%"Get", 2),
  (n%"Set", 3), (n%"Delete", 1), (n%"OwnPropertyKeys", 0)]

/-- The internal method of ordinary objects with a name (§10.1). -/
noncomputable def ordinaryMethod (m : Name) : Option AlgId := (Es2026.objects.find? n%"ordinary object").bind (find? m)

/-- The algorithm that an internal method of an object is: that of ordinary objects, unless a slot has another one. -/
def HasMethod (σ : M.Store) (o : Ref) (m : Name) (g : AlgId) : Prop := (M.field σ o m = .absent ∧ ordinaryMethod m = some g) ∨ M.field σ o m = .alg g

/-- The internal methods that a TypedArray has of its own (§10.4.5.1 to §10.4.5.8). -/
def typedMethods : List (Name × AlgId) := [(n%"PreventExtensions", n%"TypedArray.[[PreventExtensions]]"), (n%"GetOwnProperty", n%"TypedArray.[[GetOwnProperty]]"), (n%"HasProperty", n%"TypedArray.[[HasProperty]]"),
  (n%"DefineOwnProperty", n%"TypedArray.[[DefineOwnProperty]]"), (n%"Get", n%"TypedArray.[[Get]]"), (n%"Set", n%"TypedArray.[[Set]]"), (n%"Delete", n%"TypedArray.[[Delete]]"),
  (n%"OwnPropertyKeys", n%"TypedArray.[[OwnPropertyKeys]]")]

/-- An algorithm that can be the internal method of an object: what it returns is so of the properties that the object has (`own`).

- That of ordinary objects can be each of them. But [[GetOwnProperty]] and [[OwnPropertyKeys]] say what is in the store, so there has to be nothing else, and a TypedArray has only three of them.
- [[SetPrototypeOf]] can be that of an immutable prototype exotic object (§10.4.7), which `Object.prototype` is.
- A String object has three of its own (§10.4.3).
- An array has a [[DefineOwnProperty]] of its own (§10.4.2).
- A TypedArray has eight of its own (§10.4.5). -/
inductive Serves (P : Machine.Program) (σ : M.Store) (o : Ref) : Name → AlgId → Prop where
  | ordinary {m g} (h : ordinaryMethod m = some g) (h₁ : m ≠ n%"GetOwnProperty") (h₂ : m ≠ n%"OwnPropertyKeys") (h₃ : IsTyped σ o → find? m typedMethods = none) : Serves P σ o m g
  | property (h : M.field σ o n%"GetOwnProperty" = .absent) : Serves P σ o n%"GetOwnProperty" n%"ordinary object.[[GetOwnProperty]]"
  | keys (h : M.field σ o n%"GetOwnProperty" = .absent) : Serves P σ o n%"OwnPropertyKeys" n%"ordinary object.[[OwnPropertyKeys]]"
  | immutable (h : M.field σ o n%"GetPrototypeOf" = .absent) : Serves P σ o n%"SetPrototypeOf" n%"immutable prototype exotic object.[[SetPrototypeOf]]"
  | stringProperty (h : IsString P σ o) : Serves P σ o n%"GetOwnProperty" n%"String exotic object.[[GetOwnProperty]]"
  | stringDefine (h : IsString P σ o) : Serves P σ o n%"DefineOwnProperty" n%"String exotic object.[[DefineOwnProperty]]"
  | stringKeys (h : IsString P σ o) : Serves P σ o n%"OwnPropertyKeys" n%"String exotic object.[[OwnPropertyKeys]]"
  | arrayDefine (hr : ReadsNumbers P) (bits : 64 ≤ M.limits.bigIntBits) (h : M.field σ o n%"GetOwnProperty" = .absent) (h' : M.field σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]") :
      Serves P σ o n%"DefineOwnProperty" n%"Array exotic object.[[DefineOwnProperty]]"
  | typed {m g} (h : IsSeated P σ o) (hm : find? m typedMethods = some g) : Serves P σ o m g

/-- An object each of whose essential internal methods is an algorithm that serves as it. `conv` has the keys with the values that it makes other values of before it compares them. -/
structure IsFaithful (P : Machine.Program) (conv : Key M.toSorts → LanguageValue M.toSorts → Bool) (σ : M.Store) (o : Ref) : Prop where
  object : IsObject σ o
  plain : IsPlain P σ o
  converts : ∀ k v, Invariants.converts σ o k v.val = true → conv k v = true
  serves : ∀ m ∈ essential.map (·.1), ∃ g, HasMethod σ o m g ∧ Serves P σ o m g

/-- The slots that say so are not changed. -/
theorem same_method (hs : Stays P σ σ') {o : Ref} (ho : IsObject σ o) {m : Name} (hm : m ∈ essential.map (·.1)) : M.field σ' o m = M.field σ o m := by
  refine hs.method o m ho ?_
  simp only [essential, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem same_string (hs : Stays P σ σ') {o : Ref} (ho : IsObject σ o) : M.field σ' o n%"StringData" = M.field σ o n%"StringData" := hs.method o _ ho (by decide)

theorem Serves.stays {o : Ref} {m : Name} {g : AlgId} (h : Serves P σ o m g) (ho : IsObject σ o) (hs : Stays P σ σ') : Serves P σ' o m g := by
  have string (h : IsString P σ o) : IsString P σ' o := ⟨h.numbers, h.indices, (same_method hs ho (by decide)).trans h.property, h.text.imp fun _ ⟨h, hl⟩ => ⟨(same_string hs ho).trans h, hl⟩⟩
  cases h with
  | ordinary h h₁ h₂ h₃ => exact .ordinary h h₁ h₂ fun ht => h₃ ((hs.typed ho).1 ht)
  | property h => exact .property ((same_method hs ho (by decide)).trans h)
  | keys h => exact .keys ((same_method hs ho (by decide)).trans h)
  | immutable h => exact .immutable ((same_method hs ho (by decide)).trans h)
  | stringProperty h => exact .stringProperty (string h)
  | stringDefine h => exact .stringDefine (string h)
  | stringKeys h => exact .stringKeys (string h)
  | arrayDefine hr bits h h' => exact .arrayDefine hr bits ((same_method hs ho (by decide)).trans h) ((same_method hs ho (by decide)).trans h')
  | typed h hm => exact .typed (hs.seated ho h) hm

/-- Which values it makes other values of is not changed either. -/
theorem same_converts (hs : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (k : Key M.toSorts) (v : Value M) : Invariants.converts σ' o k v = Invariants.converts σ o k v := by
  unfold Invariants.converts; rw [same_method hs ho (by decide)]

/-- A faithful object stays one, whatever runs. -/
theorem IsFaithful.stays {o : Ref} (h : IsFaithful P conv σ o) (hs : Stays P σ σ') : IsFaithful P conv σ' o where
  object := hs.object h.object
  plain := hs.plain h.object h.plain
  converts k v hc := h.converts k v ((same_converts hs h.object k v.val).symm.trans hc)
  serves m hm := (h.serves m hm).imp fun _ ⟨h₁, h₂⟩ => ⟨by unfold HasMethod; rw [same_method hs h.object hm]; exact h₁, h₂.stays h.object hs⟩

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

/-- A property that is described has become what it is, and the other way round: only the value of one that can be written can be another one. -/
theorem described_near {p p' : Property M.toSorts} (h : Near p p') (hf : isFixed p = true) : Becomes (described p) (described p') ∧ Becomes (described p') (described p) := by
  rcases h with rfl | ⟨v, v', e, c, rfl, rfl⟩
  · exact ⟨described_still (.refl hf), described_still (.refl hf)⟩
  · obtain rfl : c = false := by simpa [isFixed] using hf
    exact ⟨⟨rfl, rfl, nofun⟩, ⟨rfl, rfl, nofun⟩⟩

/-- A TypedArray that can't be extended gets no element that it hasn't got: its length is fixed, and its buffer keeps its bytes until it is detached. -/
theorem no_element (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (hp : IsPlain P σ o) (hc : IsClosed σ o) {k : Key M.toSorts} (hn : elementOf P σ o k = none) : elementOf P σ' o k = none := by
  by_cases ht : IsTyped σ o
  case neg => exact elementOf_none (fun ht' => ht ((h.typed ho).1 ht')) k
  have hs := hp.owns.seated ht
  obtain ⟨_, u, hu, hou, hm⟩ := hp.settled ht hc
  have hseats := (h.slots o ho).seats u hu
  have hu' : M.field σ' o n%"ViewedArrayBuffer" = .obj u := (hseats _ (by decide)).trans hu
  obtain ⟨v, _, bytes, _, hv, _, _, _, hby, _⟩ := hs.parts
  obtain rfl : u = v := by rw [hu] at hv; cases hv; rfl
  have hle : elementsIn P σ' o ≤ elementsIn P σ o := by
    rcases (h.slots u hou).block hm ⟨_, hby⟩ with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · refine Nat.le_of_eq ?_
      unfold elementsIn roomIn
      rw [hu', hu]; simp only
      rw [h₁, h₂, hseats n%"ByteOffset" (by decide), hseats n%"ArrayLength" (by decide), hseats n%"TypedArrayName" (by decide)]
    · unfold elementsIn; rw [roomIn_detached hu' h₁]; exact Nat.zero_le _
  unfold elementOf at hn ⊢
  refine ite_eq_right fun ⟨_, t, i, e, hi, hlt⟩ => ?_
  rw [ite_eq_left ⟨ht, t, i, e, hi, Nat.lt_of_lt_of_le hlt hle⟩] at hn; cases hn

/-- What is so of a faithful object in the stores of a run. -/
noncomputable def truth (P : Machine.Program) (conv : Key M.toSorts → LanguageValue M.toSorts → Bool) (o : Ref) : Truth { σ : M.Store // IsFaithful P conv σ o ∧ (M.propKeys σ o).Nodup } (Key M.toSorts) (LanguageValue M.toSorts) where
  later σ σ' := Stays P σ.1 σ'.1
  trans := .trans
  closed σ := IsClosed σ.1 o
  prototype σ := prototypeOf (inner (M.field σ.1 o n%"Prototype"))
  own σ k := (own P σ.1 o k).map described
  closed_later {σ _} h hc := h.closed o σ.2.1.object hc
  prototype_later {σ _} h hc := by rw [h.prototype o σ.2.1.object hc]; exact option_refl _
  absent_later {σ _ k} h hc hn := by
    obtain ⟨h₁, h₂, h₃⟩ := own_none.1 (Option.map_eq_none_iff.1 hn)
    rw [own_none.2 ⟨h.absent o k σ.2.1.object σ.2.1.plain (.inl hc) h₁, (h.index σ.2.1.object k).trans h₂, no_element h σ.2.1.object σ.2.1.plain hc h₃⟩]; rfl
  fixed_later {σ τ k d} h hd hf := by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hd
    rw [described_fixed, Bool.not_eq_false'] at hf
    cases hs : M.prop σ.1 o k with
    | none =>
      -- an index of a String
      have hi := own_index hs hp hf
      have hn := h.absent o k σ.2.1.object σ.2.1.plain (.inr (.inl (by rw [hi]; exact nofun))) hs
      have : own P τ.1 o k = some p := by unfold own; rw [hn, h.index σ.2.1.object k, hi]; rfl
      exact ⟨described p, by rw [this]; rfl, described_still (.refl hf)⟩
    | some q =>
      obtain rfl : q = p := Option.some.inj ((own_prop hs).symm.trans hp)
      obtain ⟨p', hp', hs⟩ := h.fixed o k q σ.2.1.object σ.2.1.plain hs hf
      exact ⟨described p', by rw [own_prop hp']; rfl, described_still hs⟩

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

/-- A call of an essential internal method of the object `o` that returned normally, as an observation of the object (`Ecma.Invariants.Observation`): which method, with what, and what it returned. `σ`
is the store in which the call began, and `σ'` that in which it ended. -/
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

/-- A descriptor that asks for nothing else of a property that is fixed says the same as the property, but for a value that the object makes another one of. -/
theorem permits_allows {free : Prop} {conv : LanguageValue M.toSorts → Bool} {d : Ref} {p : Property M.toSorts} (h : Permits σ d free p) (hf : isFixed p = true)
    (hc : ∀ v, M.field σ d n%"Value" = v.val → free → conv v = true) : Allows conv (askedFor σ d) (described p) := by
  have off' {f : Name} (ha : ¬Has σ d f) : (given σ d f).isNone = true := by rw [given_none (Classical.not_not.1 ha)]; rfl
  have offFlag {f : Name} (ha : ¬Has σ d f) : (givenFlag σ d f).isNone = true := by unfold givenFlag; rw [Classical.not_not.1 ha]; rfl
  have some_ {w : Option (LanguageValue M.toSorts)} {q : LanguageValue M.toSorts → Bool} (hw : w.all q = true) : (w.filter fun v => !conv v).all q = true := by
    cases w with
    | none => rfl
    | some v => show ((if (!conv v) = true then some v else none : Option _).all q) = true; split <;> first | exact hw | rfl
  have configurable (h : M.field σ d n%"Configurable" ≠ .bool true) : (givenFlag σ d n%"Configurable").all (· == false) = true := all_flags fun c hc => by
    cases c with
    | false => rfl
    | true => exact absurd hc h
  have flag {f : Name} {b : Bool} (ha : M.field σ d f = .absent ∨ some (M.field σ d f) = some (.bool b)) : (givenFlag σ d f).all (· == b) = true := all_flags fun c hc => by
    rcases ha with ha | ha
    · rw [ha] at hc; cases hc
    · rw [hc] at ha; injection ha with ha; injection ha with ha; rw [ha]; exact beq_self_eq_true b
  have value {f : Name} {v : LanguageValue M.toSorts} (ha : M.field σ d f = .absent ∨ Same (M.field σ d f) v.val) : (given σ d f).all (· == v) = true := all_given fun u hu => by
    rcases ha with ha | ha
    · exact absurd (hu.symm.trans ha) (value_there u)
    · rw [hu] at ha; exact ha
  cases p with
  | data v w e f =>
    obtain rfl : f = false := by simpa [isFixed] using hf
    cases w with
    | true => exact trivial
    | false =>
      obtain ⟨hcf, he, hn, hw, hv⟩ := h.resolve_left nofun
      have hw : (givenFlag σ d n%"Writable").all (· == false) = true := all_flags fun c hc => by
        cases c with
        | false => rfl
        | true => exact absurd hc hw
      have hv : ((given σ d n%"Value").filter fun v => !conv v).all (· == v) = true := by
        rcases hv with hv | hv
        · cases hg : given σ d n%"Value" with
          | none => rfl
          | some u => show ((if (!conv u) = true then some u else none : Option _).all (· == v)) = true; rw [hc u (given_ok hg) hv]; rfl
        · exact some_ (value hv)
      show Desc.isSame _ _ = true
      simp only [Desc.isSame, askedFor, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨hv, hw⟩, off' fun hg => hn (.inl hg)⟩, off' fun hg => hn (.inr hg)⟩, flag he⟩, configurable hcf⟩
  | accessor g s e f =>
    obtain rfl : f = false := by simpa [isFixed] using hf
    obtain ⟨hcf, he, hn, hg, hs⟩ := h.resolve_left nofun
    have hv : (given σ d n%"Value").filter (fun v => !conv v) = none := by rw [given_none (Classical.not_not.1 fun hg => hn (.inl hg))]; rfl
    show Desc.isSame _ _ = true
    simp only [Desc.isSame, askedFor, described, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨by rw [hv]; rfl, offFlag fun hg => hn (.inr hg)⟩, value hg⟩, value hs⟩, flag he⟩, configurable hcf⟩

/-! ## What a call returns is so -/

theorem owned_own {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} {σ : { σ : M.Store // IsFaithful P conv σ o ∧ (M.propKeys σ o).Nodup }} (hp : own P σ.1 o k = some p) : (truth P conv o).own σ k = some (described p) := by
  show (own P σ.1 o k).map described = _; rw [hp]; rfl

theorem own_owned {o : Ref} {k : Key M.toSorts} {d : Described (LanguageValue M.toSorts)} {σ : { σ : M.Store // IsFaithful P conv σ o ∧ (M.propKeys σ o).Nodup }} (h : (truth P conv o).own σ k = some d) :
    ∃ p, own P σ.1 o k = some p ∧ d = described p := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨p, hp, rfl⟩

theorem fixed_described {p : Property M.toSorts} (h : (described p).configurable = false) : isFixed p = true := by rw [described_fixed] at h; simpa using h

/-- The keys are the same when their values are. -/
theorem same_keys {ks ks' : List (Key M.toSorts)} (h : ks.map Key.val = ks'.map Key.val) : ks = ks' := by
  have back : ∀ ks : List (Key M.toSorts), (ks.map Key.val).filterMap Val.key? = ks := fun ks => by
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons, List.filterMap_cons, key_key, ih]
  have h := congrArg (List.filterMap Val.key?) h
  rwa [back, back] at h

/-- The internal method that a TypedArray has of its own for a name is one. -/
theorem typed_method {m : Name} {g g' : AlgId} (h : find? m typedMethods = some g) (h' : find? m typedMethods = some g') : g = g' := Option.some.inj (h.symm.trans h')

/-- What the three [[OwnPropertyKeys]] return: the keys of all own properties, each once. -/
theorem lists_own {o : Ref} {b e : M.Store} {g : AlgId} {l : Ref} {ks : List (Key M.toSorts)} (hb : IsFaithful P conv b o) (once : (M.propKeys b o).Nodup) (serves : Serves P b o n%"OwnPropertyKeys" g)
    (h : says P g [.obj o] b (normal (.list l)) e) (hl : M.elems e l = ks.map Key.val) : ks.Nodup ∧ ∀ k, k ∈ ks ↔ own P b o k ≠ none := by
  cases serves with
  | ordinary _ _ h _ => exact absurd rfl h
  | typed hs hm =>
    cases hm
    obtain ⟨l', ks', e', hks, h₁, h₂⟩ := (show listsTyped P [.obj o] b (.list l) e from h _ _ rfl) o rfl hs (fun k hk => hb.plain.apart k (.inr ⟨hs.typed, hk⟩)) once
    cases e'
    obtain rfl := same_keys (hl.symm.trans hks)
    exact ⟨h₁, h₂⟩
  | keys hm =>
    obtain ⟨l', e', hperm, _⟩ := (show lists [.obj o] b (.list l) e from h _ _ rfl) o rfl hb.object.there
    cases e'
    rw [hl] at hperm
    obtain ⟨ks', e', hp⟩ := keys_of_perm hperm
    obtain rfl := same_keys e'
    refine ⟨hp.nodup_iff.2 once, fun k => ?_⟩
    rw [own_ordinary hm, hp.mem_iff, ← Option.isSome_iff_ne_none, M.laws.prop_isSome, List.any_eq_true]
    exact ⟨fun h => ⟨k, h, key_refl k⟩, fun ⟨k', h, e⟩ => key_eq e ▸ h⟩
  | stringKeys hs =>
    obtain ⟨l', ks', e', hks, h₁, h₂⟩ := (show listsString P [.obj o] b (.list l) e from h _ _ rfl) o rfl hs (fun k hk => hb.plain.apart k (.inl hk)) once
    cases e'
    obtain rfl := same_keys (hl.symm.trans hks)
    exact ⟨h₁, h₂⟩

/-- What the three [[GetOwnProperty]] return: a description of the property that the object has, and it still has it, but for an element, which can go at any time. -/
theorem tells_own {o : Ref} {b e : M.Store} {g : AlgId} {k : Key M.toSorts} {v : Value M} (ho : There b o) (hp : IsPlain P b o) (serves : Serves P b o n%"GetOwnProperty" g) (h : says P g [.obj o, k.val] b (normal v) e) :
    Tells e (own P b o k) v ∧ (v = .undefined → own P e o k = none) ∧ ∀ p, own P b o k = some p → isFixed p = true → own P e o k = some p := by
  have rests (hr : Rests b e) (ht : Tells e (own P b o k) v) (hn : IsTyped b o → IsSeated P b o ∨ ¬IsNumeric P k) : Tells e (own P b o k) v ∧ (v = .undefined → own P e o k = none) ∧ ∀ p, own P b o k = some p → isFixed p = true → own P e o k = some p := by
    have same := own_rests hr ho hn
    refine ⟨ht, fun hv => ?_, fun p hp _ => same.trans hp⟩
    rcases ht with ⟨hn, _⟩ | ⟨_, _, _, _, _, e', _⟩
    · exact same.trans hn
    · rw [hv] at e'; cases e'
  cases serves with
  | ordinary _ h _ _ => exact absurd rfl h
  | property hm =>
    obtain ⟨hr, ht, _⟩ : tellsOf M.prop b o k v e := h _ _ rfl o k rfl
    exact rests hr (by rwa [own_ordinary hm]) fun ht' => absurd (hm.symm.trans ht'.1) nofun
  | stringProperty hs =>
    obtain ⟨hr, ht, _⟩ : tellsOwn P b o k v e := h _ _ rfl o k rfl hs
    exact rests hr ht fun ht' => absurd (hs.property.symm.trans ht'.1) (by intro e; injection e with e; exact absurd e (by decide))
  | typed hs hm =>
    cases hm
    obtain ⟨h₁, h₂⟩ := (show tellsTyped P [.obj o, k.val] b v e from h _ _ rfl) hs.numbers hs.indices o k rfl hs.typed
    by_cases hn : IsNumeric P k
    · -- an element, which is no fixed property
      obtain ⟨ht, hk⟩ := h₂ hn hs
      have he : own P b o k = elementOf P b o k := by unfold own; rw [hp.apart k (.inr ⟨hs.typed, hn⟩), indexOf_typed hs.typed]; rfl
      refine ⟨by rwa [he], fun hv => ?_, fun p hp hf => ?_⟩
      · rcases ht with ⟨hn, _⟩ | ⟨_, _, _, _, _, e', _⟩
        · rw [own_kept (hk hv) ho hp.owns, he]; exact hn
        · rw [hv] at e'; cases e'
      · rw [he] at hp; rw [elementOf_loose hp] at hf; cases hf
    · obtain ⟨hr, ht, _⟩ := h₁ hn
      exact rests hr (by rwa [own_apart hs.typed hn]) fun _ => .inl hs

/-- What the four [[DefineOwnProperty]] return. -/
theorem defines_own {o : Ref} {b e : M.Store} {g : AlgId} {k : Key M.toSorts} {d : Ref} (hb : IsFaithful P conv b o) (serves : Serves P b o n%"DefineOwnProperty" g)
    (h : says P g [.obj o, k.val, .record d] b (normal (.bool true)) e) : permitted P b o k d := by
  cases serves with
  | ordinary hm _ _ _ => cases hm; exact ((show defines P [.obj o, k.val, .record d] b (.bool true) e from h _ _ rfl).2 o k d rfl hb.object hb.plain rfl).permitted
  | typed hs hm => cases hm; exact (((show onTyped (defines P) [.obj o, k.val, .record d] b (.bool true) e from h _ _ rfl) fun _ _ e => by cases e; exact hs.typed).2 o k d rfl hb.object hb.plain rfl).permitted
  | stringDefine hs => exact (((show definesString P [.obj o, k.val, .record d] b (.bool true) e from h _ _ rfl) o k d rfl hb.object hb.plain hs).2 rfl).permitted
  | arrayDefine hr bits hg ha => exact ((show definesArray P [.obj o, k.val, .record d] b (.bool true) e from h _ _ rfl) hr bits o k d rfl hb.object hb.plain hg ha).2 rfl

/-- What the two [[SetPrototypeOf]] return. A TypedArray has that of ordinary objects. -/
theorem sets_own {o : Ref} {b e : M.Store} {g : AlgId} {w : Value M} (serves : Serves P b o n%"SetPrototypeOf" g) (h : says P g [.obj o, w] b (normal (.bool true)) e) (hc : IsClosed b o) :
    Same w (inner (M.field b o n%"Prototype")) := by
  cases serves with
  | typed _ hm => cases hm
  | ordinary hm _ _ _ =>
    cases hm
    have := (show setsPrototype [.obj o, w] b (.bool true) e from h _ _ rfl).2 o w rfl rfl hc
    cases hp : M.field b o n%"Prototype" with
    | completion t u x =>
      -- a Completion Record is the same as nothing
      rw [hp] at this
      rcases same_cases this with rfl | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> first | cases h | exact nomatch (show false = true from this)
    | _ => rw [hp] at this; exact this
  | immutable hm => exact ((show keepsPrototype [.obj o, w] b (.bool true) e from h _ _ rfl) o w rfl hm).2 rfl

/-- A call of an internal method of a faithful object that returned normally tells the truth about it, with the stores in which it began and ended. -/
theorem tells {o : Ref} {b e : { σ : M.Store // IsFaithful P conv σ o ∧ (M.propKeys σ o).Nodup }} {m : Name} {g : AlgId} {args : List (Value M)} {v : Value M} {obs : Observation (Key M.toSorts) (LanguageValue M.toSorts)}
    (serves : Serves P b.1 o m g) (h : says P g (.obj o :: args) b.1 (normal v) e.1) (hobs : Observes o b.1 e.1 m args v obs) : (truth P conv o).Tells .undefined conv b e obs := by
  have hb := b.2.1
  have there := hb.object.there
  obtain ⟨x, hx⟩ := hb.plain.slot
  -- a method that only ordinary objects have
  have only {m : Name} {g g' : AlgId} (serves : Serves P b.1 o m g) (hm : ordinaryMethod m = some g')
      (hn : m ∉ [n%"GetOwnProperty", n%"OwnPropertyKeys", n%"SetPrototypeOf", n%"DefineOwnProperty"]) (ht : find? m typedMethods = none) : g = g' := by
    cases serves with
    | ordinary h _ _ _ => exact Option.some.inj (h.symm.trans hm)
    | typed _ hm => rw [ht] at hm; cases hm
    | _ => exact absurd (by decide) hn
  -- one that TypedArrays have as well: it says the same of them
  have either {m : Name} {g g₁ g₂ : AlgId} {Q : Says M} {vs : List (Value M)} {v : Value M} (serves : Serves P b.1 o m g) (hm : ordinaryMethod m = some g₁) (ht : find? m typedMethods = some g₂)
      (hn : m ∉ [n%"GetOwnProperty", n%"OwnPropertyKeys", n%"SetPrototypeOf", n%"DefineOwnProperty"]) (h₁ : says P g₁ = normally Q) (h₂ : says P g₂ = normally (onTyped Q)) (h : says P g (.obj o :: vs) b.1 (normal v) e.1) :
      Q (.obj o :: vs) b.1 v e.1 := by
    cases serves with
    | ordinary h' _ _ _ => obtain rfl := Option.some.inj (h'.symm.trans hm); rw [h₁] at h; exact h _ _ rfl
    | typed hs hm => obtain rfl := typed_method hm ht; rw [h₂] at h; exact h _ _ rfl fun _ _ e => by cases e; exact hs.typed
    | _ => exact absurd (by decide) hn
  cases hobs with
  | getPrototypeOf =>
    cases only serves rfl (by decide) rfl
    obtain ⟨hs, hv⟩ : showsPrototype [.obj o] b.1 v e.1 := h _ _ rfl
    intro _
    show (prototypeOf (inner (M.field e.1 o n%"Prototype")) == prototypeOf v) = true
    rw [hv o rfl, hs]; exact option_refl _
  | @setPrototypeOf w r =>
    intro hr hc
    subst hr
    exact prototypeOf_same (sets_own serves h hc).symm
  | @isExtensible r =>
    cases only serves rfl (by decide) rfl
    obtain ⟨hs, hv⟩ := h _ _ rfl
    have hr : r = x := by have := hv o x rfl hx; injection this
    subst hr
    have hs : e.1 = b.1 := hs
    refine ⟨fun hr => ?_, fun hr hc => ?_⟩
    · show IsClosed e.1 o
      rw [hs]; exact (closed_bool hx).2 hr
    · rw [(closed_bool hx).1 hc] at hr; cases hr
  | @preventExtensions r =>
    intro hr
    subst hr
    exact (either (Q := prevents) serves rfl rfl (by decide) rfl rfl h).2 o rfl rfl
  | @noProperty k =>
    obtain ⟨ht, hn', still⟩ := tells_own there hb.plain serves h
    refine ⟨⟨nofun, fun _ _ => ?_⟩, fun p₀ hp₀ hf => ?_, fun _ _ => rfl⟩
    · show (own P e.1 o k).map described = none
      rw [hn' rfl]; rfl
    · obtain ⟨p, hp, rfl⟩ := own_owned hp₀
      have := still p hp (fixed_described hf); rw [hn' rfl] at this; cases this
  | @property k c d hd =>
    obtain ⟨ht, _, still⟩ := tells_own there hb.plain serves h
    obtain ⟨p, p', c', hp, hnear, e', hc⟩ := ht.resolve_left fun h => nomatch h.2
    cases e'
    rw [toldOf_eq hc] at hd; cases hd
    refine ⟨⟨fun d₀ e₀ hf => ?_, nofun⟩, fun p₀ hp₀ hf => ?_, fun _ hn => ?_⟩
    · cases e₀
      have hf := hnear.fixed.trans (fixed_described hf)
      exact ⟨_, owned_own (still p hp hf), (described_near hnear hf).2⟩
    · rw [owned_own hp] at hp₀; cases hp₀
      exact ⟨_, rfl, (described_near hnear (fixed_described hf)).1⟩
    · rw [owned_own hp] at hn; cases hn
  | @defineOwnProperty k d r =>
    intro hr
    subst hr
    obtain ⟨h₁, h₂⟩ := defines_own hb serves h
    refine ⟨fun hc hn => h₁ hc (Option.map_eq_none_iff.1 hn), fun p₀ hp₀ hf => ?_⟩
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    exact permits_allows (h₂ p hp (fixed_described hf)) (fixed_described hf) fun v hv hc => hb.converts k v (by rw [← hv]; exact hc)
  | @hasProperty k r =>
    intro hr p₀ hp₀
    subst hr
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    rw [described_fixed, Bool.not_eq_true', ← Bool.not_eq_true]
    intro hf
    cases either (Q := finds P) serves rfl rfl (by decide) rfl rfl h o k p rfl hb.plain hp hf
  | @get k receiver w =>
    intro p₀ hp₀ hf
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    have hr := either (Q := reads P) serves rfl rfl (by decide) rfl rfl h o k receiver p rfl hb.plain hp (fixed_described hf)
    cases p with
    | data u wr _ _ => cases wr with
      | true => exact trivial
      | false => show compared .value u.val w.val = true; rw [show w.val = u.val from hr rfl]; exact Same.refl _
    | accessor g' _ _ _ =>
      intro hu
      have hu : g'.val = .undefined := by rcases same_cases (show Same g'.val .undefined from hu) with h | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> first | exact h | cases h
      show compared .value w.val .undefined = true
      rw [show w.val = .undefined from hr hu]; rfl
  | @set k receiver w r =>
    intro hr p₀ hp₀ hf
    subst hr
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    have hr := either (Q := writes P) serves rfl rfl (by decide) rfl rfl h o k w.val receiver p rfl hb.plain hp (fixed_described hf)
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
    intro hr p₀ hp₀
    subst hr
    obtain ⟨p, hp, rfl⟩ := own_owned hp₀
    have := (either (Q := deletes P) serves rfl rfl (by decide) rfl rfl h).2 o k p rfl hb.object hb.plain rfl hp
    rw [described_fixed, this]; rfl
  | @ownPropertyKeys l ks hl =>
    obtain ⟨h₁, mem⟩ := lists_own hb b.2.2 serves h hl
    refine ⟨h₁, fun k p hp _ => ?_, fun _ k hk hn => (mem k).1 hk (Option.map_eq_none_iff.1 hn)⟩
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

/-- The history of an object: its calls in the order in which they returned, each with how many of them had returned when it began. A call begins in the step after `begins`, and the one that ended in
the step before that configuration had returned by then. -/
def history {at_ : Nat → Config M H} {o : Ref} (calls : List (Seen P at_ o)) : List (Returned (Key M.toSorts) (LanguageValue M.toSorts)) :=
  calls.map fun c => ⟨(calls.filter fun c' => Nat.ble c'.ends c.begins).length, c.observation⟩

/-! ### Which algorithm a call runs -/

section
variable (s : Setting M P H) {at_ : Nat → Config M H} {last : Nat} {o : Ref} {c₀ : M.Store}
include s

omit s in
/-- Which methods are observed, with how many arguments. -/
theorem Observes.arity {σ σ' : M.Store} {m : Name} {args : List (Value M)} {v : Value M} {obs : Observation (Key M.toSorts) (LanguageValue M.toSorts)} (h : Observes o σ σ' m args v obs) : (m, args.length) ∈ essential := by
  cases h <;> (simp only [List.length_cons, List.length_nil]; decide)

omit s in
/-- The algorithms that serve are among those of which something is proved, and each of them has the arguments of the method. -/
theorem Serves.steps {σ : M.Store} {m : Name} {g : AlgId} {n : Nat} (h : Serves P σ o m g) (hm : (m, n) ∈ essential) :
    g ∈ writing ++ keeping ∧ ∃ q, Es2026.def? g = some (.proc q) ∧ q.params.all (· == .required) = true ∧ q.params.length = n + 1 := by
  simp only [essential, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  cases h with
  | typed _ h => rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h <;> exact ⟨by decide, _, rfl, rfl, rfl⟩
  | ordinary h _ _ _ => rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases h; exact ⟨by decide, _, rfl, rfl, rfl⟩)
  | property _ => obtain rfl : n = 1 := by simpa using hm
                  exact ⟨by decide, _, rfl, rfl, rfl⟩
  | keys _ => obtain rfl : n = 0 := by simpa using hm
              exact ⟨by decide, _, rfl, rfl, rfl⟩
  | immutable _ => obtain rfl : n = 1 := by simpa using hm
                   exact ⟨by decide, _, rfl, rfl, rfl⟩
  | stringProperty _ => obtain rfl : n = 1 := by simpa using hm
                        exact ⟨by decide, _, rfl, rfl, rfl⟩
  | stringDefine _ => obtain rfl : n = 2 := by simpa using hm
                      exact ⟨by decide, _, rfl, rfl, rfl⟩
  | stringKeys _ =>
    obtain rfl : n = 0 := by simpa using hm
    exact ⟨by decide, _, rfl, rfl, rfl⟩
  | arrayDefine _ _ _ _ =>
    obtain rfl : n = 2 := by simpa using hm
    exact ⟨by decide, _, rfl, rfl, rfl⟩

/-- What is known of a call that was seen, by the algorithm that the object's method is: `says`, between two stores in which control changed hands. The first of them has what there was when the call
was performed. -/
theorem Setting.seen_says (hr : IsRun P H at_ last) (h₀ : Sound P H (specs P) nobody c₀ (at_ 0)) (c : Seen P at_ o) (hj : c.ends ≤ last) (ho : IsFaithful P conv (at_ c.begins).store o) :
    Grows (at_ c.begins).store (at_ (c.begins + 1)).store ∧ c.begins + 1 < c.ends ∧ Settled P at_ (c.begins + 1) ∧ Settled P at_ c.ends ∧
      ∃ g, Serves P (at_ (c.begins + 1)).store o c.method g ∧ says P g (.obj o :: c.args) (at_ (c.begins + 1)).store (normal c.value) (at_ c.ends).store := by
  have arity := c.observes.arity
  obtain ⟨g, hm, hserves⟩ := ho.serves c.method (List.mem_map_of_mem arity)
  obtain ⟨hg, q, hq, hp, hl⟩ := hserves.steps arity
  have found : ∀ (E : Env M) σ, E.prog = P → M.field σ o c.method = M.field (at_ c.begins).store o c.method → internalMethodOf E σ o c.method = .alg g := fun E σ hE hf => by
    rcases hm with ⟨hm, he⟩ | hm
    · exact s.has.method hE (hf.trans hm) he
    · unfold internalMethodOf; rw [hf, hm]
  rcases s.called_method hr h₀ hj c.call found hg hq hp (by rw [hl]; rfl) ho.object with h | ⟨hgr, h, hij, h₁, h₂⟩
  · exact absurd rfl (not_limit h)
  · exact ⟨hgr, hij, h₁, h₂, g, hserves.stays ho.object (.of_grows hgr), h⟩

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

/-- spec 010 FR12 (§6.1.7.3): **the calls of a faithful object keep every rule.** `calls` are any calls of its essential internal methods in a run, in the order in which they returned. The object is a
faithful one when the first of them begins, and has no key twice then. What runs before, between and during the calls is any program. -/
theorem Setting.history_keeps (hr : IsRun P H at_ last) (h₀ : Sound P H (specs P) nobody c₀ (at_ 0)) (calls : List (Seen P at_ o)) (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last)
    (first : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsFaithful P conv (at_ c.begins).store o ∧ (M.propKeys (at_ c.begins).store o).Nodup) :
    ∀ r ∈ rules .undefined conv, keeps r (history calls) = true := by
  -- the object is a faithful one where each of them begins
  have all : ∀ c ∈ calls, IsFaithful P conv (at_ c.begins).store o ∧ (M.propKeys (at_ c.begins).store o).Nodup := by
    intro c hc
    obtain ⟨c₁, h₁, hmin⟩ := first_begins c calls hc
    obtain ⟨ho, hk⟩ := first c₁ h₁ hmin
    by_cases e : c₁.begins = c.begins
    · rw [← e]; exact ⟨ho, hk⟩
    · obtain ⟨hg, _, hset, _⟩ := s.seen_says hr h₀ c₁ (hlast c₁ h₁) ho
      have hle := hmin c hc
      have hs := (Stays.of_grows hg).trans (s.stays hr hset (m := c.begins) (by omega) (Nat.le_trans (Nat.le_of_lt c.call.before) (hlast c hc)))
      exact ⟨ho.stays hs, hs.keys o hk⟩
  -- the stores in which each of them begins and ends
  have begins (c : Seen P at_ o) (hc : c ∈ calls) : IsFaithful P conv (at_ (c.begins + 1)).store o ∧ (M.propKeys (at_ (c.begins + 1)).store o).Nodup := by
    obtain ⟨hg, _⟩ := s.seen_says hr h₀ c (hlast c hc) (all c hc).1
    have hs : Stays P _ _ := .of_grows hg
    exact ⟨(all c hc).1.stays hs, hs.keys o (all c hc).2⟩
  have ends (c : Seen P at_ o) (hc : c ∈ calls) : IsFaithful P conv (at_ c.ends).store o ∧ (M.propKeys (at_ c.ends).store o).Nodup := by
    obtain ⟨_, hij, h₁, _⟩ := s.seen_says hr h₀ c (hlast c hc) (all c hc).1
    have hs := s.stays hr h₁ (Nat.le_of_lt hij) (hlast c hc)
    exact ⟨(begins c hc).1.stays hs, hs.keys o (begins c hc).2⟩
  have h := (truth P conv o).keeps_in_time (undefined := .undefined) (converts := conv) (C := { c // c ∈ calls }) (fun c => c.1.begins) (fun c => c.1.ends) (fun c => ⟨_, begins c.1 c.2⟩)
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

/-- spec 010 FR12 (§6.1.7.3): **in every run of a program, the calls of a faithful object keep the rules for the essential internal methods.** The run starts with a main algorithm and nothing in the
store. `calls` are any calls of internal methods of the object that returned normally, in the order in which they returned, and the object is a faithful one when the first of them begins. -/
theorem Setting.program_keeps {main : AlgId} {args : List (Value M)} {h : H.State} (hs : start P H main args h = .ok (at_ 0)) (hn : (isOnlyNamed main || isOfItsObject main) = false) (hr : IsRun P H at_ last) (calls : List (Seen P at_ o))
    (order : (calls.map (·.ends)).Pairwise (· < ·)) (hlast : ∀ c ∈ calls, c.ends ≤ last) (first : ∀ c ∈ calls, (∀ c' ∈ calls, c.begins ≤ c'.begins) → IsFaithful P conv (at_ c.begins).store o) :
    ∀ r ∈ rules .undefined conv, keeps r (history calls) = true := by
  have h₀ := s.start_sound hs hn
  refine s.history_keeps hr h₀ calls order hlast fun c hc hmin => ⟨first c hc hmin, ?_⟩
  exact (s.stays hr h₀ (Nat.zero_le _) (Nat.le_trans (Nat.le_of_lt c.call.before) (hlast c hc))).keys o (start_keys hs o)

end

/-! ## The kinds of objects -/

/-- An object whose essential internal methods are those of ordinary objects (§10.1), which its slots don't replace. Only its [[SetPrototypeOf]] can be that of an immutable prototype exotic object
(§10.4.7), which `Object.prototype` is. -/
structure IsOrdinary (σ : M.Store) (o : Ref) : Prop where
  object : IsObject σ o
  methods : ∀ m ∈ [n%"GetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"GetOwnProperty", n%"DefineOwnProperty", n%"HasProperty", n%"Get", n%"Set", n%"Delete", n%"OwnPropertyKeys"],
    M.field σ o m = .absent
  setPrototype : M.field σ o n%"SetPrototypeOf" = .absent ∨ M.field σ o n%"SetPrototypeOf" = .alg n%"immutable prototype exotic object.[[SetPrototypeOf]]"
  /-- "Every ordinary object has … a corresponding internal slot named [[Extensible]]" (§10.1), which is a Boolean. -/
  extensible : ∃ b, M.field σ o n%"Extensible" = .bool b

/-- An ordinary object tells the truth, whatever the program reads as a Number. -/
theorem IsOrdinary.faithful {o : Ref} (h : IsOrdinary σ o) : IsFaithful P conv σ o := by
  have hp := h.methods n%"GetOwnProperty" (by decide)
  have other : ¬IsTyped σ o := not_typed (by rw [hp]; exact nofun)
  refine ⟨h.object, ⟨.inl hp, h.methods _ (by decide), h.extensible, fun k hk => (hk.elim (absurd (indexOf_ordinary hp k)) fun h => absurd h.1 other), fun ht => absurd ht other⟩, fun k v hc => (by unfold Invariants.converts at hc; rw [h.methods n%"DefineOwnProperty" (by decide)] at hc; cases hc), fun m hm => ?_⟩
  have ordinary {m : Name} {g : AlgId} (hm : M.field σ o m = .absent) (hg : ordinaryMethod m = some g) (h₁ : m ≠ n%"GetOwnProperty") (h₂ : m ≠ n%"OwnPropertyKeys") : ∃ g, HasMethod σ o m g ∧ Serves P σ o m g :=
    ⟨g, .inl ⟨hm, hg⟩, .ordinary hg h₁ h₂ fun ht => absurd ht other⟩
  simp only [essential, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · rcases h.setPrototype with hs | hs
    · exact ordinary hs rfl (by decide) (by decide)
    · exact ⟨_, .inr hs, .immutable (h.methods _ (by decide))⟩
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ⟨_, .inl ⟨hp, rfl⟩, .property hp⟩
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ⟨_, .inl ⟨h.methods _ (by decide), rfl⟩, .keys hp⟩

/-- "An object is a String exotic object (or simply, a String object) if its [[GetOwnProperty]], [[DefineOwnProperty]], and [[OwnPropertyKeys]] internal methods use the following implementations, and
its other essential internal methods use the definitions found in §10.1" (§10.4.3). It has a String of no more code units than there are array indices, and no property in the store where the String
has a code unit: StringCreate (§10.4.3.4) makes it without one, and its [[DefineOwnProperty]] puts none there. -/
structure IsStringObject (σ : M.Store) (o : Ref) : Prop where
  object : IsObject σ o
  methods : ∀ m ∈ [n%"GetPrototypeOf", n%"SetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"HasProperty", n%"Get", n%"Set", n%"Delete"], M.field σ o m = .absent
  property : M.field σ o n%"GetOwnProperty" = .alg n%"String exotic object.[[GetOwnProperty]]"
  define : M.field σ o n%"DefineOwnProperty" = .alg n%"String exotic object.[[DefineOwnProperty]]"
  keys : M.field σ o n%"OwnPropertyKeys" = .alg n%"String exotic object.[[OwnPropertyKeys]]"
  extensible : ∃ b, M.field σ o n%"Extensible" = .bool b
  text : ∃ t, M.field σ o n%"StringData" = .str t ∧ M.strLength t ≤ 4294967295 ∧ ∀ (k : M.Str) i, Prim.arrayIndex? k = some i → i < M.strLength t → M.prop σ o (.str k) = none

/-- A String object tells the truth, in a program that reads and writes indices as Numbers. -/
theorem IsStringObject.faithful (hr : ReadsNumbers P) (hi : ReadsIndices M P) {o : Ref} (h : IsStringObject σ o) : IsFaithful P conv σ o := by
  obtain ⟨t, ht, hl, free⟩ := h.text
  have string : IsString P σ o := ⟨hr, hi, h.property, t, ht, hl⟩
  have other : ¬IsTyped σ o := not_typed (by rw [h.property]; intro e; injection e with e; exact absurd e (by decide))
  refine ⟨h.object, ⟨.inr (.inl string), h.methods _ (by decide), h.extensible, fun k hk => ?_, fun ht => absurd ht other⟩, fun k v hc => (by unfold Invariants.converts at hc; rw [h.define] at hc; cases hc), fun m hm => ?_⟩
  · replace hk : indexOf σ o k ≠ none := hk.elim id fun h => absurd h.1 other
    rw [indexOf_string h.property ht] at hk
    obtain ⟨s, i, rfl, hs, hlt⟩ := unit_index.1 hk
    exact free s i hs hlt
  have ordinary {m : Name} {g : AlgId} (hm : M.field σ o m = .absent) (hg : ordinaryMethod m = some g) (h₁ : m ≠ n%"GetOwnProperty") (h₂ : m ≠ n%"OwnPropertyKeys") : ∃ g, HasMethod σ o m g ∧ Serves P σ o m g :=
    ⟨g, .inl ⟨hm, hg⟩, .ordinary hg h₁ h₂ fun ht => absurd ht other⟩
  simp only [essential, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ⟨_, .inr h.property, .stringProperty string⟩
  · exact ⟨_, .inr h.define, .stringDefine string⟩
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ⟨_, .inr h.keys, .stringKeys string⟩

/-- "An object is an Array exotic object (or simply, an Array) if its [[DefineOwnProperty]] internal method uses the following implementation, and its other essential internal methods use the
definitions found in §10.1" (§10.4.2). -/
structure IsArray (σ : M.Store) (o : Ref) : Prop where
  object : IsObject σ o
  methods : ∀ m ∈ [n%"GetPrototypeOf", n%"SetPrototypeOf", n%"IsExtensible", n%"PreventExtensions", n%"GetOwnProperty", n%"HasProperty", n%"Get", n%"Set", n%"Delete", n%"OwnPropertyKeys"],
    M.field σ o m = .absent
  define : M.field σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]"
  extensible : ∃ b, M.field σ o n%"Extensible" = .bool b

/-- The values of which an array makes another one before it compares it: for `length`, those that are no Numbers, and *-0* (§10.4.2.4, docs/spec-issues/array-length-as-another-value.md). -/
def lengthAsNumber (k : Key M.toSorts) (v : LanguageValue M.toSorts) : Bool := M.keyIs k lengthKey && !isNumber v.val

/-- An array tells the truth, in a program that reads and writes Numbers as §7.1 says, and in a model with room for 2^32. -/
theorem IsArray.faithful (hr : ReadsNumbers P) (bits : 64 ≤ M.limits.bigIntBits) {o : Ref} (h : IsArray σ o) : IsFaithful P lengthAsNumber σ o := by
  have hp := h.methods n%"GetOwnProperty" (by decide)
  have other : ¬IsTyped σ o := not_typed (by rw [hp]; exact nofun)
  refine ⟨h.object, ⟨.inl hp, h.methods _ (by decide), h.extensible, fun k hk => (hk.elim (absurd (indexOf_ordinary hp k)) fun h => absurd h.1 other), fun ht => absurd ht other⟩, fun k v hc => ?_, fun m hm => ?_⟩
  · unfold Invariants.converts at hc
    rw [h.define] at hc
    simp only [Nat.beq_refl, Bool.true_and] at hc; exact hc
  have ordinary {m : Name} {g : AlgId} (hm : M.field σ o m = .absent) (hg : ordinaryMethod m = some g) (h₁ : m ≠ n%"GetOwnProperty") (h₂ : m ≠ n%"OwnPropertyKeys") : ∃ g, HasMethod σ o m g ∧ Serves P σ o m g :=
    ⟨g, .inl ⟨hm, hg⟩, .ordinary hg h₁ h₂ fun ht => absurd ht other⟩
  simp only [essential, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ⟨_, .inl ⟨hp, rfl⟩, .property hp⟩
  · exact ⟨_, .inr h.define, .arrayDefine hr bits hp h.define⟩
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide)
  · exact ⟨_, .inl ⟨h.methods _ (by decide), rfl⟩, .keys hp⟩

/-- "An object is a TypedArray if its [[PreventExtensions]], [[GetOwnProperty]], [[HasProperty]], [[DefineOwnProperty]], [[Get]], [[Set]], [[Delete]], and [[OwnPropertyKeys]], internal methods use the
definitions in this section, and its other essential internal methods use the definitions found in …" §10.1 (§10.4.5). This one is complete: it has its internal slots, and its buffer is an
ArrayBuffer, or a SharedArrayBuffer whose length can't grow. TypedArrayCreate (§10.4.5.11) makes it extensible and without properties, its [[DefineOwnProperty]] puts none in the store for a Number,
and its [[PreventExtensions]] leaves it extensible when its length isn't fixed. -/
structure IsTypedArray (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop where
  object : IsObject σ o
  methods : ∀ m ∈ [n%"GetPrototypeOf", n%"SetPrototypeOf", n%"IsExtensible"], M.field σ o m = .absent
  definitions : ∀ p ∈ typedMethods, M.field σ o p.1 = .alg p.2
  extensible : ∃ b, M.field σ o n%"Extensible" = .bool b
  /-- The name of a constructor in Table 67, which has a size beside it. -/
  name : ∃ t, M.field σ o n%"TypedArrayName" = .str t ∧ 0 < elementSize P (.str t : Value M)
  length : M.field σ o n%"ArrayLength" = .enum n%"auto" ∨ ∃ n : Nat, M.field σ o n%"ArrayLength" = .math (.int n)
  start : ∃ n : Nat, M.field σ o n%"ByteOffset" = .math (.int n)
  /-- The buffer has its length in a slot, and when it can be resized, its bytes are its own. -/
  buffer : ∃ u, M.field σ o n%"ViewedArrayBuffer" = .obj u ∧ IsObject σ u ∧ M.field σ u n%"ArrayBufferByteLengthData" = .absent ∧ IsSmall (M.field σ u n%"ArrayBufferByteLength") ∧
    (M.field σ u n%"ArrayBufferMaxByteLength" = .absent ∨ IsOwnBlock σ (M.field σ u n%"ArrayBufferData"))
  free : ∀ k, IsNumeric P k → M.prop σ o k = none
  settled : IsClosed σ o → HasFixedLength σ o

/-- A TypedArray tells the truth, in a program that reads and writes indices as Numbers. -/
theorem IsTypedArray.faithful (hr : ReadsNumbers P) (hi : ReadsIndices M P) {o : Ref} (h : IsTypedArray P σ o) : IsFaithful P conv σ o := by
  have has {m : Name} {g : AlgId} (hm : find? m typedMethods = some g) : M.field σ o m = .alg g := by
    exact h.definitions _ (mem_of_find? hm)
  have typed : IsTyped σ o := ⟨has rfl, has rfl, has rfl⟩
  have seated : IsSeated P σ o := ⟨hr, hi, typed, h.name, h.length, h.start, h.buffer⟩
  refine ⟨h.object, ⟨.inr (.inr seated), h.methods _ (by decide), h.extensible, fun k hk => ?_, fun _ => h.settled⟩,
    fun k v hc => (by unfold Invariants.converts at hc; rw [has (m := n%"DefineOwnProperty") rfl] at hc; cases hc), fun m hm => ?_⟩
  · rcases hk with hk | ⟨_, hk⟩
    · exact absurd (indexOf_typed typed k) hk
    · exact h.free k hk
  have ordinary {m : Name} {g : AlgId} (hm : M.field σ o m = .absent) (hg : ordinaryMethod m = some g) (h₁ : m ≠ n%"GetOwnProperty") (h₂ : m ≠ n%"OwnPropertyKeys") (h₃ : find? m typedMethods = none) :
      ∃ g, HasMethod σ o m g ∧ Serves P σ o m g := ⟨g, .inl ⟨hm, hg⟩, .ordinary hg h₁ h₂ fun _ => h₃⟩
  have its {m : Name} {g : AlgId} (hm : find? m typedMethods = some g) : ∃ g, HasMethod σ o m g ∧ Serves P σ o m g := ⟨g, .inr (has hm), .typed seated hm⟩
  simp only [essential, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide) rfl
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide) rfl
  · exact ordinary (h.methods _ (by decide)) rfl (by decide) (by decide) rfl
  all_goals exact its rfl

end EcmaEngine.Invariants
