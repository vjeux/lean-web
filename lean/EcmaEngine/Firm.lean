import EcmaEngine.Additions
import EcmaEngine.PropertyCorrect
import EcmaEngine.Canonical

/-!
# What stays in the store, whatever runs (§6.1.7.3)

`Stays` has what the invariants of the essential internal methods say of the store itself: an object that can't be extended stays one, with its prototype and without the properties that it has not,
and a property that is not configurable stays as it is, but for the value of one that can be written. A String object has properties besides: the code units of its String (`unitOf`), which are in no
store. Here every operation of the store is asked whether it keeps that: all but those that change [[Extensible]], [[Prototype]] and properties do, whatever they write, and these do under a condition,
which the steps that call them have to see to.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {P : Machine.Program} {σ σ₁ σ₂ σ' : M.Store}

/-- What an attribute says of a property. -/
def isFixed : Property M.toSorts → Bool
  | .data _ _ _ c | .accessor _ _ _ c => !c

/-- Two values are the same by SameValue (§7.2.9). A model can have several Numbers that no operation tells apart, so this says less than that they are equal. -/
def Same (v w : Value M) : Prop := compared .value v w = true

/-- What a property that is not configurable can become: nothing else, but that one that can be written gets another value, or can't be written any more. -/
def IsStill (p p' : Property M.toSorts) : Prop :=
  match p, p' with
  | .data v w e _, .data v' w' e' c' => e' = e ∧ c' = false ∧ (w = false → w' = false ∧ Same v.val v'.val)
  | .accessor g s e _, .accessor g' s' e' c' => Same g.val g'.val ∧ Same s.val s'.val ∧ e' = e ∧ c' = false
  | _, _ => False

theorem Same.refl (v : LanguageValue M.toSorts) : Same v.val v.val := by
  have hv := v.isLanguageValue
  unfold Same compared
  cases h : v.val <;> first
    | (rw [h] at hv; cases hv; done)
    | rfl
    | (show (M.numIs _ _) = true; exact (M.laws.numIs_iff _ _).2 rfl)
    | (show (M.bigIs _ _) = true; exact (M.laws.bigIs_iff _ _).2 rfl)
    | (show (M.strIs _ _) = true; exact (M.laws.strIs_iff _ _).2 rfl)
    | (show Nat.beq _ _ = true; exact Nat.beq_refl _)
    | (rename_i b; cases b <;> rfl)

/-- What the two values can be that are the same: equal ones, or two Numbers or BigInts that stand for the same. -/
theorem same_cases {v w : Value M} (h : Same v w) : v = w ∨ (∃ x y, v = .num x ∧ w = .num y ∧ M.numView x = M.numView y) ∨ ∃ x y, v = .big x ∧ w = .big y ∧ M.bigInt x = M.bigInt y := by
  unfold Same compared at h
  cases v <;> cases w <;> first
    | (cases h; done)
    | exact .inl rfl
    | exact .inr (.inl ⟨_, _, rfl, rfl, (M.laws.numIs_iff _ _).1 h⟩)
    | exact .inr (.inr ⟨_, _, rfl, rfl, (M.laws.bigIs_iff _ _).1 h⟩)
    | exact .inl (congrArg _ (M.laws.strUnits_inj _ _ ((M.laws.strIs_iff _ _).1 h)))
    | exact .inl (congrArg _ (Nat.eq_of_beq_eq_true h))
    | (rename_i b c; cases b <;> cases c <;> first | exact .inl rfl | cases h)

theorem Same.trans {u v w : Value M} (h : Same u v) (h' : Same v w) : Same u w := by
  rcases same_cases h with rfl | ⟨x, y, rfl, rfl, e⟩ | ⟨x, y, rfl, rfl, e⟩
  · exact h'
  · rcases same_cases h' with rfl | ⟨x', y', e₁, rfl, e'⟩ | ⟨x', y', e₁, _⟩
    · exact h
    · cases e₁; exact (M.laws.numIs_iff _ _).2 (e.trans e')
    · cases e₁
  · rcases same_cases h' with rfl | ⟨x', y', e₁, _⟩ | ⟨x', y', e₁, rfl, e'⟩
    · exact h
    · cases e₁
    · cases e₁; exact (M.laws.bigIs_iff _ _).2 (e.trans e')

theorem Same.symm {v w : Value M} (h : Same v w) : Same w v := by
  rcases same_cases h with rfl | ⟨x, y, rfl, rfl, e⟩ | ⟨x, y, rfl, rfl, e⟩
  · exact h
  · exact (M.laws.numIs_iff _ _).2 e.symm
  · exact (M.laws.bigIs_iff _ _).2 e.symm

theorem IsStill.refl {p : Property M.toSorts} (h : isFixed p = true) : IsStill p p := by
  cases p <;> (unfold isFixed at h; simp only [Bool.not_eq_true'] at h; subst h)
  · exact ⟨rfl, rfl, fun h => ⟨h, .refl _⟩⟩
  · exact ⟨.refl _, .refl _, rfl, rfl⟩

theorem IsStill.fixed {p p' : Property M.toSorts} (h : IsStill p p') : isFixed p' = true := by
  cases p <;> cases p' <;> first | exact h.elim | (unfold isFixed; simp only [Bool.not_eq_true']; first | exact h.2.1 | exact h.2.2.2)

theorem IsStill.trans {p p' p'' : Property M.toSorts} (h : IsStill p p') (h' : IsStill p' p'') : IsStill p p'' := by
  cases p <;> cases p' <;> first | exact h.elim | (cases p'' <;> first | exact h'.elim | skip)
  · exact ⟨h'.1.trans h.1, h'.2.1, fun hw => ⟨(h'.2.2 (h.2.2 hw).1).1, (h.2.2 hw).2.trans (h'.2.2 (h.2.2 hw).1).2⟩⟩
  · exact ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2⟩

/-- Whether [[Extensible]] of an object is *false*. -/
def IsClosed (σ : M.Store) (o : Ref) : Prop := M.field σ o n%"Extensible" = .bool false

/-- There is an object at this address. -/
def IsObject (σ : M.Store) (o : Ref) : Prop := M.kind σ o = some n%"Object"

/-- The essential internal methods (§6.1.7.2, Table 4), and with [[Extensible]], [[Prototype]] and [[StringData]] all fields that the invariants speak of. -/
def isGuarded (f : Name) : Bool :=
  Nat.beq f n%"Extensible" || Nat.beq f n%"Prototype" || Nat.beq f n%"GetPrototypeOf" || Nat.beq f n%"SetPrototypeOf" || Nat.beq f n%"IsExtensible" || Nat.beq f n%"PreventExtensions" ||
    Nat.beq f n%"GetOwnProperty" || Nat.beq f n%"DefineOwnProperty" || Nat.beq f n%"HasProperty" || Nat.beq f n%"Get" || Nat.beq f n%"Set" || Nat.beq f n%"Delete" || Nat.beq f n%"OwnPropertyKeys" || Nat.beq f n%"StringData"

/-- The program reads Numbers in keys in a way that is settled (`Canon`): the steps behind CanonicalNumericIndexString only calculate, and no |StringNumericLiteral| has an early error, whatever the
parser makes of it. -/
structure ReadsNumbers (P : Machine.Program) : Prop where
  steady : ∀ g ∈ [n%"Number::toString", n%"RoundMVResult"], Steady P g
  rules : ∀ table n r n', P.sdos.find? n%"StringNumericValue" = some table → findRule table n = some (r, n') → Steady P r.proc
  settled : IsSettled P
  early : ∀ {M : Model} (t : M.Str) (root : ParseNode) (tree : Ref), parsedNumber P t = .ok root → earlyErrorClosures (M := M) P tree (root.earlyErrorNodes false []) = []
  points : Points.HasPoints P

/-- The parser reads the decimal digits of an index as that number, where it gives a tree for them, and it doesn't refuse them. The model has room for such a text (spec 004 FR1). -/
structure ReadsIndices (M : Model) (P : Machine.Program) : Prop where
  keys : Keys.HasKeys P
  bits : 64 ≤ M.limits.bigIntBits
  room : 21 ≤ M.limits.stringLength
  index : ∀ (t : M.Str) (i : Nat), Prim.arrayIndex? t = some i → match parsedNumber P t with
    | .ok root => wholeOf root = some i
    | .error (.syntaxError _) => False
    | .error _ => True

/-- The property that a String has for a key that is one of its indices (§10.4.3.5): one code unit, which can't be changed. -/
def unitOf (s : M.Str) : Key M.toSorts → Option (Property M.toSorts)
  | .str t => match Prim.arrayIndex? t with
    | some i => match Nat.blt i (M.strLength s) with
      | true => some (.data ⟨.str (M.strSub s i (i + 1)), rfl⟩ false true false)
      | false => none
    | none => none
  | .sym _ => none

/-- The property that a String object has for a key besides those in the store (§10.4.3). -/
def indexOf (σ : M.Store) (o : Ref) (k : Key M.toSorts) : Option (Property M.toSorts) :=
  match M.field σ o n%"GetOwnProperty", M.field σ o n%"StringData" with
  | .alg g, .str s => match Nat.beq g n%"String exotic object.[[GetOwnProperty]]" with
    | true => unitOf s k
    | false => none
  | _, _ => none

/-- The own property of an object whose [[GetOwnProperty]] is the one of ordinary objects or of String objects. The program is a parameter for the objects that come next: which keys are Numbers, and
no properties of a TypedArray, is what its steps find. -/
def own (_ : Machine.Program) (σ : M.Store) (o : Ref) (k : Key M.toSorts) : Option (Property M.toSorts) := (M.prop σ o k).or (indexOf σ o k)

/-- A String object: its [[GetOwnProperty]] is that of §10.4.3, and it has a String of no more code units than there are array indices, in a program that reads and writes these as Numbers. -/
structure IsString (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop where
  numbers : ReadsNumbers P
  indices : ReadsIndices M P
  property : M.field σ o n%"GetOwnProperty" = .alg n%"String exotic object.[[GetOwnProperty]]"
  text : ∃ s, M.field σ o n%"StringData" = .str s ∧ M.strLength s ≤ 4294967295

/-- Whether the [[GetOwnProperty]] of an object says what is in the store, and the indices of its String when it is a String object. -/
def Owns (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop := M.field σ o n%"GetOwnProperty" = .absent ∨ IsString P σ o

/-- What has a field is there. -/
theorem there_of_field {o : Ref} {f : Name} (h : M.field σ o f ≠ .absent) : There σ o := fun hn => h (by
  rw [M.laws.fields_eq, show M.fields σ o = [] from congrArg Contents.fields hn]; rfl)

/-- A code unit of a String is a data property, and fixed. -/
theorem unitOf_data {s : M.Str} {k : Key M.toSorts} {p : Property M.toSorts} (h : unitOf s k = some p) : ∃ v, p = .data v false true false := by
  unfold unitOf at h
  repeat' split at h
  · cases h; exact ⟨_, rfl⟩
  all_goals cases h

theorem indexOf_unit {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : indexOf σ o k = some p) : ∃ s, M.field σ o n%"StringData" = .str s ∧ unitOf s k = some p := by
  unfold indexOf at h
  split at h
  · next hs => split at h <;> first | exact ⟨_, hs, h⟩ | cases h
  · cases h

theorem indexOf_string {o : Ref} {s : M.Str} (h : M.field σ o n%"GetOwnProperty" = .alg n%"String exotic object.[[GetOwnProperty]]") (hs : M.field σ o n%"StringData" = .str s) (k : Key M.toSorts) :
    indexOf σ o k = unitOf s k := by unfold indexOf; rw [h, hs]

theorem indexOf_fixed {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : indexOf σ o k = some p) : isFixed p = true := by
  obtain ⟨s, _, h⟩ := indexOf_unit h
  obtain ⟨v, rfl⟩ := unitOf_data h; rfl

theorem indexOf_ordinary {o : Ref} (h : M.field σ o n%"GetOwnProperty" = .absent) (k : Key M.toSorts) : indexOf σ o k = none := by unfold indexOf; rw [h]

theorem own_ordinary {o : Ref} (h : M.field σ o n%"GetOwnProperty" = .absent) (k : Key M.toSorts) : own P σ o k = M.prop σ o k := by unfold own; rw [indexOf_ordinary h, Option.or_none]

theorem own_prop {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : M.prop σ o k = some p) : own P σ o k = some p := by unfold own; rw [h]; rfl

theorem own_none {o : Ref} {k : Key M.toSorts} : own P σ o k = none ↔ M.prop σ o k = none ∧ indexOf σ o k = none := by unfold own; exact Option.or_eq_none_iff

/-- A property that isn't in the store is an index of a String, and fixed. -/
theorem own_index {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : M.prop σ o k = none) (hp : own P σ o k = some p) : indexOf σ o k = some p := by unfold own at hp; rw [h] at hp; exact hp

theorem indexOf_same {o : Ref} (h : M.field σ' o n%"GetOwnProperty" = M.field σ o n%"GetOwnProperty") (h' : M.field σ' o n%"StringData" = M.field σ o n%"StringData") (k : Key M.toSorts) : indexOf σ' o k = indexOf σ o k := by
  unfold indexOf; rw [h, h']

/-- An object whose properties are those of `own`, and that can be extended when the store says so: its [[GetOwnProperty]] is that of ordinary objects or of String objects, its [[IsExtensible]] that
of ordinary ones, and it has the "corresponding internal slot named [[Extensible]]" (§10.1). A String object has nothing in the store for an index of its String. -/
structure IsPlain (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop where
  owns : Owns P σ o
  asks : M.field σ o n%"IsExtensible" = .absent
  slot : ∃ b, M.field σ o n%"Extensible" = .bool b
  apart : ∀ k, indexOf σ o k ≠ none → M.prop σ o k = none

/-- What the store `σ'` keeps of every object that there is in `σ`. -/
structure Stays (P : Machine.Program) (σ σ' : M.Store) : Prop where
  kind : ∀ r, M.kind σ r ≠ none → M.kind σ' r = M.kind σ r
  method : ∀ o f, IsObject σ o → isGuarded f = true → f ≠ n%"Extensible" → f ≠ n%"Prototype" → M.field σ' o f = M.field σ o f
  extensible : ∀ o, IsObject σ o → M.field σ' o n%"Extensible" = M.field σ o n%"Extensible" ∨ IsClosed σ' o
  prototype : ∀ o, IsObject σ o → IsClosed σ o → M.field σ' o n%"Prototype" = M.field σ o n%"Prototype"
  absent : ∀ o k, IsObject σ o → IsPlain P σ o → IsClosed σ o ∨ indexOf σ o k ≠ none → M.prop σ o k = none → M.prop σ' o k = none
  fixed : ∀ o k p, IsObject σ o → IsPlain P σ o → M.prop σ o k = some p → isFixed p = true → ∃ p', M.prop σ' o k = some p' ∧ IsStill p p'
  keys : ∀ r, (M.propKeys σ r).Nodup → (M.propKeys σ' r).Nodup

theorem Stays.closed (h : Stays P σ σ') (o : Ref) (ho : IsObject σ o) (hc : IsClosed σ o) : IsClosed σ' o := (h.extensible o ho).elim (fun e => e.trans hc) id

theorem IsObject.there {o : Ref} (h : IsObject σ o) : There σ o := there_of_kind (by rw [show M.kind σ o = _ from h]; exact nofun)

theorem Stays.object (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) : IsObject σ' o := (h.kind o (by rw [show M.kind σ o = _ from ho]; exact nofun)).trans ho

theorem Stays.index (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (k : Key M.toSorts) : indexOf σ' o k = indexOf σ o k :=
  indexOf_same (h.method o _ ho (by decide) (by decide) (by decide)) (h.method o _ ho (by decide) (by decide) (by decide)) k

theorem Owns.same {o : Ref} (hp : Owns P σ o) (h : M.field σ' o n%"GetOwnProperty" = M.field σ o n%"GetOwnProperty") (h' : M.field σ' o n%"StringData" = M.field σ o n%"StringData") : Owns P σ' o := by
  exact hp.imp h.trans fun hp => ⟨hp.numbers, hp.indices, h.trans hp.property, hp.text.imp fun _ ⟨h₁, h₂⟩ => ⟨h'.trans h₁, h₂⟩⟩

theorem Stays.owns (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (hp : Owns P σ o) : Owns P σ' o :=
  hp.same (h.method o _ ho (by decide) (by decide) (by decide)) (h.method o _ ho (by decide) (by decide) (by decide))

theorem Stays.plain (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (hp : IsPlain P σ o) : IsPlain P σ' o :=
  ⟨h.owns ho hp.owns, (h.method o _ ho (by decide) (by decide) (by decide)).trans hp.asks,
    (h.extensible o ho).elim (fun e => hp.slot.imp fun _ h => e.trans h) fun hc => ⟨_, hc⟩,
    fun k hk => by rw [h.index ho] at hk; exact h.absent o k ho hp (.inr hk) (hp.apart k hk)⟩

theorem Stays.refl (σ : M.Store) : Stays P σ σ :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => .inl rfl, fun _ _ _ => rfl, fun _ _ _ _ _ h => h, fun _ _ p _ _ h hf => ⟨p, h, .refl hf⟩, fun _ h => h⟩

theorem Stays.trans (h : Stays P σ σ₁) (h' : Stays P σ₁ σ₂) : Stays P σ σ₂ where
  kind r hr := (h'.kind r (by rw [h.kind r hr]; exact hr)).trans (h.kind r hr)
  method o f ho hf he hp := (h'.method o f (h.object ho) hf he hp).trans (h.method o f ho hf he hp)
  extensible o ho := by
    rcases h'.extensible o (h.object ho) with e | hc
    · rcases h.extensible o ho with e' | hc
      · exact .inl (e.trans e')
      · exact .inr (e.trans hc)
    · exact .inr hc
  prototype o ho hc := (h'.prototype o (h.object ho) (h.closed o ho hc)).trans (h.prototype o ho hc)
  absent o k ho hl hc hk := h'.absent o k (h.object ho) (h.plain ho hl) (hc.imp (h.closed o ho) fun hi => by rw [h.index ho]; exact hi) (h.absent o k ho hl hc hk)
  fixed o k p ho hl hp hf := by
    obtain ⟨p', hp', hs⟩ := h.fixed o k p ho hl hp hf
    obtain ⟨p'', hp'', hs'⟩ := h'.fixed o k p' (h.object ho) (h.plain ho hl) hp' hs.fixed
    exact ⟨p'', hp'', hs.trans hs'⟩
  keys r hr := h'.keys r (h.keys r hr)

theorem Stays.of_keeps (h : Keeps σ σ') (hk : ∀ r, (M.propKeys σ r).Nodup → (M.propKeys σ' r).Nodup) : Stays P σ σ' where
  kind _ hr := Properties.kept_kind h (there_of_kind hr)
  method _ f ho _ _ _ := Properties.kept_field h ho.there f
  extensible _ ho := .inl (Properties.kept_field h ho.there _)
  prototype _ ho _ := Properties.kept_field h ho.there _
  absent _ k ho _ _ hk := (Properties.kept_prop h ho.there k).trans hk
  fixed _ k p ho _ hp hf := ⟨p, (Properties.kept_prop h ho.there k).trans hp, .refl hf⟩
  keys := hk

theorem Stays.of_same (h : M.Same σ σ') : Stays P σ σ' := .of_keeps (fun r _ => h r) fun r hr => by rw [show M.propKeys σ' r = M.propKeys σ r from congrArg Contents.propKeys (h r)]; exact hr

theorem Stays.of_grows (h : Grows σ σ') : Stays P σ σ' := .of_keeps h.keeps h.keys

/-! ## Writes to one address -/

theorem field_of (σ : M.Store) (r : Ref) (f : Name) : M.field σ r f = (find? f (M.contents σ r).fields).getD .absent := M.laws.fields_eq σ r f

/-- A write keeps what it has to keep when it does so at its own address, as far as there is an object. -/
theorem Stays.of_changed {r : Ref} {c : Contents M.toSorts} (h : M.Changed σ σ' r c) (hk : c.kind = M.kind σ r)
    (method : IsObject σ r → ∀ f, isGuarded f = true → f ≠ n%"Extensible" → f ≠ n%"Prototype" → (find? f c.fields).getD .absent = M.field σ r f)
    (extensible : IsObject σ r → (find? n%"Extensible" c.fields).getD .absent = M.field σ r n%"Extensible" ∨ (find? n%"Extensible" c.fields).getD .absent = .bool false)
    (prototype : IsObject σ r → IsClosed σ r → (find? n%"Prototype" c.fields).getD .absent = M.field σ r n%"Prototype")
    (absent : IsObject σ r → IsPlain P σ r → ∀ k, IsClosed σ r ∨ indexOf σ r k ≠ none → M.prop σ r k = none → c.prop k = none)
    (fixed : IsObject σ r → IsPlain P σ r → ∀ k p, M.prop σ r k = some p → isFixed p = true → ∃ p', c.prop k = some p' ∧ IsStill p p')
    (keys : (M.propKeys σ r).Nodup → c.propKeys.Nodup) : Stays P σ σ' := by
  have at_ : M.contents σ' r = c := by rw [h r, ite_eq_left rfl]
  have other {s : Ref} (ne : s ≠ r) : M.contents σ' s = M.contents σ s := by rw [h s, ite_eq_right ne]
  refine ⟨fun s _ => ?_, fun s f hs hf he hp => ?_, fun s hs => ?_, fun s hs hc => ?_, fun s k hs hl hc hn => ?_, fun s k p hs hl hp hf => ?_, fun s hs => ?_⟩ <;> by_cases e : s = r
  · subst e; exact (congrArg Contents.kind at_).trans hk
  · exact congrArg Contents.kind (other e)
  · subst e; rw [field_of σ', at_]; exact method hs f hf he hp
  · rw [field_of σ', other e]; exact (field_of σ s f).symm
  · subst e; unfold IsClosed; rw [field_of σ', at_]; exact extensible hs
  · left; rw [field_of σ', other e, ← field_of σ]
  · subst e; rw [field_of σ', at_]; exact prototype hs hc
  · rw [field_of σ', other e]; exact (field_of σ s _).symm
  · subst e; exact (congrFun (congrArg Contents.prop at_) k).trans (absent hs hl k hc hn)
  · exact (congrFun (congrArg Contents.prop (other e)) k).trans hn
  · subst e
    obtain ⟨p', h₁, h₂⟩ := fixed hs hl k p hp hf
    exact ⟨p', (congrFun (congrArg Contents.prop at_) k).trans h₁, h₂⟩
  · exact ⟨p, (congrFun (congrArg Contents.prop (other e)) k).trans hp, .refl hf⟩
  · subst e; show (M.contents σ' s).propKeys.Nodup; rw [at_]; exact keys hs
  · show (M.contents σ' s).propKeys.Nodup; rw [other e]; exact hs

/-- A write to what was no object when the activation got control, whatever it is. -/
theorem Stays.elsewhere (h : Stays P σ σ₁) {r : Ref} {c : Contents M.toSorts} (hn : M.kind σ r ≠ some n%"Object") (hc : M.Changed σ₁ σ₂ r c) (hk : c.kind = M.kind σ₁ r)
    (keys : (M.propKeys σ₁ r).Nodup → c.propKeys.Nodup) : Stays P σ σ₂ := by
  have other {s : Ref} (ne : s ≠ r) : M.contents σ₂ s = M.contents σ₁ s := by rw [hc s, ite_eq_right ne]
  have ne {s : Ref} (hs : IsObject σ s) : s ≠ r := by rintro rfl; exact hn hs
  have field {s : Ref} (hs : IsObject σ s) (f : Name) : M.field σ₂ s f = M.field σ₁ s f := by rw [field_of σ₂, other (ne hs)]; exact (field_of σ₁ s f).symm
  have prop {s : Ref} (hs : IsObject σ s) (k : Key M.toSorts) : M.prop σ₂ s k = M.prop σ₁ s k := congrFun (congrArg Contents.prop (other (ne hs))) k
  refine ⟨fun s hs => ?_, fun s f hs hf he hp => (field hs f).trans (h.method s f hs hf he hp), fun s hs => by unfold IsClosed; rw [field hs]; exact h.extensible s hs,
    fun s hs hc => (field hs _).trans (h.prototype s hs hc), fun s k hs hl hc hk => (prop hs k).trans (h.absent s k hs hl hc hk), fun s k p hs hl hp hf => ?_, fun s hs => ?_⟩
  · refine Eq.trans ?_ (h.kind s hs)
    by_cases e : s = r
    · subst e; exact (congrArg Contents.kind ((hc s).trans (ite_eq_left rfl))).trans hk
    · exact congrArg Contents.kind (other e)
  · obtain ⟨p', h₁, h₂⟩ := h.fixed s k p hs hl hp hf
    exact ⟨p', (prop hs k).trans h₁, h₂⟩
  · have hs := h.keys s hs
    show (M.contents σ₂ s).propKeys.Nodup
    by_cases e : s = r
    · subst e; rw [hc s, ite_eq_left rfl]; exact keys hs
    · rw [other e]; exact hs

/-! ## Writes that no invariant speaks of -/

theorem setField_stays {r : Ref} {f : Name} {v : Value M} (h : isGuarded f = false) : Stays P σ (M.setField σ r f v) := by
  by_cases hk : M.kind σ r = none
  · exact .of_same ((M.laws.written_nowhere σ r hk).1 f v)
  have same (g : Name) (hg : isGuarded g = true) : (find? g (setIn f v (M.fields σ r))).getD .absent = M.field σ r g := by
    rw [find?_setIn, ite_eq_right (by rintro rfl; rw [h] at hg; cases hg)]; exact (M.laws.fields_eq σ r g).symm
  exact .of_changed (M.laws.setField_eq σ r f v hk) rfl (fun _ g hg _ _ => same g hg) (fun _ => .inl (same _ (by decide))) (fun _ _ => same _ (by decide)) (fun _ _ _ _ h => h)
    (fun _ _ k p hp hf => ⟨p, hp, .refl hf⟩) id

/-- A write to a Record, or to an object that the activation has just made. -/
theorem setField_elsewhere (h : Stays P σ σ₁) {r : Ref} (hn : M.kind σ r ≠ some n%"Object") {f : Name} {v : Value M} : Stays P σ (M.setField σ₁ r f v) := by
  by_cases hk : M.kind σ₁ r = none
  · exact h.trans (.of_same ((M.laws.written_nowhere σ₁ r hk).1 f v))
  · exact h.elsewhere hn (M.laws.setField_eq σ₁ r f v hk) rfl id

theorem key_eq {k k' : Key M.toSorts} (h : M.keyIs k' k = true) : k' = k := by
  cases k' <;> cases k <;> first
    | exact congrArg Key.str (M.laws.strUnits_inj _ _ ((M.laws.strIs_iff _ _).1 h))
    | exact congrArg Key.sym (Nat.eq_of_beq_eq_true h)
    | cases h

theorem key_refl (k : Key M.toSorts) : M.keyIs k k = true := by
  cases k with
  | str s => exact (M.laws.strIs_iff _ _).2 rfl
  | sym r => exact Nat.beq_refl r

/-- A property more, or another one in the place of one. -/
theorem setProp_keys {r : Ref} {k : Key M.toSorts} (h : (M.propKeys σ r).Nodup) : (if (M.propKeys σ r).any (M.keyIs k) then M.propKeys σ r else M.propKeys σ r ++ [k]).Nodup := by
  split
  · exact h
  · next hn =>
    refine List.nodup_append.2 ⟨h, List.nodup_cons.2 ⟨nofun, .nil⟩, fun a ha b hb e => hn ?_⟩
    obtain rfl := List.mem_singleton.1 hb
    subst e
    exact List.any_eq_true.2 ⟨a, ha, key_refl a⟩

theorem setProp_elsewhere (h : Stays P σ σ₁) {r : Ref} (hn : M.kind σ r ≠ some n%"Object") {k : Key M.toSorts} {p : Property M.toSorts} : Stays P σ (M.setProp σ₁ r k p) := by
  by_cases hk : M.kind σ₁ r = none
  · exact h.trans (.of_same ((M.laws.written_nowhere σ₁ r hk).2.2.2.2.2.2.1 k p))
  · exact h.elsewhere hn (M.laws.setProp_eq σ₁ r k p hk) rfl setProp_keys

section
variable (σ) (r : Ref)

theorem rest_stays {c : Contents M.toSorts} (h : M.kind σ r = none → M.Same σ σ') (h' : M.kind σ r ≠ none → M.Changed σ σ' r c) (hk : c.kind = M.kind σ r) (hf : c.fields = M.fields σ r)
    (hp : c.prop = M.prop σ r) (hq : c.propKeys = M.propKeys σ r := by rfl) : Stays P σ σ' := by
  by_cases hn : M.kind σ r = none
  · exact .of_same (h hn)
  · have same (g : Name) : (find? g c.fields).getD .absent = M.field σ r g := by rw [hf]; exact (M.laws.fields_eq σ r g).symm
    exact .of_changed (h' hn) hk (fun _ g _ _ _ => same g) (fun _ => .inl (same _)) (fun _ _ => same _) (fun _ _ _ k h => by rw [hp]; exact h) (fun _ _ k p h hf => ⟨p, by rw [hp]; exact h, .refl hf⟩)
      fun h => by rw [hq]; exact h

theorem setElems_stays (vs : List (Value M)) : Stays P σ (M.setElems σ r vs) := rest_stays σ r (fun h => (M.laws.written_nowhere σ r h).2.1 vs) (M.laws.setElems_eq σ r vs) rfl rfl rfl
theorem setElem_stays (i : Nat) (v : Value M) : Stays P σ (M.setElem σ r i v) := rest_stays σ r (fun h => (M.laws.written_nowhere σ r h).2.2.2.1 i v) (M.laws.setElem_eq σ r i v) rfl rfl rfl
theorem push_stays (v : Value M) : Stays P σ (M.push σ r v) := rest_stays σ r (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.1 v) (M.laws.push_eq σ r v) rfl rfl rfl
theorem removeFirst_stays : Stays P σ (M.removeFirst σ r) := rest_stays σ r (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.1) (M.laws.removeFirst_eq σ r) rfl rfl rfl
theorem setBinding_stays (n : M.Str) (b : Binding M.toSorts) : Stays P σ (M.setBinding σ r n b) :=
  rest_stays σ r (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.1 n b) (M.laws.setBinding_eq σ r n b) rfl rfl rfl
theorem removeBinding_stays (n : M.Str) : Stays P σ (M.removeBinding σ r n) := rest_stays σ r (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.2.1 n) (M.laws.removeBinding_eq σ r n) rfl rfl rfl
theorem setSuspended_stays (fs : List (Frame M.toSorts)) : Stays P σ (M.setSuspended σ r fs) :=
  rest_stays σ r (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.2.2 fs) (M.laws.setSuspended_eq σ r fs) rfl rfl rfl
end

/-! ## Writes that need a condition -/

/-- [[Extensible]] becomes *false*. -/
theorem setExtensible_stays {o : Ref} : Stays P σ (M.setField σ o n%"Extensible" (.bool false)) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).1 _ _)
  have at_ (g : Name) : (find? g (setIn n%"Extensible" (.bool false) (M.fields σ o))).getD .absent = if g = n%"Extensible" then .bool false else M.field σ o g := by
    rw [find?_setIn]; split
    · rfl
    · exact (M.laws.fields_eq σ o g).symm
  exact .of_changed (M.laws.setField_eq σ o _ _ hk) rfl (fun _ g _ he _ => (at_ g).trans (ite_eq_right he)) (fun _ => .inr ((at_ _).trans (ite_eq_left rfl)))
    (fun _ _ => (at_ _).trans (ite_eq_right (by decide))) (fun _ _ _ _ h => h) (fun _ _ k p hp hf => ⟨p, hp, .refl hf⟩) id

/-- The prototype of an object that can be extended. -/
theorem setPrototype_stays {o : Ref} {v : Value M} (h : ¬IsClosed σ o) : Stays P σ (M.setField σ o n%"Prototype" v) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).1 _ v)
  have other (g : Name) (hp : g ≠ n%"Prototype") : (find? g (setIn n%"Prototype" v (M.fields σ o))).getD .absent = M.field σ o g := by
    rw [find?_setIn, ite_eq_right hp]; exact (M.laws.fields_eq σ o g).symm
  exact .of_changed (M.laws.setField_eq σ o _ _ hk) rfl (fun _ g _ _ hp => other g hp) (fun _ => .inl (other _ (by decide))) (fun _ hc => absurd hc h) (fun _ _ _ _ h => h)
    (fun _ _ k p hp hf => ⟨p, hp, .refl hf⟩) id

theorem same_fields (o : Ref) (g : Name) : (find? g (M.contents σ o).fields).getD .absent = M.field σ o g := (M.laws.fields_eq σ o g).symm

/-- A property of an object gets other attributes, or is new: the object can be extended when it is new, and one that is not configurable is still what it was. -/
theorem setProp_stays {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (new : IsObject σ o → IsPlain P σ o → M.prop σ o k = none → ¬IsClosed σ o ∧ indexOf σ o k = none)
    (still : IsObject σ o → IsPlain P σ o → ∀ q, M.prop σ o k = some q → isFixed q = true → IsStill q p) : Stays P σ (M.setProp σ o k p) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).2.2.2.2.2.2.1 k p)
  refine .of_changed (M.laws.setProp_eq σ o k p hk) rfl (fun _ g _ _ _ => same_fields o g) (fun _ => .inl (same_fields o _)) (fun _ _ => same_fields o _) (fun ho hl k' hc h => ?_) (fun ho hl k' q h hf => ?_)
    setProp_keys
  · show (if M.keyIs k' k then some p else M.prop σ o k') = none
    rw [ite_eq_right]; exact h
    intro e; rw [key_eq e] at h hc; exact hc.elim (new ho hl h).1 fun hi => hi (new ho hl h).2
  · show ∃ p', (if M.keyIs k' k then some p else M.prop σ o k') = some p' ∧ _
    by_cases e : M.keyIs k' k = true
    · rw [ite_eq_left e]; exact ⟨p, rfl, still ho hl q (key_eq e ▸ h) hf⟩
    · rw [ite_eq_right e]; exact ⟨q, h, .refl hf⟩

/-- A property that is configurable goes. -/
theorem removeProp_stays {o : Ref} {k : Key M.toSorts} (h : IsObject σ o → IsPlain P σ o → ∀ q, M.prop σ o k = some q → isFixed q = false) : Stays P σ (M.removeProp σ o k) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).2.2.2.2.2.2.2.1 k)
  refine .of_changed (M.laws.removeProp_eq σ o k hk) rfl (fun _ g _ _ _ => same_fields o g) (fun _ => .inl (same_fields o _)) (fun _ _ => same_fields o _) (fun _ _ k' _ h' => ?_) (fun ho hl k' q h' hf => ?_)
    fun h => h.sublist List.filter_sublist
  · show (if M.keyIs k' k then none else M.prop σ o k') = none
    split <;> first | rfl | exact h'
  · show ∃ p', (if M.keyIs k' k then none else M.prop σ o k') = some p' ∧ _
    rw [ite_eq_right]; exact ⟨q, h', .refl hf⟩
    intro e; rw [key_eq e] at h'; rw [h ho hl q h'] at hf; cases hf

end EcmaEngine.Invariants
