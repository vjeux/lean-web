import EcmaEngine.Additions
import EcmaEngine.PropertyCorrect
import EcmaEngine.Canonical

/-!
# What stays in the store, whatever runs (§6.1.7.3)

`Stays` has what the invariants of the essential internal methods say of the store itself: an object that can't be extended stays one, with its prototype and without the properties that it has not,
and a property that is not configurable stays as it is, but for the value of one that can be written. Two kinds of objects have properties besides, which are in no store: a String object has the code
units of its String (`unitOf`), and a TypedArray the elements for which its buffer has room (`elementOf`), which are never fixed. Here every operation of the store is asked whether it keeps that: all
but those that change [[Extensible]], [[Prototype]], properties and the slots of buffers and TypedArrays do, whatever they write, and these do under a condition, which the steps that call them have to
see to.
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

/-- The slots that say which elements a TypedArray has in its buffer (§23.2.5.1). They are complete when it has the buffer. -/
def isSeating (f : Name) : Bool := Nat.beq f n%"ViewedArrayBuffer" || Nat.beq f n%"ArrayLength" || Nat.beq f n%"ByteOffset" || Nat.beq f n%"TypedArrayName"

/-- The slots that say how long a buffer is (§25.1.3.1, §25.2.2.1). -/
def isBuffering (f : Name) : Bool := Nat.beq f n%"ArrayBufferData" || Nat.beq f n%"ArrayBufferByteLength" || Nat.beq f n%"ArrayBufferByteLengthData" || Nat.beq f n%"ArrayBufferMaxByteLength"

/-- The essential internal methods (§6.1.7.2, Table 4) and [[StringData]], which never change. -/
def isFirm (f : Name) : Bool :=
  Nat.beq f n%"GetPrototypeOf" || Nat.beq f n%"SetPrototypeOf" || Nat.beq f n%"IsExtensible" || Nat.beq f n%"PreventExtensions" || Nat.beq f n%"GetOwnProperty" || Nat.beq f n%"DefineOwnProperty" ||
    Nat.beq f n%"HasProperty" || Nat.beq f n%"Get" || Nat.beq f n%"Set" || Nat.beq f n%"Delete" || Nat.beq f n%"OwnPropertyKeys" || Nat.beq f n%"StringData"

/-- All fields that the invariants speak of. -/
def isGuarded (f : Name) : Bool := isFirm f || Nat.beq f n%"Extensible" || Nat.beq f n%"Prototype" || isSeating f || isBuffering f

/-- A mathematical value: a buffer that is complete has one for its length. -/
def IsMath (v : Value M) : Prop := ∃ x, v = .math x

/-- A length in bytes that a block can have here (`Prim.newBlock`). So the index of an element is always an array index. -/
def IsSmall (v : Value M) : Prop := ∃ n : Nat, v = .math (.int n) ∧ n ≤ Prim.blockCapacity

/-- What a buffer has for its bytes when no other agent sees them: a Data Block, or *null* when it is detached. -/
def IsOwnBlock (σ : M.Store) (v : Value M) : Prop := v = .null ∨ ∃ r, v = .record r ∧ M.kind σ r = some n%"Data Block"

theorem IsOwnBlock.kinds {v : Value M} (hv : IsOwnBlock σ v) (h : ∀ r, M.kind σ r ≠ none → M.kind σ' r = M.kind σ r) : IsOwnBlock σ' v := hv.imp id fun ⟨r, e, hr⟩ => ⟨r, e, (h r (by rw [hr]; exact nofun)).trans hr⟩

/-- A new object: the slots for the length of a buffer have no value yet, or it has none of them. -/
structure IsRaw (σ : M.Store) (o : Ref) : Prop where
  there : M.kind σ o ≠ none
  slots : ∀ f, isBuffering f = true → M.field σ o f = .undefined ∨ M.field σ o f = .absent

/-- What stays of these slots, by what an object has for a name before and after. Those of a TypedArray with a buffer are the same. A buffer has the slot [[ArrayBufferMaxByteLength]] or hasn't got it.
One without it that is complete has the same bytes, or has been detached. None gets longer than an index can say. -/
structure SlotsAt (F F' : Name → Value M) : Prop where
  seats : ∀ u, F n%"ViewedArrayBuffer" = .obj u → ∀ f, isSeating f = true → F' f = F f
  fixed : F n%"ArrayBufferMaxByteLength" = .absent ↔ F' n%"ArrayBufferMaxByteLength" = .absent
  plain : F n%"ArrayBufferByteLengthData" = .absent → F' n%"ArrayBufferByteLengthData" = .absent
  block : F n%"ArrayBufferMaxByteLength" = .absent → IsMath (F n%"ArrayBufferByteLength") →
    (F' n%"ArrayBufferData" = F n%"ArrayBufferData" ∧ F' n%"ArrayBufferByteLength" = F n%"ArrayBufferByteLength") ∨ F' n%"ArrayBufferData" = .null ∧ IsMath (F' n%"ArrayBufferByteLength")
  small : IsSmall (F n%"ArrayBufferByteLength") → IsSmall (F' n%"ArrayBufferByteLength")

theorem SlotsAt.same {F F' : Name → Value M} (h : ∀ f, isSeating f = true ∨ isBuffering f = true → F' f = F f) : SlotsAt F F' where
  seats _ _ f hf := h f (.inl hf)
  fixed := by rw [h n%"ArrayBufferMaxByteLength" (.inr (by decide))]
  plain e := (h _ (.inr (by decide))).trans e
  block _ _ := .inl ⟨h _ (.inr (by decide)), h _ (.inr (by decide))⟩
  small hs := by rw [h _ (.inr (by decide))]; exact hs

/-- The same with what a buffer has for its bytes. -/
theorem slots_same {F F' : Name → Value M} (h : ∀ f, isSeating f = true ∨ isBuffering f = true → F' f = F f) :
    SlotsAt F F' ∧ (IsOwnBlock σ (F n%"ArrayBufferData") → IsOwnBlock σ (F' n%"ArrayBufferData")) := ⟨.same h, fun hb => by rw [h _ (.inr (by decide))]; exact hb⟩

theorem SlotsAt.trans {F F₁ F₂ : Name → Value M} (h : SlotsAt F F₁) (h' : SlotsAt F₁ F₂) : SlotsAt F F₂ where
  seats u hu f hf := (h'.seats u ((h.seats u hu _ (by decide)).trans hu) f hf).trans (h.seats u hu f hf)
  fixed := h.fixed.trans h'.fixed
  plain e := h'.plain (h.plain e)
  block e hn := by
    rcases h.block e hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂]; exact h'.block (h.fixed.1 e) (by rw [h₂]; exact hn)
    · rcases h'.block (h.fixed.1 e) h₂ with ⟨h₃, h₄⟩ | h₃
      · exact .inr ⟨h₃.trans h₁, by rw [h₄]; exact h₂⟩
      · exact .inr h₃
  small hs := h'.small (h.small hs)

/-- The object has the internal methods of a TypedArray that say what it has, and that change its properties (§10.4.5). -/
def IsTyped (σ : M.Store) (o : Ref) : Prop := M.field σ o n%"GetOwnProperty" = .alg n%"TypedArray.[[GetOwnProperty]]" ∧ M.field σ o n%"DefineOwnProperty" = .alg n%"TypedArray.[[DefineOwnProperty]]" ∧
  M.field σ o n%"PreventExtensions" = .alg n%"TypedArray.[[PreventExtensions]]"

/-- Its length doesn't follow that of its buffer, which can't be resized (IsTypedArrayFixedLength, §10.4.5.15). -/
def HasFixedLength (σ : M.Store) (o : Ref) : Prop := M.field σ o n%"ArrayLength" ≠ .enum n%"auto" ∧ ∃ u, M.field σ o n%"ViewedArrayBuffer" = .obj u ∧ IsObject σ u ∧ M.field σ u n%"ArrayBufferMaxByteLength" = .absent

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
  index : ∀ (t : M.Str) (i : Nat), Prim.integerIndex? t = some i → match parsedNumber P t with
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

/-- The size of an element, by what the program has beside a name in Table 67. -/
def sizeIn (s : M.Str) : List (Notation.Lit × Notation.Lit) → Nat
  | [] => 0
  | (.string u, .math n 1) :: rows => match M.strIs s (M.strLit u) with
    | true => n.toNat
    | false => sizeIn s rows
  | _ :: _ => 0

def elementSize (P : Machine.Program) (v : Value M) : Nat := match v, P.tables.find? n%"table-the-typedarray-constructors:1:3" with
  | .str s, some rows => sizeIn s rows
  | _, _ => 0

/-- How many elements a TypedArray has: as many as [[ArrayLength]] says, or as fit behind [[ByteOffset]] (§10.4.5.13). `none` when its buffer is detached, or has got too short for that (§10.4.5.14).
-/
def roomIn (P : Machine.Program) (σ : M.Store) (o : Ref) : Option Nat := match M.field σ o n%"ViewedArrayBuffer" with
  | .obj u => match M.field σ u n%"ArrayBufferData", M.field σ o n%"ByteOffset", M.field σ u n%"ArrayBufferByteLength" with
    | .null, _, _ => none
    | _, .math (.int (.ofNat start)), .math (.int (.ofNat bytes)) => match M.field σ o n%"ArrayLength" with
      | .math (.int (.ofNat n)) => if start + n * elementSize P (M.field σ o n%"TypedArrayName") ≤ bytes then some n else none
      | _ => if start ≤ bytes then some ((bytes - start) / elementSize P (M.field σ o n%"TypedArrayName")) else none
    | _, _, _ => none
  | _ => none

def elementsIn (P : Machine.Program) (σ : M.Store) (o : Ref) : Nat := (roomIn P σ o).getD 0

/-- Whether a key is the text of a Number, for which a TypedArray answers itself (§7.1.21). An integer index is one (§6.1.7), also where the steps of the program come to no end. -/
def IsNumeric (P : Machine.Program) (k : Key M.toSorts) : Prop := ∃ t : M.Str, k = .str t ∧ ((∃ x, Canonical P t (.num x)) ∨ ∃ i, Prim.integerIndex? t = some i)

/-- A key that is the index of one of `n` elements. -/
def IsIndexBelow (n : Nat) (k : Key M.toSorts) : Prop := ∃ (t : M.Str) (i : Nat), k = .str t ∧ Prim.integerIndex? t = some i ∧ i < n

open Classical in
/-- The property that a TypedArray has for the index of an element. The value is in the buffer, and it is always one that can be written and is configurable, for it goes when the buffer is detached.
-/
noncomputable def elementOf (P : Machine.Program) (σ : M.Store) (o : Ref) (k : Key M.toSorts) : Option (Property M.toSorts) :=
  if IsTyped σ o ∧ IsIndexBelow (elementsIn P σ o) k then some (.data ⟨.undefined, rfl⟩ true true true) else none

/-- The own property of an object whose [[GetOwnProperty]] is the one of ordinary objects, of String objects or of TypedArrays. Which keys are Numbers is what the steps of the program find. -/
noncomputable def own (P : Machine.Program) (σ : M.Store) (o : Ref) (k : Key M.toSorts) : Option (Property M.toSorts) := (M.prop σ o k).or ((indexOf σ o k).or (elementOf P σ o k))

/-- The keys for which an object never has anything in the store. -/
def IsReserved (P : Machine.Program) (σ : M.Store) (o : Ref) (k : Key M.toSorts) : Prop := indexOf σ o k ≠ none ∨ IsTyped σ o ∧ IsNumeric P k

/-- A String object: its [[GetOwnProperty]] is that of §10.4.3, and it has a String of no more code units than there are array indices, in a program that reads and writes these as Numbers. -/
structure IsString (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop where
  numbers : ReadsNumbers P
  indices : ReadsIndices M P
  property : M.field σ o n%"GetOwnProperty" = .alg n%"String exotic object.[[GetOwnProperty]]"
  text : ∃ s, M.field σ o n%"StringData" = .str s ∧ M.strLength s ≤ 4294967295

/-- A TypedArray that is complete (§23.2.5.1), on a buffer that is no growable SharedArrayBuffer: how long one of those is, a read of shared memory says, and it need not see the last that was written.
-/
structure IsSeated (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop where
  numbers : ReadsNumbers P
  indices : ReadsIndices M P
  typed : IsTyped σ o
  name : ∃ s, M.field σ o n%"TypedArrayName" = .str s ∧ 0 < elementSize P (.str s : Value M)
  length : M.field σ o n%"ArrayLength" = .enum n%"auto" ∨ ∃ n : Nat, M.field σ o n%"ArrayLength" = .math (.int n)
  start : ∃ n : Nat, M.field σ o n%"ByteOffset" = .math (.int n)
  buffer : ∃ u, M.field σ o n%"ViewedArrayBuffer" = .obj u ∧ IsObject σ u ∧ M.field σ u n%"ArrayBufferByteLengthData" = .absent ∧ IsSmall (M.field σ u n%"ArrayBufferByteLength") ∧
    (M.field σ u n%"ArrayBufferMaxByteLength" = .absent ∨ IsOwnBlock σ (M.field σ u n%"ArrayBufferData"))

/-- Whether the [[GetOwnProperty]] of an object says what is in the store, and the indices of its String when it is a String object, and the elements of a TypedArray. -/
def Owns (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop := M.field σ o n%"GetOwnProperty" = .absent ∨ IsString P σ o ∨ IsSeated P σ o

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

theorem not_typed {o : Ref} (h : M.field σ o n%"GetOwnProperty" ≠ .alg n%"TypedArray.[[GetOwnProperty]]") : ¬IsTyped σ o := fun ht => h ht.1

theorem elementOf_none {o : Ref} (h : ¬IsTyped σ o) (k : Key M.toSorts) : elementOf P σ o k = none := by unfold elementOf; exact ite_eq_right fun h' => h h'.1

theorem elementOf_ok {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : elementOf P σ o k = some p) : IsTyped σ o ∧ IsIndexBelow (elementsIn P σ o) k := by
  unfold elementOf at h; split at h <;> first | assumption | cases h

/-- The key of an element is the text of a Number. -/
theorem IsIndexBelow.numeric {n : Nat} {k : Key M.toSorts} (h : IsIndexBelow n k) : IsNumeric P k := by obtain ⟨t, i, rfl, hi, _⟩ := h; exact ⟨t, rfl, .inr ⟨i, hi⟩⟩

/-- An element is never fixed. -/
theorem elementOf_loose {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : elementOf P σ o k = some p) : isFixed p = false := by
  unfold elementOf at h; split at h <;> cases h; rfl

theorem own_ordinary {o : Ref} (h : M.field σ o n%"GetOwnProperty" = .absent) (k : Key M.toSorts) : own P σ o k = M.prop σ o k := by
  unfold own; rw [indexOf_ordinary h, elementOf_none (not_typed (by rw [h]; exact nofun))]; exact Option.or_none

/-- What an object has that is no TypedArray. -/
theorem own_plain {o : Ref} (h : ¬IsTyped σ o) (k : Key M.toSorts) : own P σ o k = (M.prop σ o k).or (indexOf σ o k) := by
  unfold own; rw [elementOf_none h, Option.or_none]

theorem own_prop {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : M.prop σ o k = some p) : own P σ o k = some p := by unfold own; rw [h]; rfl

theorem own_none {o : Ref} {k : Key M.toSorts} : own P σ o k = none ↔ M.prop σ o k = none ∧ indexOf σ o k = none ∧ elementOf P σ o k = none := by unfold own; rw [Option.or_eq_none_iff, Option.or_eq_none_iff]

/-- A fixed property that isn't in the store is an index of a String. -/
theorem own_index {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : M.prop σ o k = none) (hp : own P σ o k = some p) (hf : isFixed p = true) : indexOf σ o k = some p := by
  unfold own at hp
  rw [h] at hp
  have hp : (indexOf σ o k).or (elementOf P σ o k) = some p := hp
  cases hi : indexOf σ o k with
  | some q => rw [hi] at hp; exact hp
  | none => rw [hi] at hp; rw [elementOf_loose (show elementOf P σ o k = some p from hp)] at hf; cases hf

theorem indexOf_same {o : Ref} (h : M.field σ' o n%"GetOwnProperty" = M.field σ o n%"GetOwnProperty") (h' : M.field σ' o n%"StringData" = M.field σ o n%"StringData") (k : Key M.toSorts) : indexOf σ' o k = indexOf σ o k := by
  unfold indexOf; rw [h, h']

/-- An object whose properties are those of `own`, and that can be extended when the store says so: its [[GetOwnProperty]] is that of ordinary objects, of String objects or of TypedArrays, its
[[IsExtensible]] that of ordinary ones, and it has the "corresponding internal slot named [[Extensible]]" (§10.1). It has nothing in the store for a key that it answers for itself, and a TypedArray
that can't be extended has a fixed length. -/
structure IsPlain (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop where
  owns : Owns P σ o
  asks : M.field σ o n%"IsExtensible" = .absent
  slot : ∃ b, M.field σ o n%"Extensible" = .bool b
  apart : ∀ k, IsReserved P σ o k → M.prop σ o k = none
  settled : IsTyped σ o → IsClosed σ o → HasFixedLength σ o

/-- The same of an object that may still have to get its buffer: a TypedArray says then what is in the store for a key that is no Number. -/
def Speaks (P : Machine.Program) (σ : M.Store) (o : Ref) : Prop := M.field σ o n%"GetOwnProperty" = .absent ∨ IsString P σ o ∨ (ReadsNumbers P ∧ ReadsIndices M P) ∧ IsTyped σ o

theorem Owns.speaks {o : Ref} (h : Owns P σ o) : Speaks P σ o := h.imp id (Or.imp id fun h => ⟨⟨h.numbers, h.indices⟩, h.typed⟩)

/-- A TypedArray has no indices of a String. -/
theorem indexOf_typed {o : Ref} (ht : IsTyped σ o) (k : Key M.toSorts) : indexOf σ o k = none := by unfold indexOf; rw [ht.1]; split <;> first | (next h _ => cases h; rfl) | rfl

/-- What such an object has for a key that is no Number when it is a TypedArray. -/
theorem own_apart {o : Ref} {k : Key M.toSorts} (ht : IsTyped σ o) (hn : ¬IsNumeric P k) : own P σ o k = M.prop σ o k := by
  have hi := indexOf_typed ht k
  have he : elementOf P σ o k = none := by
    cases he : elementOf P σ o k with
    | none => rfl
    | some p => unfold elementOf at he; split at he <;> first | (next h => exact absurd h.2.numeric hn) | cases he
  unfold own; rw [hi, he]; exact Option.or_none

/-- What a TypedArray has for a Number is no fixed property. -/
theorem IsPlain.free {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : IsPlain P σ o) (hp : own P σ o k = some p) (hf : isFixed p = true) (ht : IsTyped σ o) : ¬IsNumeric P k := fun hn => by
  have := own_index (h.apart k (.inr ⟨ht, hn⟩)) hp hf
  rw [indexOf_typed ht] at this; cases this

/-- A TypedArray among these objects is a complete one. -/
theorem Owns.seated {o : Ref} (h : Owns P σ o) (ht : IsTyped σ o) : IsSeated P σ o := by
  rcases h with h | h | h
  · rw [ht.1] at h; cases h
  · have := h.property; rw [ht.1] at this; cases this
  · exact h

/-- What the store `σ'` keeps of every object that there is in `σ`. -/
structure Stays (P : Machine.Program) (σ σ' : M.Store) : Prop where
  kind : ∀ r, M.kind σ r ≠ none → M.kind σ' r = M.kind σ r
  method : ∀ o f, IsObject σ o → isFirm f = true → M.field σ' o f = M.field σ o f
  slots : ∀ o, IsObject σ o → SlotsAt (M.field σ o) (M.field σ' o)
  extensible : ∀ o, IsObject σ o → M.field σ' o n%"Extensible" = M.field σ o n%"Extensible" ∨ IsClosed σ' o ∧ (IsPlain P σ o → IsTyped σ o → HasFixedLength σ o)
  prototype : ∀ o, IsObject σ o → IsClosed σ o → M.field σ' o n%"Prototype" = M.field σ o n%"Prototype"
  absent : ∀ o k, IsObject σ o → IsPlain P σ o → IsClosed σ o ∨ IsReserved P σ o k → M.prop σ o k = none → M.prop σ' o k = none
  fixed : ∀ o k p, IsObject σ o → IsPlain P σ o → M.prop σ o k = some p → isFixed p = true → ∃ p', M.prop σ' o k = some p' ∧ IsStill p p'
  keys : ∀ r, (M.propKeys σ r).Nodup → (M.propKeys σ' r).Nodup
  blocks : ∀ o, IsObject σ o → IsOwnBlock σ (M.field σ o n%"ArrayBufferData") → IsOwnBlock σ' (M.field σ' o n%"ArrayBufferData")

theorem Stays.closed (h : Stays P σ σ') (o : Ref) (ho : IsObject σ o) (hc : IsClosed σ o) : IsClosed σ' o := (h.extensible o ho).elim (fun e => e.trans hc) (·.1)

theorem IsObject.there {o : Ref} (h : IsObject σ o) : There σ o := there_of_kind (by rw [show M.kind σ o = _ from h]; exact nofun)

theorem Stays.object (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) : IsObject σ' o := (h.kind o (by rw [show M.kind σ o = _ from ho]; exact nofun)).trans ho

theorem Stays.index (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (k : Key M.toSorts) : indexOf σ' o k = indexOf σ o k := indexOf_same (h.method o _ ho (by decide)) (h.method o _ ho (by decide)) k

theorem typed_same {o : Ref} (h : ∀ f, isFirm f = true → M.field σ' o f = M.field σ o f) : IsTyped σ' o ↔ IsTyped σ o := by
  unfold IsTyped; rw [h _ (by decide), h _ (by decide), h _ (by decide)]

theorem Stays.typed (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) : IsTyped σ' o ↔ IsTyped σ o := typed_same fun f => h.method o f ho

theorem Stays.reserved (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (k : Key M.toSorts) : IsReserved P σ' o k ↔ IsReserved P σ o k := by unfold IsReserved; rw [h.index ho, h.typed ho]

/-- Whether the length of a complete TypedArray is fixed never changes. -/
theorem Stays.length (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (hs : IsSeated P σ o) : HasFixedLength σ' o ↔ HasFixedLength σ o := by
  obtain ⟨u, hu, hou, _⟩ := hs.buffer
  have hseats := (h.slots o ho).seats u hu
  unfold HasFixedLength
  rw [hseats _ (by decide), hseats _ (by decide), hu]
  refine and_congr_right fun _ => ⟨fun ⟨w, e, _, hm⟩ => ?_, fun ⟨w, e, _, hm⟩ => ?_⟩
  · cases e; exact ⟨u, rfl, hou, (h.slots u hou).fixed.2 hm⟩
  · cases e; exact ⟨u, rfl, h.object hou, (h.slots u hou).fixed.1 hm⟩

theorem Stays.seated (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (hs : IsSeated P σ o) : IsSeated P σ' o := by
  obtain ⟨u, hu, hou, hp, hsm, hb⟩ := hs.buffer
  have hseats := (h.slots o ho).seats u hu
  exact ⟨hs.numbers, hs.indices, (h.typed ho).2 hs.typed, by rw [hseats _ (by decide)]; exact hs.name, by rw [hseats _ (by decide)]; exact hs.length, by rw [hseats _ (by decide)]; exact hs.start,
    u, (hseats _ (by decide)).trans hu, h.object hou, (h.slots u hou).plain hp, (h.slots u hou).small hsm, hb.imp (h.slots u hou).fixed.1 (h.blocks u hou)⟩

theorem Stays.owns (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (hp : Owns P σ o) : Owns P σ' o :=
  hp.imp (h.method o _ ho (by decide)).trans (Or.imp (fun hp => ⟨hp.numbers, hp.indices, (h.method o _ ho (by decide)).trans hp.property, hp.text.imp fun _ ⟨h₁, h₂⟩ => ⟨(h.method o _ ho (by decide)).trans h₁, h₂⟩⟩) (h.seated ho))

theorem Stays.plain (h : Stays P σ σ') {o : Ref} (ho : IsObject σ o) (hp : IsPlain P σ o) : IsPlain P σ' o where
  owns := h.owns ho hp.owns
  asks := (h.method o _ ho (by decide)).trans hp.asks
  slot := (h.extensible o ho).elim (fun e => hp.slot.imp fun _ h => e.trans h) fun hc => ⟨_, hc.1⟩
  apart k hk := by rw [h.reserved ho] at hk; exact h.absent o k ho hp (.inr hk) (hp.apart k hk)
  settled ht hc := by
    have ht := (h.typed ho).1 ht
    refine (h.length ho (hp.owns.seated ht)).2 ?_
    rcases h.extensible o ho with e | ⟨_, hf⟩
    · exact hp.settled ht (e.symm.trans hc)
    · exact hf hp ht

theorem Stays.refl (σ : M.Store) : Stays P σ σ :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => .same fun _ _ => rfl, fun _ _ => .inl rfl, fun _ _ _ => rfl, fun _ _ _ _ _ h => h, fun _ _ p _ _ h hf => ⟨p, h, .refl hf⟩, fun _ h => h, fun _ _ h => h⟩

theorem Stays.trans (h : Stays P σ σ₁) (h' : Stays P σ₁ σ₂) : Stays P σ σ₂ where
  kind r hr := (h'.kind r (by rw [h.kind r hr]; exact hr)).trans (h.kind r hr)
  method o f ho hf := (h'.method o f (h.object ho) hf).trans (h.method o f ho hf)
  slots o ho := (h.slots o ho).trans (h'.slots o (h.object ho))
  extensible o ho := by
    rcases h'.extensible o (h.object ho) with e | ⟨hc, hf⟩
    · rcases h.extensible o ho with e' | ⟨hc, hf⟩
      · exact .inl (e.trans e')
      · exact .inr ⟨e.trans hc, hf⟩
    · exact .inr ⟨hc, fun hp ht => (h.length ho (hp.owns.seated ht)).1 (hf (h.plain ho hp) ((h.typed ho).2 ht))⟩
  prototype o ho hc := (h'.prototype o (h.object ho) (h.closed o ho hc)).trans (h.prototype o ho hc)
  absent o k ho hl hc hk := h'.absent o k (h.object ho) (h.plain ho hl) (hc.imp (h.closed o ho) (h.reserved ho k).2) (h.absent o k ho hl hc hk)
  fixed o k p ho hl hp hf := by
    obtain ⟨p', hp', hs⟩ := h.fixed o k p ho hl hp hf
    obtain ⟨p'', hp'', hs'⟩ := h'.fixed o k p' (h.object ho) (h.plain ho hl) hp' hs.fixed
    exact ⟨p'', hp'', hs.trans hs'⟩
  keys r hr := h'.keys r (h.keys r hr)
  blocks o ho hb := h'.blocks o (h.object ho) (h.blocks o ho hb)

theorem Stays.of_keeps (h : Keeps σ σ') (hk : ∀ r, (M.propKeys σ r).Nodup → (M.propKeys σ' r).Nodup) : Stays P σ σ' where
  kind _ hr := Properties.kept_kind h (there_of_kind hr)
  method _ f ho _ := Properties.kept_field h ho.there f
  slots _ ho := .same fun f _ => Properties.kept_field h ho.there f
  extensible _ ho := .inl (Properties.kept_field h ho.there _)
  prototype _ ho _ := Properties.kept_field h ho.there _
  absent _ k ho _ _ hk := (Properties.kept_prop h ho.there k).trans hk
  fixed _ k p ho _ hp hf := ⟨p, (Properties.kept_prop h ho.there k).trans hp, .refl hf⟩
  keys := hk
  blocks _ ho hb := by rw [Properties.kept_field h ho.there]; exact hb.kinds fun _ hr => Properties.kept_kind h (there_of_kind hr)

theorem Stays.of_same (h : M.Same σ σ') : Stays P σ σ' := .of_keeps (fun r _ => h r) fun r hr => by rw [show M.propKeys σ' r = M.propKeys σ r from congrArg Contents.propKeys (h r)]; exact hr

theorem Stays.of_grows (h : Grows σ σ') : Stays P σ σ' := .of_keeps h.keeps h.keys

/-! ## Writes to one address -/

theorem field_of (σ : M.Store) (r : Ref) (f : Name) : M.field σ r f = (find? f (M.contents σ r).fields).getD .absent := M.laws.fields_eq σ r f

/-- A write keeps what it has to keep when it does so at its own address, as far as there is an object. -/
theorem Stays.of_changed {r : Ref} {c : Contents M.toSorts} (h : M.Changed σ σ' r c) (hk : c.kind = M.kind σ r)
    (method : IsObject σ r → ∀ f, isFirm f = true → (find? f c.fields).getD .absent = M.field σ r f)
    (slots : IsObject σ r → SlotsAt (M.field σ r) (fun f => (find? f c.fields).getD .absent) ∧ (IsOwnBlock σ (M.field σ r n%"ArrayBufferData") → IsOwnBlock σ ((find? n%"ArrayBufferData" c.fields).getD .absent)))
    (extensible : IsObject σ r → (find? n%"Extensible" c.fields).getD .absent = M.field σ r n%"Extensible" ∨
      (find? n%"Extensible" c.fields).getD .absent = .bool false ∧ (IsPlain P σ r → IsTyped σ r → HasFixedLength σ r))
    (prototype : IsObject σ r → IsClosed σ r → (find? n%"Prototype" c.fields).getD .absent = M.field σ r n%"Prototype")
    (absent : IsObject σ r → IsPlain P σ r → ∀ k, IsClosed σ r ∨ IsReserved P σ r k → M.prop σ r k = none → c.prop k = none)
    (fixed : IsObject σ r → IsPlain P σ r → ∀ k p, M.prop σ r k = some p → isFixed p = true → ∃ p', c.prop k = some p' ∧ IsStill p p')
    (keys : (M.propKeys σ r).Nodup → c.propKeys.Nodup) : Stays P σ σ' := by
  have at_ : M.contents σ' r = c := by rw [h r, ite_eq_left rfl]
  have other {s : Ref} (ne : s ≠ r) : M.contents σ' s = M.contents σ s := by rw [h s, ite_eq_right ne]
  have kinds (s : Ref) : M.kind σ' s = M.kind σ s := by
    by_cases e : s = r
    · subst e; exact (congrArg Contents.kind at_).trans hk
    · exact congrArg Contents.kind (other e)
  refine ⟨fun s _ => kinds s, fun s f hs hf => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs hc => ?_, fun s k hs hl hc hn => ?_, fun s k p hs hl hp hf => ?_, fun s hs => ?_, fun s hs hb => ?_⟩ <;> by_cases e : s = r
  · subst e; rw [field_of σ', at_]; exact method hs f hf
  · rw [field_of σ', other e]; exact (field_of σ s f).symm
  · subst e; rw [show M.field σ' s = _ from funext fun f => (field_of σ' s f).trans (by rw [at_])]; exact (slots hs).1
  · exact .same fun f _ => by rw [field_of σ', other e]; exact (field_of σ s f).symm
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
  · subst e; rw [field_of σ', at_]; exact ((slots hs).2 hb).kinds fun r _ => kinds r
  · rw [field_of σ', other e, ← field_of σ]; exact hb.kinds fun r _ => kinds r

/-- A write to what was no object when the activation got control, whatever it is. -/
theorem Stays.elsewhere (h : Stays P σ σ₁) {r : Ref} {c : Contents M.toSorts} (hn : M.kind σ r ≠ some n%"Object") (hc : M.Changed σ₁ σ₂ r c) (hk : c.kind = M.kind σ₁ r)
    (keys : (M.propKeys σ₁ r).Nodup → c.propKeys.Nodup) : Stays P σ σ₂ := by
  have other {s : Ref} (ne : s ≠ r) : M.contents σ₂ s = M.contents σ₁ s := by rw [hc s, ite_eq_right ne]
  have ne {s : Ref} (hs : IsObject σ s) : s ≠ r := by rintro rfl; exact hn hs
  have field {s : Ref} (hs : IsObject σ s) (f : Name) : M.field σ₂ s f = M.field σ₁ s f := by rw [field_of σ₂, other (ne hs)]; exact (field_of σ₁ s f).symm
  have prop {s : Ref} (hs : IsObject σ s) (k : Key M.toSorts) : M.prop σ₂ s k = M.prop σ₁ s k := congrFun (congrArg Contents.prop (other (ne hs))) k
  have kinds (s : Ref) : M.kind σ₂ s = M.kind σ₁ s := by
    by_cases e : s = r
    · subst e; exact (congrArg Contents.kind ((hc s).trans (ite_eq_left rfl))).trans hk
    · exact congrArg Contents.kind (other e)
  refine ⟨fun s hs => (kinds s).trans (h.kind s hs), fun s f hs hf => (field hs f).trans (h.method s f hs hf), fun s hs => by rw [show M.field σ₂ s = M.field σ₁ s from funext (field hs)]; exact h.slots s hs, fun s hs => by unfold IsClosed; rw [field hs]; exact h.extensible s hs,
    fun s hs hc => (field hs _).trans (h.prototype s hs hc), fun s k hs hl hc hk => (prop hs k).trans (h.absent s k hs hl hc hk), fun s k p hs hl hp hf => ?_, fun s hs => ?_, fun s hs hb => by rw [field hs]; exact (h.blocks s hs hb).kinds fun r _ => kinds r⟩
  · obtain ⟨p', h₁, h₂⟩ := h.fixed s k p hs hl hp hf
    exact ⟨p', (prop hs k).trans h₁, h₂⟩
  · have hs := h.keys s hs
    show (M.contents σ₂ s).propKeys.Nodup
    by_cases e : s = r
    · subst e; rw [hc s, ite_eq_left rfl]; exact keys hs
    · rw [other e]; exact hs

/-! ## Writes that no invariant speaks of -/

theorem firm_guarded {f : Name} (h : isFirm f = true) : isGuarded f = true := by unfold isGuarded; rw [h]; rfl

theorem slot_guarded {f : Name} (h : isSeating f = true ∨ isBuffering f = true) : isGuarded f = true := by
  unfold isGuarded; rcases h with h | h <;> rw [h] <;> simp

theorem setField_stays {r : Ref} {f : Name} {v : Value M} (h : isGuarded f = false) : Stays P σ (M.setField σ r f v) := by
  by_cases hk : M.kind σ r = none
  · exact .of_same ((M.laws.written_nowhere σ r hk).1 f v)
  have same (g : Name) (hg : isGuarded g = true) : (find? g (setIn f v (M.fields σ r))).getD .absent = M.field σ r g := by
    rw [find?_setIn, ite_eq_right (by rintro rfl; rw [h] at hg; cases hg)]; exact (M.laws.fields_eq σ r g).symm
  exact .of_changed (M.laws.setField_eq σ r f v hk) rfl (fun _ g hg => same g (firm_guarded hg)) (fun _ => slots_same fun g hg => same g (slot_guarded hg)) (fun _ => .inl (same _ (by decide))) (fun _ _ => same _ (by decide)) (fun _ _ _ _ h => h)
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
    exact .of_changed (h' hn) hk (fun _ g _ => same g) (fun _ => slots_same fun g _ => same g) (fun _ => .inl (same _)) (fun _ _ => same _) (fun _ _ _ k h => by rw [hp]; exact h) (fun _ _ k p h hf => ⟨p, by rw [hp]; exact h, .refl hf⟩)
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

/-- The three kinds of names have nothing in common. -/
theorem no_slot {f : Name} (h : isFirm f = true) : isSeating f = false ∧ isBuffering f = false := by
  unfold isFirm at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;> rw [Nat.eq_of_beq_eq_true h] <;> exact ⟨by decide, by decide⟩

theorem buffer_no_seat (f : Name) (h : isBuffering f = true) : isSeating f = false := by
  unfold isBuffering at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h <;> rw [Nat.eq_of_beq_eq_true h] <;> decide

/-- None of the others has this name. -/
theorem firm_ne {f g : Name} (h : isFirm f = true) (hg : isFirm g = false) : f ≠ g := by rintro rfl; rw [h] at hg; cases hg

theorem slot_ne {f g : Name} (h : isSeating f = true ∨ isBuffering f = true) (hg : isSeating g = false ∧ isBuffering g = false) : f ≠ g := by
  rintro rfl
  rcases h with h | h
  · rw [h] at hg; cases hg.1
  · rw [h] at hg; cases hg.2

/-- [[Extensible]] becomes *false*. A TypedArray has a fixed length then (§10.4.5.1). -/
theorem setExtensible_stays {o : Ref} (hl : IsObject σ o → IsPlain P σ o → IsTyped σ o → HasFixedLength σ o) : Stays P σ (M.setField σ o n%"Extensible" (.bool false)) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).1 _ _)
  have at_ (g : Name) : (find? g (setIn n%"Extensible" (.bool false) (M.fields σ o))).getD .absent = if g = n%"Extensible" then .bool false else M.field σ o g := by
    rw [find?_setIn]; split
    · rfl
    · exact (M.laws.fields_eq σ o g).symm
  exact .of_changed (M.laws.setField_eq σ o _ _ hk) rfl (fun _ g hg => (at_ g).trans (ite_eq_right (firm_ne hg (by decide)))) (fun _ => slots_same fun g hg => (at_ g).trans (ite_eq_right (slot_ne hg (by decide))))
    (fun ho => .inr ⟨(at_ _).trans (ite_eq_left rfl), hl ho⟩)
    (fun _ _ => (at_ _).trans (ite_eq_right (by decide))) (fun _ _ _ _ h => h) (fun _ _ k p hp hf => ⟨p, hp, .refl hf⟩) id

/-- The prototype of an object that can be extended. -/
theorem setPrototype_stays {o : Ref} {v : Value M} (h : ¬IsClosed σ o) : Stays P σ (M.setField σ o n%"Prototype" v) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).1 _ v)
  have other (g : Name) (hp : g ≠ n%"Prototype") : (find? g (setIn n%"Prototype" v (M.fields σ o))).getD .absent = M.field σ o g := by
    rw [find?_setIn, ite_eq_right hp]; exact (M.laws.fields_eq σ o g).symm
  exact .of_changed (M.laws.setField_eq σ o _ _ hk) rfl (fun _ g hg => other g (firm_ne hg (by decide))) (fun _ => slots_same fun g hg => other g (slot_ne hg (by decide))) (fun _ => .inl (other _ (by decide))) (fun _ hc => absurd hc h) (fun _ _ _ _ h => h)
    (fun _ _ k p hp hf => ⟨p, hp, .refl hf⟩) id

/-- A slot of a TypedArray that has no buffer yet, or of a buffer, as far as `SlotsAt` allows it. -/
theorem setSlot_stays {o : Ref} {f : Name} {v : Value M} (hf : isSeating f = true ∨ isBuffering f = true)
    (h : IsObject σ o → SlotsAt (M.field σ o) (fun g => if g = f then v else M.field σ o g) ∧
      (IsOwnBlock σ (M.field σ o n%"ArrayBufferData") → IsOwnBlock σ (if n%"ArrayBufferData" = f then v else M.field σ o n%"ArrayBufferData"))) : Stays P σ (M.setField σ o f v) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).1 _ _)
  have at_ (g : Name) : (find? g (setIn f v (M.fields σ o))).getD .absent = if g = f then v else M.field σ o g := by
    rw [find?_setIn]; split
    · rfl
    · exact (M.laws.fields_eq σ o g).symm
  have ne {g : Name} (hg : isFirm g = true ∨ g = n%"Extensible" ∨ g = n%"Prototype") : g ≠ f := by
    rintro rfl
    rcases hg with hg | rfl | rfl
    · have := no_slot hg; rw [this.1, this.2] at hf; simp at hf
    · exact absurd hf (by decide)
    · exact absurd hf (by decide)
  refine .of_changed (M.laws.setField_eq σ o _ _ hk) rfl (fun _ g hg => (at_ g).trans (ite_eq_right (ne (.inl hg)))) (fun ho => ?_) (fun _ => .inl ((at_ _).trans (ite_eq_right (ne (.inr (.inl rfl))))))
    (fun _ _ => (at_ _).trans (ite_eq_right (ne (.inr (.inr rfl))))) (fun _ _ _ _ h => h) (fun _ _ k p hp hf => ⟨p, hp, .refl hf⟩) id
  rw [show (fun g => (find? g (setIn f v (M.fields σ o))).getD .absent) = _ from funext at_]; exact ⟨(h ho).1, fun hb => by rw [at_]; exact (h ho).2 hb⟩

/-- The buffer of an object that has none yet (§23.2.5.1), and the slots that come with it. -/
theorem setSeat_stays {o : Ref} {f : Name} {v : Value M} (hf : isSeating f = true) (h : IsObject σ o → ∀ u, M.field σ o n%"ViewedArrayBuffer" ≠ .obj u) : Stays P σ (M.setField σ o f v) :=
  setSlot_stays (.inl hf) fun ho => by
    have ne {g : Name} (hg : isBuffering g = true) : g ≠ f := by rintro rfl; rw [(show ∀ g, isBuffering g = true → isSeating g = false from buffer_no_seat) g hg] at hf; cases hf
    exact ⟨⟨fun u hu => absurd hu (h ho u), by rw [ite_eq_right (ne (by decide))], fun e => by rw [ite_eq_right (ne (by decide))]; exact e,
      fun _ _ => .inl ⟨ite_eq_right (ne (by decide)), ite_eq_right (ne (by decide))⟩, fun e => by rw [ite_eq_right (ne (by decide))]; exact e⟩, fun e => by rw [ite_eq_right (ne (by decide))]; exact e⟩

/-- The same where the object had no buffer when the activation got control, whatever it has now: the slots come one after the other. -/
theorem setSeat_later (h : Stays P σ σ₁) {r : Ref} {f : Name} {v : Value M} (hf : isSeating f = true) (hn : IsObject σ r → ∀ u, M.field σ r n%"ViewedArrayBuffer" ≠ .obj u) : Stays P σ (M.setField σ₁ r f v) := by
  by_cases hk : M.kind σ₁ r = none
  · exact h.trans (.of_same ((M.laws.written_nowhere σ₁ r hk).1 f v))
  have hc := M.laws.setField_eq σ₁ r f v hk
  have other {s : Ref} (ne : s ≠ r) : M.contents (M.setField σ₁ r f v) s = M.contents σ₁ s := by rw [hc s, ite_eq_right ne]
  have field (s : Ref) {g : Name} (hg : isSeating g = false) : M.field (M.setField σ₁ r f v) s g = M.field σ₁ s g := by
    rw [field_of _ s, field_of σ₁ s]
    by_cases e : s = r
    · subst e; rw [hc s, ite_eq_left rfl]; show (find? g (setIn f v (M.fields σ₁ s))).getD .absent = _
      rw [find?_setIn, ite_eq_right (by rintro rfl; rw [hf] at hg; cases hg)]; rfl
    · rw [other e]
  have rest (s : Ref) : M.kind (M.setField σ₁ r f v) s = M.kind σ₁ s ∧ M.prop (M.setField σ₁ r f v) s = M.prop σ₁ s ∧ M.propKeys (M.setField σ₁ r f v) s = M.propKeys σ₁ s := by
    by_cases e : s = r
    · subst e; have := (hc s).trans (ite_eq_left rfl); exact ⟨congrArg Contents.kind this, congrArg Contents.prop this, congrArg Contents.propKeys this⟩
    · exact ⟨congrArg Contents.kind (other e), congrArg Contents.prop (other e), congrArg Contents.propKeys (other e)⟩
  refine ⟨fun s hs => (rest s).1.trans (h.kind s hs), fun s g hs hg => (field s (no_slot hg).1).trans (h.method s g hs hg), fun s hs => ?_, fun s hs => by unfold IsClosed; rw [field s (by decide)]; exact h.extensible s hs,
    fun s hs hc => (field s (by decide)).trans (h.prototype s hs hc), fun s k hs hl hc hk => by rw [(rest s).2.1]; exact h.absent s k hs hl hc hk, fun s k p hs hl hp hf => by rw [(rest s).2.1]; exact h.fixed s k p hs hl hp hf,
    fun s hs => by rw [(rest s).2.2]; exact h.keys s hs, fun s hs hb => by rw [field s (by decide)]; exact (h.blocks s hs hb).kinds fun r _ => (rest r).1⟩
  have old := h.slots s hs
  have buffer {g : Name} (hg : isBuffering g = true) := field s (buffer_no_seat g hg)
  refine ⟨fun u hu g hg => ?_, by rw [buffer (by decide)]; exact old.fixed, by rw [buffer (by decide)]; exact old.plain, by rw [buffer (by decide), buffer (by decide)]; exact old.block,
    by rw [buffer (by decide)]; exact old.small⟩
  by_cases e : s = r
  · subst e; exact absurd hu (hn hs u)
  · rw [field_of _ s, other e, ← field_of σ₁ s]; exact old.seats u hu g hg

theorem same_fields (o : Ref) (g : Name) : (find? g (M.contents σ o).fields).getD .absent = M.field σ o g := (M.laws.fields_eq σ o g).symm

/-- A property of an object gets other attributes, or is new: the object can be extended when it is new, and one that is not configurable is still what it was. -/
theorem setProp_stays {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (new : IsObject σ o → IsPlain P σ o → M.prop σ o k = none → ¬IsClosed σ o ∧ ¬IsReserved P σ o k)
    (still : IsObject σ o → IsPlain P σ o → ∀ q, M.prop σ o k = some q → isFixed q = true → IsStill q p) : Stays P σ (M.setProp σ o k p) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).2.2.2.2.2.2.1 k p)
  refine .of_changed (M.laws.setProp_eq σ o k p hk) rfl (fun _ g _ => same_fields o g) (fun _ => slots_same fun g _ => same_fields o g) (fun _ => .inl (same_fields o _)) (fun _ _ => same_fields o _) (fun ho hl k' hc h => ?_) (fun ho hl k' q h hf => ?_)
    setProp_keys
  · show (if M.keyIs k' k then some p else M.prop σ o k') = none
    rw [ite_eq_right]; exact h
    intro e; rw [key_eq e] at h hc; exact hc.elim (new ho hl h).1 (new ho hl h).2
  · show ∃ p', (if M.keyIs k' k then some p else M.prop σ o k') = some p' ∧ _
    by_cases e : M.keyIs k' k = true
    · rw [ite_eq_left e]; exact ⟨p, rfl, still ho hl q (key_eq e ▸ h) hf⟩
    · rw [ite_eq_right e]; exact ⟨q, h, .refl hf⟩

/-- A property that is configurable goes. -/
theorem removeProp_stays {o : Ref} {k : Key M.toSorts} (h : IsObject σ o → IsPlain P σ o → ∀ q, M.prop σ o k = some q → isFixed q = false) : Stays P σ (M.removeProp σ o k) := by
  by_cases hk : M.kind σ o = none
  · exact .of_same ((M.laws.written_nowhere σ o hk).2.2.2.2.2.2.2.1 k)
  refine .of_changed (M.laws.removeProp_eq σ o k hk) rfl (fun _ g _ => same_fields o g) (fun _ => slots_same fun g _ => same_fields o g) (fun _ => .inl (same_fields o _)) (fun _ _ => same_fields o _) (fun _ _ k' _ h' => ?_) (fun ho hl k' q h' hf => ?_)
    fun h => h.sublist List.filter_sublist
  · show (if M.keyIs k' k then none else M.prop σ o k') = none
    split <;> first | rfl | exact h'
  · show ∃ p', (if M.keyIs k' k then none else M.prop σ o k') = some p' ∧ _
    rw [ite_eq_right]; exact ⟨q, h', .refl hf⟩
    intro e; rw [key_eq e] at h'; rw [h ho hl q h'] at hf; cases hf

end EcmaEngine.Invariants
