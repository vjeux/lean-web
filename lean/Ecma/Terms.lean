import Ecma.Calendar
import Ecma.Machine.Eval
import Ecma.Machine.Memory
import Ecma.Machine.Relation

/-!
# What the terms of ECMA-262 mean here

ECMA-262 defines its terms in sentences: "A _function object_ is an object that supports the [[Call]] internal method" (§6.1.7.2).
The steps use a term through a type (`Notation.Ty`), a condition or a primitive, whose meaning is a function of the machine. Each
theorem here says of one term that this function is what its sentence says. In the transcription, the mark of that sentence names the
theorem (spec 010 FR12), and `notation gen --check` looks for it.

A value of the machine is of one of the kinds of `Val`, which is the list of the types (§6.1, §6.2). `Val.isLanguageValue` tells the
language's from the others.
-/

namespace Ecma.Terms

open Notation Machine

variable {M : Model} (E : Env M) (σ : M.Store) (v : Value M)

/-! ## The types of the language (§6.1) -/

/-- §6.1: "The ECMAScript language types are Undefined, Null, Boolean, String, Symbol, Number, BigInt, and Object." -/
theorem languageValue : isA E σ (.kind .languageValue) v = true ↔
    v = .undefined ∨ v = .null ∨ (∃ b, v = .bool b) ∨ (∃ s, v = .str s) ∨ (∃ r, v = .sym r) ∨ (∃ x, v = .num x) ∨
      (∃ x, v = .big x) ∨ ∃ r, v = .obj r := by
  cases v <;> simp [isAIn, isKind, Val.isLanguageValue]

/-- §6.2: specification type values "cannot be stored as properties of objects or values of ECMAScript language variables": what a store says of a
property of an object and of a variable, in every model and after any steps, is a value of the language. A variable that is imported has the one that
is in the module, and one that isn't initialized has none. -/
theorem storedValues :
    (∀ (o : Ref) (k : Key M.toSorts) v w e c, M.prop σ o k = some (.data v w e c) → v.val.isLanguageValue = true) ∧
    (∀ (o : Ref) (k : Key M.toSorts) g s e c, M.prop σ o k = some (.accessor g s e c) → g.val.isLanguageValue = true ∧ s.val.isLanguageValue = true) ∧
    ∀ (env : Ref) (n : M.Str) v m s d, M.binding σ env n = some (.direct v m s d) → v.val.isLanguageValue = true :=
  ⟨fun _ _ v _ _ _ _ => v.isLanguageValue, fun _ _ g s _ _ _ => ⟨g.isLanguageValue, s.isLanguageValue⟩, fun _ _ v _ _ _ _ => v.isLanguageValue⟩

/-- §6.2, §6.2.3, §9.1, §9.4: so no property and no variable has a List, a Record such as an Environment Record or an execution context, an Abstract
Closure, a Completion Record, a Parse Node, an enum or a mathematical value: "It is impossible for an ECMAScript program to directly access or
manipulate such values". -/
theorem noSpecificationValue (v : LanguageValue M.toSorts) : (∀ r, v.val ≠ .list r) ∧ (∀ r, v.val ≠ .record r) ∧ (∀ x, v.val ≠ .enum x) ∧
    (∀ x, v.val ≠ .math x) ∧ (∀ a cs, v.val ≠ .closure a cs) ∧ (∀ t w x, v.val ≠ .completion t w x) ∧ (∀ t n, v.val ≠ .node t n) ∧
    ∀ a, v.val ≠ .alg a := by
  obtain ⟨v, h⟩ := v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rintro rfl <;> cases h

/-- §6.1.7.2: internal slots "are allocated as part of the process of creating an object, Symbol, or Private Name and may not be dynamically added":
where the object doesn't have the slot [[`f`]] that a step sets, there is no next step; where it does, the step changes the value of this slot and nothing
else. -/
theorem slotsAreNotAdded {P : Machine.Program} {H : HostOps M} {c : Config M H} {alg pc L dst fs p r f e} {o : Ref} {v : Value M} {σ : M.Store}
    (i : Runs1 P c alg pc L dst fs p (.setField r f e)) (h : evalAll (Machine.env P c fs) L [r, e] c.store = .ok [.obj o, v] σ) :
    (isThere (M.field σ o f) = false → ∀ x c', ¬ Machine.Step P H c x c') ∧
      ∀ {x c'}, Machine.Step P H c x c' → c'.store = M.setField σ o f v := by
  have hstep := step_of_runs1 (H := H) i
  simp only [exec, h, putInField] at hstep
  refine ⟨fun hn x c' hs => ?_, fun {x c'} hs => ?_⟩ <;> rcases step_spec.1 hs with ⟨hs, _⟩ | ⟨_, _, hs, _⟩ <;> rw [hs] at hstep
  · rw [hn] at hstep; cases hstep
  · rw [hn] at hstep; cases hstep
  · split at hstep
    · cases hstep; rfl
    · cases hstep
  · split at hstep <;> cases hstep

/-- The same for the step that sets the slot whose name a value has. -/
theorem slotsAreNotAddedByName {E : Machine.Env M} {o : Ref} {n v : Value M} {σ : M.Store} {f : Name} {cx : List Ref} (hn : Prim.fieldName n = some f) :
    (isThere (M.field σ o f) = false → Act.setFieldNamed E [.obj o, n, v] σ cx = .fail (.stuck f) σ) ∧
      (isThere (M.field σ o f) = true → Act.setFieldNamed E [.obj o, n, v] σ cx = .ok (M.setField σ o f v) cx) := by
  constructor <;> intro h <;> simp only [Act.setFieldNamed, hn, h]

/-- §4.4.5: "member of one of the types Undefined, Null, Boolean, Number, BigInt, Symbol, or String": a value of the language that is no object. -/
theorem primitiveValue : (isA E σ (.kind .languageValue) v && !isA E σ .object v) = true ↔
    v = .undefined ∨ v = .null ∨ (∃ b, v = .bool b) ∨ (∃ x, v = .num x) ∨ (∃ x, v = .big x) ∨ (∃ r, v = .sym r) ∨ ∃ s, v = .str s := by
  cases v <;> simp [isAIn, isKind, Val.isLanguageValue]

/-- §4.4.13, §4.4.15: the "type whose sole value is the *undefined* value", and the "type whose sole value is the *null* value". -/
theorem undefinedAndNull : (isA E σ .undefined v = true ↔ v = .undefined) ∧ (isA E σ .null v = true ↔ v = .null) := by
  cases v <;> simp [isAIn]

/-- §6.1.3: "The Boolean type represents a logical entity having two values, called *true* and *false*." -/
theorem boolean : isA E σ .boolean v = true ↔ v = .bool true ∨ v = .bool false := by
  cases v with
  | bool b => cases b <;> simp [isAIn]
  | _ => simp [isAIn]

/-- §6.1.4: a value of the String type is a String. -/
theorem string : isA E σ .string v = true ↔ ∃ s, v = .str s := by cases v <;> simp [isAIn]

/-- §6.1.5: a value of the Symbol type is a Symbol. -/
theorem symbol : isA E σ .symbol v = true ↔ ∃ r, v = .sym r := by cases v <;> simp [isAIn]

/-- §6.1.6.1: a value of the Number type is a Number. -/
theorem number : isA E σ .number v = true ↔ ∃ x, v = .num x := by cases v <;> simp [isAIn]

/-- §6.1.6.2: a value of the BigInt type is a BigInt. -/
theorem bigint : isA E σ .bigint v = true ↔ ∃ x, v = .big x := by cases v <;> simp [isAIn]

/-- §6.1.7: a value of the Object type is an Object. -/
theorem object : isA E σ .object v = true ↔ ∃ r, v = .obj r := by cases v <;> simp [isAIn]

/-- §6.1.7: "A property key is either a String or a Symbol. All Strings and Symbols, including the empty String, are valid as property
keys." -/
theorem propertyKey : isA E σ (.kind .propertyKey) v = true ↔ (∃ s, v = .str s) ∨ ∃ r, v = .sym r := by
  cases v <;> simp [isAIn, isKind]

/-- §6.1.7: "Each own property of an object must each have a key value that is distinct from the key values of the other own properties of that object." -/
def KeysAreDistinct (σ : M.Store) (o : Ref) : Prop := (M.propKeys σ o).Pairwise fun p q => M.keyIs p q = false

/-- §6.1.7: whatever a step does to the properties of an object, by the three operations of the store that steps have for it, each key stays distinct
from the others: a new property comes behind them when no other one has its key, and takes the place of the one that has it. -/
theorem propertyKeysStayDistinct (o o' : Ref) (hk : M.kind σ o ≠ none) (h : KeysAreDistinct σ o') :
    (∀ p a, KeysAreDistinct (M.setProp σ o p a) o') ∧ (∀ p, KeysAreDistinct (M.removeProp σ o p) o') ∧
      ∀ ps : List (Key M.toSorts × Property M.toSorts), KeysAreDistinct (M.setProps σ o ps) o' := by
  have symm (p q : Key M.toSorts) : M.keyIs p q = M.keyIs q p := by
    cases p <;> cases q <;> simp only [Ops.keyIs]
    · rw [Bool.eq_iff_iff, M.laws.strIs_iff, M.laws.strIs_iff]; exact eq_comm
    · rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact eq_comm
  have one (σ : M.Store) (hk : M.kind σ o ≠ none) (h : KeysAreDistinct σ o') (p a) : KeysAreDistinct (M.setProp σ o p a) o' := by
    have he := congrArg Contents.propKeys (M.laws.setProp_eq σ o p a hk o')
    unfold KeysAreDistinct
    simp only [Ops.contents] at he
    rw [he]
    split
    · next hr =>
      subst hr
      simp only
      split
      · exact h
      · next hn =>
        refine List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, fun q hq r hr => ?_⟩
        rw [List.mem_singleton.mp hr, symm]
        simpa using fun hx => hn (List.any_eq_true.mpr ⟨q, hq, hx⟩)
    · exact h
  refine ⟨one σ hk h, fun p => ?_, fun ps => ?_⟩
  · have he := congrArg Contents.propKeys (M.laws.removeProp_eq σ o p hk o')
    unfold KeysAreDistinct
    simp only [Ops.contents] at he
    rw [he]
    split
    · next hr => subst hr; exact h.filter _
    · exact h
  · rw [M.laws.setProps_eq]
    induction ps generalizing σ with
    | nil => exact h
    | cons p ps ih =>
      refine ih (σ := M.setProp σ o p.1 p.2) ?_ (one σ hk h p.1 p.2)
      have he := congrArg Contents.kind (M.laws.setProp_eq σ o p.1 p.2 hk o)
      simp only [Ops.contents, ↓reduceIte] at he
      rw [he]; exact hk

/-! ### Strings (§6.1.4) -/

/-- §6.1.4: "The String type is the set of all ordered sequences of zero or more 16-bit unsigned integer values": each String is one, and
each such sequence is that of a String, of one only. -/
theorem strings_are_sequences : (∀ s : M.Str, ∀ u ∈ M.strUnits s, u < 2 ^ 16) ∧
    (∀ us : List Nat, (∀ u ∈ us, u < 2 ^ 16) → M.strUnits (M.strOfUnits us) = us) ∧
    ∀ s t : M.Str, M.strIs s t = true ↔ M.strUnits s = M.strUnits t :=
  ⟨fun s => M.laws.strUnits_lt s, fun us h => M.laws.strUnits_of us h, M.laws.strIs_iff⟩

/-- §6.1.4: "These positions are indexed with non-negative integers. The first element (if any) is at index 0, the next element (if any)
at index 1, and so on. The length of a String is the number of elements (i.e., 16-bit values) within it. The empty String has length
zero and therefore contains no elements." -/
theorem elements_of_a_string (s : M.Str) : M.strLength s = (M.strUnits s).length ∧
    (∀ i, M.strUnit s i = (M.strUnits s)[i]?) ∧ M.strUnits (M.strOfUnits []) = [] :=
  ⟨M.laws.strLength_eq s, M.laws.strUnit_eq s, M.laws.strUnits_of [] (by simp)⟩

/-- A natural number that is not below `lo` and not above `hi`. -/
theorem between (lo hi : Nat) : Machine.between lo hi v = true ↔ ∃ n : Nat, v = .math (.int n) ∧ lo ≤ n ∧ n ≤ hi := by
  unfold Machine.between
  split
  · next n =>
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact ⟨fun h => ⟨n, rfl, h⟩, fun ⟨m, hm, h⟩ => by injection hm with hm; injection hm with hm; injection hm with hm; exact hm ▸ h⟩
  · next h => simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; intro n hv; exact absurd hv (h n)

/-- §6.1.4: "every code unit with a numeric value in the inclusive interval from 0xD800 to 0xDBFF (… a leading surrogate …) and every code
unit with a numeric value in the inclusive interval from 0xDC00 to 0xDFFF (… a trailing surrogate …)". -/
theorem surrogates :
    (isA E σ (.kind .leadingSurrogate) v = true ↔ ∃ n : Nat, v = .math (.int n) ∧ 0xD800 ≤ n ∧ n ≤ 0xDBFF) ∧
    (isA E σ (.kind .trailingSurrogate) v = true ↔ ∃ n : Nat, v = .math (.int n) ∧ 0xDC00 ≤ n ∧ n ≤ 0xDFFF) :=
  ⟨between v _ _, between v _ _⟩

/-- §6.1.4: "the string-concatenation of _A_, _B_, ..." of two Strings "denotes the String value whose sequence of code units is the
concatenation of the code units (in order) of each of the arguments (in order)". `EcmaEngine.StringCorrect.concatenates` says it of any
number of them, and of code units. -/
theorem stringConcatenation (s t : M.Str) : M.strUnits (M.strConcat s t) = M.strUnits s ++ M.strUnits t := M.laws.strUnits_concat s t

/-- §6.1.4: "the substring of _S_ from _inclusiveStart_ to _exclusiveEnd_ … denotes the String value consisting of the consecutive code
units of _S_ beginning at index _inclusiveStart_ and ending immediately before index _exclusiveEnd_". -/
theorem substring (s : M.Str) (a b : Nat) (h : a ≤ b) (hb : b ≤ M.strLength s) :
    Prim.substring E [.str s, .math (.int a), .math (.int b)] σ = .ok (.str (M.strSub s a b)) σ ∧
      (M.strUnits (M.strSub s a b)).length = b - a ∧ ∀ i, i < b - a → (M.strUnits (M.strSub s a b))[i]? = (M.strUnits s)[a + i]? := by
  have hb' := hb
  rw [M.laws.strLength_eq] at hb'
  refine ⟨?_, ?_, ?_⟩
  · show (match Nat.ble a b && Nat.ble b (M.strLength s) with
      | true => Prim.pure (.str (M.strSub s a b)) σ
      | false => _) = _
    rw [Nat.ble_eq.mpr h, Nat.ble_eq.mpr hb]; rfl
  · rw [M.laws.strUnits_sub, List.length_drop, List.length_take]; omega
  · intro i hi
    rw [M.laws.strUnits_sub, List.getElem?_drop, List.getElem?_take]
    simp; omega

/-- §6.1.4: "If the "to" suffix is omitted, the length of _S_ is used as the value of _exclusiveEnd_." -/
theorem substringWithoutEnd (s : M.Str) (a : Nat) :
    Prim.substringFrom E [.str s, .math (.int a)] σ = Prim.substring E [.str s, .math (.int a), .math (.int (M.strLength s))] σ := by
  show (match Nat.ble a (M.strLength s) with | true => _ | false => _) =
    match Nat.ble a (M.strLength s) && Nat.ble (M.strLength s) (M.strLength s) with | true => _ | false => _
  rw [show Nat.ble (M.strLength s) (M.strLength s) = true from Nat.ble_eq.mpr (Nat.le_refl _), Bool.and_true]

/-! ### Numbers (§5.2.6, §6.1.6.1) -/

/-- What a Number is, by its mathematical value: the finite ones have one. -/
theorem numMath_isSome (x : M.Number) : (M.numMath x).isSome = true ↔
    M.numView x ≠ .nan ∧ M.numView x ≠ .posInf ∧ M.numView x ≠ .negInf := by
  rw [M.laws.numMath_eq]; cases M.numView x <;> simp

/-- §5.2.6: "A conversion from a Number … _x_ to a mathematical value is denoted as "the mathematical value of _x_", or ℝ(_x_). The
mathematical value of *+0*𝔽 and *-0*𝔽 is the mathematical value 0. The mathematical value of non-finite values is not defined." -/
theorem mathematicalValueOf (x : M.Number) :
    (∀ q, M.numView x = .real q → Prim.toMath E [.num x] σ = .ok (.math (.ofRat q)) σ) ∧
    (M.numView x = .negZero → Prim.toMath E [.num x] σ = .ok (.math (.int 0)) σ) ∧
    (M.numView x = .nan ∨ M.numView x = .posInf ∨ M.numView x = .negInf → ∃ why, Prim.toMath E [.num x] σ = .fail why σ) := by
  have h : Prim.toMath E [.num x] σ = Prim.defined (M.numMath x) σ := rfl
  rw [h, M.laws.numMath_eq]
  refine ⟨fun q h => by rw [h]; rfl, fun h => by rw [h]; rfl, fun h => ?_⟩
  rcases h with h | h | h <;> rw [h] <;> exact ⟨_, rfl⟩

/-- §5.2.6: "The extended mathematical value of _x_ is the mathematical value of _x_ for finite values, and is +∞ and -∞ for *+∞*𝔽 and *-∞*𝔽
respectively; it is not defined for *NaN*." -/
theorem extendedMathematicalValueOf (x : M.Number) :
    (M.numView x = .posInf → Prim.toExtendedMath E [.num x] σ = .ok (.math .posInf) σ) ∧
    (M.numView x = .negInf → Prim.toExtendedMath E [.num x] σ = .ok (.math .negInf) σ) ∧
    (M.numView x = .nan → ∃ why, Prim.toExtendedMath E [.num x] σ = .fail why σ) ∧
    (M.numView x = .negZero ∨ (∃ q, M.numView x = .real q) → Prim.toExtendedMath E [.num x] σ = Prim.toMath E [.num x] σ) := by
  have h : Prim.toExtendedMath E [.num x] σ = match M.numView x with
    | .posInf => Prim.pure (.math .posInf) σ
    | .negInf => Prim.pure (.math .negInf) σ
    | _ => Prim.defined (M.numMath x) σ := rfl
  have h' : Prim.toMath E [.num x] σ = Prim.defined (M.numMath x) σ := rfl
  rw [h, h', M.laws.numMath_eq]
  refine ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl, fun h => by rw [h]; exact ⟨_, rfl⟩, fun h => ?_⟩
  rcases h with h | ⟨q, h⟩ <;> rw [h]

/-- §5.2.6: a BigInt has its integer as its mathematical value, and "the BigInt value for" an integer is the BigInt that has it. -/
theorem bigIntValueFor (n : Int) (x : M.BigInt) :
    M.bigInt (M.bigOf n) = n ∧ Prim.toMath E [.big x] σ = .ok (.math (.int (M.bigInt x))) σ := ⟨M.laws.bigInt_of n, rfl⟩

/-- §5.2.6: "A conversion from an integer _x_ to a BigInt is denoted as "the BigInt value for _x_" or ℤ(_x_)": what the steps get is the
BigInt with that value, or a stop when it has more bits than the implementation holds. -/
theorem toBigInt (n : Int) : Prim.toBigInt E [.math (.int n)] σ = .ok (.big (M.bigOf n)) σ ∧ M.bigInt (M.bigOf n) = n ∨
    Prim.toBigInt E [.math (.int n)] σ = .fail (.limit n%"BigInt size") σ := by
  show Prim.bigOf n σ = _ ∧ _ ∨ Prim.bigOf n σ = _
  unfold Prim.bigOf
  split
  · exact .inl ⟨rfl, M.laws.bigInt_of n⟩
  · exact .inr rfl

/-- §5.2.6: "the Number value for _x_" or 𝔽(_x_), "defined in" §6.1.6.1, for a mathematical value that is exact. -/
theorem numberValueFor (x : Math) (q : Rat) (h : x.rat? = some q) :
    Prim.toNumber E [.math x] σ = .ok (.num (M.numOf x)) σ ∧ NumberValueFor q (M.numView (M.numOf x)) := ⟨rfl, M.laws.numView_of x q h⟩

/-- §5.2.6: a value is a mathematical value when it is a real number: an integer, another rational number, or a real one that is only
described (§21.3). -/
theorem mathematicalValue : isA E σ (.kind .mathematicalValue) v = true ↔
    (∃ n, v = .math (.int n)) ∨ (∃ q h, v = .math (.frac q h)) ∨ ∃ x, v = .real x := by
  cases v with
  | math x => cases x with
    | frac q h => simp [isAIn, isKind, h]
    | _ => simp [isAIn, isKind]
  | _ => simp [isAIn, isKind]

/-- §5.2.6: "Extended mathematical values: Mathematical values together with +∞ and -∞": besides the real numbers that are only described, a
mathematical value here is a rational number or one of the two infinities. -/
theorem extendedMathematicalValue : ((∃ x, v = .math x) ∨ ∃ x, v = .real x) ↔
    isA E σ (.kind .mathematicalValue) v = true ∨ v = .math .posInf ∨ v = .math .negInf := by
  cases v with
  | math x => cases x <;> simp [isAIn, isKind]
  | _ => simp [isAIn, isKind]

/-- §5.2.6: "the term integer … refers to a mathematical value which is in the set of integers". -/
theorem integer : isA E σ (.kind .integer) v = true ↔ ∃ n : Int, v = .math (.int n) := by
  cases v with
  | math x => cases x <;> simp [isAIn, isKind]
  | _ => simp [isAIn, isKind]

/-- §5.2.6: "the term integral Number … refers to a finite Number value whose mathematical value is in the set of integers". -/
theorem integralNumber : isA E σ (.kind .integralNumber) v = true ↔ ∃ x, v = .num x ∧ ∃ n : Int, M.numMath x = some (.int n) := by
  cases v with
  | num x =>
    simp only [isAIn, isKind, Prim.intOfNum]
    cases h : M.numMath x with
    | none => simp [h]
    | some y => cases y <;> simp [h]
  | _ => simp [isAIn, isKind]

/-- §6.1.6.1: the finite Numbers are those that have a mathematical value (§5.2.6): not *NaN*, *+∞*𝔽 and *-∞*𝔽. -/
theorem finite (x : M.Number) : predicate E σ .isFinite [.num x] = .ok (M.numMath x).isSome := by
  show (match M.numView x with | .real _ | .negZero => Except.ok true | _ => .ok false) = _
  rw [M.laws.numMath_eq]
  cases M.numView x <;> rfl

/-- `<` goes on from one to the next, over the extended real numbers. -/
theorem lt_trans {x y z : Math} (h : x.lt y = true) (h' : y.lt z = true) : x.lt z = true := by
  have rat (p : Rat) (x : Math) (hx : x.rat? = some p) (q : Rat) (y : Math) (hy : y.rat? = some q) := Math.lt_iff hx hy
  have finite (x : Math) : (∃ p, x.rat? = some p) ∨ x = .posInf ∨ x = .negInf := by cases x <;> simp [Math.rat?]
  rcases finite x with ⟨p, hx⟩ | rfl | rfl <;> rcases finite y with ⟨q, hy⟩ | rfl | rfl <;> rcases finite z with ⟨r, hz⟩ | rfl | rfl
  · rw [rat p x hx r z hz]; exact Std.lt_trans ((rat p x hx q y hy).mp h) ((rat q y hy r z hz).mp h')
  all_goals first
    | (cases x <;> simp [Math.lt, Math.rat?] at *; done)
    | (cases y <;> simp [Math.lt, Math.rat?] at *; done)
    | (cases z <;> simp [Math.lt, Math.rat?] at *; done)
    | simp [Math.lt] at *

/-- `<` holds in at most one direction, and when it holds in none the values are the same. -/
theorem lt_or_eq (x y : Math) : x.lt y = true ∧ y.lt x = false ∨ x.lt y = false ∧ y.lt x = true ∨ x.lt y = false ∧ y.lt x = false ∧ x = y := by
  have finite (x : Math) : (∃ p, x.rat? = some p) ∨ x = .posInf ∨ x = .negInf := by cases x <;> simp [Math.rat?]
  have rat {p q : Rat} (hx : x.rat? = some p) (hy : y.rat? = some q) := And.intro (Math.lt_iff hx hy) (Math.lt_iff hy hx)
  simp only [← Bool.not_eq_true]
  rcases finite x with ⟨p, hx⟩ | rfl | rfl <;> rcases finite y with ⟨q, hy⟩ | rfl | rfl
  · rw [(rat hx hy).1, (rat hx hy).2]
    rcases Std.lt_trichotomy p q with h | h | h
    · exact .inl ⟨h, fun h' => Std.lt_irrefl (Std.lt_trans h h')⟩
    · subst h; exact .inr (.inr ⟨Std.lt_irrefl, Std.lt_irrefl, Math.eq_of_rat? hx hy⟩)
    · exact .inr (.inl ⟨fun h' => Std.lt_irrefl (Std.lt_trans h h'), h⟩)
  all_goals first
    | (cases x <;> simp [Math.lt, Math.rat?] at *; done)
    | (cases y <;> simp [Math.lt, Math.rat?] at *; done)
    | simp [Math.lt]

/-- `f` applied to the first value and each of the others in turn gives one of them that `better` prefers to no other. -/
theorem fold_spec (f : Math → Math → Math) (le : Math → Math → Prop) (refl : ∀ x, le x x) (trans : ∀ {x y z}, le x y → le y z → le x z)
    (pick : ∀ x y, (f x y = x ∨ f x y = y) ∧ le (f x y) x ∧ le (f x y) y) : ∀ (xs : List Math) (a : Math),
    ∃ m, Prim.fold f a (xs.map fun x => (.math x : Value M)) = some m ∧ m ∈ a :: xs ∧ ∀ x ∈ a :: xs, le m x
  | [], a => ⟨a, rfl, by simp, by simp [refl]⟩
  | x :: xs, a => by
    obtain ⟨m, h₁, h₂, h₃⟩ := fold_spec f le refl trans pick xs (f a x)
    obtain ⟨p₁, p₂, p₃⟩ := pick a x
    refine ⟨m, h₁, ?_, ?_⟩
    · rcases List.mem_cons.1 h₂ with h | h
      · rcases p₁ with p | p <;> simp [h, p]
      · simp [h]
    · have hf := h₃ (f a x) (by simp)
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact trans hf p₂
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact trans hf p₃
        · exact h₃ y (by simp [hy])

/-- §5.2.6: "The mathematical function min(_x1_, _x2_, … , _xN_) produces the mathematically smallest of _x1_ through _xN_. The mathematical function
max(_x1_, _x2_, ..., _xN_) produces the mathematically largest of _x1_ through _xN_. The domain and range of these mathematical functions are the
extended mathematical values": it is one of them, and none is smaller, or larger. -/
theorem smallestAndLargest (a : Math) (xs : List Math) :
    (∃ m, Prim.min E ((a :: xs).map .math) σ = .ok (.math m) σ ∧ m ∈ a :: xs ∧ ∀ x ∈ a :: xs, x.lt m = false) ∧
    ∃ m, Prim.max E ((a :: xs).map .math) σ = .ok (.math m) σ ∧ m ∈ a :: xs ∧ ∀ x ∈ a :: xs, m.lt x = false := by
  have refl (x : Math) : x.lt x = false := by rcases lt_or_eq x x with h | h | h <;> simp_all
  have trans {x y z : Math} (h : y.lt x = false) (h' : z.lt y = false) : z.lt x = false := by
    rw [← Bool.not_eq_true]; intro h''
    rcases lt_or_eq x y with ⟨h₁, _⟩ | ⟨_, h₁⟩ | ⟨_, _, rfl⟩
    · rw [lt_trans h'' h₁] at h'; cases h'
    · rw [h] at h₁; cases h₁
    · rw [h'] at h''; cases h''
  constructor
  · obtain ⟨m, h₁, h₂, h₃⟩ := fold_spec (M := M) Math.min (fun x y => y.lt x = false) refl trans (fun x y => by
      unfold Math.min; rcases lt_or_eq x y with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', _⟩ <;> simp [h, h', refl]) xs a
    exact ⟨m, by show Prim.defined (Prim.fold Math.min a (xs.map _)) σ = _; rw [h₁]; rfl, h₂, h₃⟩
  · obtain ⟨m, h₁, h₂, h₃⟩ := fold_spec (M := M) Math.max (fun x y => x.lt y = false) refl (fun h h' => trans h' h) (fun x y => by
      unfold Math.max; rcases lt_or_eq x y with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', _⟩ <;> simp [h, h', refl]) xs a
    exact ⟨m, by show Prim.defined (Prim.fold Math.max a (xs.map _)) σ = _; rw [h₁]; rfl, h₂, h₃⟩

/-- §5.2.6: "The phrase "the result of clamping _x_ between _lower_ and _upper_" … produces _lower_ if _x_ < _lower_, produces _upper_ if
_x_ > _upper_, and otherwise produces _x_." -/
theorem clamping (x lower upper : Math) (h : lower.lt upper = true ∨ lower = upper) : Prim.clamp E [.math x, .math lower, .math upper] σ =
    .ok (.math (if x.lt lower then lower else if upper.lt x then upper else x)) σ := by
  show Prim.pure (.math ((x.max lower).min upper)) σ = _
  unfold Prim.pure Math.max Math.min
  have self (y : Math) : y.lt y = false := by
    cases y <;> simp [Math.lt, Math.intLt_eq]
  cases hx : x.lt lower with
  | true =>
    simp only [ite_true]
    rcases h with h | h
    · have : upper.lt lower = false := by
        rw [← Bool.not_eq_true]; intro h'
        exact absurd (lt_trans h h') (by simp [self])
      simp [this]
    · subst h; simp [self]
  | false => simp

/-- §5.2.6: "Numeric operators such as +, ×, =, and ≥ refer to those operations as determined by the type of the operands": the operations of `Math`
for mathematical values, which `Math.rat?_add` and its companions say are "the usual" ones and which are not there for "indeterminate forms",
and those of IEEE 754-2019 for Numbers, as `Laws` has them. -/
theorem numericOperators (x y : Math) (a b : M.Number) :
    (Prim.add E [.math x, .math y] σ = Prim.defined (x.add y) σ ∧ Prim.sub E [.math x, .math y] σ = Prim.defined (x.sub y) σ ∧
      Prim.mul E [.math x, .math y] σ = Prim.defined (x.mul y) σ ∧ Prim.div E [.math x, .math y] σ = Prim.defined (x.div y) σ) ∧
    (Prim.add E [.num a, .num b] σ = .ok (.num (M.numAdd a b)) σ ∧ Prim.sub E [.num a, .num b] σ = .ok (.num (M.numAdd a (M.numNeg b))) σ ∧
      Prim.mul E [.num a, .num b] σ = .ok (.num (M.numMul a b)) σ ∧ Prim.div E [.num a, .num b] σ = .ok (.num (M.numDiv a b)) σ) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- §5.2.6: "When applied to BigInts, the operators refer to the usual mathematical operations applied to the mathematical value of the BigInt",
unless the implementation has no room for the result. -/
theorem numericOperatorsOnBigInts (m n : M.BigInt) :
    (∀ r σ', Prim.add E [.big m, .big n] σ = .ok r σ' → ∃ k, r = .big k ∧ M.bigInt k = M.bigInt m + M.bigInt n) ∧
    (∀ r σ', Prim.sub E [.big m, .big n] σ = .ok r σ' → ∃ k, r = .big k ∧ M.bigInt k = M.bigInt m - M.bigInt n) ∧
    ∀ r σ', Prim.mul E [.big m, .big n] σ = .ok r σ' → ∃ k, r = .big k ∧ M.bigInt k = M.bigInt m * M.bigInt n := by
  have room (op : BigIntOperator) (x y k : Int) (r : Value M) (σ' : M.Store)
      (h : Prim.withRoom E op x y (fun σ => Prim.bigOf k σ) σ = .ok r σ') : ∃ b, r = .big b ∧ M.bigInt b = k := by
    unfold Prim.withRoom at h
    split at h
    · cases h
    · unfold Prim.bigOf at h
      split at h
      · cases h; exact ⟨_, rfl, M.laws.bigInt_of k⟩
      · cases h
  exact ⟨fun r σ' => room .sum _ _ _ r σ', fun r σ' => room .sum _ (-M.bigInt n) _ r σ', fun r σ' => room .product _ _ _ r σ'⟩

/-- §5.2.6: "Numeric operators applied to mixed-type operands (such as a Number and a mathematical value) are not defined": the machine stops. -/
theorem mixedOperands (x : Math) (a : M.Number) (n : M.BigInt) :
    ∀ f ∈ ([Machine.Prim.add, Machine.Prim.sub, Machine.Prim.mul, Machine.Prim.div] : List (Env M → List (Value M) → M.Store → Res M (Value M))),
      ∀ args ∈ [[.math x, .num a], [.num a, .math x], [.math x, .big n], [.big n, .math x], [.num a, .big n], [.big n, .num a]],
        f E args σ = Prim.badArgs σ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  cases x <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- §5.2.6: "=", "≥" and their like are "determined by the type of the operands", too: the order of the extended mathematical values, that of
IEEE 754-2019, where *NaN* is neither equal to nor ordered with anything, and that of the integers. For mixed operands they "are not defined":
the machine stops. -/
theorem comparisonOperators (x y : Math) (a b : M.Number) (m n : M.BigInt) :
    (compareValues .lt (.math x : Value M) (.math y) = .ok (x.lt y) ∧ compareValues .ge (.math x : Value M) (.math y) = .ok (y.le x) ∧
      compareValues .eq (.math x : Value M) (.math y) = .ok (Math.same x y)) ∧
    (∀ op, compareValues op (.num a : Value M) (.num b) = .ok (match op with
      | .lt => M.numLt a b
      | .gt => M.numLt b a
      | .le => !(M.numIs a M.numNaN || M.numIs b M.numNaN) && !M.numLt b a
      | .ge => !(M.numIs a M.numNaN || M.numIs b M.numNaN) && !M.numLt a b
      | .eq => !(M.numIs a M.numNaN || M.numIs b M.numNaN) && !M.numLt a b && !M.numLt b a
      | .ne => M.numIs a M.numNaN || M.numIs b M.numNaN || M.numLt a b || M.numLt b a)) ∧
    (compareValues .lt (.big m : Value M) (.big n) = .ok (decide (M.bigInt m < M.bigInt n)) ∧
      compareValues .ge (.big m : Value M) (.big n) = .ok (decide (M.bigInt n ≤ M.bigInt m)) ∧
      compareValues .eq (.big m : Value M) (.big n) = .ok (decide (M.bigInt m = M.bigInt n))) ∧
    ∀ op, ∀ p ∈ ([(.math x, .num a), (.num a, .math x), (.math x, .big n), (.big n, .math x), (.num a, .big n), (.big n, .num a)] :
      List (Value M × Value M)), compareValues op p.1 p.2 = badTest := by
  refine ⟨by cases x <;> exact ⟨rfl, rfl, rfl⟩, fun op => by cases op <;> rfl, ⟨rfl, rfl, rfl⟩, fun op => ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  cases x <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `min` and `max` go through their arguments, and there is no way past one that is no mathematical value. -/
theorem fold_none (g : Math → Math → Math) {v : Value M} (hv : ∀ x, v ≠ .math x) : ∀ (vs : List (Value M)) (a : Math), v ∈ vs → Prim.fold g a vs = none
  | w :: vs, a, hw => by
    cases w with
    | math b => exact fold_none g hv vs _ ((List.mem_cons.1 hw).resolve_left (hv b))
    | _ => rfl

/-- §5.2.6: "Mathematical functions min, max, abs, floor, and truncate are not defined for Numbers and BigInts": the machine stops when one is
among the arguments. -/
theorem functionsOfNumbers (vs : List (Value M)) (h : ∃ v ∈ vs, (∃ x, v = .num x) ∨ ∃ x, v = .big x) :
    ∀ f ∈ ([Machine.Prim.min, Machine.Prim.max, Machine.Prim.abs, Machine.Prim.floor, Machine.Prim.truncate] :
      List (Env M → List (Value M) → M.Store → Res M (Value M))), ∃ why, f E vs σ = .fail why σ := by
  obtain ⟨v, hv, h⟩ := h
  have ne (x : Math) : v ≠ .math x := by rintro rfl; simp at h
  have ends (g : Math → Math → Math) (a : Math) (ws : List (Value M)) (hw : v ∈ .math a :: ws) :
      ∃ why, (Prim.defined (Prim.fold g a ws) σ : Res M (Value M)) = .fail why σ := by
    rw [fold_none g ne ws a ((List.mem_cons.1 hw).resolve_left (ne a))]; exact ⟨_, rfl⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  match vs, hv with
  | [w], hv =>
    obtain rfl := List.mem_singleton.1 hv
    rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩
  | w :: w' :: ws, hv =>
    -- `floor` has a case for one argument that is a quotient by a power of 2, and none for two.
    have floor : ∃ why, Machine.Prim.floor E (w :: w' :: ws) σ = .fail why σ := by
      unfold Machine.Prim.floor
      split
      · next h => simp at h
      · next h => simp at h
      · exact ⟨_, rfl⟩
    cases w <;> first
      | exact ⟨ends _ _ _ hv, ends _ _ _ hv, ⟨_, rfl⟩, floor, _, rfl⟩
      | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, floor, _, rfl⟩

/-- §5.2.6: "An interval from _a_ (inclusive) to _b_ (inclusive) … includes all values _x_ of the same numeric type such that _a_ ≤ _x_ ≤
_b_, and no others." For the values of a type that are in such an interval of mathematical values. -/
theorem inclusiveInterval (t : Ty) (a b : Int) : isA E σ (.interval t (.math a 1) (.math b 1)) v = true ↔
    isA E σ t v = true ∧ ∃ x : Math, v = .math x ∧ (Math.int a).le x = true ∧ x.le (.int b) = true := by
  have whole (n : Int) : Prim.literal E σ (.math n 1) = .ok (.math (.int n)) := by simp only [Prim.literal, Prim.ratio]
  simp only [isAIn, whole, Bool.and_eq_true]
  refine and_congr_right fun _ => ?_
  cases v <;> simp [intervalLe]

/-- §5.2.6: "An interval from _a_ (inclusive) to _b_ (exclusive) includes all values _x_ of the same numeric type such that _a_ ≤ _x_ < _b_, and
no others": what a List of the integers in one has (`Val.interval`). -/
theorem halfOpenInterval (a : Int) (n : Nat) (x : Int) :
    (.math (.int x) : Value M) ∈ Val.integers false a n ↔ a ≤ x ∧ x < a + n := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [Val.getElem?_integers] at hi
    split at hi
    · next h =>
      simp only [Option.some.injEq, Val.math.injEq, Math.int.injEq] at hi
      omega
    · cases hi
  · intro ⟨h₁, h₂⟩
    refine ⟨(x - a).toNat, ?_⟩
    rw [Val.getElem?_integers, ite_eq_left (by omega)]
    congr 3
    omega

/-- §5.2.6: "For the purpose of defining intervals, *-0*𝔽 < *+0*𝔽 …. *NaN* is never included in an interval." -/
theorem numberInterval (a x b : M.Number) (h : intervalLe (M := M) (.num a) (.num x) = true ∧ intervalLe (M := M) (.num x) (.num b) = true) :
    M.numView x ≠ .nan := by
  intro hx
  have lt (y : M.Number) : M.numLt y x = false ∧ M.numLt x y = false := by
    simp only [← Bool.not_eq_true, M.laws.numLt_iff, hx]
    cases M.numView y <;> simp [NumberView.Lt]
  have hn : M.numIs x M.numNaN = true := by rw [M.laws.numIs_iff, hx, M.laws.numView_nan]
  have hz : M.numIs x M.numNegZero = false := by
    rw [← Bool.not_eq_true, M.laws.numIs_iff, hx, M.laws.numView_negZero]; simp
  have := h.2
  simp only [intervalLe, (lt b).2, hn, hz] at this
  cases hb : M.numIs x b <;> simp [hb] at this

/-- §5.2.6: "an inclusive interval with a lower bound of *+0*𝔽 includes *+0*𝔽 but not *-0*𝔽". -/
theorem intervalFromZero : intervalLe (M := M) (.num (M.numOf (.int 0))) (.num (M.numOf (.int 0))) = true ∧
    intervalLe (M := M) (.num (M.numOf (.int 0))) (.num M.numNegZero) = false := by
  -- The Number for 0 is the member of the set that is closest to 0, and 0 is one.
  have hview : M.numView (M.numOf (.int 0)) = .real 0 := by
    obtain ⟨q, hq, h⟩ := M.laws.numView_of (.int 0) 0 rfl
    have h0 := hq.closest 0 (.inl (.inl rfl))
    have : q = 0 := by
      have a := Rat.abs_nonneg (x := 0 - q)
      rw [Rat.sub_self, Rat.abs_zero] at h0
      have := Rat.abs_eq_zero_iff.1 (Std.le_antisymm h0 a); grind
    subst this
    have large : (0 : Rat) < 2 ^ 1024 := Rat.pow_pos (by decide)
    rw [h, ite_eq_right (Std.ne_of_lt large), ite_eq_right (by grind), ite_eq_right (fun h => Std.lt_irrefl h.2)]
  have hlt (x : M.Number) (hx : M.numView x = .real 0 ∨ M.numView x = .negZero) : M.numLt (M.numOf (.int 0)) x = false := by
    rw [← Bool.not_eq_true, M.laws.numLt_iff, hview]
    rcases hx with hx | hx <;> simp [hx, NumberView.Lt, NumberView.value, Std.lt_irrefl]
  have hnan : M.numIs (M.numOf (.int 0)) M.numNaN = false := by
    rw [← Bool.not_eq_true, M.laws.numIs_iff, hview, M.laws.numView_nan]; exact nofun
  have hneg : M.numIs (M.numOf (.int 0)) M.numNegZero = false := by
    rw [← Bool.not_eq_true, M.laws.numIs_iff, hview, M.laws.numView_negZero]; exact nofun
  have hself : M.numIs (M.numOf (.int 0)) (M.numOf (.int 0)) = true := (M.laws.numIs_iff _ _).2 rfl
  constructor
  · simp only [intervalLe, hlt _ (.inl hview), hself, hnan, Bool.not_false]
  · simp only [intervalLe, hlt _ (.inr M.laws.numView_negZero), hneg, Bool.false_and]

/-! ## Objects (§6.1.7) -/

/-- §6.1.7.2: "A function object is an object that supports the [[Call]] internal method. A constructor is an object that supports the
[[Construct]] internal method." -/
theorem functionObject : (isA E σ (.kind .functionObject) v = true ↔ ∃ r, v = .obj r ∧ isThere (internalMethodOf E σ r n%"Call") = true) ∧
    (isA E σ (.kind .constructor) v = true ↔ ∃ r, v = .obj r ∧ isThere (internalMethodOf E σ r n%"Construct") = true) := by
  constructor <;> cases v <;> simp [isAIn, isKind, hasInternalMethod]

/-- §6.1.7.2: an internal method of an object is the one that a kind of object has when it is the same algorithm. An object that has none of its
own uses that of §10.1 (`internalMethodOf`). -/
theorem hasMethod (kind m : Name) (r : Ref) : hasMethodOf E σ kind m r = true ↔
    ∃ a, internalMethodOf E σ r m = .alg a ∧ Prim.methodOf E kind m = (.alg a : Value M) := by
  unfold hasMethodOf
  split
  · next a b ha hb => simp only [ha, hb, Nat.beq_eq, Val.alg.injEq, exists_eq_left']; exact eq_comm
  · next h =>
    constructor
    · intro h'; cases h'
    · rintro ⟨a, ha, hb⟩; exact absurd hb (h a a ha)

/-- §6.1.7.2: "An ordinary object is an object that satisfies all of the following criteria: For the internal methods listed in Table 4, the
object uses those defined in §10.1. If the object has a [[Call]] internal method, it uses either the one defined in §10.2.1 or the one
defined in §10.3.1. If the object has a [[Construct]] internal method, it uses either the one defined in §10.2.2 or the one defined in
§10.3.2." -/
theorem ordinaryObject (ms : List (Name × AlgId)) (h : E.prog.objects.find? n%"ordinary object" = some ms) :
    isA E σ (.kind .ordinaryObject) v = true ↔ ∃ r, v = .obj r ∧ (∀ p ∈ ms, hasMethodOf E σ n%"ordinary object" p.1 r = true) ∧
      ∀ m ∈ [n%"Call", n%"Construct"], isThere (internalMethodOf E σ r m) = true →
        hasMethodOf E σ n%"ECMAScript function object" m r = true ∨ hasMethodOf E σ n%"built-in function object" m r = true := by
  have one (r : Ref) (m : Name) : (!isThere (internalMethodOf E σ r m) || hasMethodOf E σ n%"ECMAScript function object" m r ||
      hasMethodOf E σ n%"built-in function object" m r) = true ↔ (isThere (internalMethodOf E σ r m) = true →
        hasMethodOf E σ n%"ECMAScript function object" m r = true ∨ hasMethodOf E σ n%"built-in function object" m r = true) := by
    cases isThere (internalMethodOf E σ r m) <;> simp
  cases v with
  | obj r =>
    simp only [isAIn, Bool.false_and, isKind, isOrdinary, h, functionMethods, Bool.and_eq_true, List.all_eq_true, one, Val.obj.injEq,
      exists_eq_left']
  | _ => simp [isAIn, isKind]

/-- §6.1.7.2: "An exotic object is an object that is not an ordinary object." -/
theorem notOrdinary : isA E σ .object v = true ∧ isA E σ (.kind .ordinaryObject) v = false ↔ ∃ r, v = .obj r ∧ isOrdinary E σ r = false := by
  cases v <;> simp [isAIn, isKind]

/-- §10.4.1 to §10.4.6, §10.5: "An object is an Array exotic object … if its [[DefineOwnProperty]] internal method uses the following
implementation, and its other essential internal methods use the definitions found in §10.1", and so on: each essential internal method is
the one of the kind if the kind has one, and else that of §10.1, and there is no [[Call]] or [[Construct]] but that of the kind. `own` has
the internal methods that the section of the kind defines, and `ms` those of §10.1. -/
theorem exoticObject (kind : Name) (own ms : List (Name × AlgId)) (hk : E.prog.objects.find? kind = some own)
    (ho : E.prog.objects.find? n%"ordinary object" = some ms) : isExotic E σ kind v = true ↔ ∃ r, v = .obj r ∧
      (∀ p ∈ ms, hasMethodOf E σ (if (Ecma.find? p.1 own).isSome then kind else n%"ordinary object") p.1 r = true) ∧
      ∀ m ∈ [n%"Call", n%"Construct"], isThere (internalMethodOf E σ r m) = true → hasMethodOf E σ kind m r = true := by
  have one (r : Ref) (m : Name) : (!isThere (internalMethodOf E σ r m) || hasMethodOf E σ kind m r) = true ↔
      (isThere (internalMethodOf E σ r m) = true → hasMethodOf E σ kind m r = true) := by
    cases isThere (internalMethodOf E σ r m) <;> simp
  cases v with
  | obj r =>
    simp only [isExotic, hk, ho, functionMethods, Bool.and_eq_true, List.all_eq_true, one, Val.obj.injEq, exists_eq_left']
    exact and_congr_left fun _ => forall₂_congr fun p _ => by cases Ecma.find? p.1 own <;> rfl
  | _ => simp [isExotic]

/-- The kinds of exotic object, each by the section that defines it (§10.4, §10.5). "its [[Call]] and (if applicable) [[Construct]]": a bound
function exotic object has a [[Call]]. -/
theorem exoticKinds : isA E σ (.kind .array) v = isExotic E σ n%"Array exotic object" v ∧
    isA E σ (.kind .stringExotic) v = isExotic E σ n%"String exotic object" v ∧
    isA E σ (.kind .argumentsExotic) v = isExotic E σ n%"arguments exotic object" v ∧
    isA E σ (.kind .typedArray) v = isExotic E σ n%"TypedArray" v ∧
    isA E σ (.kind .moduleNamespace) v = isExotic E σ n%"module namespace exotic object" v ∧
    isA E σ (.kind .proxy) v = isExotic E σ n%"Proxy exotic object" v ∧
    isA E σ (.kind .boundFunction) v = (isExotic E σ n%"bound function exotic object" v && isA E σ (.kind .functionObject) v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- §10.4.7: "An object is an immutable prototype exotic object if its [[SetPrototypeOf]] internal method uses the following implementation.
(Its other essential internal methods may use any implementation …)" -/
theorem immutablePrototype : isA E σ (.kind .immutablePrototype) v = true ↔
    ∃ r, v = .obj r ∧ hasMethodOf E σ n%"immutable prototype exotic object" n%"SetPrototypeOf" r = true := by
  cases v <;> simp [isAIn, isKind]

/-- An object that has an internal slot. -/
theorem withSlot (f : Name) : hasSlot σ f v = true ↔ ∃ r, v = .obj r ∧ isThere (M.field σ r f) = true := by
  cases v <;> simp [hasSlot]

/-! ### Indices (§6.1.7) -/

/-- The digits of a natural number as decimal code units, without a zero in front: how Number::toString writes one that is below 10^21
(§6.1.6.1.20). -/
def IsDecimal (n : Nat) (units : List Nat) : Prop :=
  (∀ u ∈ units, 0x30 ≤ u ∧ u ≤ 0x39) ∧ units ≠ [] ∧ (units.head? = some 0x30 → units = [0x30]) ∧
    units.foldl (fun n u => 10 * n + (u - 0x30)) 0 = n

/-- What the machine reads as digits. -/
theorem decimal_eq : ∀ (us : List Nat) (n m : Nat), Prim.decimal n us = some m ↔
    (∀ u ∈ us, 0x30 ≤ u ∧ u ≤ 0x39) ∧ us.foldl (fun n u => 10 * n + (u - 0x30)) n = m
  | [], n, m => by simp [Prim.decimal]
  | u :: us, n, m => by
    unfold Prim.decimal
    cases h : Nat.ble 0x30 u && Nat.ble u 0x39 with
    | true =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
      simp only [decimal_eq us, List.mem_cons, forall_eq_or_imp, h, true_and, List.foldl_cons, and_self]
    | false =>
      have : ¬(0x30 ≤ u ∧ u ≤ 0x39) := fun ⟨a, b⟩ => by
        rw [Nat.ble_eq.mpr a, Nat.ble_eq.mpr b] at h; cases h
      simp only [reduceCtorEq, List.mem_cons, forall_eq_or_imp, false_iff, not_and]
      intro ⟨h', _⟩; exact absurd h' this

/-- More digits spell a larger number. -/
theorem spelled_ge : ∀ (us : List Nat) (n : Nat), n * 10 ^ us.length ≤ us.foldl (fun n u => 10 * n + (u - 0x30)) n
  | [], n => by simp
  | u :: us, n => by
    have := spelled_ge us (10 * n + (u - 0x30))
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ]
    refine Nat.le_trans ?_ this
    rw [Nat.mul_comm (10 ^ us.length) 10, ← Nat.mul_assoc, Nat.mul_comm n 10]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- `indexBelow?` finds the number below `bound` that a String is, if it has at most `digits` digits. -/
theorem indexBelow (digits bound : Nat) (s : M.Str) (n : Nat) (h0 : 0 < digits) (h1 : 0 < bound) (hb : bound ≤ 10 ^ digits) :
    Prim.indexBelow? digits bound s = some n ↔ IsDecimal n (M.strUnits s) ∧ n < bound := by
  unfold Prim.indexBelow?
  rw [M.laws.strLength_eq]
  cases hl : Nat.ble (M.strUnits s).length digits with
  | false =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro ⟨hu, hne, hz, hn⟩ hlt
    have hlong : digits < (M.strUnits s).length := by
      rw [← Nat.not_le, ← Nat.ble_eq, hl]; simp
    cases hs : M.strUnits s with
    | nil => exact hne hs
    | cons u us =>
      rw [hs] at hu hz hn hlong
      by_cases h0 : u = 0x30
      · subst h0
        have := hz rfl
        rw [List.cons.injEq] at this
        rw [this.2] at hlong hn
        simp at hlong hn
        omega
      · have hu' := hu u (by simp)
        have := spelled_ge us (10 * 0 + (u - 0x30))
        rw [List.foldl_cons] at hn
        rw [hn] at this
        rw [List.length_cons] at hlong
        have h1 : 1 * 10 ^ digits ≤ (10 * 0 + (u - 0x30)) * 10 ^ us.length :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
  | true =>
    simp only
    cases hs : M.strUnits s with
    | nil => simp [IsDecimal]
    | cons u us =>
      dsimp only
      cases h0 : Nat.beq u 0x30 with
      | true =>
        rw [Nat.beq_eq] at h0; subst h0
        cases us with
        | nil =>
          simp only [Option.some.injEq, IsDecimal, List.mem_singleton, forall_eq, List.foldl_cons, List.foldl_nil]
          constructor
          · rintro rfl; exact ⟨⟨by omega, by simp, by simp, by omega⟩, h1⟩
          · rintro ⟨⟨_, _, _, h⟩, _⟩; omega
        | cons w ws => simp [IsDecimal]
      | false =>
        have h0' : u ≠ 0x30 := fun h => by rw [← Nat.beq_eq] at h; simp [h] at h0
        have canonical : IsDecimal n (u :: us) ↔ Prim.decimal 0 (u :: us) = some n := by
          rw [decimal_eq]
          exact ⟨fun ⟨h, _, _, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, by simp, fun h => absurd (Option.some.inj h) h0', h'⟩⟩
        rw [canonical]
        dsimp only
        cases Prim.decimal 0 (u :: us) with
        | none => simp
        | some m =>
          simp only [Option.some.injEq]
          cases hm : Nat.blt m bound with
          | true =>
            rw [Nat.blt_eq] at hm
            simp only [Option.some.injEq]
            exact ⟨fun h => ⟨h, h ▸ hm⟩, fun h => h.1⟩
          | false =>
            simp only [reduceCtorEq, false_iff, not_and]
            rintro rfl h
            rw [← Nat.blt_eq, hm] at h; cases h

/-- §6.1.7: "An array index is an integer index _n_ such that CanonicalNumericIndexString(_n_) returns an integral Number in the inclusive
interval from *+0*𝔽 to 𝔽(2^32 - 2)": the Strings that such a number is written as. -/
theorem arrayIndex (s : M.Str) : isA E σ (.kind .arrayIndex) (.str s) = true ↔ ∃ n, IsDecimal n (M.strUnits s) ∧ n ≤ 2 ^ 32 - 2 := by
  show (Prim.arrayIndex? s).isSome = true ↔ _
  rw [Option.isSome_iff_exists]
  refine exists_congr fun n => ?_
  rw [Prim.arrayIndex?, indexBelow 10 4294967295 s n (by decide) (by decide) (by decide)]
  exact and_congr_right fun _ => by omega

/-- §6.1.7: "An integer index is a property name _n_ such that CanonicalNumericIndexString(_n_) returns an integral Number in the inclusive
interval from *+0*𝔽 to 𝔽(2^53 - 1)." -/
theorem integerIndex (s : M.Str) : (Prim.integerIndex? s).isSome = true ↔ ∃ n, IsDecimal n (M.strUnits s) ∧ n ≤ 2 ^ 53 - 1 := by
  rw [Option.isSome_iff_exists]
  refine exists_congr fun n => ?_
  rw [Prim.integerIndex?, indexBelow 16 9007199254740992 s n (by decide) (by decide) (by decide)]
  exact and_congr_right fun _ => by omega

/-! ## Lists and Records (§6.2.2) -/

/-- §6.2.2: "Values of the List type are simply ordered sequences of list elements containing the individual values. These sequences may be
of any length. The elements of a list may be randomly accessed using 0-origin indices. … _arguments_[2] is shorthand for saying the
3rd element of the List _arguments_." -/
theorem elementOfAList (r i : Nat) : getElement (.ok (.math (.int i))) (.ok (.list r) σ) = match (M.elems σ r)[i]? with
    | some v => .ok v σ
    | none => .fail (.stuck n%"List index") σ := by
  show (match M.elem σ r i with | some v => Res.ok v σ | none => _) = _
  rw [M.laws.elem_eq]

/-- §6.2.2: "A Record type value consists of one or more named fields": a new Record has the fields that its literal gives it, and "[a]ny
fields that are not explicitly listed are considered to be absent". -/
theorem fieldsOfARecord (schema f : Name) (fs : List (Name × Value M)) (h : (fs.map (·.1)).Nodup) :
    M.field (M.alloc σ schema fs).2 (M.alloc σ schema fs).1 f = (find? f fs).getD .absent := M.laws.field_alloc σ schema f fs h

/-- `lexLe` is the order that IsLessThan gives two Strings (§7.2.12). -/
theorem lexLe_total : ∀ xs ys : List Nat, Prim.lexLe xs ys = true ∨ Prim.lexLe ys xs = true
  | [], _ => .inl rfl
  | _ :: _, [] => .inr rfl
  | x :: xs, y :: ys => by
    simp only [Prim.lexLe]
    rcases Nat.lt_trichotomy x y with h | rfl | h
    · rw [show Nat.beq x y = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, Nat.blt_eq]; exact .inl h
    · rw [show Nat.beq x x = true from Nat.beq_eq.mpr rfl]; exact lexLe_total xs ys
    · rw [show Nat.beq y x = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, Nat.blt_eq]; exact .inr h

/-- That order goes on from one to the next. -/
theorem lexLe_trans : ∀ {xs ys zs : List Nat}, Prim.lexLe xs ys = true → Prim.lexLe ys zs = true → Prim.lexLe xs zs = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [Prim.lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [Prim.lexLe] at h
  | x :: xs, y :: ys, z :: zs, h, h' => by
    simp only [Prim.lexLe] at h h' ⊢
    cases hxy : Nat.beq x y with
    | true =>
      rw [Nat.beq_eq] at hxy; subst hxy
      rw [show Nat.beq x x = true from Nat.beq_eq.mpr rfl] at h
      cases hxz : Nat.beq x z with
      | true => rw [hxz] at h'; exact lexLe_trans h h'
      | false => rw [hxz] at h'; exact h'
    | false =>
      rw [hxy] at h
      simp only [Nat.blt_eq] at h
      cases hyz : Nat.beq y z with
      | true => rw [Nat.beq_eq] at hyz; subst hyz; rw [hxy]; exact Nat.blt_eq.mpr h
      | false =>
        rw [hyz] at h'
        simp only [Nat.blt_eq] at h'
        rw [show Nat.beq x z = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega]
        exact Nat.blt_eq.mpr (Nat.lt_trans h h')

/-- The keys are in order. -/
def Sorted (l : List (List Nat × Value M)) : Prop := l.Pairwise fun a b => Prim.lexLe a.1 b.1 = true

/-- A key goes to its place, and nothing is lost. -/
theorem insertByKey_spec (k : List Nat) (v : Value M) : ∀ {l : List (List Nat × Value M)}, Sorted l →
    Sorted (Prim.insertByKey k v l) ∧ (Prim.insertByKey k v l).Perm ((k, v) :: l)
  | [], _ => ⟨List.pairwise_singleton _ _, .refl _⟩
  | (j, w) :: l, h => by
    have ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    have ⟨ih, ip⟩ := insertByKey_spec k v h₂
    unfold Prim.insertByKey
    cases hj : Prim.lexLe j k with
    | true =>
      refine ⟨List.pairwise_cons.mpr ⟨fun p hp => ?_, ih⟩, (ip.cons _).trans (.swap _ _ _)⟩
      rcases List.mem_cons.mp (ip.mem_iff.mp hp) with rfl | hp
      · exact hj
      · exact h₁ p hp
    | false =>
      refine ⟨List.pairwise_cons.mpr ⟨fun p hp => ?_, h⟩, .refl _⟩
      have hk : Prim.lexLe k j = true := (lexLe_total k j).resolve_right (by simp [hj])
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hk
      · exact lexLe_trans hk (h₁ p hp)

/-- A String with its code units as its key. -/
def keyed (s : M.Str) : List Nat × Value M := (M.strUnits s, .str s)

/-- Strings with their keys, in another order, are the Strings in another order with theirs. -/
theorem keyed_of_perm {l : List (List Nat × Value M)} {ss : List M.Str} (h : l.Perm (ss.map keyed)) : ∃ ts : List M.Str, l = ts.map keyed ∧
    ts.Perm ss := by
  have : ∀ p ∈ l, ∃ s, keyed s = p := fun p hp => by
    obtain ⟨s, _, h⟩ := List.mem_map.mp (h.mem_iff.mp hp); exact ⟨s, h⟩
  have made : ∃ ts : List M.Str, l = ts.map keyed := by
    clear h
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons p l ih =>
      obtain ⟨s, rfl⟩ := this p (by simp)
      obtain ⟨ts, rfl⟩ := ih fun p hp => this p (by simp [hp])
      exact ⟨s :: ts, rfl⟩
  obtain ⟨ts, rfl⟩ := made
  refine ⟨ts, rfl, ?_⟩
  have back (ts : List M.Str) : (ts.map keyed).filterMap (fun p : List Nat × Value M => match p.2 with | .str s => some s | _ => none) = ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, List.filterMap_cons, keyed, ih]
  have := h.filterMap fun p : List Nat × Value M => match p.2 with | .str s => some s | _ => none
  rwa [back, back] at this

/-- `sortStrings` puts Strings in order among sorted ones. -/
theorem sortStrings_spec : ∀ (ss ts : List M.Str), Sorted (ts.map keyed) → ∃ us : List M.Str,
    Prim.sortStrings (ss.map .str) (ts.map keyed) = some (us.map .str) ∧ Sorted (us.map keyed) ∧ us.Perm (ss ++ ts)
  | [], ts, h => ⟨ts, by simp [Prim.sortStrings, keyed], h, .refl _⟩
  | s :: ss, ts, h => by
    obtain ⟨hs, hp⟩ := insertByKey_spec (M.strUnits s) (.str s) h
    obtain ⟨ts', he, hp'⟩ := keyed_of_perm (ss := s :: ts) hp
    rw [he] at hs
    obtain ⟨us, hu, hs', hu'⟩ := sortStrings_spec ss ts' hs
    refine ⟨us, ?_, hs', hu'.trans ?_⟩
    · show Prim.sortStrings (ss.map .str) (Prim.insertByKey (M.strUnits s) (.str s) (ts.map keyed)) = _
      rw [he, hu]
    · exact ((List.Perm.refl ss).append hp').trans List.perm_middle

/-- §6.2.2: "As applied to a List of Strings, the phrase "sorted according to lexicographic code unit order" means sorting by the numeric
value of each code unit up to the length of the shorter string, and sorting the shorter string before the longer string if all are
equal, as described in the abstract operation IsLessThan." -/
theorem lexicographicCodeUnitOrder (r : Ref) (ss : List M.Str) (h : M.elems σ r = ss.map .str) : ∃ us : List M.Str,
    Prim.sortedStrings E [.list r] σ = Prim.newList (us.map .str) σ ∧ us.Perm ss ∧
      us.Pairwise fun s t => Prim.lexLe (M.strUnits s) (M.strUnits t) = true := by
  obtain ⟨us, hu, hs, hp⟩ := sortStrings_spec ss [] List.Pairwise.nil
  refine ⟨us, ?_, by simpa using hp, List.pairwise_map.mp hs⟩
  show (match Prim.sortStrings (M.elems σ r) [] with | some vs => _ | none => _) = _
  rw [h]
  rw [List.map_nil] at hu
  rw [hu]

/-! ## Completion Records (§6.2.4) -/

/-- §6.2.4: "The following shorthand terms are sometimes used to refer to Completion Records": a "normal completion refers to any Completion
Record with a [[Type]] value of ~normal~", and so on for ~break~, ~continue~, ~return~ and ~throw~, and an "abrupt completion refers to any
Completion Record with a [[Type]] value other than ~normal~". A "normal completion containing some type of value refers to a normal completion
that has a value of that type in its [[Value]] field". -/
theorem completion (k : CompletionKind) (t : Ty) : isA E σ (.completion k t) v = true ↔
    ∃ type value target, v = .completion type value target ∧ isA E σ t value = true ∧ match k with
      | .normal => type = n%"normal"
      | .break_ => type = n%"break"
      | .continue_ => type = n%"continue"
      | .return_ => type = n%"return"
      | .throw_ => type = n%"throw"
      | .abrupt => type ≠ n%"normal" := by
  cases v with
  | completion type value target =>
    simp only [isAIn, Bool.and_eq_true, Val.completion.injEq]
    constructor
    · intro ⟨h, h'⟩
      refine ⟨type, value, target, ⟨rfl, rfl, rfl⟩, h', ?_⟩
      cases k <;> simpa [isCompletionKind, ← Bool.not_eq_true] using h
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h', h⟩
      refine ⟨?_, h'⟩
      cases k <;> simpa [isCompletionKind, ← Bool.not_eq_true] using h
  | _ => simp [isAIn]

/-! ## Data Blocks (§6.2.9) -/

/-- §6.2.9: "A byte value is an integer in the inclusive interval from 0 to 255." -/
theorem byteValue : isA E σ (.kind .byte) v = true ↔ ∃ n : Nat, v = .math (.int n) ∧ n ≤ 255 := by
  refine (between v 0 255).trans ?_
  simp

/-- §6.2.9: "A Data Block value is created with a fixed number of bytes that each have the initial value 0." -/
theorem newDataBlock (n : Nat) (h : n ≤ Prim.blockCapacity) : ∃ r σ', Prim.newDataBlock E [.math (.int n)] σ = .ok (.record r) σ' ∧
    M.elems σ' r = List.replicate n (Prim.nat 0) := by
  have there : M.kind (M.alloc σ n%"Data Block" []).2 (M.alloc σ n%"Data Block" []).1 ≠ none := by
    have := congrArg Contents.kind (M.laws.alloc_contents σ n%"Data Block" [] (M.alloc σ n%"Data Block" []).1)
    simp only [↓reduceIte] at this
    rw [show M.kind _ _ = some n%"Data Block" from this]; simp
  refine ⟨(M.alloc σ n%"Data Block" []).1,
    M.setElems (M.alloc σ n%"Data Block" []).2 (M.alloc σ n%"Data Block" []).1 (List.replicate n (Prim.nat 0)), ?_, ?_⟩
  · show (match Nat.ble n Prim.blockCapacity with | true => _ | false => _) = _
    rw [Nat.ble_eq.mpr h]
  · have := congrArg Contents.elems (M.laws.setElems_eq (M.alloc σ n%"Data Block" []).2 _ (List.replicate n (Prim.nat 0)) there
      (M.alloc σ n%"Data Block" []).1)
    simp only [↓reduceIte] at this
    exact this

/-- §6.2.9: "The Data Block specification type is used to describe a distinct … sequence of byte-sized (8 bit) numeric values": a new one is at
an address where nothing was. -/
theorem newBlockIsDistinct (n : Nat) (r : Ref) (σ' : M.Store) (h : Prim.newDataBlock E [.math (.int n)] σ = .ok (.record r) σ') :
    M.contents σ r = .none M.toSorts := by
  have : Prim.newDataBlock E [.math (.int n)] σ = Prim.newBlock n%"Data Block" [.math (.int n)] σ := rfl
  rw [this] at h
  have hb : Prim.newBlock n%"Data Block" [.math (.int n)] σ = (match Nat.ble n Prim.blockCapacity with
    | true => .ok (.record (M.alloc σ n%"Data Block" []).1)
        (M.setElems (M.alloc σ n%"Data Block" []).2 (M.alloc σ n%"Data Block" []).1 (List.replicate n (Prim.nat 0)))
    | false => .fail (.limit n%"Data Block size") σ) := rfl
  rw [hb] at h
  split at h
  · cases h; exact M.laws.alloc_new σ n%"Data Block" []
  · cases h

/-! ## Abstract Closures (§6.2.8) -/

/-- §6.2.8: "The Abstract Closure specification type is used to refer to algorithm steps together with a collection of values": a step that makes
one keeps the values that the aliases it captures have then. -/
theorem abstractClosure (L : Locals M) (a : AlgId) (captures : List Nat) :
    eval E L (.closure a captures) σ = .ok (.closure a (capture L captures)) σ ∧
      (capture L captures).length = captures.length ∧ (isA E σ (.kind .closure) v = true ↔ ∃ a vs, v = .closure a vs) := by
  refine ⟨rfl, ?_, by cases v <;> simp [isAIn, isKind]⟩
  induction captures with
  | nil => rfl
  | cons i is ih => simp [capture, ih]

/-- §6.2.8: "Abstract Closures … are invoked using function application style …. Like abstract operations, invocations perform the algorithm
steps described by the Abstract Closure": a call of one runs its algorithm, with the values that it captured in front of the arguments. The
behaviour of a built-in function that refers to its *this* value is called by [[Call]] only (§10.3). -/
theorem invokeClosure (a : AlgId) (caps args : List (Value M)) (h : isBehaviour E.prog a = false) (hn : isOnlyNamed a = false) (hi : isOfItsObject a = false) :
    resolve E σ .value (.closure a caps :: args) = .ok ⟨a, caps ++ args, false⟩ := by
  simp only [resolve, h, notOfItsObject, notNamed, hn, hi]

/-! ## Execution contexts and agents (§9.4, §9.6) -/

/-- §9.4: "The running execution context is always the top element of this stack." -/
theorem runningExecutionContext (r : Ref) (rs : List Ref) (h : E.context = r :: rs) :
    Prim.runningContext E [] σ = .ok (.record r) σ := by
  show (match ([] : List (Value M)), E.context with
    | [], c :: _ => Prim.pure (.record c) σ
    | [], [] => _
    | _, _ => _) = _
  rw [h]; rfl

/-- §9.4: "The value of the Realm component of the running execution context is also called the current Realm Record. The value of the
Function component of the running execution context is also called the active function object." -/
theorem currentRealmRecord (r : Ref) (rs : List Ref) (h : E.context = r :: rs) :
    Prim.currentRealm E [] σ = Prim.component E [.record r, .enum n%"Realm"] σ ∧
    Prim.activeFunction E [] σ = Prim.component E [.record r, .enum n%"Function"] σ := by
  constructor
  · show (match ([] : List (Value M)), E.context with
      | [], c :: _ => Prim.fieldOf σ c n%"Realm"
      | [], [] => _
      | _, _ => _) = _
    rw [h]; rfl
  · show (match ([] : List (Value M)), E.context with
      | [], c :: _ => Prim.fieldOf σ c n%"Function"
      | [], [] => _
      | _, _ => _) = _
    rw [h]; rfl

/-- The contexts of a stack from the topmost one on whose ScriptOrModule component is not *null*. -/
def fromScript (σ : M.Store) : List Ref → List Ref
  | [] => []
  | c :: cs => match M.field σ c n%"ScriptOrModule" with
    | .null | .absent => fromScript σ cs
    | _ => c :: cs

/-- What GetActiveScriptOrModule returns (§9.4.1): the ScriptOrModule component of the topmost context that has one, or *null*. -/
def activeScriptOrModule (σ : M.Store) (stack : List Ref) : Value M :=
  match fromScript σ stack with
  | [] => .null
  | c :: _ => M.field σ c n%"ScriptOrModule"

/-- §9.5: "At any particular time, _scriptOrModule_ (a Script Record, a Module Record, or *null*) is the active script or module if all of the
following conditions are true: GetActiveScriptOrModule() is _scriptOrModule_. If _scriptOrModule_ is a Script Record or Module Record, let _ec_ be
the topmost execution context on the execution context stack whose ScriptOrModule component is _scriptOrModule_. The Realm component of _ec_ is
_scriptOrModule_.[[Realm]]." -/
structure IsActiveScriptOrModule (σ : M.Store) (stack : List Ref) (scriptOrModule : Value M) : Prop where
  isActive : activeScriptOrModule σ stack = scriptOrModule
  realm : ∀ r, scriptOrModule = .record r → ∀ ec, stack.find? (fun c => isSame (M.field σ c n%"ScriptOrModule") scriptOrModule) = some ec →
    M.field σ ec n%"Realm" = M.field σ r n%"Realm"

/-- §9.5: "At any particular time, an execution is prepared to evaluate ECMAScript code if all of the following conditions are true: The execution
context stack is not empty. The Realm component of the topmost execution context on the execution context stack is a Realm Record." -/
structure IsPreparedToEvaluateCode (stack : List Ref) : Prop where
  notEmpty : stack ≠ []
  realm : ∀ c cs, stack = c :: cs → isA E σ (.record n%"Realm Record") (M.field σ c n%"Realm") = true

/-- §9.4.1: "the topmost execution context on the execution context stack whose ScriptOrModule component is not *null*", which
GetActiveScriptOrModule asks for, is the first of `fromScript`; ~empty~ says that there is none. -/
theorem topScriptContext : Prim.topScriptContext E [] σ = .ok (match fromScript σ E.context with
    | [] => .enum n%"empty"
    | c :: _ => .record c) σ := by
  show Prim.pure (Prim.scriptContext σ E.context) σ = _
  congr 1
  induction E.context with
  | nil => rfl
  | cons c cs ih =>
    unfold Prim.scriptContext fromScript
    cases M.field σ c n%"ScriptOrModule" <;> first | exact ih | rfl

/-- §9.6: "The steps use the surrounding agent to access the specification-level execution objects held within the agent": "the Agent Record
of the surrounding agent" is the one that the machine runs. -/
theorem surroundingAgent : Prim.agentRecord E [] σ = .ok (.record E.agent) σ := rfl

/-! ## Parse Nodes (§5.1.4, §5.2.3) -/

/-- §5.1.4: "Parse Nodes are considered the same Parse Node if and only if they represent the same span of source text, are instances of the
same grammar symbol, and resulted from the same parser invocation." The Record of a source text is new for every invocation (`parseText`), and
the nodes of a tree have different numbers (`EcmaParse.Parse.numbered`). -/
theorem sameParseNode (t t' : Ref) (n n' : ParseNode) :
    isSame (M := M) (.node t n) (.node t' n') = true ↔ t = t' ∧ n.id = n'.id := by
  show (Nat.beq t t' && Nat.beq n.id n'.id) = true ↔ _
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]

/-- §5.2.3: "The source text matched by a grammar production or Parse Node derived from it is the portion of the source text that starts at
the beginning of the first terminal that participated in the match and ends at the end of the last terminal that participated in the
match." Where a node starts and stops is `EcmaParse.Parse.ranged`. -/
theorem sourceTextMatchedBy (t : Ref) (n : ParseNode) (s : M.Str) (h : M.field σ t n%"Text" = .text s) :
    ∃ s', Prim.sourceText E [.node t n] σ = .ok (.text s') σ ∧ M.strUnits s' = ((M.strUnits s).take n.stop).drop n.start := by
  refine ⟨M.strSub s n.start n.stop, ?_, M.laws.strUnits_sub s n.start n.stop⟩
  have : Prim.textOf σ t n = some (M.strSub s n.start n.stop) := by simp only [Prim.textOf, h]
  show (match Prim.textOf σ t n with | some s => _ | none => _) = _
  rw [this]; rfl

/-! ## Property Descriptors (§6.2.6) -/

/-- §6.2.6: "A fully populated Property Descriptor is one that is either an accessor Property Descriptor or a data Property Descriptor and
that has all of the corresponding fields". -/
theorem fullyPopulated (d : Ref) : isFullyPopulated σ d = true ↔
    (isThere (M.field σ d n%"Enumerable") = true ∧ isThere (M.field σ d n%"Configurable") = true) ∧
      ((isThere (M.field σ d n%"Get") = true ∧ isThere (M.field σ d n%"Set") = true) ∨
        isThere (M.field σ d n%"Value") = true ∧ isThere (M.field σ d n%"Writable") = true) := by
  simp only [isFullyPopulated, Bool.and_eq_true, Bool.or_eq_true]

/-! ## Times (§21.4.1.1) -/

/-- §21.4.1.1: "An ECMAScript time value is a Number, either a finite integral Number representing an instant in time to millisecond precision or *NaN*
representing no specific instant." -/
theorem timeValue : isA E σ (.either [.kind .integralNumber, .lit (.number .nan)]) v = true ↔
    ∃ x, v = .num x ∧ ((∃ n : Int, M.numMath x = some (.int n)) ∨ M.numView x = .nan) := by
  have nan (x : M.Number) : isSame (.num x : Value M) (.num M.numNaN) = true ↔ M.numView x = .nan := by
    show M.numIs x M.numNaN = true ↔ _
    rw [M.laws.numIs_iff, M.laws.numView_nan]
  have either (t u : Ty) : isA E σ (.either [t, u]) v = true ↔ isA E σ t v = true ∨ isA E σ u v = true := by
    simp only [isA, isAIn, isAnyOfIn]
    cases isAIn false E σ t v <;> cases isAIn false E σ u v <;> simp
  rw [either, integralNumber]
  have : isA E σ (.lit (.number .nan)) v = true ↔ ∃ x, v = .num x ∧ M.numView x = .nan := by
    show isSame v (.num M.numNaN) = true ↔ _
    cases v with
    | num x => rw [nan]; simp
    | _ => simp [isSame, isSameDeep, isSameFlat]
  rw [this]
  constructor
  · rintro (⟨x, h, h'⟩ | ⟨x, h, h'⟩)
    · exact ⟨x, h, .inl h'⟩
    · exact ⟨x, h, .inr h'⟩
  · rintro ⟨x, h, h' | h'⟩
    · exact .inl ⟨x, h, h'⟩
    · exact .inr ⟨x, h, h'⟩

/-- §21.4.1.1: "an epoch of midnight at the beginning of 1 January 1970 UTC, and an accounting of every day as comprising exactly 86,400
seconds (each of which is 1000 milliseconds long)". -/
theorem epoch : Calendar.dayFromYear 1970 = 0 ∧ Calendar.dateOfDay 0 = (1970, 0, 1) ∧ Calendar.msPerDay = 86400 * 1000 := by decide +kernel

/-! ## Memory (§29.1) -/

/-- Whether an index is in a range. -/
def InRange (e : Memory.Access) (i : Nat) : Prop := e.start ≤ i ∧ i < e.start + e.size

/-- §29.1: "Two events' memory ranges are equal when the events have the same [[Block]], [[ByteIndex]], and [[ElementSize]]": for events
of one block, which are the only ones that the machine compares. Then they have the same integers, and only then, if they have any. -/
theorem equalRanges (e d : Memory.Access) : (e.sameRange d = true ↔ e.start = d.start ∧ e.size = d.size) ∧
    (0 < e.size → (e.sameRange d = true ↔ ∀ i, InRange e i ↔ InRange d i)) := by
  have h : e.sameRange d = true ↔ e.start = d.start ∧ e.size = d.size := by
    simp only [Memory.Access.sameRange, Bool.and_eq_true, Nat.beq_eq]
  refine ⟨h, fun he => h.trans ⟨fun ⟨a, b⟩ i => by simp only [InRange, a, b], fun hi => ?_⟩⟩
  have h₁ := (hi e.start).mp ⟨Nat.le_refl _, by omega⟩
  have h₂ := (hi d.start).mpr ⟨Nat.le_refl _, by have := h₁.1; have := h₁.2; omega⟩
  have h₃ := (hi (e.start + e.size - 1)).mp ⟨by omega, by omega⟩
  have h₄ := (hi (d.start + d.size - 1)).mpr ⟨by have := h₁.2; have := h₁.1; omega, by have := h₁.2; have := h₁.1; omega⟩
  simp only [InRange] at h₁ h₂ h₃ h₄
  omega

/-- §29.1: "overlapping when the events have the same [[Block]], the ranges are not equal, and their intersection is non-empty". -/
def Overlap (e d : Memory.Access) : Prop := e.sameRange d = false ∧ ∃ i, InRange e i ∧ InRange d i

/-- §29.1: "Two events' memory ranges are disjoint when the events do not have the same [[Block]] or their ranges are neither equal nor
overlapping": two ranges of one block, then, have no integer in common. -/
theorem disjointRanges (e d : Memory.Access) (h : 0 < e.size) :
    (e.sameRange d = false ∧ ¬Overlap e d) ↔ ∀ i, ¬(InRange e i ∧ InRange d i) := by
  have eq := (equalRanges e d).1
  constructor
  · intro ⟨hs, ho⟩ i hi
    exact ho ⟨hs, i, hi⟩
  · intro hd
    refine ⟨?_, fun ⟨_, i, hi⟩ => hd i hi⟩
    cases hs : e.sameRange d with
    | false => rfl
    | true =>
      obtain ⟨h₁, h₂⟩ := eq.mp hs
      exact absurd ⟨⟨Nat.le_refl _, by omega⟩, ⟨by omega, by omega⟩⟩ (hd e.start)

/-- §29.1, §29.9: two events that touch the same byte, neither of which happens before the other and one of which writes it, are in a data
race when they are not both ~seq-cst~ or their ranges overlap: this is what the machine asks. -/
theorem races (e d : Memory.Access) (i : Nat) (he : InRange e i) (hd : InRange d i) :
    e.races d = true ↔ ¬(e.isSeqCst = true ∧ d.isSeqCst = true) ∨ Overlap e d := by
  simp only [Memory.Access.races, Overlap]
  have : ∃ i, InRange e i ∧ InRange d i := ⟨i, he, hd⟩
  cases e.isSeqCst <;> cases d.isSeqCst <;> cases e.sameRange d <;> simp [this]

/-! ## Kinds of source code (§11.2) -/

/-- The nonterminals whose instances are no part of the code around them (§11.2). -/
def nestedCode : List Name := [n%"FunctionDeclaration", n%"FunctionExpression", n%"GeneratorDeclaration", n%"GeneratorExpression", n%"AsyncFunctionDeclaration",
  n%"AsyncFunctionExpression", n%"AsyncGeneratorDeclaration", n%"AsyncGeneratorExpression", n%"MethodDefinition", n%"ArrowFunction", n%"AsyncArrowFunction",
  n%"ClassDeclaration", n%"ClassExpression"]

/-- §11.2: `m` is in the code whose node is `n`. "Global code is source text that is treated as an ECMAScript |Script|", "Module code is source text that is code that is provided as a
|ModuleBody|", and neither includes "any source text that is parsed as part of a" function or a class. No step asks for it: what the semantics has of the kind of a code is whether it is
strict mode code (§11.2.2), and each node says that of itself (`ParseNode.strict`). -/
inductive InCode (n : ParseNode) : ParseNode → Prop where
  | whole : InCode n n
  | part {p m : ParseNode} (h : InCode n p) (hm : m ∈ p.kids) (own : nestedCode.contains m.nonterminal = false) : InCode n m

/-! ## Sorting (§23.1.3.30.1) -/

/-- The objects of "_obj_ or any object on _obj_'s prototype chain" (§23.1.3.30.1). -/
inductive OnChain (σ : M.Store) (obj : Ref) : Ref → Prop where
  | self : OnChain σ obj obj
  | next {r r' : Ref} (h : OnChain σ obj r) (h' : M.field σ r n%"Prototype" = .obj r') : OnChain σ obj r'

/-- §23.1.3.30.1: "An Abstract Closure or function _comparator_ is a consistent comparator for a set of values _S_ if all of the
requirements below are met for all values _a_, _b_, and _c_ (possibly the same value) in the set _S_". `Calls a b σ o` is that calling
_comparator_(_a_, _b_) in the store `σ` can end with `o`: a value that it returns and the store after it, or `none` when it throws or never
ends. `compare a b` is the Number that it always returns. "_a_ <C _b_ means ℝ(_comparator_(_a_, _b_)) < 0; _a_ =C _b_ means
ℝ(_comparator_(_a_, _b_)) = 0; and _a_ >C _b_ means ℝ(_comparator_(_a_, _b_)) > 0." -/
structure ConsistentComparator {α : Type} (S : α → Prop) (obj : Ref) (Calls : α → α → M.Store → Option (Value M × M.Store) → Prop)
    (compare : α → α → NumberView) : Prop where
  /-- "Calling _comparator_(_a_, _b_) always returns the same value _v_ when given a specific pair of values _a_ and _b_ as its two arguments":
  a call ends in some way, … -/
  ends : ∀ a b σ, S a → S b → ∃ o, Calls a b σ o
  /-- … and in no other way than by returning that value. -/
  same : ∀ a b σ o, S a → S b → Calls a b σ o → ∃ x σ', o = some (.num x, σ') ∧ M.numView x = compare a b
  /-- "Furthermore, _v_ is a Number, and _v_ is not *NaN*." -/
  isNumber : ∀ a b, S a → S b → compare a b ≠ .nan
  /-- "Calling _comparator_(_a_, _b_) does not modify _obj_ or any object on _obj_'s prototype chain." -/
  keeps : ∀ a b σ v σ', S a → S b → Calls a b σ (some (v, σ')) → ∀ r, OnChain σ obj r → M.contents σ' r = M.contents σ r
  /-- "_a_ =C _a_ (reflexivity)" -/
  reflexive : ∀ a, S a → (compare a a).isZero = true
  /-- "If _a_ =C _b_, then _b_ =C _a_ (symmetry)" -/
  symmetric : ∀ a b, S a → S b → (compare a b).isZero = true → (compare b a).isZero = true
  /-- "If _a_ =C _b_ and _b_ =C _c_, then _a_ =C _c_ (transitivity of =C)" -/
  equal_trans : ∀ a b c, S a → S b → S c → (compare a b).isZero = true → (compare b c).isZero = true → (compare a c).isZero = true
  /-- "If _a_ <C _b_ and _b_ <C _c_, then _a_ <C _c_ (transitivity of <C)" -/
  less_trans : ∀ a b c, S a → S b → S c → (compare a b).Lt (.real 0) → (compare b c).Lt (.real 0) → (compare a c).Lt (.real 0)
  /-- "If _a_ >C _b_ and _b_ >C _c_, then _a_ >C _c_ (transitivity of >C)" -/
  greater_trans : ∀ a b c, S a → S b → S c → NumberView.Lt (.real 0) (compare a b) → NumberView.Lt (.real 0) (compare b c) →
    NumberView.Lt (.real 0) (compare a c)

/-- §23.1.3.30.1: what the sort order has to be. `old` is _items_ before the sort and `new` after it, which the text writes old[_j_] and new[_j_]; `compare a b` is the Number that _SortCompare_(_a_, _b_) returns.
"There must be some mathematical permutation π of the non-negative integers less than _itemCount_": `π` takes them to each other, and no two to the same one. -/
structure IsSortOf {α : Type} (new old : List α) (compare : α → α → NumberView) (π : Nat → Nat) : Prop where
  length : new.length = old.length
  below : ∀ j, j < old.length → π j < old.length
  injective : ∀ j k, j < old.length → k < old.length → π j = π k → j = k
  /-- "for every non-negative integer _j_ less than _itemCount_, the element old[_j_] is exactly the same as new[π(_j_)]" -/
  same : ∀ j, j < old.length → old[j]? = new[π j]?
  /-- "for all non-negative integers _j_ and _k_, each less than _itemCount_, if ℝ(_SortCompare_(old[_j_], old[_k_])) < 0, then π(_j_) < π(_k_)" -/
  ordered : ∀ j k a b, old[j]? = some a → old[k]? = some b → (compare a b).Lt (.real 0) → π j < π k
  /-- "for all non-negative integers _j_ and _k_ such that _j_ < _k_ < _itemCount_, if ℝ(_SortCompare_(old[_j_], old[_k_])) = 0, then π(_j_) < π(_k_); i.e., the sort is stable" -/
  stable : ∀ j k a b, j < k → old[j]? = some a → old[k]? = some b → (compare a b).isZero = true → π j < π k

/-- §23.1.3.30.1: "this implies that exactly one of _a_ <C _b_, _a_ =C _b_, and _a_ >C _b_ will be true for a given pair of _a_ and _b_." -/
theorem exactlyOne (x : NumberView) (h : x ≠ .nan) :
    (x.Lt (.real 0) ∧ x.isZero = false ∧ ¬NumberView.Lt (.real 0) x) ∨ (¬x.Lt (.real 0) ∧ x.isZero = true ∧ ¬NumberView.Lt (.real 0) x) ∨
      (¬x.Lt (.real 0) ∧ x.isZero = false ∧ NumberView.Lt (.real 0) x) := by
  cases x with
  | nan => exact absurd rfl h
  | real q =>
    simp only [NumberView.Lt, NumberView.value, NumberView.isZero, decide_eq_false_iff_not, decide_eq_true_eq]
    rcases Std.lt_trichotomy q 0 with h | rfl | h
    · exact .inl ⟨h, fun h' => Std.lt_irrefl (h' ▸ h), fun h' => Std.lt_irrefl (Std.lt_trans h h')⟩
    · exact .inr (.inl ⟨Std.lt_irrefl, rfl, Std.lt_irrefl⟩)
    · exact .inr (.inr ⟨fun h' => Std.lt_irrefl (Std.lt_trans h h'), fun h' => Std.lt_irrefl (h' ▸ h), h⟩)
  | _ => simp [NumberView.Lt, NumberView.value, NumberView.isZero, Std.lt_irrefl]

/-! ## Identity (§5.2.8) -/

/-- The values that have identity: what tells two of them apart is where they are. Records are Property Descriptors, Data Blocks, Private Names and
execution contexts, too. Three kinds are not among them, although the text gives them identity. Completion Records and Abstract Closures have no
address here, and `isSame` says why no step can tell. An agent signifier is the name of its agent, and no two agents have the same one. -/
def hasIdentity : Value M → Bool
  | .sym _ | .obj _ | .list _ | .record _ | .node .. => true
  | _ => false

/-- §5.2.8: "A value without identity is never equal to a value with identity." -/
theorem neverEqual (v w : Value M) (h : isSame v w = true) : hasIdentity v = hasIdentity w := by
  cases v <;> cases w <;> first | rfl | (simp [isSame, isSameDeep, isSameFlat] at h)

/-- §5.2.8: "The ECMAScript language values without specification identity … are *undefined*, *null*, Booleans, Strings, Numbers, and BigInts." Those
with it "are Symbols … and Objects". -/
theorem languageValuesWithIdentity (h : isA E σ (.kind .languageValue) v = true) :
    (hasIdentity v = false ↔ v = .undefined ∨ v = .null ∨ (∃ b, v = .bool b) ∨ (∃ s, v = .str s) ∨ (∃ x, v = .num x) ∨ ∃ x, v = .big x) ∧
    (hasIdentity v = true ↔ (∃ r, v = .sym r) ∨ ∃ r, v = .obj r) := by
  cases v <;> simp [hasIdentity, isAIn, isKind, Val.isLanguageValue] at h ⊢

/-- §5.2.8: "Specification identity agrees with language identity for all ECMAScript language values": what SameValue answers (`compared .value`, which
`EcmaEngine.ComparisonCorrect.sameValue_steps` proves of its steps) is what “is” means. "Symbol values produced by Symbol.for have specification
identity, but not language identity": they are equal to themselves only, but who has the key gets one again from Symbol.for (§20.4.2.2), so
CanBeHeldWeakly (§9.13) refuses them. -/
theorem identitiesAgree (v w : Value M) (hv : isA E σ (.kind .languageValue) v = true) (hw : isA E σ (.kind .languageValue) w = true) :
    compared .value v w = isSame v w := by
  cases v <;> simp [isAIn, isKind, Val.isLanguageValue] at hv <;> cases w <;> simp [isAIn, isKind, Val.isLanguageValue] at hw <;>
    simp [compared, areOfOneType, comparedNumbers, isSame, isSameFlat]

/-- §5.2.8: "each value with identity is unique and therefore only equal to itself": objects, symbols, Lists and Records are the same when they
are at one address, and a new one is at an address where nothing was (`Laws.alloc_new`). -/
theorem withIdentity (r r' : Ref) : (isSame (.obj r : Value M) (.obj r') = true ↔ r = r') ∧ (isSame (.sym r : Value M) (.sym r') = true ↔ r = r') ∧
    (isSame (.list r : Value M) (.list r') = true ↔ r = r') ∧ (isSame (.record r : Value M) (.record r') = true ↔ r = r') := by
  simp [isSame, isSameFlat, Nat.beq_eq]

/-- §5.2.8: "Values without identity are equal to other values without identity if all of their innate characteristics are the same —
characteristics such as the magnitude of an integer or the length of a sequence." -/
theorem withoutIdentity (x y : Math) (s t : M.Str) (a b : M.Number) (m n : M.BigInt) (e f : Name) (g h : AlgId) :
    (isSame (.math x : Value M) (.math y) = true ↔ x = y) ∧ (isSame (.str s : Value M) (.str t) = true ↔ M.strUnits s = M.strUnits t) ∧
    (isSame (.num a : Value M) (.num b) = true ↔ M.numView a = M.numView b) ∧ (isSame (.big m : Value M) (.big n) = true ↔ M.bigInt m = M.bigInt n) ∧
    (isSame (.enum e : Value M) (.enum f) = true ↔ e = f) ∧ (isSame (.alg g : Value M) (.alg h) = true ↔ g = h) ∧
    (isSame (.text s : Value M) (.text t) = true ↔ M.strUnits s = M.strUnits t) := by
  simp [isSame, isSameFlat, Nat.beq_eq, Math.same_iff, M.laws.strIs_iff, M.laws.numIs_iff, M.laws.bigIs_iff]

/-- §6.2.9: "Two data blocks are equal only if the sets of the locations they contain are equal …. Finally, Shared Data Blocks can be
distinguished from Data Blocks." A block is one address, which the agents of a cluster share with the store, and its kind is told by its
name, for the names of blocks are those of no schema. -/
theorem sharedDataBlock (n : Nat) (h : n ≤ Prim.blockCapacity) (hs : E.prog.schemas.find? n%"Shared Data Block" = none) :
    ∃ r σ', Prim.newSharedDataBlock E [.math (.int n)] σ = .ok (.record r) σ' ∧
      isA E σ' (.kind .sharedDataBlock) (.record r) = true ∧ isA E σ' (.kind .dataBlock) (.record r) = false := by
  -- what is written into a block or beside it does not change its kind
  have kind_alloc (σ : M.Store) (k : Name) (r : Ref) (hr : M.kind σ r = some n%"Shared Data Block") :
      M.kind (M.alloc σ k []).2 r = some n%"Shared Data Block" := by
    have h := congrArg Contents.kind (M.laws.alloc_contents σ k [] r)
    have hne : r ≠ (M.alloc σ k []).1 := by
      rintro rfl
      have := congrArg Contents.kind (M.laws.alloc_new σ k [])
      rw [show (M.contents σ (M.alloc σ k []).1).kind = _ from hr] at this
      cases this
    simp only [hne, ↓reduceIte] at h
    exact (show M.kind _ r = M.kind σ r from h).trans hr
  have kind_elems (σ : M.Store) (l r : Ref) (vs : List (Value M)) (hl : M.kind σ l ≠ none) (hr : M.kind σ r = some n%"Shared Data Block") :
      M.kind (M.setElems σ l vs) r = some n%"Shared Data Block" := by
    have h := congrArg Contents.kind (M.laws.setElems_eq σ l vs hl r)
    split at h
    · next h' => subst h'; exact (show M.kind _ r = M.kind σ r from h).trans hr
    · exact (show M.kind _ r = M.kind σ r from h).trans hr
  have kind_new (σ : M.Store) (k : Name) : M.kind (M.alloc σ k []).2 (M.alloc σ k []).1 = some k := by
    have h := congrArg Contents.kind (M.laws.alloc_contents σ k [] (M.alloc σ k []).1)
    simp only [↓reduceIte] at h
    exact h
  -- the store after each write
  let r := (M.alloc σ n%"Shared Data Block" []).1
  let σ₁ := M.setElems (M.alloc σ n%"Shared Data Block" []).2 r (List.replicate n (Prim.nat 0))
  have h₁ : M.kind σ₁ r = some n%"Shared Data Block" :=
    kind_elems _ _ _ _ (by rw [kind_new]; simp) (kind_new _ _)
  let ws := (M.alloc σ₁ n%"List" []).1
  let σ₂ := M.setElems (M.alloc σ₁ n%"List" []).2 ws (List.replicate (M.length (M.alloc σ₁ n%"List" []).2 r) (.rest []))
  have h₂ : M.kind σ₂ r = some n%"Shared Data Block" := kind_elems _ _ _ _ (by rw [kind_new]; simp) (kind_alloc _ _ _ h₁)
  let σ₃ := M.setField σ₂ r n%"Writes" (.list ws)
  have h₃ : M.kind σ₃ r = some n%"Shared Data Block" := by
    have h := congrArg Contents.kind (M.laws.setField_eq σ₂ r n%"Writes" (.list ws) (by rw [h₂]; simp) r)
    simp only [↓reduceIte] at h
    exact (show M.kind _ r = M.kind σ₂ r from h).trans h₂
  refine ⟨r, σ₃, ?_, ?_, ?_⟩
  · have hb : Prim.newBlock n%"Shared Data Block" [.math (.int n)] σ = .ok (.record r) σ₁ := by
      show (match Nat.ble n Prim.blockCapacity with | true => _ | false => _) = _
      rw [Nat.ble_eq.mpr h]
    show (match Prim.newBlock n%"Shared Data Block" [.math (.int n)] σ with
      | .ok (.record r) σ => _
      | result => result) = _
    rw [hb]
  · show (match M.kind σ₃ r with | some k => _ | none => false) = true
    rw [h₃]; rfl
  · show (match M.kind σ₃ r with | some k => _ | none => false) = false
    rw [h₃]
    show isSubschema E n%"Data Block" 8 n%"Shared Data Block" = false
    simp [isSubschema, hs]

end Ecma.Terms
