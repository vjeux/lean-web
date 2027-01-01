import Ecma.Invariants

/-!
# The rules of §6.1.7.3 refuse what breaks them

`Ecma.Invariants` has each invariant of the essential internal methods as a rule about a call and those before it. Here is a history of an ordinary object
that keeps all of them, and for each rule one that breaks this rule and no other. And there are histories that V8, SpiderMonkey, JavaScriptCore and these semantics all give, which stricter
readings of three rules would refuse.
-/

namespace EcmaEngine.InvariantsTest

open Ecma.Invariants

/-- Keys and values are numbers here, and *undefined* is 0. -/
abbrev Call := Observation Nat Nat

/-- The rules that some calls break, by their places in `rules`. The key 9 is `length` of an array, and 30 the String *"3"*, which it takes for the 3. -/
def brokenBy (history : List (Returned Nat Nat)) (converts : Nat → Nat → Bool := fun k v => k == 9 && v == 30) : List Nat :=
  go (rules (K := Nat) (V := Nat) 0 converts) 0
where
  go : List (Rule Nat Nat) → Nat → List Nat
    | [], _ => []
    | r :: rs, i => if keeps r history then go rs (i + 1) else i :: go rs (i + 1)

/-- The same of calls that come one after the other. -/
def broken (calls : List Call) : List Nat := brokenBy (inTurn calls)

/-- An ordinary object gets another prototype and a property, which changes, goes and comes back for good. Then the object cannot be extended any more. -/
def ordinary : List Call := [.isExtensible true, .getPrototypeOf (some 5), .setPrototypeOf (some 6) true, .getPrototypeOf (some 6), .getOwnProperty 1 none,
  .defineOwnProperty 1 { value := some 7, writable := some true, configurable := some true } true, .getOwnProperty 1 (some (.data 7 true false true)), .set 1 8 true,
  .getOwnProperty 1 (some (.data 8 true false true)), .delete 1 true, .getOwnProperty 1 none, .hasProperty 1 false, .defineOwnProperty 1 { value := some 9 } true,
  .getOwnProperty 1 (some (.data 9 false false false)), .get 1 9, .set 1 8 false, .defineOwnProperty 1 { value := some 9 } true,
  .defineOwnProperty 1 { value := some 8 } false, .delete 1 false, .hasProperty 1 true, .preventExtensions true, .isExtensible false, .setPrototypeOf (some 6) true,
  .setPrototypeOf (some 5) false, .getPrototypeOf (some 6), .getOwnProperty 2 none, .defineOwnProperty 2 {} false, .getOwnProperty 2 none, .ownPropertyKeys [1]]

/-- A property that is there for good, and one that cannot be written either. -/
def fixed : Call := .getOwnProperty 1 (some (.data 7 true true false))
def constant : Call := .getOwnProperty 1 (some (.data 7 false true false))

/-- Histories that break one rule each, in the order of `rules`. -/
def wrong : List (List Call) := [
  [.preventExtensions true, .getPrototypeOf (some 5), .getPrototypeOf (some 6)],
  [.preventExtensions true, .getPrototypeOf (some 5), .setPrototypeOf (some 6) true],
  [.isExtensible false, .isExtensible true],
  [.preventExtensions true, .isExtensible true],
  [constant, .getOwnProperty 1 (some (.data 8 false true false))],
  [fixed, .getOwnProperty 1 (some (.data 7 true false false))],
  [constant, fixed],
  [.preventExtensions true, .getOwnProperty 1 none, .getOwnProperty 1 (some (.data 7 true true true))],
  [constant, .defineOwnProperty 1 { value := some 8 } true],
  [.preventExtensions true, .getOwnProperty 1 none, .defineOwnProperty 1 { value := some 8 } true],
  [fixed, .hasProperty 1 false],
  [constant, .get 1 8],
  [.getOwnProperty 1 (some (.accessor 0 5 true false)), .get 1 8],
  [constant, .set 1 8 true],
  [.getOwnProperty 1 (some (.accessor 5 0 true false)), .set 1 8 true],
  [fixed, .delete 1 true],
  [.ownPropertyKeys [1, 2, 1]],
  [fixed, .ownPropertyKeys [2]],
  [.preventExtensions true, .getOwnProperty 1 none, .ownPropertyKeys [1]]]

/-- spec 010 FR12, spec 005 FR13 (§6.1.7.3): each of the 19 rules refuses a history that no other rule refuses, and an ordinary object keeps all. A property that is there for good is not
deleted either: that breaks the rule about its attributes. -/
theorem every_rule_is_needed : broken ordinary = [] ∧ wrong.map broken = (List.range 19).map ([·]) ∧ (rules (K := Nat) (V := Nat) 0 fun _ _ => false).length = 19 ∧
    broken [fixed, .getOwnProperty 1 none] = [5] := by
  decide +kernel

/-! ## What every engine does -/

/-- A Proxy's trap for [[GetOwnProperty]] answers *true* for [[Configurable]] with a getter, which first makes the property of the target one that is there for good, and asks the Proxy again. The
inner call returns first, with a constant, and then the outer one says that the property can change. -/
def nested : List (Returned Nat Nat) := [⟨0, constant⟩, ⟨0, .getOwnProperty 1 (some (.data 7 true true true))⟩, ⟨2, constant⟩]

/-- `Object.freeze([1, 2, 3])`: `Reflect.defineProperty` of `length` is *true* with *"3"*, and *false* with 4. -/
def frozenArray : List Call := [.getOwnProperty 9 (some (.data 3 false false false)), .defineOwnProperty 9 { value := some 30 } true, .defineOwnProperty 9 { value := some 4 } false,
  .getOwnProperty 9 (some (.data 3 false false false))]

/-- A Proxy whose trap says of an extensible target that its prototype is 6, while it is 5. When the target can't be extended any more, `setPrototypeOf` is *true* for 5. -/
def liar : List Call := [.getPrototypeOf (some 6), .preventExtensions true, .setPrototypeOf (some 5) true, .getPrototypeOf (some 5), .setPrototypeOf (some 6) false]

/-- spec 010 FR12 (§6.1.7.3): "all future calls" are those that begin later. -/
theorem nested_calls_keep_all : brokenBy nested = [] := by decide +kernel

/-- spec 010 FR12 (§10.4.2.4, §6.1.7.3): `length` is made a Number before it is compared. Nothing else is: the value 4 breaks the rule, and so does another attribute beside *"3"*. -/
theorem length_is_converted : broken frozenArray = [] ∧ broken [.getOwnProperty 9 (some (.data 3 false false false)), .defineOwnProperty 9 { value := some 4 } true] = [8] ∧
    broken [.getOwnProperty 9 (some (.data 3 false false false)), .defineOwnProperty 9 { value := some 30, enumerable := some true } true] = [8] := by decide +kernel

/-- spec 010 FR12 (§6.1.7.3): what was seen of a prototype before the target was non-extensible binds nobody. -/
theorem earlier_prototypes_bind_nobody : broken liar = [] := by decide +kernel

/-! Other readings of these rules, which refuse these histories. -/

/-- Every call comes after all that had returned before it returned itself. -/
theorem not_inTheOrderOfReturns : broken (nested.map (·.observation)) = [5, 6] := by decide +kernel

/-- *"3"* is not the SameValue as 3. -/
theorem not_withoutConverting : brokenBy (inTurn frozenArray) (fun _ _ => false) = [8] := by decide +kernel

/-- The last prototype that was observed, if the target is non-extensible now. -/
theorem not_theLastPrototype :
    let theLast : List Call → Option (Option Nat) := fun past => past.findSome? fun | .getPrototypeOf v => some v | _ => none
    let rule : Rule Nat Nat := fun past o => match o with | .setPrototypeOf v true => !isNonExtensible past || (theLast past).all (· == v) | _ => true
    keeps rule (inTurn liar) = false := by decide +kernel

end EcmaEngine.InvariantsTest
