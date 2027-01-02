/-!
# The invariants of the essential internal methods (§6.1.7.3)

They are about what one sees of an object over time: "all future calls", "has previously been observed". So each is a rule here about a call of an internal method of
one object, the target, and the calls that came before it. A rule says nothing about a call that throws.

That ordinary objects keep these rules is a theorem, for every run of ES2026 (`EcmaEngine.OrdinaryTest.ordinary_objects_keep`, §10.1), and so is it for those that only have a [[SetPrototypeOf]] of their own
(§10.4.7), for String objects (`EcmaEngine.StringObjectTest.string_objects_keep`, §10.4.3) and for arrays (`EcmaEngine.ArrayObjectTest.arrays_keep`, §10.4.2). For the other kinds it is none yet, so the sentences that say it of all objects are open: the marks name the
steps that would have to keep them. Such a proof has three parts:
- of the store, that no step of any algorithm makes a non-extensible object extensible, or changes what is fixed of a property that is not configurable. That is proved, for every run of ES2026
  (`EcmaEngine.Invariants.objects_stay`), of objects whose [[GetOwnProperty]] is that of ordinary objects or of String objects, and whose [[IsExtensible]] is that of ordinary objects;
- of each essential internal method, that what it answers is what the store has (`EcmaEngine.Invariants.posts` has what is known of each algorithm);
- and that an object that tells the truth in this way keeps every rule (`Ecma.Invariants.Truth.keeps_in_time`), which is proved of any object.
-/

namespace Ecma.Invariants

/-- What [[GetOwnProperty]] says of a property: "a fully populated Property Descriptor". The [[Get]] and [[Set]] of an accessor are language values, for they can be *undefined*. -/
inductive Described (V : Type) where
  | data (value : V) (writable enumerable configurable : Bool)
  | accessor (get set : V) (enumerable configurable : Bool)
deriving DecidableEq

namespace Described

variable {V : Type}

def configurable : Described V → Bool
  | .data _ _ _ c | .accessor _ _ _ c => c

/-- The "attributes other than [[Writable]] and [[Value]]" of two descriptions are the same. -/
def agree [BEq V] : Described V → Described V → Bool
  | .data _ _ e c, .data _ _ e' c' => e == e' && c == c'
  | .accessor g s e c, .accessor g' s' e' c' => g == g' && s == s' && e == e' && c == c'
  | _, _ => false

end Described

/-- A Property Descriptor that [[DefineOwnProperty]] gets: any of the fields can be absent. -/
structure Desc (V : Type) where
  value : Option V := none
  writable : Option Bool := none
  get : Option V := none
  set : Option V := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

/-- "All attributes of _Desc_ are the SameValue as _P_'s attributes." -/
def Desc.isSame {V : Type} [BEq V] (d : Desc V) : Described V → Bool
  | .data v w e c => d.value.all (· == v) && d.writable.all (· == w) && d.get.isNone && d.set.isNone && d.enumerable.all (· == e) && d.configurable.all (· == c)
  | .accessor g s e c => d.value.isNone && d.writable.isNone && d.get.all (· == g) && d.set.all (· == s) && d.enumerable.all (· == e) && d.configurable.all (· == c)

/-- A call of an essential internal method of the target that returned something, with what it returned. `none` is *null* for a prototype and *undefined* for a property. -/
inductive Observation (K V : Type) where
  | getPrototypeOf (result : Option V)
  | setPrototypeOf (V : Option V) (result : Bool)
  | isExtensible (result : Bool)
  | preventExtensions (result : Bool)
  | getOwnProperty (P : K) (result : Option (Described V))
  | defineOwnProperty (P : K) (Desc : Desc V) (result : Bool)
  | hasProperty (P : K) (result : Bool)
  | get (P : K) (result : V)
  | set (P : K) (value : V) (result : Bool)
  | delete (P : K) (result : Bool)
  | ownPropertyKeys (result : List K)

/-- A rule for a call, by those that had returned when it began, the last one first: "all future calls", "has previously been observed". -/
abbrev Rule (K V : Type) : Type := (past : List (Observation K V)) → Observation K V → Bool

variable {K V : Type} [BEq K] [BEq V]

/-- "A target is _non-extensible_ if it has been observed to return *false* from its [[IsExtensible]] internal method, or *true* from its [[PreventExtensions]] internal
method." -/
def isNonExtensible (past : List (Observation K V)) : Bool := past.any fun
  | .isExtensible false | .preventExtensions true => true
  | _ => false

/-- "A _non-existent_ property is a property that does not exist as an own property on a non-extensible target": [[GetOwnProperty]] said so after the target was seen to be
non-extensible. -/
def isNonExistent (P : K) : List (Observation K V) → Bool
  | [] => false
  | .getOwnProperty Q none :: past => Q == P && isNonExtensible past || isNonExistent P past
  | _ :: past => isNonExistent P past

/-- The descriptions of a property that [[GetOwnProperty]] has given. -/
def seen (past : List (Observation K V)) (P : K) : List (Described V) := past.filterMap fun
  | .getOwnProperty Q (some d) => if Q == P then some d else none
  | _ => none

/-- Whether a property was seen to be non-configurable. -/
def isFixed (past : List (Observation K V)) (P : K) : Bool := (seen past P).any (!·.configurable)

/-- "If target is non-extensible, and [[GetPrototypeOf]] returns a value _V_, then any future calls to [[GetPrototypeOf]] should return the SameValue as _V_." -/
def samePrototype : Rule K V := fun past o => match o with
  | .getPrototypeOf v => go v past
  | _ => true
where
  go (v : Option V) : List (Observation K V) → Bool
    | [] => true
    | .getPrototypeOf w :: past => (!isNonExtensible past || w == v) && go v past
    | _ :: past => go v past

/-- "the target's observed [[GetPrototypeOf]] value": what it returned after the target was seen to be non-extensible. What it returned before that can have changed since, and nobody sees
it: a Proxy may say what it likes about the prototype of a target that can be extended. By `samePrototype` all of them are the same. -/
def observedPrototypes : List (Observation K V) → List (Option V)
  | [] => []
  | .getPrototypeOf v :: past => if isNonExtensible past then v :: observedPrototypes past else observedPrototypes past
  | _ :: past => observedPrototypes past

/-- "If target is non-extensible, [[SetPrototypeOf]] must return *false*, unless _V_ is the SameValue as the target's observed [[GetPrototypeOf]] value." Where nobody has asked for the
prototype, nothing can be said: an ordinary object returns *true* for the one that it has. -/
def noNewPrototype : Rule K V := fun past o => match o with
  | .setPrototypeOf v true => (observedPrototypes past).all (· == v)
  | _ => true

/-- "If [[IsExtensible]] returns *false*, all future calls to [[IsExtensible]] on the target must return *false*." -/
def staysNonExtensible : Rule K V := fun past o => match o with
  | .isExtensible true => !past.any fun | .isExtensible false => true | _ => false
  | _ => true

/-- "If [[PreventExtensions]] returns *true*, all future calls to [[IsExtensible]] on the target must return *false* and the target is now considered non-extensible." -/
def isPrevented : Rule K V := fun past o => match o with
  | .isExtensible true => !past.any fun | .preventExtensions true => true | _ => false
  | _ => true

/-- "If _P_ is described as a non-configurable, non-writable own data property, all future calls to [[GetOwnProperty]] ( _P_ ) must return Property Descriptor whose
[[Value]] is SameValue as _P_'s [[Value]] attribute." -/
def keepsItsValue : Rule K V := fun past o => match o with
  | .getOwnProperty P d => (seen past P).all fun
    | .data v false _ false => match d with | some (.data w ..) => w == v | _ => false
    | _ => true
  | _ => true

/-- "If _P_'s attributes other than [[Writable]] and [[Value]] may change over time, or if the property might be deleted, then _P_'s [[Configurable]] attribute must be *true*." -/
def keepsItsAttributes : Rule K V := fun past o => match o with
  | .getOwnProperty P d => (seen past P).all fun e => e.configurable || d.any e.agree
  | _ => true

/-- "If the [[Writable]] attribute may change from *false* to *true*, then the [[Configurable]] attribute must be *true*." -/
def staysNonWritable : Rule K V := fun past o => match o with
  | .getOwnProperty P (some (.data _ true _ _)) => (seen past P).all fun | .data _ false _ false => false | _ => true
  | _ => true

/-- "If the target is non-extensible and _P_ is non-existent, then all future calls to [[GetOwnProperty]] (_P_) on the target must describe _P_ as non-existent (i.e.
[[GetOwnProperty]] (_P_) must return *undefined*)." -/
def staysNonExistent : Rule K V := fun past o => match o with
  | .getOwnProperty P (some _) => !isNonExistent P past
  | _ => true

/-- "[[DefineOwnProperty]] must return *false* if _P_ has previously been observed as a non-configurable own property of the target, unless either: _P_ is a writable data
property. … All attributes of _Desc_ are the SameValue as _P_'s attributes." `converts` has the keys with the values that the object itself makes other values of, before it compares
them: `length` of an Array takes `"3"` for 3 (§10.4.2.4, docs/spec-issues/array-length-as-another-value.md). For these only the other attributes have to be the same. -/
def changesNothingFixed (converts : K → V → Bool) : Rule K V := fun past o => match o with
  | .defineOwnProperty P d true => (seen past P).all fun e =>
    e.configurable || (match e with | .data _ w _ _ => w | _ => false) || { d with value := d.value.filter (!converts P ·) }.isSame e
  | _ => true

/-- "[[DefineOwnProperty]] (_P_, _Desc_) must return *false* if target is non-extensible and _P_ is a non-existent own property. That is, a non-extensible target object cannot be
extended with new properties." -/
def noNewProperty : Rule K V := fun past o => match o with
  | .defineOwnProperty P _ true => !isNonExistent P past
  | _ => true

/-- "If _P_ was previously observed as a non-configurable own data or accessor property of the target, [[HasProperty]] must return *true*." -/
def hasWhatIsFixed : Rule K V := fun past o => match o with
  | .hasProperty P false => !isFixed past P
  | _ => true

/-- "If _P_ was previously observed as a non-configurable, non-writable own data property of the target with value _V_, then [[Get]] must return the SameValue as _V_." -/
def getsTheValue : Rule K V := fun past o => match o with
  | .get P v => (seen past P).all fun | .data w false _ false => w == v | _ => true
  | _ => true

/-- "If _P_ was previously observed as a non-configurable own accessor property of the target whose [[Get]] attribute is *undefined*, the [[Get]] operation must return
*undefined*." -/
def getsUndefined (undefined : V) : Rule K V := fun past o => match o with
  | .get P v => (seen past P).all fun | .accessor g _ _ false => !(g == undefined) || v == undefined | _ => true
  | _ => true

/-- "If _P_ was previously observed as a non-configurable, non-writable own data property of the target, then [[Set]] must return *false* unless _V_ is the SameValue as _P_'s
[[Value]] attribute." -/
def setsNoFixedValue : Rule K V := fun past o => match o with
  | .set P v true => (seen past P).all fun | .data w false _ false => w == v | _ => true
  | _ => true

/-- "If _P_ was previously observed as a non-configurable own accessor property of the target whose [[Set]] attribute is *undefined*, the [[Set]] operation must return *false*." -/
def setsNothingWithoutSetter (undefined : V) : Rule K V := fun past o => match o with
  | .set P _ true => (seen past P).all fun | .accessor _ s _ false => !(s == undefined) | _ => true
  | _ => true

/-- "If _P_ was previously observed as a non-configurable own data or accessor property of the target, [[Delete]] must return *false*." -/
def deletesNothingFixed : Rule K V := fun past o => match o with
  | .delete P true => !isFixed past P
  | _ => true

/-- "The returned List must not contain any duplicate entries." -/
def noKeyTwice : Rule K V := fun _ o => match o with
  | .ownPropertyKeys ks => go ks
  | _ => true
where
  go : List K → Bool
    | [] => true
    | k :: ks => !ks.any (· == k) && go ks

/-- "The returned List must contain at least the keys of all non-configurable own properties that have previously been observed." -/
def hasTheFixedKeys : Rule K V := fun past o => match o with
  | .ownPropertyKeys ks => past.all fun | .getOwnProperty P (some d) => d.configurable || ks.any (· == P) | _ => true
  | _ => true

/-- "If the target is non-extensible, the returned List must contain only the keys of all own properties of the target that are observable using [[GetOwnProperty]]": none that
is non-existent. -/
def hasNoOtherKeys : Rule K V := fun past o => match o with
  | .ownPropertyKeys ks => ks.all fun P => !isNonExistent P past
  | _ => true

/-- All of them, with what *undefined* is, and which values of which properties the object makes other values of. -/
def rules (undefined : V) (converts : K → V → Bool) : List (Rule K V) := [samePrototype, noNewPrototype, staysNonExtensible, isPrevented, keepsItsValue, keepsItsAttributes, staysNonWritable,
  staysNonExistent, changesNothingFixed converts, noNewProperty, hasWhatIsFixed, getsTheValue, getsUndefined undefined, setsNoFixedValue, setsNothingWithoutSetter undefined,
  deletesNothingFixed, noKeyTwice, hasTheFixedKeys, hasNoOtherKeys]

/-- A call that has returned, in the order in which they returned: how many of the target's calls had returned when it began, and what it returned itself. A trap of a Proxy, or a getter that
it asks, can call the same object again, so that the inner call returns first. Nothing binds the outer one to what it finds out. -/
structure Returned (K V : Type) where
  before : Nat
  observation : Observation K V

/-- Whether every call of a history keeps a rule; the history has the call first that returned first. -/
def keeps (rule : Rule K V) (history : List (Returned K V)) : Bool := go [] history
where
  /-- `past` has the last one first, so what had returned when a call began is what stands behind those that returned since. -/
  go (past : List (Observation K V)) : List (Returned K V) → Bool
    | [] => true
    | c :: rest => rule (past.drop (past.length - c.before)) c.observation && go (c.observation :: past) rest

/-- Calls that come one after the other. -/
def inTurn (calls : List (Observation K V)) : List (Returned K V) := calls.mapIdx fun i o => ⟨i, o⟩

end Ecma.Invariants
