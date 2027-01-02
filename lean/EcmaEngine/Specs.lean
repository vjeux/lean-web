import EcmaEngine.KernelProgram
import EcmaEngine.Reading

/-!
# What is known of the algorithms that the invariants rest on

`specs` has what two operations ask of their callers, and what some algorithms return, in the words of the store: of descriptors, of the essential internal methods of ordinary objects and String
objects, of the one that arrays have of their own, of the operations under them, and of what makes a Number of a key. Everything else returns whatever it returns.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model}

/-! ## Property Descriptors -/

/-- The Record at `c` is a Property Descriptor with what a property has, and nothing else. -/
structure Describes (σ : M.Store) (c : Ref) (p : Property M.toSorts) : Prop where
  kind : M.kind σ c = some n%"Property Descriptor"
  field : ∀ f ∈ [n%"Value", n%"Writable", n%"Get", n%"Set", n%"Enumerable", n%"Configurable"], M.field σ c f = (Prim.attributeOf p f).getD .absent
  asked : M.field σ c Prim.askedBy = .absent

theorem Describes.keeps {c : Ref} {p : Property M.toSorts} {σ σ' : M.Store} (h : Describes σ c p) (hk : Keeps σ σ') : Describes σ' c p := by
  have there : There σ c := there_of_kind (by rw [h.kind]; exact nofun)
  exact ⟨(Properties.kept_kind hk there).trans h.kind, fun f hf => (Properties.kept_field hk there f).trans (h.field f hf), (Properties.kept_field hk there _).trans h.asked⟩

/-- Whether a Record has a field. -/
def Has (σ : M.Store) (d : Ref) (f : Name) : Prop := M.field σ d f ≠ .absent

/-- Two properties are the same, but for the value of one that can be written. That value is not in the store for some objects: what an arguments object has is in a variable, and what a TypedArray has
in its buffer. -/
def Near (p p' : Property M.toSorts) : Prop := p = p' ∨ ∃ v v' e c, p = .data v true e c ∧ p' = .data v' true e c

theorem Near.fixed {p p' : Property M.toSorts} (h : Near p p') : isFixed p = isFixed p' := by rcases h with rfl | ⟨_, _, _, _, rfl, rfl⟩ <;> rfl

/-- A value for a property of an object: a description of it, or *undefined* when there is none. -/
def Tells (σ : M.Store) (q : Option (Property M.toSorts)) (v : Value M) : Prop := (q = none ∧ v = .undefined) ∨ ∃ p p' c, q = some p ∧ Near p p' ∧ v = .record c ∧ Describes σ c p'

/-! ## What is known -/

/-- What holds of an algorithm when it returns: its arguments, the store in which it began, the value and the store. -/
abbrev Says (M : Model) : Type := List (Value M) → M.Store → Value M → M.Store → Prop

/-- Of a Completion Record only what a normal one has is said. -/
def normally (Q : List (Value M) → M.Store → Value M → M.Store → Prop) : Says M := fun vs σ v σ' => ∀ w x, v = .completion n%"normal" w x → Q vs σ w σ'

/-- What is known of a descriptor by the operations that ask for its fields: they make nothing. -/
def asks (Q : M.Store → Ref → Prop) : Says M := fun vs σ v σ' => σ' = σ ∧ ∀ d, vs = [.record d] → (v = .bool true ∧ Q σ d) ∨ (v = .bool false ∧ ¬Q σ d)

/-- The same for an object and a key. -/
def ofProperty (Q : M.Store → Ref → Key M.toSorts → Value M → M.Store → Prop) : Says M := fun vs σ v σ' => ∀ o k, vs = [.obj o, k.val] → Q σ o k v σ'

/-- A property of an object, in a description that is new. -/
def tellsOf (which : M.Store → Ref → Key M.toSorts → Option (Property M.toSorts)) (σ : M.Store) (o : Ref) (k : Key M.toSorts) (v : Value M) (σ' : M.Store) : Prop :=
  Keeps σ σ' ∧ Tells σ' (which σ o k) v ∧ (There σ o ∨ σ' = σ)

/-- The own property of an object. -/
abbrev tellsOwn (P : Machine.Program) : M.Store → Ref → Key M.toSorts → Value M → M.Store → Prop := tellsOf (own P)

def isAccessor (σ : M.Store) (d : Ref) : Prop := Has σ d n%"Get" ∨ Has σ d n%"Set"
def isData (σ : M.Store) (d : Ref) : Prop := Has σ d n%"Value" ∨ Has σ d n%"Writable"

/-- "All attributes of _Desc_ are the SameValue as _P_'s attributes" (§6.1.7.3), for a property that is not configurable: what the descriptor at `d` has a field for is as it is. Only the value of a
property that can be written is its own, and whether it can be written. -/
structure Obeys (σ : M.Store) (d : Ref) (p : Property M.toSorts) : Prop where
  configurable : M.field σ d n%"Configurable" ≠ .bool true
  enumerable : M.field σ d n%"Enumerable" = .absent ∨ some (M.field σ d n%"Enumerable") = Prim.attributeOf p n%"Enumerable"
  rest : match p with
    | .data v w _ _ => ¬isAccessor σ d ∧ (w = false → M.field σ d n%"Writable" ≠ .bool true ∧ (M.field σ d n%"Value" = .absent ∨ Same (M.field σ d n%"Value") v.val))
    | .accessor g s _ _ => ¬isData σ d ∧ (M.field σ d n%"Get" = .absent ∨ Same (M.field σ d n%"Get") g.val) ∧ (M.field σ d n%"Set" = .absent ∨ Same (M.field σ d n%"Set") s.val)

/-- What a property is asked to become is no more than what it can become: an object that can't be extended has it already, and when it is not configurable, nothing else is asked of it. -/
def allowed (P : Machine.Program) (σ : M.Store) (o : Ref) (k : Key M.toSorts) (d : Ref) : Prop := (IsClosed σ o → own P σ o k ≠ none) ∧ ∀ p, own P σ o k = some p → isFixed p = true → Obeys σ d p

/-- A data property that can be written. -/
def isWritable : Property M.toSorts → Bool
  | .data _ w _ _ => w
  | .accessor .. => false

/-- A Number, but not *-0*: ToUint32 makes *+0* of that. -/
def isNumber : Value M → Bool
  | .num x => !M.numIs x M.numNegZero
  | _ => false

/-- The key of the `length` of an array. -/
def lengthKey : Key M.toSorts := .str (M.strLit u%"length")

/-- Whether an object makes another value of this one before it compares it with what the property has: an array makes a Number of it for its `length` (§10.4.2.4). -/
def converts (σ : M.Store) (o : Ref) (k : Key M.toSorts) (v : Value M) : Bool := match M.field σ o n%"DefineOwnProperty" with
  | .alg g => Nat.beq g n%"Array exotic object.[[DefineOwnProperty]]" && M.keyIs k lengthKey && !isNumber v
  | _ => false

/-- What [[DefineOwnProperty]] may say *true* of when a property is not configurable (§6.1.7.3): of anything, if the property can be written, and else of what it is already. `free` says that the value
of the descriptor is one of which the object makes another one first. -/
def Permits (σ : M.Store) (d : Ref) (free : Prop) (p : Property M.toSorts) : Prop := isWritable p = true ∨ (M.field σ d n%"Configurable" ≠ .bool true ∧
  (M.field σ d n%"Enumerable" = .absent ∨ some (M.field σ d n%"Enumerable") = Prim.attributeOf p n%"Enumerable") ∧ match p with
    | .data v _ _ _ => ¬isAccessor σ d ∧ M.field σ d n%"Writable" ≠ .bool true ∧ (free ∨ M.field σ d n%"Value" = .absent ∨ Same (M.field σ d n%"Value") v.val)
    | .accessor g s _ _ => ¬isData σ d ∧ (M.field σ d n%"Get" = .absent ∨ Same (M.field σ d n%"Get") g.val) ∧ (M.field σ d n%"Set" = .absent ∨ Same (M.field σ d n%"Set") s.val))

theorem Obeys.permits {σ : M.Store} {d : Ref} {free : Prop} {p : Property M.toSorts} (h : Obeys σ d p) : Permits σ d free p := by
  cases p with
  | data v w e c =>
    cases w with
    | true => exact .inl rfl
    | false => exact .inr ⟨h.configurable, h.enumerable, h.rest.1, (h.rest.2 rfl).1, .inr (h.rest.2 rfl).2⟩
  | accessor g s e c => exact .inr ⟨h.configurable, h.enumerable, h.rest⟩

/-- What [[DefineOwnProperty]] of any of these objects may say *true* of: no new property of an object that can't be extended, and nothing else of one that is not configurable. -/
def permitted (P : Machine.Program) (σ : M.Store) (o : Ref) (k : Key M.toSorts) (d : Ref) : Prop :=
  (IsClosed σ o → own P σ o k ≠ none) ∧ ∀ p, own P σ o k = some p → isFixed p = true → Permits σ d (converts σ o k (M.field σ d n%"Value") = true) p

theorem allowed.permitted {P : Machine.Program} {σ : M.Store} {o : Ref} {k : Key M.toSorts} {d : Ref} (h : allowed P σ o k d) : permitted P σ o k d := ⟨h.1, fun p hp hf => (h.2 p hp hf).permits⟩

theorem Obeys.near {σ : M.Store} {d : Ref} {p p' : Property M.toSorts} (h : Obeys σ d p') (hn : Near p p') : Obeys σ d p := by
  rcases hn with rfl | ⟨v, v', e, c, rfl, rfl⟩
  · exact h
  · exact ⟨h.configurable, h.enumerable, h.rest.1, nofun⟩

/-- Nothing is asked of a property that is not configurable that it isn't. `c` is the description of it, and `u` the object that is written to, if there is one. No steps look for fields of both kinds
in a Record unless they write it, so that is left out where there is no such object. -/
def AsksNoMore (P : Machine.Program) (σ : M.Store) (u : Value M) (d c : Ref) : Prop :=
  ∀ p, Describes σ c p → isFixed p = true → (isAccessor σ c → ¬isData σ d ∨ ∃ o, u = .obj o ∧ IsObject σ o ∧ IsPlain P σ o) → Obeys σ d p

/-- When ValidateAndApplyPropertyDescriptor returns *true* (§10.1.6.3): the object can be extended or has the property, and nothing more is asked of that. -/
def validates (P : Machine.Program) : Says M := fun vs σ v _ => (∃ t, v = .bool t) ∧ ∀ u (k : Key M.toSorts) e d c, vs = [u, k.val, e, .record d, c] → v = .bool true →
  (c = .undefined → e ≠ .bool false) ∧ ∀ c', c = .record c' → AsksNoMore P σ u d c'

/-- When [[DefineOwnProperty]] of a plain object returns *true*, nothing was asked for that is not allowed. -/
def defines (P : Machine.Program) : Says M := fun vs σ v _ => (∃ t, v = .bool t) ∧ ∀ o (k : Key M.toSorts) d, vs = [.obj o, k.val, .record d] → IsObject σ o → IsPlain P σ o → v = .bool true → allowed P σ o k d

/-- When [[Delete]] of a plain object returns *true*, it had no such property that is not configurable. -/
def deletes (P : Machine.Program) : Says M := fun vs σ v _ => (∃ t, v = .bool t) ∧ ∀ o (k : Key M.toSorts) p, vs = [.obj o, k.val] → IsObject σ o → IsPlain P σ o → v = .bool true → own P σ o k = some p → isFixed p = false

/-- When [[SetPrototypeOf]] returns *true* for an object that can't be extended, it was asked for the prototype that it has. -/
def setsPrototype : Says M := fun vs σ v _ => (∃ t, v = .bool t) ∧ ∀ o w, vs = [.obj o, w] → v = .bool true → IsClosed σ o → Same w (M.field σ o n%"Prototype")

/-- The prototype of an object that has the slot. -/
def tellsPrototype : Says M := fun vs σ v σ' => σ' = σ ∧ ∀ o, vs = [.obj o] → v = M.field σ o n%"Prototype"

/-- What a step takes for the value of another one: that of a Completion Record. No program stores one in a slot, but the store has nothing that says so. -/
def inner : Value M → Value M
  | .completion _ v _ => v
  | v => v

/-- The same of the internal method, which returns a Completion Record. -/
def showsPrototype : Says M := fun vs σ v σ' => σ' = σ ∧ ∀ o, vs = [.obj o] → v = inner (M.field σ o n%"Prototype")

/-- When the [[SetPrototypeOf]] of an immutable prototype exotic object returns *true*, it was asked for the prototype that it has. -/
def keepsPrototype : Says M := fun vs σ v _ => ∀ o w, vs = [.obj o, w] → M.field σ o n%"GetPrototypeOf" = .absent → (∃ t, v = .bool t) ∧ (v = .bool true → Same w (inner (M.field σ o n%"Prototype")))

/-- When [[PreventExtensions]] returns *true*, the object can't be extended. -/
def prevents : Says M := fun vs _ v σ' => (∃ t, v = .bool t) ∧ ∀ o, vs = [.obj o] → v = .bool true → IsClosed σ' o

/-- What [[HasProperty]] returns when the object has the property. -/
def finds (P : Machine.Program) : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) p, vs = [.obj o, k.val] → Owns P σ o → own P σ o k = some p → v = .bool true

/-- What [[Get]] returns for a property of the object: the value of one that can't be written, and *undefined* where it has no getter. What a getter returns is its own business. -/
def gets (v : Value M) : Property M.toSorts → Prop
  | .data w wr _ _ => wr = false → v = w.val
  | .accessor g _ _ _ => g.val = .undefined → v = .undefined

def reads (P : Machine.Program) : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) r p, vs = [.obj o, k.val, r] → Owns P σ o → own P σ o k = some p → gets v p

/-- What [[Set]] returns for a property of the object that can't be written, or that has no setter. -/
def refuses (v : Value M) : Property M.toSorts → Prop
  | .data _ w _ _ => w = false → v = .bool false
  | .accessor _ s _ _ => s.val = .undefined → v = .bool false

def writes (P : Machine.Program) : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) w r p, vs = [.obj o, k.val, w, r] → Owns P σ o → own P σ o k = some p → refuses v p

/-- The same of the operation that gets a description of the property. -/
def writesTo : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) w r d p, vs = [o, k.val, w, r, .record d] → Describes σ d p → refuses v p

/-- The keys of an object, in a List that is new. -/
def lists : Says M := fun vs σ v σ' => ∀ o, vs = [.obj o] → There σ o → ∃ l, v = .list l ∧ (M.elems σ' l).Perm ((M.propKeys σ o).map Key.val) ∧ M.contents σ' o = M.contents σ o

/-- The same of the [[GetOwnProperty]] of String objects. -/
def tellsString (P : Machine.Program) : Says M := fun vs σ v σ' => ∀ o (k : Key M.toSorts), vs = [.obj o, k.val] → IsString P σ o → tellsOwn P σ o k v σ'

/-- IsCompatiblePropertyDescriptor (§10.1.6.2): ValidateAndApplyPropertyDescriptor without an object. -/
def fits (P : Machine.Program) : Says M := fun vs σ v _ => (∃ t, v = .bool t) ∧ ∀ e d c, vs = [e, .record d, c] → v = .bool true → (c = .undefined → e ≠ .bool false) ∧ ∀ c', c = .record c' → AsksNoMore P σ .undefined d c'

/-- When the [[DefineOwnProperty]] of a String object returns *true*, nothing was asked for that is not allowed. -/
def definesString (P : Machine.Program) : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) d, vs = [.obj o, k.val, .record d] → IsObject σ o → IsPlain P σ o → IsString P σ o →
  (∃ t, v = .bool t) ∧ (v = .bool true → allowed P σ o k d)

/-- What is known of a text as a Number, where the program reads these in a way that is settled: the operation gets this text, and changes nothing that is in the store. -/
def ofText (P : Machine.Program) (rest : List (Value M)) (Q : M.Str → Value M → M.Store → Prop) : Says M := fun vs σ v σ' => ReadsNumbers P → ∀ t : M.Str, vs = .str t :: rest → Q t v σ' ∧ Keeps σ σ'

/-- What ParseText gives for a |StringNumericLiteral|: the tree of this text, or a List of errors. -/
def parsesNumber (P : Machine.Program) (t : M.Str) (v : Value M) (σ' : M.Store) : Prop := match parsedNumber P t with
  | .ok root => ∃ u, v = .node u root ∧ There σ' u ∧ M.field σ' u n%"Text" = .text (sourceOf t)
  | .error (.syntaxError _) => ∃ r, v = .list r
  | .error _ => False

/-- ToString gives for a Number what Number::toString does. -/
def writesNumber' (P : Machine.Program) : Says M := fun vs σ v σ' => ReadsNumbers P → ∀ x, vs = [.num x] → Writes P (.num x) v ∧ Keeps σ σ'

/-- The unit of a String at the index that a key is. -/
def tellsUnit (P : Machine.Program) : Says M := fun vs σ v σ' => ReadsNumbers P → ReadsIndices M P → ∀ o (k : Key M.toSorts) s, vs = [.obj o, k.val] → M.field σ o n%"StringData" = .str s →
  M.strLength s ≤ 4294967295 → Keeps σ σ' ∧ Tells σ' (unitOf s k) v

/-- ToIntegerOrInfinity (§7.1.5) of an array index. -/
def integerOfIndex (P : Machine.Program) : Says M := fun vs σ v σ' => ReadsNumbers P → ReadsIndices M P → ∀ (t : M.Str) i, vs = [.str t] → Prim.arrayIndex? t = some i → v = Prim.nat i ∧ Keeps σ σ'

/-- ToNumber (§7.1.4) of a Number is that, and of a String what it reads as. -/
def numbers (P : Machine.Program) : Says M := fun vs σ v σ' => (∀ x, vs = [.num x] → v = .num x ∧ σ' = σ) ∧ ofText P [] (fun t v _ => Reads P t v) vs σ v σ'

/-- ToUint32 (§7.1.7) of a Number is one that isn't *-0*, and neither a Number nor a String runs a program. -/
def uint32 (P : Machine.Program) : Says M := fun vs σ v σ' => (∀ x, vs = [.num x] → 64 ≤ M.limits.bigIntBits → (∃ u, v = .num u ∧ M.numIs u M.numNegZero = false) ∧ Keeps σ σ') ∧
  (ReadsNumbers P → ∀ t : M.Str, vs = [.str t] → Keeps σ σ')

/-- When the [[DefineOwnProperty]] of an array returns *true*, nothing was asked for that is not permitted. Its own properties are those in the store. -/
def definesArray (P : Machine.Program) : Says M := fun vs σ v _ => ReadsNumbers P → 64 ≤ M.limits.bigIntBits → ∀ o (k : Key M.toSorts) d, vs = [.obj o, k.val, .record d] → IsObject σ o → IsPlain P σ o →
  M.field σ o n%"GetOwnProperty" = .absent → M.field σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]" → (∃ t, v = .bool t) ∧ (v = .bool true → permitted P σ o k d)

/-- The same of ArraySetLength (§10.4.2.4), for the `length`. -/
def definesLength (P : Machine.Program) : Says M := fun vs σ v _ => 64 ≤ M.limits.bigIntBits → ∀ o d, vs = [.obj o, .record d] → IsObject σ o → IsPlain P σ o →
  M.field σ o n%"GetOwnProperty" = .absent → M.field σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]" → (∃ t, v = .bool t) ∧ (v = .bool true → permitted P σ o lengthKey d)

/-- The keys of a String object, each once, in a List: of each own property one. -/
def listsString (P : Machine.Program) : Says M := fun vs σ v σ' => ∀ o, vs = [.obj o] → IsString P σ o → (∀ k, indexOf σ o k ≠ none → M.prop σ o k = none) → (M.propKeys σ o).Nodup →
  ∃ (l : Ref) (ks : List (Key M.toSorts)), v = .list l ∧ M.elems σ' l = ks.map Key.val ∧ ks.Nodup ∧ ∀ k, k ∈ ks ↔ own P σ o k ≠ none

/-- What is known of the algorithms, by their names. -/
def posts (P : Machine.Program) : List (AlgId × Says M) := [
  (n%"IsAccessorDescriptor", asks isAccessor),
  (n%"IsDataDescriptor", asks isData),
  (n%"IsGenericDescriptor", asks fun σ d => ¬isAccessor σ d ∧ ¬isData σ d),
  (n%"OrdinaryIsExtensible", fun vs σ v σ' => σ' = σ ∧ ∀ o b, vs = [.obj o] → M.field σ o n%"Extensible" = .bool b → v = .bool b),
  (n%"ordinary object.[[IsExtensible]]", normally fun vs σ v σ' => σ' = σ ∧ ∀ o b, vs = [.obj o] → M.field σ o n%"Extensible" = .bool b → v = .bool b),
  (n%"IsExtensible", normally fun vs σ v σ' => ∀ o, vs = [.obj o] → M.field σ o n%"IsExtensible" = .absent → σ' = σ ∧ ∀ b, M.field σ o n%"Extensible" = .bool b → v = .bool b),
  (n%"OrdinaryGetOwnProperty", ofProperty (tellsOf M.prop)),
  (n%"ordinary object.[[GetOwnProperty]]", normally (ofProperty (tellsOf M.prop))),
  (n%"String exotic object.[[GetOwnProperty]]", normally (tellsString P)),
  (n%"OrdinaryDefineOwnProperty", normally (defines P)),
  (n%"ordinary object.[[DefineOwnProperty]]", normally (defines P)),
  (n%"OrdinaryDelete", normally (deletes P)),
  (n%"ordinary object.[[Delete]]", normally (deletes P)),
  (n%"OrdinarySetPrototypeOf", setsPrototype),
  (n%"ordinary object.[[SetPrototypeOf]]", normally setsPrototype),
  (n%"OrdinaryGetPrototypeOf", tellsPrototype),
  (n%"ordinary object.[[GetPrototypeOf]]", normally showsPrototype),
  (n%"SetImmutablePrototype", normally keepsPrototype),
  (n%"immutable prototype exotic object.[[SetPrototypeOf]]", normally keepsPrototype),
  (n%"OrdinaryPreventExtensions", prevents),
  (n%"ordinary object.[[PreventExtensions]]", normally prevents),
  (n%"OrdinaryHasProperty", normally (finds P)),
  (n%"ordinary object.[[HasProperty]]", normally (finds P)),
  (n%"OrdinaryGet", normally (reads P)),
  (n%"ordinary object.[[Get]]", normally (reads P)),
  (n%"OrdinarySetWithOwnDescriptor", normally writesTo),
  (n%"OrdinarySet", normally (writes P)),
  (n%"ordinary object.[[Set]]", normally (writes P)),
  (n%"OrdinaryOwnPropertyKeys", lists),
  (n%"ordinary object.[[OwnPropertyKeys]]", normally lists),
  (n%"StringGetOwnProperty", tellsUnit P),
  (n%"IsCompatiblePropertyDescriptor", fits P),
  (n%"String exotic object.[[DefineOwnProperty]]", normally (definesString P)),
  (n%"String exotic object.[[OwnPropertyKeys]]", normally (listsString P)),
  (n%"ToIntegerOrInfinity", normally (integerOfIndex P)),
  (n%"ValidateAndApplyPropertyDescriptor", validates P),
  (n%"ParseText", ofText P [.enum n%"StringNumericLiteral"] (parsesNumber P)),
  (n%"StringToNumber", ofText P [] fun t v _ => Reads P t v),
  (n%"ToNumber", normally (numbers P)),
  (n%"ToUint32", normally (uint32 P)),
  (n%"ArraySetLength", normally (definesLength P)),
  (n%"Array exotic object.[[DefineOwnProperty]]", normally (definesArray P)),
  (n%"ToString", normally (writesNumber' P)),
  (n%"CanonicalNumericIndexString", ofText P [] fun t v _ => Canonical P t v)]

/-- What an algorithm is known to return, when it is one of them. -/
def says (P : Machine.Program) (g : AlgId) : Says M := (find? g (posts P)).getD fun _ _ _ _ => True

/-- What is known of a call, by the locals that it began with. -/
def Knows (P : Machine.Program) (Q : Says M) (g : AlgId) (L : Locals M) (σ : M.Store) (v : Value M) (σ' : M.Store) : Prop :=
  ∀ q ws, P.def? g = some (.proc q) → ws.length = q.params.length → L = initialLocals ws q.size → Q ws σ v σ'

/-- What an activation leaves that is a part of its caller, and what the operation on descriptors leaves. -/
def leavesFor (P : Machine.Program) (g : AlgId) (σ : M.Store) (v : Value M) (σ' : M.Store) : Prop :=
  (g = n%"MakeBasicObject" → Stays P σ σ' ∧ Calm σ σ' ∧ Known.new.Holds σ σ' v) ∧ (g = n%"ToPropertyDescriptor" → Known.completion.Holds σ' σ' v)

/-- What ValidateAndApplyPropertyDescriptor asks of its callers when it is to define a property of an object (§10.1.6.3): what it gets as the property that is there is that, and it is told whether
the object can be extended. Of an object with internal methods of its own, which says itself what its properties are, nothing is asked. -/
def AsksRight (P : Machine.Program) (σ : M.Store) (vs : List (Value M)) : Prop := ∀ o (k : Key M.toSorts) e d c, vs = [.obj o, k.val, e, d, c] → IsObject σ o → IsPlain P σ o → e = M.field σ o n%"Extensible" ∧ Tells σ (own P σ o k) c

/-- What an algorithm asks of its callers. -/
def needs (P : Machine.Program) (g : AlgId) (L : Locals M) (σ : M.Store) : Prop :=
  (g = n%"ValidateAndApplyPropertyDescriptor" → ∀ ws : List (Value M), L = initialLocals ws 13 → ws.length = 5 → AsksRight P σ ws) ∧
    (g = n%"CompletePropertyDescriptor" → Known.record.Holds σ σ (local? L 0))

/-- What the proof of the invariants knows of the algorithms of a program. -/
def specs (P : Machine.Program) : Specs M where
  pre g L σ := Begins P g L ∧ needs P g L σ
  post g L σ v σ' := Knows P (says P g) g L σ v σ' ∧ leavesFor P g σ v σ'
  later := Stays P
  refl := .refl
  trans := .trans
  grows := .of_grows
  suspends σ r fs := setSuspended_stays σ r fs
  quick g := g = n%"MakeBasicObject"

/-- A program has the steps of ES2026 for what is looked at step by step, without shortcuts. -/
structure HasKeeping (P : Machine.Program) : Prop where
  steps : ∀ a ∈ writing ++ keeping, P.def? a = (Es2026.def? a).map Def.plain
  objects : P.objects.find? n%"ordinary object" = Es2026.objects.find? n%"ordinary object"

theorem HasKeeping.fetch {P : Machine.Program} (has : HasKeeping P) {a : AlgId} (ha : a ∈ writing ++ keeping) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

theorem specs_fit (P : Machine.Program) (_ : ∀ q, P.def? n%"ValidateAndApplyPropertyDescriptor" = some (.proc q) → q.size = 13 ∧ q.params.length = 5) : Fits P (specs (M := M) P) where
  later _ _ := .rfl
  quick _ := .rfl
  free g L σ h₁ h₂ hb := ⟨hb, fun e => absurd e h₁, fun e => absurd e h₂⟩
  validates L σ hb h := by
    refine ⟨hb, fun _ ws hL hl => ?_, fun e => absurd e (by decide)⟩
    intro o k e d c hws
    subst hws
    rw [hL] at h; cases h
  completes L σ hb := ⟨fun h => h.2.2 rfl, fun h => ⟨hb, fun e => absurd e (by decide), fun _ => h⟩⟩
  makes L σ v σ' _ h := h.2.1 rfl
  describes L σ v σ' _ h := h.2.2 rfl

end EcmaEngine.Invariants
