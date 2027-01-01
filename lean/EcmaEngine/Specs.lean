import EcmaEngine.KernelProgram
import EcmaEngine.Reading

/-!
# What is known of the algorithms that the invariants rest on

`specs` has what two operations ask of their callers, and what some algorithms return, in the words of the store: of descriptors, of the essential internal methods of ordinary objects, and of the
operations under them. Everything else returns whatever it returns.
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

/-- A value for an own property of an object: a description of it, or *undefined* when there is none. -/
def Tells (σ : M.Store) (o : Ref) (k : Key M.toSorts) (v : Value M) : Prop :=
  (M.prop σ o k = none ∧ v = .undefined) ∨ ∃ p c, M.prop σ o k = some p ∧ v = .record c ∧ Describes σ c p

/-! ## What is known -/

/-- What holds of an algorithm when it returns: its arguments, the store in which it began, the value and the store. -/
abbrev Says (M : Model) : Type := List (Value M) → M.Store → Value M → M.Store → Prop

/-- Of a Completion Record only what a normal one has is said. -/
def normally (Q : List (Value M) → M.Store → Value M → M.Store → Prop) : Says M := fun vs σ v σ' => ∀ w x, v = .completion n%"normal" w x → Q vs σ w σ'

/-- What is known of a descriptor by the operations that ask for its fields: they make nothing. -/
def asks (Q : M.Store → Ref → Prop) : Says M := fun vs σ v σ' => σ' = σ ∧ ∀ d, vs = [.record d] → (v = .bool true ∧ Q σ d) ∨ (v = .bool false ∧ ¬Q σ d)

/-- The same for an object and a key. -/
def ofProperty (Q : M.Store → Ref → Key M.toSorts → Value M → M.Store → Prop) : Says M := fun vs σ v σ' => ∀ o k, vs = [.obj o, k.val] → Q σ o k v σ'

/-- The own property of an object, in a description that is new. -/
def tellsOwn (σ : M.Store) (o : Ref) (k : Key M.toSorts) (v : Value M) (σ' : M.Store) : Prop := Grows σ σ' ∧ Tells σ' o k v ∧ (M.prop σ o k = none → σ' = σ)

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
def allowed (σ : M.Store) (o : Ref) (k : Key M.toSorts) (d : Ref) : Prop := (IsClosed σ o → M.prop σ o k ≠ none) ∧ ∀ p, M.prop σ o k = some p → isFixed p = true → Obeys σ d p

/-- When [[DefineOwnProperty]] of a plain object returns *true*, nothing was asked for that is not allowed. -/
def defines : Says M := fun vs σ v _ => (∃ t, v = .bool t) ∧ ∀ o (k : Key M.toSorts) d, vs = [.obj o, k.val, .record d] → IsObject σ o → IsPlain σ o → v = .bool true → allowed σ o k d

/-- When [[Delete]] of a plain object returns *true*, it had no such property that is not configurable. -/
def deletes : Says M := fun vs σ v _ => (∃ t, v = .bool t) ∧ ∀ o (k : Key M.toSorts) p, vs = [.obj o, k.val] → IsObject σ o → IsPlain σ o → v = .bool true → M.prop σ o k = some p → isFixed p = false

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
def finds : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) p, vs = [.obj o, k.val] → M.field σ o n%"GetOwnProperty" = .absent → M.prop σ o k = some p → v = .bool true

/-- What [[Get]] returns for a property of the object: its value, and *undefined* where it has no getter. What a getter returns is its own business. -/
def gets (v : Value M) : Property M.toSorts → Prop
  | .data w _ _ _ => v = w.val
  | .accessor g _ _ _ => g.val = .undefined → v = .undefined

def reads : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) r p, vs = [.obj o, k.val, r] → M.field σ o n%"GetOwnProperty" = .absent → M.prop σ o k = some p → gets v p

/-- What [[Set]] returns for a property of the object that can't be written, or that has no setter. -/
def refuses (v : Value M) : Property M.toSorts → Prop
  | .data _ w _ _ => w = false → v = .bool false
  | .accessor _ s _ _ => s.val = .undefined → v = .bool false

def writes : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) w r p, vs = [.obj o, k.val, w, r] → M.field σ o n%"GetOwnProperty" = .absent → M.prop σ o k = some p → refuses v p

/-- The same of the operation that gets a description of the property. -/
def writesTo : Says M := fun vs σ v _ => ∀ o (k : Key M.toSorts) w r d p, vs = [o, k.val, w, r, .record d] → Describes σ d p → refuses v p

/-- The keys of an object, in a List that is new. -/
def lists : Says M := fun vs σ v σ' => ∀ o, vs = [.obj o] → There σ o → ∃ l, v = .list l ∧ (M.elems σ' l).Perm ((M.propKeys σ o).map Key.val) ∧ M.contents σ' o = M.contents σ o

/-- What is known of the algorithms, by their names. -/
def posts : List (AlgId × Says M) := [
  (n%"IsAccessorDescriptor", asks isAccessor),
  (n%"IsDataDescriptor", asks isData),
  (n%"IsGenericDescriptor", asks fun σ d => ¬isAccessor σ d ∧ ¬isData σ d),
  (n%"OrdinaryIsExtensible", fun vs σ v σ' => σ' = σ ∧ ∀ o b, vs = [.obj o] → M.field σ o n%"Extensible" = .bool b → v = .bool b),
  (n%"ordinary object.[[IsExtensible]]", normally fun vs σ v σ' => σ' = σ ∧ ∀ o b, vs = [.obj o] → M.field σ o n%"Extensible" = .bool b → v = .bool b),
  (n%"IsExtensible", normally fun vs σ v σ' => ∀ o, vs = [.obj o] → M.field σ o n%"IsExtensible" = .absent → σ' = σ ∧ ∀ b, M.field σ o n%"Extensible" = .bool b → v = .bool b),
  (n%"OrdinaryGetOwnProperty", ofProperty tellsOwn),
  (n%"ordinary object.[[GetOwnProperty]]", normally (ofProperty tellsOwn)),
  (n%"OrdinaryDefineOwnProperty", normally defines),
  (n%"ordinary object.[[DefineOwnProperty]]", normally defines),
  (n%"OrdinaryDelete", normally deletes),
  (n%"ordinary object.[[Delete]]", normally deletes),
  (n%"OrdinarySetPrototypeOf", setsPrototype),
  (n%"ordinary object.[[SetPrototypeOf]]", normally setsPrototype),
  (n%"OrdinaryGetPrototypeOf", tellsPrototype),
  (n%"ordinary object.[[GetPrototypeOf]]", normally showsPrototype),
  (n%"SetImmutablePrototype", normally keepsPrototype),
  (n%"immutable prototype exotic object.[[SetPrototypeOf]]", normally keepsPrototype),
  (n%"OrdinaryPreventExtensions", prevents),
  (n%"ordinary object.[[PreventExtensions]]", normally prevents),
  (n%"OrdinaryHasProperty", normally finds),
  (n%"ordinary object.[[HasProperty]]", normally finds),
  (n%"OrdinaryGet", normally reads),
  (n%"ordinary object.[[Get]]", normally reads),
  (n%"OrdinarySetWithOwnDescriptor", normally writesTo),
  (n%"OrdinarySet", normally writes),
  (n%"ordinary object.[[Set]]", normally writes),
  (n%"OrdinaryOwnPropertyKeys", lists),
  (n%"ordinary object.[[OwnPropertyKeys]]", normally lists),
  (n%"ValidateAndApplyPropertyDescriptor", fun vs σ v _ => (∃ t, v = .bool t) ∧ ∀ o (k : Key M.toSorts) e d c, vs = [.obj o, k.val, e, .record d, c] → IsObject σ o → IsPlain σ o → v = .bool true → allowed σ o k d)]

/-- What an algorithm is known to return, when it is one of them. -/
def says (g : AlgId) : Says M := (find? g posts).getD fun _ _ _ _ => True

/-- What is known of a call, by the locals that it began with. -/
def Knows (P : Machine.Program) (Q : Says M) (g : AlgId) (L : Locals M) (σ : M.Store) (v : Value M) (σ' : M.Store) : Prop :=
  ∀ q ws, P.def? g = some (.proc q) → ws.length = q.params.length → L = initialLocals ws q.size → Q ws σ v σ'

/-- What an activation leaves that is a part of its caller, and what the operation on descriptors leaves. -/
def leavesFor (g : AlgId) (σ : M.Store) (v : Value M) (σ' : M.Store) : Prop :=
  (g = n%"MakeBasicObject" → Stays σ σ' ∧ Calm σ σ' ∧ Known.new.Holds σ σ' v) ∧ (g = n%"ToPropertyDescriptor" → Known.completion.Holds σ' σ' v)

/-- What ValidateAndApplyPropertyDescriptor asks of its callers when it is to define a property of an object (§10.1.6.3): what it gets as the property that is there is that, and it is told whether
the object can be extended. Of an object with internal methods of its own, which says itself what its properties are, nothing is asked. -/
def AsksRight (σ : M.Store) (vs : List (Value M)) : Prop := ∀ o (k : Key M.toSorts) e d c, vs = [.obj o, k.val, e, d, c] → IsObject σ o → IsPlain σ o → e = M.field σ o n%"Extensible" ∧ Tells σ o k c

/-- What an algorithm asks of its callers. -/
def needs (g : AlgId) (L : Locals M) (σ : M.Store) : Prop :=
  (g = n%"ValidateAndApplyPropertyDescriptor" → ∀ ws : List (Value M), L = initialLocals ws 13 → ws.length = 5 → AsksRight σ ws) ∧
    (g = n%"CompletePropertyDescriptor" → Known.record.Holds σ σ (local? L 0))

/-- What the proof of the invariants knows of the algorithms of a program. -/
def specs (P : Machine.Program) : Specs M where
  pre g L σ := Begins P g L ∧ needs g L σ
  post g L σ v σ' := Knows P (says g) g L σ v σ' ∧ leavesFor g σ v σ'
  later := Stays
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
