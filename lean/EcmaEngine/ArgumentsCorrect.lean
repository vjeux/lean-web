import EcmaEngine.PropertyCorrect

/-!
# The arguments object of a function

CreateMappedArgumentsObject (§10.4.4.7) makes an object with a property for each argument, one with a getter and a setter for each parameter that got one, and the functions for these. Here its
steps are run, as ES2026 has them: they make the objects that `Ecma.Machine.mappedOf` has, with the same in them, in another order and with much beside them that nobody has afterwards.
-/

namespace EcmaEngine.ShortcutCorrect.Arguments

open Ecma Ecma.Machine KernelTest
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record evalAll_two evalAll_cons eval_var test_is test_not test_and evalArgs_one)
open Properties
open EcmaEngine.ListCorrect (MakesList)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ₁ σ₂ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop}

/-! ## The program -/

/-- The alternatives of the grammar that parameters which are names alone are made of. -/
def parameters : List Name := [n%"FormalParameters.1", n%"FormalParameters.3", n%"FormalParameters.4", n%"FormalParameterList.1", n%"FormalParameterList.2", n%"FormalParameter.1", n%"BindingElement.1",
  n%"SingleNameBinding.1", n%"BindingIdentifier.1"]

/-- A program has the steps of ES2026 that make an arguments object. -/
structure HasArguments (P : Machine.Program) : Prop where
  steps : ∀ a ∈ mapping, P.def? a = (Es2026.def? a).map Def.plain
  rules : ∀ alt ∈ parameters, rulesAt P n%"BoundNames" alt = rulesAt Es2026 n%"BoundNames" alt
  slots : P.slots.find? n%"built-in function object" = Es2026.slots.find? n%"built-in function object"
  properties : HasProperties P

theorem HasArguments.fetch (has : HasArguments P) {a : AlgId} (ha : a ∈ mapping) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-! ## An object with the ordinary internal methods gets a property that it doesn't have (§10.1.6) -/

/-- A new Property Descriptor, by its fields. -/
theorem descriptor_new (σ : M.Store) (fs : List (Name × Value M)) (f : Name) (h : (fs.map (·.1)).Nodup) :
    M.field (M.alloc σ n%"Property Descriptor" fs).2 (M.alloc σ n%"Property Descriptor" fs).1 f = (find? f fs).getD .absent := M.laws.field_alloc σ _ f fs h

section
variable (has : HasArguments P)
include has

/-- DefinePropertyOrThrow (§7.3.8), when [[DefineOwnProperty]] defines the property. -/
theorem define_or_throw {o : Ref} {k : Key M.toSorts} {d : Ref} {a : AlgId} {Q : M.Store → Prop} (hm : ∀ E : Env M, E.prog = P → internalMethodOf E σ o n%"DefineOwnProperty" = .alg a)
    (h : EndsIn P H cx ag σ a [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ Q σ') (hn : isOnlyNamed a = false := by decide) :
    EndsIn P H cx ag σ n%"DefinePropertyOrThrow" [.obj o, k.val, .record d] fun x σ' => x = .normal (.enum n%"unused") ∧ Q σ' := by
  have at_ := has.fetch (a := n%"DefinePropertyOrThrow") (by decide)
  refine ⟨_, has.steps n%"DefinePropertyOrThrow" (by decide), rfl, rfl, .internal (at_ 0) (vs := [k.val, .record d]) (fun E _ => rfl) rfl hm h (fun x σ₁ ⟨e, q⟩ => ?_) hn⟩
  subst e
  exact .unwrap (at_ 1) rfl (.no (at_ 2) (fun E _ => rfl) (.ret (at_ 4) (fun E _ => rfl) ⟨rfl, q⟩))

/-- [[DefineOwnProperty]] of an object with the ordinary internal methods (§10.1.6), for a new data property. -/
theorem defines_data {o : Ref} {k : Key M.toSorts} {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool} (plain : IsPlain σ o true) (new : M.prop σ o k = none) (hd : IsFull σ d v w e c) :
    EndsIn P H cx ag σ n%"ordinary object.[[DefineOwnProperty]]" [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ Keeps (M.setProp σ o k (.data v w e c)) σ' := by
  have at_ := has.properties.fetch (a := n%"ordinary object.[[DefineOwnProperty]]") (by decide)
  refine ⟨_, has.properties.steps n%"ordinary object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o, k.val, .record d]) (fun E _ => rfl)
    (defined has.properties plain (.new rfl new hd)) fun x σ₁ ⟨e, q⟩ => ?_⟩
  subst e
  exact .unwrap (at_ 1) rfl (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, q⟩)

/-- One Property Descriptor that says all of an accessor property. -/
structure _root_.EcmaEngine.ShortcutCorrect.Arguments.IsAccessor (σ : M.Store) (d : Ref) (g s : LanguageValue M.toSorts) (e c : Bool) : Prop where
  kind : M.kind σ d = some n%"Property Descriptor"
  get : M.field σ d n%"Get" = g.val
  set : M.field σ d n%"Set" = s.val
  enumerable : M.field σ d n%"Enumerable" = .bool e
  configurable : M.field σ d n%"Configurable" = .bool c

theorem is_accessor {d : Ref} {g s : LanguageValue M.toSorts} {e c : Bool} (h : IsAccessor σ d g s e c) : EndsIn P H cx ag σ n%"IsAccessorDescriptor" [.record d] fun w σ' => w = .bool true ∧ σ' = σ := by
  have at_ := has.properties.fetch (a := n%"IsAccessorDescriptor") (by decide)
  exact ⟨_, has.properties.steps n%"IsAccessorDescriptor" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => test_has rfl h.get (value_there g)) (.ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩

/-- ValidateAndApplyPropertyDescriptor (§10.1.6.3) for a new accessor property. -/
theorem applied_accessor {o : Ref} {k : Key M.toSorts} {d : Ref} {g s : LanguageValue M.toSorts} {e c : Bool} (hd : IsAccessor σ d g s e c) :
    EndsIn P H cx ag σ n%"ValidateAndApplyPropertyDescriptor" [.obj o, k.val, .bool true, .record d, .undefined] fun x σ' => x = .bool true ∧ σ' = M.setProp σ o k (.accessor g s e c) := by
  have at_ := has.properties.fetch (a := n%"ValidateAndApplyPropertyDescriptor") (by decide)
  refine ⟨_, has.properties.steps n%"ValidateAndApplyPropertyDescriptor" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_isA (eval_var rfl (key_there k)) (by cases k <;> rfl)) ?_⟩
  refine .yes (at_ 1) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.gives (at_ 6) (vs := [.record d]) (fun E _ => rfl) (is_accessor has hd) fun x σ₁ ⟨e', k'⟩ => ?_)))
  subst e'; subst k'
  refine .yes (at_ 7) (fun E _ => rfl) (.act (at_ 8) (vs := [k.val, .obj o, .record d]) (fun E _ => rfl) (fun E _ => ?_) (.jump (at_ 9) (.ret (at_ 11) (fun E _ => rfl) ⟨rfl, rfl⟩)))
  show (match k.val.key?, Act.fieldOr σ₁ d n%"Get" .undefined, Act.fieldOr σ₁ d n%"Set" .undefined with
    | some k, some g, some s => Acted.ok (M.setProp σ₁ o k (.accessor g s (Act.flag σ₁ d n%"Enumerable") (Act.flag σ₁ d n%"Configurable"))) cx | some _, _, _ => _ | none, _, _ => _) = _
  rw [key_key, fieldOr_is hd.get, fieldOr_is hd.set]
  unfold Act.flag
  rw [hd.enumerable, hd.configurable]

/-- [[DefineOwnProperty]] of an object with the ordinary internal methods, for a new accessor property. -/
theorem defines_accessor {o : Ref} {k : Key M.toSorts} {d : Ref} {g s : LanguageValue M.toSorts} {e c : Bool} (plain : IsPlain σ o true) (new : M.prop σ o k = none) (hd : IsAccessor σ d g s e c) :
    EndsIn P H cx ag σ n%"ordinary object.[[DefineOwnProperty]]" [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ σ' = M.setProp σ o k (.accessor g s e c) := by
  have at_ := has.properties.fetch (a := n%"ordinary object.[[DefineOwnProperty]]") (by decide)
  have at₁ := has.properties.fetch (a := n%"OrdinaryDefineOwnProperty") (by decide)
  have inner : EndsIn P H cx ag σ n%"OrdinaryDefineOwnProperty" [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ σ' = M.setProp σ o k (.accessor g s e c) := by
    refine ⟨_, has.properties.steps n%"OrdinaryDefineOwnProperty" (by decide), rfl, rfl, .internal (at₁ 0) (vs := [k.val]) (fun E _ => rfl) rfl (ordinary_method has.properties plain.get rfl)
      (own_nothing has.properties new) fun x σ₁ ⟨e', k'⟩ => ?_⟩
    subst e'; subst k'
    refine .unwrap (at₁ 1) rfl (.gives (at₁ 2) (vs := [.obj o]) (fun E _ => rfl) (is_extensible has.properties plain) fun x σ₁ ⟨e', k'⟩ => ?_)
    subst e'; subst k'
    refine .unwrap (at₁ 3) rfl (.gives (at₁ 4) (vs := [.obj o, k.val, .bool true, .record d, .undefined]) (fun E _ => rfl) (applied_accessor has hd) fun x σ₁ ⟨e', k'⟩ => ?_)
    subst e'; subst k'
    exact .ret (at₁ 5) (fun E _ => rfl) ⟨rfl, rfl⟩
  refine ⟨_, has.properties.steps n%"ordinary object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o, k.val, .record d]) (fun E _ => rfl) inner fun x σ₁ ⟨e', q⟩ => ?_⟩
  subst e'
  exact .unwrap (at_ 1) rfl (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, q⟩)

/-! ## The arguments object gets a property (§10.4.4.2) -/

/-- HasOwnProperty (§7.3.13) of an ordinary object without the property. -/
theorem has_not {o : Ref} {k : Key M.toSorts} (get : hasOrdinary σ o n%"GetOwnProperty" = true) (new : M.prop σ o k = none) :
    EndsIn P H cx ag σ n%"HasOwnProperty" [.obj o, k.val] fun x σ' => x = .normal (.bool false) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"HasOwnProperty") (by decide)
  refine ⟨_, has.steps n%"HasOwnProperty" (by decide), rfl, rfl, .internal (at_ 0) (vs := [k.val]) (fun E _ => rfl) rfl (ordinary_method has.properties get rfl) (own_nothing has.properties new)
    fun x σ₁ ⟨e, k'⟩ => ?_⟩
  subst e; subst k'
  exact .unwrap (at_ 1) rfl (.yes (at_ 2) (fun E _ => rfl) (.ret (at_ 3) (fun E _ => rfl) ⟨rfl, rfl⟩))

/-- An object with the internal methods of an arguments object, and its [[ParameterMap]]. -/
structure _root_.EcmaEngine.ShortcutCorrect.Arguments.IsArguments (σ : M.Store) (o map : Ref) : Prop where
  kind : M.kind σ o ≠ none
  get : M.field σ o n%"GetOwnProperty" = .alg n%"arguments exotic object.[[GetOwnProperty]]"
  defines : M.field σ o n%"DefineOwnProperty" = .alg n%"arguments exotic object.[[DefineOwnProperty]]"
  asks : hasOrdinary σ o n%"IsExtensible" = true
  extensible : M.field σ o n%"Extensible" = .bool true
  map : M.field σ o n%"ParameterMap" = .obj map

/-- [[GetOwnProperty]] of it (§10.4.4.1), when it has no such property. -/
theorem arguments_nothing {o : Ref} {k : Key M.toSorts} (new : M.prop σ o k = none) :
    EndsIn P H cx ag σ n%"arguments exotic object.[[GetOwnProperty]]" [.obj o, k.val] fun x σ' => x = .normal .undefined ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"arguments exotic object.[[GetOwnProperty]]") (by decide)
  refine ⟨_, has.steps n%"arguments exotic object.[[GetOwnProperty]]" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o, k.val]) (fun E _ => rfl) (get_nothing has.properties new) fun x σ₁ ⟨e, k'⟩ => ?_⟩
  subst e; subst k'
  exact .yes (at_ 1) (fun E _ => rfl) (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, rfl⟩)

/-- [[DefineOwnProperty]] of it for a new data property that isn't in the map. -/
theorem arguments_defines {o map : Ref} {k : Key M.toSorts} {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool} (is : IsArguments σ o map) (new : M.prop σ o k = none)
    (get : hasOrdinary σ map n%"GetOwnProperty" = true) (free : M.prop σ map k = none) (hd : IsFull σ d v w e c) :
    EndsIn P H cx ag σ n%"arguments exotic object.[[DefineOwnProperty]]" [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ σ' = M.setProp σ o k (.data v w e c) := by
  have at_ := has.fetch (a := n%"arguments exotic object.[[DefineOwnProperty]]") (by decide)
  have at₁ := has.properties.fetch (a := n%"OrdinaryDefineOwnProperty") (by decide)
  have method (E : Env M) (_ : E.prog = P) : internalMethodOf E σ o n%"GetOwnProperty" = .alg n%"arguments exotic object.[[GetOwnProperty]]" := by unfold internalMethodOf; rw [is.get]
  have extensible : EndsIn P H cx ag σ n%"IsExtensible" [.obj o] fun v σ' => v = .normal (.bool true) ∧ σ' = σ := by
    have at₂ := has.properties.fetch (a := n%"IsExtensible") (by decide)
    have at₃ := has.properties.fetch (a := n%"ordinary object.[[IsExtensible]]") (by decide)
    have at₄ := has.properties.fetch (a := n%"OrdinaryIsExtensible") (by decide)
    have slot : EndsIn P H cx ag σ n%"OrdinaryIsExtensible" [.obj o] fun v σ' => v = .bool true ∧ σ' = σ :=
      ⟨_, has.properties.steps n%"OrdinaryIsExtensible" (by decide), rfl, rfl, .ret (at₄ 0) (fun E _ => eval_slot rfl is.extensible nofun) ⟨rfl, rfl⟩⟩
    have ordinary : EndsIn P H cx ag σ n%"ordinary object.[[IsExtensible]]" [.obj o] fun v σ' => v = .normal (.bool true) ∧ σ' = σ := by
      refine ⟨_, has.properties.steps n%"ordinary object.[[IsExtensible]]" (by decide), rfl, rfl, .gives (at₃ 0) (vs := [.obj o]) (fun E _ => rfl) slot fun x σ₁ ⟨e, k'⟩ => ?_⟩
      subst e; subst k'
      exact .ret (at₃ 1) (fun E _ => rfl) ⟨rfl, rfl⟩
    refine ⟨_, has.properties.steps n%"IsExtensible" (by decide), rfl, rfl, .internal (at₂ 0) (fun E _ => rfl) rfl (ordinary_method has.properties is.asks rfl) ordinary fun v σ₁ ⟨e, k'⟩ => ?_⟩
    subst e; subst k'
    exact .unwrap (at₂ 1) rfl (.ret (at₂ 2) (fun E _ => rfl) ⟨rfl, rfl⟩)
  have inner : EndsIn P H cx ag σ n%"OrdinaryDefineOwnProperty" [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ σ' = M.setProp σ o k (.data v w e c) := by
    refine ⟨_, has.properties.steps n%"OrdinaryDefineOwnProperty" (by decide), rfl, rfl, .internal (at₁ 0) (vs := [k.val]) (fun E _ => rfl) rfl method (arguments_nothing has new) fun x σ₁ ⟨e', k'⟩ => ?_⟩
    subst e'; subst k'
    refine .unwrap (at₁ 1) rfl (.gives (at₁ 2) (vs := [.obj o]) (fun E _ => rfl) extensible fun x σ₁ ⟨e', k'⟩ => ?_)
    subst e'; subst k'
    refine .unwrap (at₁ 3) rfl (.gives (at₁ 4) (vs := [.obj o, k.val, .bool true, .record d, .undefined]) (fun E _ => rfl) (applied_new has.properties hd) fun x σ₁ ⟨e', k'⟩ => ?_)
    subst e'; subst k'
    exact .ret (at₁ 5) (fun E _ => rfl) ⟨rfl, rfl⟩
  refine ⟨_, has.steps n%"arguments exotic object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .eval (at_ 0) (v := .obj map) (fun E _ => eval_slot rfl is.map nofun)
    (.gives (at_ 1) (vs := [.obj map, k.val]) (fun E _ => rfl) (has_not has get free) fun x σ₁ ⟨e', k'⟩ => ?_)⟩
  subst e'; subst k'
  refine .must (at_ 2) rfl (.eval (at_ 3) (v := .record d) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.eval (at_ 11) (v := .bool false) (fun E _ => rfl) (.no (at_ 12) (fun E _ => rfl)
    (.gives (at_ 18) (vs := [.obj o, k.val, .record d]) (fun E _ => rfl) inner fun x σ₁ ⟨e', k'⟩ => ?_)))))
  subst e'; subst k'
  exact .must (at_ 19) rfl (.no (at_ 20) (fun E _ => rfl) (.no (at_ 22) (fun E _ => rfl) (.ret (at_ 34) (fun E _ => rfl) ⟨rfl, rfl⟩)))

end

/-! ## New objects (§7.3.1, §10.1.12) -/

theorem kind_objectOf {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : M.contents σ o = objectOf fs ps) : M.kind σ o ≠ none := by
  rw [show M.kind σ o = some n%"Object" from congrArg Contents.kind h]; exact nofun

theorem field_objectOf {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : M.contents σ o = objectOf fs ps) (f : Name) :
    M.field σ o f = (find? f fs).getD .absent := by rw [M.laws.fields_eq, show M.fields σ o = fs from congrArg Contents.fields h]

theorem prop_objectOf {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : M.contents σ o = objectOf fs ps) (k : Key M.toSorts) :
    M.prop σ o k = propertyIn ps k := congrFun (congrArg Contents.prop h) k

/-- What is in an object after one of its slots has got a value. -/
theorem changed_slot {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : M.contents σ o = objectOf fs ps) (f : Name) (v : Value M) :
    M.Changed σ (M.setField σ o f v) o (objectOf (setIn f v fs) ps) := fun r => by
  rw [M.laws.setField_eq σ o f v (kind_objectOf h) r, h, show M.fields σ o = fs from congrArg Contents.fields h]; rfl

/-- The same after it has got a property that it didn't have. -/
theorem changed_prop {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} {k : Key M.toSorts} (h : M.contents σ o = objectOf fs ps)
    (new : ∀ q ∈ ps, M.keyIs k q.1 = false) (p : Property M.toSorts) : M.Changed σ (M.setProp σ o k p) o (objectOf fs (ps ++ [(k, p)])) := fun r => by
  by_cases e : r = o
  · rw [ite_eq_left e, e]; exact objectOf_setProp h new p
  · rw [ite_eq_right e, M.laws.setProp_eq σ o k p (kind_objectOf h) r, ite_eq_right e]

/-- The names of slots that a step writes. -/
theorem slots_enum : ∀ (fs : List Name), Prim.slots (M := M) (fs.map .enum) = some (fs.map fun f => (f, (Val.undefined : Value M)))
  | [] => rfl
  | f :: fs => by show (match Prim.slots (M := M) (fs.map .enum) with | some gs => some ((f, (Val.undefined : Value M)) :: gs) | none => none) = _; rw [slots_enum fs]; rfl

theorem present_undefined : ∀ (fs : List Name), present (fs.map fun f => (f, (Val.undefined : Value M))) = fs.map fun f => (f, (Val.undefined : Value M))
  | [] => rfl
  | f :: fs => by show (f, (Val.undefined : Value M)) :: present (fs.map fun f => (f, (Val.undefined : Value M))) = _; rw [present_undefined fs]; rfl

/-- A new List, as something new. -/
theorem _root_.EcmaEngine.ShortcutCorrect.News.makes {τ τ₁ τ₂ : M.Store} {ts : List (Ref × Contents M.toSorts)} {r : Ref} {vs : List (Value M)} (h : News τ τ₁ ts) (hl : ListCorrect.MakesList τ₁ τ₂ r vs) : News τ τ₂ ((r, listOf vs) :: ts) :=
  h.add hl.1 (.list hl) ((hl.2 r).trans (ite_eq_left rfl)) nofun

/-- The slots of a basic object: those that are named, all undefined but [[PrivateElements]] and [[Extensible]]. -/
def basicFields (fs : List Name) (elements : Ref) : List (Name × Value M) :=
  setIn n%"Extensible" (.bool true) (setIn n%"PrivateElements" (.list elements) ((fs ++ [n%"PrivateElements"]).map fun f => (f, .undefined)))

section
variable (has : HasArguments P)
include has

/-- MakeBasicObject (§7.3.1), for slots that have [[Extensible]] among them. -/
theorem basic_object {r : Ref} {fs : List Name} (hr : IsList σ r (fs.map .enum)) (he : isAmong (M := M) (.enum n%"Extensible") ((fs ++ [n%"PrivateElements"]).map .enum) = true)
    (hp : isThere ((find? n%"PrivateElements" ((fs ++ [n%"PrivateElements"]).map fun f => (f, (Val.undefined : Value M)))).getD .absent) = true)
    (hx : ∀ el, isThere ((find? n%"Extensible" (setIn n%"PrivateElements" (Val.list el : Value M) ((fs ++ [n%"PrivateElements"]).map fun f => (f, .undefined)))).getD .absent) = true) :
    EndsIn P H cx ag σ n%"MakeBasicObject" [.list r] fun v σ' => ∃ o el, v = .obj o ∧ News σ σ' [(el, listOf []), (o, objectOf (basicFields fs el) [])] := by
  have at_ := has.fetch (a := n%"MakeBasicObject") (by decide)
  obtain ⟨r₁, σ₁, h₁, l₁⟩ := newList_makes σ [(.enum n%"PrivateElements" : Value M)]
  have k₁ : Keeps σ σ₁ := .list l₁
  obtain ⟨r₂, σ₂, h₂, l₂⟩ := ListCorrect.concatenates ⟨P, [], cx, ag⟩ σ₁ [r, r₁]
  rw [show [r, r₁].flatMap (M.elems σ₁) = M.elems σ₁ r ++ (M.elems σ₁ r₁ ++ []) from rfl, (hr.keeps k₁).2, (IsList.of l₁).2, List.append_nil] at l₂
  have all : fs.map (Val.enum : Name → Value M) ++ [.enum n%"PrivateElements"] = (fs ++ [n%"PrivateElements"]).map .enum := by rw [List.map_append]; rfl
  rw [all] at l₂
  let gs : List (Name × Value M) := (fs ++ [n%"PrivateElements"]).map fun f => (f, .undefined)
  let o := (M.alloc σ₂ n%"Object" gs).1
  let σ₃ := (M.alloc σ₂ n%"Object" gs).2
  have n₁ : News σ σ₃ [(o, objectOf gs [])] := ((News.none σ).aside (k₁.trans (.list l₂))).add (M.laws.alloc_new ..) (Keeps.alloc _ _ _)
    ((alloc_has ..).trans (by rw [show present gs = gs from present_undefined _]; rfl)) nofun
  obtain ⟨el, σ₄, h₄, l₄⟩ := newList_makes σ₃ ([] : List (Value M))
  have n₂ := n₁.makes l₄
  have at₂ : M.contents σ₄ o = objectOf gs [] := (n₂.has _ (.tail _ (.head _))).1
  have n₃ := News.change (as := [(el, listOf [])]) (bs := []) n₂ (changed_slot at₂ n%"PrivateElements" (.list el)) nofun
  have at₃ := (n₃.has (o, _) (.tail _ (.head _))).1
  have n₄ := News.change (as := [(el, listOf [])]) (bs := []) n₃ (changed_slot at₃ n%"Extensible" (.bool true)) nofun
  have k₅ : Keeps σ₂ (M.setField σ₄ o n%"PrivateElements" (.list el)) := kept_new ((Keeps.alloc _ _ _).trans (.list l₄)) (M.laws.alloc_new ..) (kind_objectOf at₂) _ _
  refine ⟨_, has.steps n%"MakeBasicObject" (by decide), rfl, rfl, .eval (at_ 0) (v := .list r₂) (σ' := σ₂) (fun E _ => ?_) (.eval (at_ 1) (v := .obj o) (σ' := σ₃) (fun E _ => ?_)
    (.slot (at_ 2) (v := .list el) (σ' := σ₄) (fun E _ => ?_) (by rw [field_objectOf at₂]; exact hp) (.act (at_ 3) (vs := [.obj o]) (fun E _ => rfl) (fun E _ => rfl)
      (.yes (at_ 4) (fun E _ => ?_) (.slot (at_ 5) (v := .bool true) (fun E _ => rfl) (by rw [field_objectOf at₃]; exact hx el) (.ret (at_ 6) (fun E _ => rfl) ⟨o, el, rfl, n₄⟩))))))⟩
  · show runPrim .listConcat E (prependTo (.list r) (andThen (.ok []) (makeList (.ok [.enum n%"PrivateElements"] σ)))) = _
    rw [show makeList (.ok [(.enum n%"PrivateElements" : Value M)] σ) = .ok (.list r₁) σ₁ from h₁]
    exact h₂
  · show (match Prim.slots (M.elems σ₂ r₂) with | some fs => _ | none => _) = _
    rw [(IsList.of l₂).2, slots_enum]
  · show andThen (evalAll E _ [.list []]) (.ok (.obj o) σ₃) = _
    show prependTo (.obj o) (andThen (.ok []) (makeList (.ok [] σ₃))) = _
    rw [show makeList (.ok ([] : List (Value M)) σ₃) = .ok (.list el) σ₄ from h₄]; rfl
  · show Res.ofExcept _ (Except.ok (isAmong _ (M.elems _ r₂))) = _
    rw [((IsList.of l₂).keeps k₅).2, he]; rfl

/-- The fields of an object of OrdinaryObjectCreate(null) (§10.1.12). -/
def mapFields (el : Ref) : List (Name × Value M) := [(n%"Prototype", .null), (n%"Extensible", .bool true), (n%"PrivateElements", .list el)]

/-- The slots and the internal methods of the arguments object (§10.4.4.7, steps 3 to 11). -/
def argumentFields (op map el : Ref) : List (Name × Value M) :=
  [(n%"Prototype", .obj op), (n%"Extensible", .bool true), (n%"ParameterMap", .obj map), (n%"PrivateElements", .list el),
    (n%"GetOwnProperty", .alg n%"arguments exotic object.[[GetOwnProperty]]"), (n%"DefineOwnProperty", .alg n%"arguments exotic object.[[DefineOwnProperty]]"),
    (n%"Get", .alg n%"arguments exotic object.[[Get]]"), (n%"Set", .alg n%"arguments exotic object.[[Set]]"), (n%"Delete", .alg n%"arguments exotic object.[[Delete]]")]

/-- OrdinaryObjectCreate, for the [[ParameterMap]]: an object without a prototype. -/
theorem create_map : EndsIn P H cx ag σ n%"OrdinaryObjectCreate" [.null, .absent] fun v σ' => ∃ o el, v = .obj o ∧ News σ σ' [(el, listOf []), (o, objectOf (mapFields el) [])] := by
  have at_ := has.fetch (a := n%"OrdinaryObjectCreate") (by decide)
  obtain ⟨r, σ₁, h₁, l₁⟩ := newList_makes σ [(.enum n%"Prototype" : Value M), .enum n%"Extensible"]
  refine ⟨_, has.steps n%"OrdinaryObjectCreate" (by decide), rfl, rfl, .eval (at_ 0) (v := .list r) (σ' := σ₁) (fun E _ => h₁) (.no (at_ 1) (fun E _ => rfl)
    (.gives (at_ 3) (vs := [.list r]) (fun E _ => rfl) (basic_object has (fs := [n%"Prototype", n%"Extensible"]) (.of l₁) rfl rfl fun _ => rfl) fun x σ₂ ⟨o, el, e, n⟩ => ?_))⟩
  subst e
  have here := (n.has (o, _) (.tail _ (.head _))).1
  have n' := News.change (as := [(el, listOf [])]) (bs := []) n (changed_slot here n%"Prototype" .null) nofun
  have all : News σ (M.setField σ₂ o n%"Prototype" .null) [(el, listOf []), (o, objectOf (mapFields el) [])] :=
    ⟨(Keeps.list l₁).trans n'.keeps, n'.apart, fun t ht => (News.append ((News.none σ).aside (.list l₁)) n').new t ht, n'.has⟩
  exact .slot (at_ 4) (v := .null) (fun E _ => rfl) (by rw [field_objectOf here]; rfl) (.ret (at_ 5) (fun E _ => rfl) ⟨o, el, rfl, all⟩)

/-! ## A getter or setter of the map (§10.3.4, §10.4.4.7.1, §10.4.4.7.2) -/

omit has in
/-- A new Property Descriptor of a data property, made by an expression with all four fields. -/
theorem full_descriptor {E : Env M} {L : Locals M} {x : Exp} {v : LanguageValue M.toSorts} {w e c : Bool} (hx : eval E L x σ = .ok v.val σ) :
    ∃ d σ', eval E L (.record n%"Property Descriptor" [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] [x, .lit (.bool w), .lit (.bool e), .lit (.bool c)]) σ = .ok (.record d) σ' ∧
      Keeps σ σ' ∧ M.contents σ d = .none M.toSorts ∧ IsFull σ' d v w e c :=
  ⟨_, _, eval_record rfl (evalAll_cons hx rfl), .alloc _ _ _, M.laws.alloc_new .., made_full σ v w e c⟩

/-- The slots of an object in the order in which CreateBuiltinFunction has them, with the values that it gives them, and `initial` as the [[InitialName]]. -/
def functionFields (proto realm el : Ref) (call : AlgId) (behaviour initial : Value M) : List (Name × Value M) :=
  [(n%"Prototype", .obj proto), (n%"Extensible", .bool true), (n%"Realm", .record realm), (n%"InitialName", initial), (n%"Async", .bool false), (n%"Behaviour", behaviour), (n%"Call", .alg call),
    (n%"PrivateElements", .list el)]

omit has in
theorem function_plain {o proto realm el : Ref} {call : AlgId} {behaviour initial : Value M} {ps : List (Key M.toSorts × Property M.toSorts)}
    (h : M.contents σ o = objectOf (functionFields proto realm el call behaviour initial) ps) : IsPlain σ o true ∧ hasOrdinary σ o n%"DefineOwnProperty" = true := by
  have at_ := field_objectOf h
  refine ⟨⟨kind_objectOf h, ?_, ?_, at_ _⟩, ?_⟩ <;> (unfold hasOrdinary; rw [at_]; rfl)

/-- A function that is being made gets one of its first two properties: DefinePropertyOrThrow with a new Property Descriptor. -/
theorem function_property {o : Ref} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} {k : Key M.toSorts} {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool}
    (plain : IsPlain σ o true) (defines : hasOrdinary σ o n%"DefineOwnProperty" = true) (h : M.contents σ o = objectOf fs ps) (new : ∀ q ∈ ps, M.keyIs k q.1 = false) (hd : IsFull σ d v w e c) :
    EndsIn P H cx ag σ n%"DefinePropertyOrThrow" [.obj o, k.val, .record d] fun x σ' => x = .normal (.enum n%"unused") ∧ Keeps (M.setProp σ o k (.data v w e c)) σ' :=
  define_or_throw has (fun E hE => ordinary_method has.properties defines rfl E hE) (defines_data has plain ((prop_objectOf h k).trans (propertyIn_none new)) hd)

omit has in
theorem extensible_is {o : Ref} (h : IsPlain σ o true) : isExtensible σ (.obj o) = true := by
  show (match M.field σ o n%"Extensible" with | .bool true => true | _ => false) = true
  rw [h.slot]

omit has in
/-- A String is a key, so two texts give two keys when their code units differ. -/
theorem keyIs_lit (u v : Utf16) : M.keyIs (.str (M.strLit u)) (.str (M.strLit v)) = decide (u.units = v.units) := by
  show M.strIs (M.strLit u) (M.strLit v) = _
  rw [Bool.eq_iff_iff, M.laws.strIs_iff, M.laws.strUnits_lit, M.laws.strUnits_lit, decide_eq_true_iff]

/-- SetFunctionLength (§10.2.10) of a function that has no properties yet. -/
theorem function_length {o proto realm el : Ref} {call : AlgId} {behaviour initial : Value M} {count : Nat} (h : M.contents σ o = objectOf (functionFields proto realm el call behaviour initial) []) :
    EndsIn P H cx ag σ n%"SetFunctionLength" [.obj o, Prim.nat count] fun x σ' => x = .enum n%"unused" ∧
      ∃ τ, Keeps σ τ ∧ Keeps (M.setProp τ o (lengthKey (M := M)) (.data (.num (M.numOf (.int count))) false false true)) σ' := by
  have at_ := has.fetch (a := n%"SetFunctionLength") (by decide)
  obtain ⟨plain, defines⟩ := function_plain h
  let v : LanguageValue M.toSorts := .num (M.numOf (.int count))
  let fs : List (Name × Value M) := [(n%"Value", v.val), (n%"Writable", .bool false), (n%"Enumerable", .bool false), (n%"Configurable", .bool true)]
  let d := (M.alloc σ n%"Property Descriptor" fs).1
  let τ := (M.alloc σ n%"Property Descriptor" fs).2
  have k₁ : Keeps σ τ := .alloc _ _ _
  have h₁ : M.contents τ o = _ := (k₁ o plain.there).trans h
  refine ⟨_, has.steps n%"SetFunctionLength" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) ?_ (fun _ => ?_) nofun)
    (.makes (at_ 1) (vs := [.obj o, (lengthKey (M := M)).val, .record d]) (vs' := [.obj o, (lengthKey (M := M)).val, .record d]) (σ₁ := τ) (fun E _ => ?_) (fun q hq => ?_)
      (function_property has (plain.keeps k₁) (by rw [hasOrdinary_same (kept_field k₁ plain.there _)]; exact defines) h₁ (fun q hq => absurd hq List.not_mem_nil) (made_full σ v false false true))
      fun x σ₁ ⟨e, k⟩ => ?_)⟩
  · exact test_isA (v := .obj o) rfl (extensible_is plain)
  · refine test_not (b := false) (test_pred (vs := [.obj o, .str (M.strLit u%"length")]) rfl ?_)
    show Except.ok (M.prop σ o (.str (M.strLit u%"length"))).isSome = _
    rw [prop_objectOf h]; rfl
  · refine evalArgs_one (v := .obj o) (σ' := σ) rfl (evalArgs_one (v := .str (M.strLit u%"length")) (σ' := σ) rfl (evalArgs_one (v := .record d) (σ' := τ) ?_ rfl))
    exact eval_record (vs := [v.val, .bool false, .bool false, .bool true]) rfl (evalAll_cons rfl rfl)
  · rw [has.steps n%"DefinePropertyOrThrow" (by decide)] at hq; cases hq; rfl
  · subst e
    exact .must (at_ 2) rfl (.ret (at_ 3) (fun E _ => rfl) ⟨rfl, τ, k₁, k⟩)

/-- SetFunctionName (§10.2.9) with the empty String, of a function that has its `length` alone. -/
theorem function_name {o proto realm el : Ref} {call : AlgId} {behaviour : Value M} {p : Property M.toSorts}
    (h : M.contents σ o = objectOf (functionFields proto realm el call behaviour .null) [(lengthKey (M := M), p)]) :
    EndsIn P H cx ag σ n%"SetFunctionName" [.obj o, .str (M.strLit u%""), .absent] fun x σ' => x = .enum n%"unused" ∧
      ∃ τ, Keeps (M.setField σ o n%"InitialName" (.str (M.strLit u%""))) τ ∧
        Keeps (M.setProp τ o (.str (M.strLit u%"name")) (.data (.str (M.strLit u%"")) false false true)) σ' := by
  have at_ := has.fetch (a := n%"SetFunctionName") (by decide)
  have apart : ∀ q ∈ [(lengthKey (M := M), p)], M.keyIs (.str (M.strLit u%"name")) q.1 = false := fun q hq => by
    rw [List.mem_singleton.1 hq]; exact (keyIs_lit _ _).trans (by decide)
  let σ₁ := M.setField σ o n%"InitialName" (.str (M.strLit u%""))
  have h₁ : M.contents σ₁ o = objectOf (functionFields proto realm el call behaviour (.str (M.strLit u%""))) [(lengthKey (M := M), p)] :=
    (changed_slot h n%"InitialName" (.str (M.strLit u%"")) o).trans (ite_eq_left rfl)
  obtain ⟨plain, defines⟩ := function_plain h₁
  let v : LanguageValue M.toSorts := .str (M.strLit u%"")
  let fs : List (Name × Value M) := [(n%"Value", v.val), (n%"Writable", .bool false), (n%"Enumerable", .bool false), (n%"Configurable", .bool true)]
  let d := (M.alloc σ₁ n%"Property Descriptor" fs).1
  let τ := (M.alloc σ₁ n%"Property Descriptor" fs).2
  have k₁ : Keeps σ₁ τ := .alloc _ _ _
  have h₂ : M.contents τ o = _ := (k₁ o plain.there).trans h₁
  refine ⟨_, has.steps n%"SetFunctionName" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) ?_ (fun _ => ?_) nofun)
    (.no (at_ 1) (fun E _ => rfl) (.no (at_ 8) (fun E _ => rfl) (.yes (at_ 10) (fun E _ => ?_) (.slot (at_ 11) (v := .str (M.strLit u%"")) (fun E _ => rfl) (by rw [field_objectOf h]; rfl)
      (.no (at_ 12) (fun E _ => rfl) (.makes (at_ 17) (vs := [.obj o, .str (M.strLit u%"name"), .record d]) (vs' := [.obj o, .str (M.strLit u%"name"), .record d]) (σ₁ := τ) (fun E _ => ?_)
        (fun q hq => ?_) (function_property has (k := .str (M.strLit u%"name")) (plain.keeps k₁) (by rw [hasOrdinary_same (kept_field k₁ plain.there _)]; exact defines) h₂ apart
          (made_full σ₁ v false false true)) fun x σ₂ ⟨e, k⟩ => ?_))))))⟩
  · exact test_isA (v := .obj o) rfl (extensible_is (function_plain h).1)
  · refine test_not (b := false) (test_pred (vs := [.obj o, .str (M.strLit u%"name")]) rfl ?_)
    show Except.ok (M.prop σ o (.str (M.strLit u%"name"))).isSome = _
    rw [prop_objectOf h, propertyIn_none apart]; rfl
  · show Res.ofExcept σ (.ok (isThere (M.field σ o n%"InitialName"))) = _
    rw [field_objectOf h]; rfl
  · refine evalArgs_one (v := .obj o) (σ' := σ₁) rfl (evalArgs_one (v := .str (M.strLit u%"name")) (σ' := σ₁) rfl (evalArgs_one (v := .record d) (σ' := τ) ?_ rfl))
    exact eval_record (vs := [v.val, .bool false, .bool false, .bool true]) rfl (evalAll_cons rfl rfl)
  · rw [has.steps n%"DefinePropertyOrThrow" (by decide)] at hq; cases hq; rfl
  · subst e
    exact .must (at_ 18) rfl (.ret (at_ 19) (fun E _ => rfl) ⟨rfl, τ, k₁, k⟩)

omit has in
/-- What the running execution context leads to: the current Realm Record, and the intrinsic %Function.prototype% in it. -/
structure _root_.EcmaEngine.ShortcutCorrect.Arguments.InRealm (σ : M.Store) (context realm proto : Ref) : Prop where
  running : M.field σ context n%"Realm" = .record realm
  intrinsics : ∃ is, M.field σ realm n%"Intrinsics" = .record is ∧ M.field σ is n%"Function.prototype" = .obj proto

omit has in
theorem _root_.EcmaEngine.ShortcutCorrect.Arguments.InRealm.keeps {context realm proto : Ref} (h : InRealm σ context realm proto) (hk : Keeps σ σ') : InRealm σ' context realm proto := by
  obtain ⟨is, h₁, h₂⟩ := h.intrinsics
  exact ⟨hk.field h.running nofun, is, hk.field h₁ nofun, hk.field h₂ nofun⟩

omit has in
/-- The two properties of a getter or setter that is made here, in order: a getter takes nothing, and a setter one value. -/
def accessorProperties (count : Nat) : List (Key M.toSorts × Property M.toSorts) :=
  [(lengthKey (M := M), .data (.num (M.numOf (.int count))) false false true), (.str (M.strLit u%"name"), .data (.str (M.strLit u%"")) false false true)]

/-- CreateBuiltinFunction (§10.3.4) for a behaviour that is an Abstract Closure and no constructor's, with the name "" and no more slots. -/
theorem builtin_function {context realm proto r : Ref} {others : List Ref} {b call : AlgId} {captured : List (Value M)} {count : Nat} (at_realm : InRealm σ context realm proto) (hr : IsList σ r [])
    (hc : (P.objects.find? n%"built-in function object").bind (find? n%"Call") = some call) (hb : ∀ E : Env M, E.prog = P → Prim.isConstructorSteps E (.closure b captured) = false) :
    EndsIn P H (context :: others) ag σ n%"CreateBuiltinFunction" [.closure b captured, Prim.nat count, .str (M.strLit u%""), .list r, .absent, .absent, .absent, .absent] fun v σ' =>
      ∃ o el, v = .obj o ∧
        News σ σ' [(o, objectOf (functionFields proto realm el call (.closure b captured) (.str (M.strLit u%""))) (accessorProperties (M := M) count)), (el, listOf [])] := by
  have at_ := has.fetch (a := n%"CreateBuiltinFunction") (by decide)
  obtain ⟨is, h₁, h₂⟩ := at_realm.intrinsics
  let names : List Name := [n%"Prototype", n%"Extensible", n%"Realm", n%"InitialName", n%"Async"]
  have slots : P.slots.find? n%"built-in function object" = some names := has.slots.trans rfl
  obtain ⟨s, σ₁, made₁, l₁⟩ := newList_makes σ (names.map (Val.enum : Name → Value M))
  have k₁ : Keeps σ σ₁ := .list l₁
  -- the slots of the kind of object, and none more
  let σ₂ := M.setElems σ₁ s (M.elems σ₁ s ++ M.elems σ₁ r)
  have there₁ : M.kind σ₁ s ≠ none := by rw [show M.kind σ₁ s = some n%"List" from congrArg Contents.kind ((l₁.2 s).trans (ite_eq_left rfl))]; exact nofun
  have k₂ : Keeps σ σ₂ := fun x hx => by
    show M.contents (M.setElems ..) x = _
    rw [M.laws.setElems_eq σ₁ s _ there₁ x, ite_eq_right (by rintro rfl; exact hx l₁.1)]; exact k₁ x hx
  have elems₂ : M.elems σ₂ s = names.map .enum := by
    have := (M.laws.setElems_eq σ₁ s (M.elems σ₁ s ++ M.elems σ₁ r) there₁ s).trans (ite_eq_left rfl)
    rw [show M.elems σ₂ s = M.elems σ₁ s ++ M.elems σ₁ r from congrArg Contents.elems this, (IsList.of l₁).2, (hr.keeps k₁).2, List.append_nil]
  -- the object
  let el := (M.alloc σ₂ n%"List" []).1
  let σ₃ := (M.alloc σ₂ n%"List" []).2
  let gs : List (Name × Value M) := [(n%"Prototype", .undefined), (n%"Extensible", .undefined), (n%"Realm", .undefined), (n%"InitialName", .undefined), (n%"Async", .undefined),
    (n%"Behaviour", .closure b captured), (n%"Call", .alg call), (n%"PrivateElements", .list el)]
  let o := (M.alloc σ₃ n%"Object" gs).1
  let σ₄ := (M.alloc σ₃ n%"Object" gs).2
  have n₄ : News σ σ₄ [(o, objectOf gs []), (el, listOf [])] := (((News.none σ).aside k₂).add (M.laws.alloc_new ..) (Keeps.alloc _ _ _) (alloc_has ..) nofun).add (M.laws.alloc_new ..) (Keeps.alloc _ _ _) (alloc_has ..) nofun
  -- one slot after the other
  have step {τ : M.Store} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : News σ τ [(o, objectOf fs ps), (el, listOf [])]) (f : Name) (v : Value M) :
      News σ (M.setField τ o f v) [(o, objectOf (setIn f v fs) ps), (el, listOf [])] := News.change (as := []) (bs := [(el, listOf [])]) h (changed_slot (h.has _ (.head _)).1 f v) nofun
  have n₅ := step n₄ n%"Async" (.bool false)
  have n₆ := step n₅ n%"Prototype" (.obj proto)
  have n₇ := step n₆ n%"Extensible" (.bool true)
  have n₈ := step n₇ n%"Realm" (.record realm)
  have n₉ := step n₈ n%"InitialName" .null
  have here₉ : M.contents _ o = objectOf (functionFields proto realm el call (.closure b captured) .null) [] := (n₉.has _ (.head _)).1
  refine ⟨_, has.steps n%"CreateBuiltinFunction" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => rfl) (.eval (at_ 1) (v := .record realm) (fun E hE => ?_) (.yes (at_ 2) (fun E _ => rfl)
    (.eval (at_ 3) (v := .obj proto) (fun E _ => eval_field (eval_field rfl h₁ nofun) h₂ nofun) (.yes (at_ 4) (fun E _ => rfl) (.eval (at_ 5) (v := .bool false) (fun E _ => rfl)
    (.eval (at_ 6) (v := .list s) (σ' := σ₁) (fun E hE => ?_) (.act (at_ 7) (vs := [.list r, .list s]) (σ' := σ₂) (fun E _ => rfl) (fun E _ => rfl)
    (.eval (at_ 8) (v := .obj o) (σ' := σ₄) (fun E hE => ?_) (.slot (at_ 9) (v := .bool false) (fun E _ => rfl) (by rw [field_objectOf (n₄.has _ (.head _)).1]; rfl)
    (.slot (at_ 10) (v := .obj proto) (fun E _ => rfl) (by rw [field_objectOf (n₅.has _ (.head _)).1]; rfl) (.slot (at_ 11) (v := .bool true) (fun E _ => rfl) (by rw [field_objectOf (n₆.has _ (.head _)).1]; rfl)
    (.slot (at_ 12) (v := .record realm) (fun E _ => rfl) (by rw [field_objectOf (n₇.has _ (.head _)).1]; rfl) (.slot (at_ 13) (v := .null) (fun E _ => rfl) (by rw [field_objectOf (n₈.has _ (.head _)).1]; rfl)
    (.gives (at_ 14) (vs := [.obj o, Prim.nat count]) (fun E _ => rfl) (function_length has here₉) fun x σ' ⟨e, τ, kτ, kσ⟩ => ?_))))))))))))))⟩
  · show Prim.currentRealm E [] σ = _
    unfold Prim.currentRealm
    rw [hE.context]
    show Prim.fieldOf σ context n%"Realm" = _
    unfold Prim.fieldOf; rw [at_realm.running]
  · show (match E.prog.slots.find? n%"built-in function object" with | some fs => Prim.newList (fs.map .enum) σ | none => _) = _
    rw [hE.prog, slots]; exact made₁
  · show (match Prim.slots (M.elems σ₂ s) with | some fs => _ | none => _) = _
    rw [elems₂, slots_enum]
    show (match Prim.createObject (names.map (fun f => (f, .undefined)) ++ (n%"Behaviour", .closure b captured) :: (match Prim.isConstructorSteps E (.closure b captured) with | true => _ | false => [(n%"Call", Prim.methodOf E n%"built-in function object" n%"Call")])) σ₂ with
      | (o, σ) => (Res.ok (Val.obj o) σ : Res M (Value M))) = _
    rw [hb E hE.prog, show Prim.methodOf E n%"built-in function object" n%"Call" = .alg call by
      unfold Prim.methodOf; rw [hE.prog]
      cases ho : P.objects.find? n%"built-in function object" with
      | none => rw [ho] at hc; cases hc
      | some ms => rw [ho] at hc; simp only; rw [show find? n%"Call" ms = some call from hc]]
    rfl
  · subst e
    -- `length`
    have nτ := n₉.aside kτ
    have hτ := (nτ.has _ (.head _)).1
    have nₗ := (News.change (as := []) (bs := [(el, listOf [])]) nτ (changed_prop hτ (k := lengthKey (M := M)) nofun (.data (.num (M.numOf (.int count))) false false true)) nofun).aside kσ
    have hₗ := (nₗ.has _ (.head _)).1
    refine .yes (at_ 15) (fun E _ => rfl) (.makes (at_ 16) (vs := [.obj o, .str (M.strLit u%"")]) (vs' := [.obj o, .str (M.strLit u%""), .absent]) (σ₁ := σ') (fun E _ => rfl) (fun q hq => ?_)
      (function_name has hₗ) fun x σ'' ⟨e, ρ, kρ, k''⟩ => ?_)
    · rw [has.steps n%"SetFunctionName" (by decide)] at hq; cases hq; rfl
    · subst e
      -- [[InitialName]] and `name`
      have nᵢ := (step nₗ n%"InitialName" (.str (M.strLit u%""))).aside kρ
      have hᵢ := (nᵢ.has _ (.head _)).1
      have nₙ := (News.change (as := []) (bs := [(el, listOf [])]) nᵢ (changed_prop hᵢ (k := .str (M.strLit u%"name")) (fun q hq => by
        rw [List.mem_singleton.1 hq]; exact (keyIs_lit _ _).trans (by decide)) (.data (.str (M.strLit u%"")) false false true)) nofun).aside k''
      exact .jump (at_ 17) (.ret (at_ 19) (fun E _ => rfl) ⟨o, el, rfl, nₙ⟩)

/-- What a new getter or setter is, with the List of its private elements. -/
def accessorObject (proto realm el : Ref) (call b : AlgId) (count : Nat) (n : M.Str) (env : Ref) : Contents M.toSorts :=
  objectOf (functionFields proto realm el call (.closure b [.str n, .record env]) (.str (M.strLit u%""))) (accessorProperties (M := M) count)

omit has in
theorem not_constructor {b : AlgId} {q : Proc} (hd : P.def? b = some (.proc q)) (hq : q.isConstructor = false) (captured : List (Value M)) :
    ∀ E : Env M, E.prog = P → Prim.isConstructorSteps E (.closure b captured) = false := fun E hE => by
  show (match E.prog.def? b with | some (.proc p) => p.isConstructor | _ => false) = _
  rw [hE, hd]; exact hq

/-- MakeArgGetter (§10.4.4.7.1). -/
theorem make_getter {context realm proto env : Ref} {others : List Ref} {call : AlgId} {n : M.Str} (at_realm : InRealm σ context realm proto)
    (hc : (P.objects.find? n%"built-in function object").bind (find? n%"Call") = some call) :
    EndsIn P H (context :: others) ag σ n%"MakeArgGetter" [.str n, .record env] fun v σ' =>
      ∃ o el, v = .obj o ∧ News σ σ' [(o, accessorObject proto realm el call n%"MakeArgGetter#01" 0 n env), (el, listOf [])] := by
  have at_ := has.fetch (a := n%"MakeArgGetter") (by decide)
  obtain ⟨r, σ₁, h₁, l₁⟩ := newList_makes σ ([] : List (Value M))
  refine ⟨_, has.steps n%"MakeArgGetter" (by decide), rfl, rfl, .eval (at_ 0) (v := .closure n%"MakeArgGetter#01" [.str n, .record env]) (fun E _ => rfl)
    (.makes (at_ 1) (vs := [.closure n%"MakeArgGetter#01" [.str n, .record env], Prim.nat 0, .str (M.strLit u%""), .list r])
      (vs' := [.closure n%"MakeArgGetter#01" [.str n, .record env], Prim.nat 0, .str (M.strLit u%""), .list r, .absent, .absent, .absent, .absent]) (σ₁ := σ₁) (fun E _ => ?_) (fun q hq => ?_)
      (builtin_function has (at_realm.keeps (.list l₁)) (.of l₁) hc (not_constructor (has.steps n%"MakeArgGetter#01" (by decide)) rfl _)) fun x σ₂ ⟨o, el, e, n'⟩ => ?_)⟩
  · refine evalArgs_one (v := .closure n%"MakeArgGetter#01" [.str n, .record env]) (σ' := σ) rfl (evalArgs_one (v := Prim.nat 0) (σ' := σ) rfl (evalArgs_one (v := .str (M.strLit u%"")) (σ' := σ) rfl
      (evalArgs_one (v := .list r) (σ' := σ₁) h₁ rfl)))
  · rw [has.steps n%"CreateBuiltinFunction" (by decide)] at hq; cases hq; rfl
  · subst e
    exact .ret (at_ 2) (fun E _ => rfl) ⟨o, el, rfl, .append ((News.none σ).aside (.list l₁)) n'⟩

/-- MakeArgSetter (§10.4.4.7.2). -/
theorem make_setter {context realm proto env : Ref} {others : List Ref} {call : AlgId} {n : M.Str} (at_realm : InRealm σ context realm proto)
    (hc : (P.objects.find? n%"built-in function object").bind (find? n%"Call") = some call) :
    EndsIn P H (context :: others) ag σ n%"MakeArgSetter" [.str n, .record env] fun v σ' =>
      ∃ o el, v = .obj o ∧ News σ σ' [(o, accessorObject proto realm el call n%"MakeArgSetter#01" 1 n env), (el, listOf [])] := by
  have at_ := has.fetch (a := n%"MakeArgSetter") (by decide)
  obtain ⟨r, σ₁, h₁, l₁⟩ := newList_makes σ ([] : List (Value M))
  refine ⟨_, has.steps n%"MakeArgSetter" (by decide), rfl, rfl, .eval (at_ 0) (v := .closure n%"MakeArgSetter#01" [.str n, .record env]) (fun E _ => rfl)
    (.makes (at_ 1) (vs := [.closure n%"MakeArgSetter#01" [.str n, .record env], Prim.nat 1, .str (M.strLit u%""), .list r])
      (vs' := [.closure n%"MakeArgSetter#01" [.str n, .record env], Prim.nat 1, .str (M.strLit u%""), .list r, .absent, .absent, .absent, .absent]) (σ₁ := σ₁) (fun E _ => ?_) (fun q hq => ?_)
      (builtin_function has (at_realm.keeps (.list l₁)) (.of l₁) hc (not_constructor (has.steps n%"MakeArgSetter#01" (by decide)) rfl _)) fun x σ₂ ⟨o, el, e, n'⟩ => ?_)⟩
  · refine evalArgs_one (v := .closure n%"MakeArgSetter#01" [.str n, .record env]) (σ' := σ) rfl (evalArgs_one (v := Prim.nat 1) (σ' := σ) rfl (evalArgs_one (v := .str (M.strLit u%"")) (σ' := σ) rfl
      (evalArgs_one (v := .list r) (σ' := σ₁) h₁ rfl)))
  · rw [has.steps n%"CreateBuiltinFunction" (by decide)] at hq; cases hq; rfl
  · subst e
    exact .ret (at_ 2) (fun E _ => rfl) ⟨o, el, rfl, .append ((News.none σ).aside (.list l₁)) n'⟩

/-! ## The names of the parameters (§8.2.1) -/

theorem name_rule {alt : Name} {found : Option (List Rule) × Option Rule} (ha : alt ∈ parameters) (h : rulesAt Es2026 n%"BoundNames" alt = some found) :
    ∃ table, P.sdos.find? n%"BoundNames" = some table ∧ table.rules.find? alt = found.1 ∧ table.otherwise = found.2 := by
  have := (has.rules alt ha).trans h
  unfold rulesAt at this
  cases ht : P.sdos.find? n%"BoundNames" with
  | none => rw [ht] at this; cases this
  | some table => rw [ht] at this; cases this; exact ⟨table, rfl, rfl, rfl⟩

/-- BoundNames has one rule for an alternative: what its steps return is what the operation does. -/
theorem names_by_rule {alt : Name} {proc : AlgId} {kids : List Nat} {o : Option Rule} {q : Proc} (ha : alt ∈ parameters) (hp : proc ∈ mapping)
    (hr : rulesAt Es2026 n%"BoundNames" alt = some (some [⟨[], proc, kids⟩], o)) (hq : Es2026.def? proc = some (.proc q)) (hid : q.id = proc) {t : Ref} {i p x y : Nat} {s : Bool}
    {ks cs : List ParseNode} {vs : List (Value M)} {Q : Value M → M.Store → Prop} (hb : bindArgs false q.params (.node t (.node i alt p s x y ks cs) :: kidArgs t ks kids ++ []) σ = .ok vs σ)
    (h : Returns P H σ proc 0 (initialLocals vs q.size) Q) : Does P H σ n%"BoundNames" t (.node i alt p s x y ks cs) Q := by
  obtain ⟨table, ht, hf, _⟩ := name_rule has ha hr
  have hd : P.def? proc = some (.proc { q with shortcut := none }) := by rw [has.steps proc hp, hq]; rfl
  exact ⟨rfl, table, _, _, _, vs, ht, findRule_own hf rfl, hd, hb, rfl, by show Returns P H σ q.id 0 _ _; rw [hid]; exact h⟩

/-- An alternative without a rule and with one nonterminal: the names are those of its child (§5.2.3). A comma behind it is no matter. -/
theorem names_by_child {alt : Name} (ha : alt ∈ parameters) (hr : rulesAt Es2026 n%"BoundNames" alt = some (none, none)) {t : Ref} {i p x y : Nat} {s : Bool} {k : ParseNode} {ks cs : List ParseNode}
    {Q : Value M → M.Store → Prop} (hk : ks = [k] ∨ ∃ u v, ks = [k, .term u v]) (h : Does P H σ n%"BoundNames" t k Q) : Does P H σ n%"BoundNames" t (.node i alt p s x y ks cs) Q := by
  obtain ⟨he, table, r, n', q, vs, ht, hf, hd, hb, hs⟩ := h
  obtain ⟨table', ht', hn, hno⟩ := name_rule has ha hr
  rw [ht] at ht'; cases ht'
  refine ⟨he, table, r, n', q, vs, ht, ?_, hd, hb, hs⟩
  have hc : countNodes [k] = 1 := by cases k with | node => rfl | _ => unfold findRule at hf; cases hf
  have hc' : ∀ u v, countNodes [k, .term u v] = 1 := fun u v => by cases k with | node => rfl | _ => unfold findRule at hf; cases hf
  rcases hk with rfl | ⟨u, v, rfl⟩
  · rw [findRule_only hn hno hc]; exact findOnly_first hf
  · rw [findRule_only hn hno (hc' u v)]; exact findOnly_first hf

/-- A List of names. -/
def IsNames (σ : M.Store) (v : Value M) (names : List M.Str) : Prop := ∃ r, v = .list r ∧ M.contents σ r = listOf (names.map .str)

omit has in
theorem listOf_is {r : Ref} {es : List (Value M)} (h : M.contents σ r = listOf es) : IsList σ r es := ⟨fun e => by rw [h] at e; exact absurd (congrArg Contents.kind e) nofun, congrArg Contents.elems h⟩

omit has in
theorem listOf_keeps {r : Ref} {es : List (Value M)} (h : M.contents σ r = listOf es) (hk : Keeps σ σ') : M.contents σ' r = listOf es := (hk r (listOf_is h).1).trans h

omit has in
theorem listOf_made {r : Ref} {es : List (Value M)} (h : MakesList σ σ' r es) : M.contents σ' r = listOf es := (h.2 r).trans (ite_eq_left rfl)

/-- §8.2.1: BoundNames of a |BindingIdentifier|. -/
theorem name_of_binding {t : Ref} {n : ParseNode} {name : M.Str} (h : nameOfBinding σ t n = some name) : Does P H σ n%"BoundNames" t n fun v σ' => IsNames σ' v [name] := by
  unfold nameOfBinding at h
  split at h
  case h_2 => cases h
  next i a p s x y k cs =>
  split at h
  case h_2 => cases h
  next hb =>
  obtain rfl := Nat.eq_of_beq_eq_true hb
  have inner := identifier_gives (H := H) has.properties.keys.names h
  have there : k.present = true := by obtain ⟨_, _, _, _, _, _, _, e, _⟩ := nameOfIdentifier_is h; rw [e]; rfl
  have at_ := has.fetch (a := n%"BoundNames@BindingIdentifier.1") (by decide)
  obtain ⟨i', a', p', s', x', y', ks', cs', rfl⟩ : ∃ i' a' p' s' x' y' ks' cs', k = .node i' a' p' s' x' y' ks' cs' := by
    obtain ⟨_, _, _, _, _, _, _, e, _⟩ := nameOfIdentifier_is h; exact ⟨_, _, _, _, _, _, _, _, e⟩
  refine names_by_rule has (proc := n%"BoundNames@BindingIdentifier.1") (kids := [0]) (by decide) (by decide) rfl rfl rfl rfl (.sdo (at_ 0) rfl inner fun v σ₁ hk e => ?_)
  subst e
  refine .ret' (at_ 1) fun E => ?_
  obtain ⟨r, σ', he, hl⟩ := newList_makes σ₁ [(.str name : Value M)]
  exact ⟨_, σ', he, .list hl, r, rfl, listOf_made hl⟩

/-- What `parameterNames` reads, one alternative after the other: the names of parameters that are names alone, in front of `rest`. -/
inductive Reads (σ : M.Store) (t : Ref) : (n : ParseNode) → (rest names : List M.Str) → Prop where
  | none {i p x y : Nat} {s : Bool} {cs : List ParseNode} {rest : List M.Str} : Reads σ t (.node i n%"FormalParameters.1" p s x y [] cs) rest rest
  | child {i a p x y : Nat} {s : Bool} {cs : List ParseNode} {k : ParseNode} {rest names : List M.Str}
      (ha : a = n%"FormalParameters.3" ∨ a = n%"FormalParameterList.1" ∨ a = n%"FormalParameter.1" ∨ a = n%"BindingElement.1") (h : Reads σ t k rest names) : Reads σ t (.node i a p s x y [k] cs) rest names
  | name {i p x y : Nat} {s : Bool} {cs : List ParseNode} {k : ParseNode} {rest : List M.Str} {name : M.Str} (h : nameOfBinding σ t k = some name) :
      Reads σ t (.node i n%"SingleNameBinding.1" p s x y [k, .absent] cs) rest (name :: rest)
  | comma {i p x y u v : Nat} {s : Bool} {cs : List ParseNode} {k : ParseNode} {rest names : List M.Str} (h : Reads σ t k rest names) :
      Reads σ t (.node i n%"FormalParameters.4" p s x y [k, .term u v] cs) rest names
  | more {i p x y u v : Nat} {s : Bool} {cs : List ParseNode} {l m : ParseNode} {rest between names : List M.Str} (last : Reads σ t m rest between) (first : Reads σ t l between names) :
      Reads σ t (.node i n%"FormalParameterList.2" p s x y [l, .term u v, m] cs) rest names

omit has in
theorem parameterNames_reads {t : Ref} : ∀ (n : ParseNode) (rest names : List M.Str), parameterNames σ t rest n = some names → Reads σ t n rest names
  | .node i a p s x y [] cs, rest, names, h => by
    unfold parameterNames at h; simp only at h
    split at h
    · next e => cases h; obtain rfl := Nat.eq_of_beq_eq_true e; exact .none
    · cases h
  | .node i a p s x y [.node i' a' p' s' x' y' ks' cs'] cs, rest, names, h => by
    unfold parameterNames at h; simp only at h
    split at h
    · next e => simp only [Bool.or_eq_true, Nat.beq_eq] at e; exact .child (by omega) (parameterNames_reads _ _ _ h)
    · cases h
  | .node i a p s x y [.node i' a' p' s' x' y' ks' cs', .absent] cs, rest, names, h => by
    unfold parameterNames at h; simp only at h
    split at h
    · next e hn => cases h; obtain rfl := Nat.eq_of_beq_eq_true e; exact .name hn
    · cases h
  | .node i a p s x y [.node i' a' p' s' x' y' ks' cs', .term u v] cs, rest, names, h => by
    unfold parameterNames at h; simp only at h
    split at h
    · next e => obtain rfl := Nat.eq_of_beq_eq_true e; exact .comma (parameterNames_reads _ _ _ h)
    · cases h
  | .node i a p s x y [l, .term u v, m] cs, rest, names, h => by
    unfold parameterNames at h; simp only at h
    split at h
    · next between e hm => obtain rfl := Nat.eq_of_beq_eq_true e; exact .more (parameterNames_reads _ _ _ hm) (parameterNames_reads _ _ _ h)
    · cases h
  | .absent, _, _, h | .term _ _, _, _, h | .node _ _ _ _ _ _ [.absent] _, _, _, h | .node _ _ _ _ _ _ [.term _ _] _, _, _, h | .node _ _ _ _ _ _ [.absent, _] _, _, _, h |
    .node _ _ _ _ _ _ [.term _ _, _] _, _, _, h | .node _ _ _ _ _ _ [.node .., .node ..] _, _, _, h | .node _ _ _ _ _ _ [_, .absent, _] _, _, _, h |
    .node _ _ _ _ _ _ [_, .node .., _] _, _, _, h | .node _ _ _ _ _ _ (_ :: _ :: _ :: _ :: _) _, _, _, h => by
    unfold parameterNames at h; first | cases h | (simp only at h; cases h)

omit has in
theorem nameOfBinding_keeps {t : Ref} {n : ParseNode} {s : M.Str} (h : nameOfBinding σ t n = some s) (hk : Keeps σ σ') : nameOfBinding σ' t n = some s := by
  unfold nameOfBinding at h ⊢
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  obtain ⟨_, _, _, _, _, _, k, rfl, hn⟩ := nameOfIdentifier_is h
  show nameOf σ' t _ = some s
  unfold nameOf at hn ⊢
  split at hn
  case h_2 => cases hn
  next text ht => rw [hk.field ht nofun]; exact hn

omit has in
theorem Reads.keeps {t : Ref} {n : ParseNode} {rest names : List M.Str} (h : Reads σ t n rest names) (hk : Keeps σ σ') : Reads σ' t n rest names := by
  induction h with
  | none => exact .none
  | child ha _ ih => exact .child ha ih
  | name h => exact .name (nameOfBinding_keeps h hk)
  | comma _ ih => exact .comma ih
  | more _ _ ih₁ ih₂ => exact .more ih₁ ih₂

/-- §8.2.1: BoundNames of |FormalParameters| that are names alone is a List of these names. -/
theorem names_are {t : Ref} {n : ParseNode} {rest names : List M.Str} (h : Reads σ t n rest names) : ∀ σ', Keeps σ σ' →
    ∃ own, names = own ++ rest ∧ (∃ i a p s x y ks cs, n = .node i a p s x y ks cs) ∧ Does P H σ' n%"BoundNames" t n fun v τ => IsNames τ v own := by
  induction h with
  | none =>
    intro σ' _
    have at_ := has.fetch (a := n%"BoundNames@FormalParameters.1") (by decide)
    refine ⟨[], rfl, ⟨_, _, _, _, _, _, _, _, rfl⟩, names_by_rule has (proc := n%"BoundNames@FormalParameters.1") (kids := []) (by decide) (by decide) rfl rfl rfl rfl (.ret' (at_ 0) fun E => ?_)⟩
    obtain ⟨r, τ, he, hl⟩ := newList_makes σ' ([] : List (Value M))
    exact ⟨_, τ, he, .list hl, r, rfl, listOf_made hl⟩
  | child ha _ ih =>
    intro σ' hk
    obtain ⟨own, e, _, inner⟩ := ih σ' hk
    refine ⟨own, e, ⟨_, _, _, _, _, _, _, _, rfl⟩, ?_⟩
    rcases ha with rfl | rfl | rfl | rfl <;> exact names_by_child has (by decide) rfl (.inl rfl) inner
  | comma _ ih =>
    intro σ' hk
    obtain ⟨own, e, _, inner⟩ := ih σ' hk
    exact ⟨own, e, ⟨_, _, _, _, _, _, _, _, rfl⟩, names_by_child has (by decide) rfl (.inr ⟨_, _, rfl⟩) inner⟩
  | @name _ _ _ _ _ _ k _ _ h =>
    intro σ' hk
    have h' := nameOfBinding_keeps h hk
    have inner := name_of_binding (H := H) has h'
    obtain ⟨i', a', p', s', x', y', ks', cs', rfl⟩ : ∃ i' a' p' s' x' y' ks' cs', k = .node i' a' p' s' x' y' ks' cs' := by
      unfold nameOfBinding at h
      split at h
      · exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      · cases h
    have at_ := has.fetch (a := n%"BoundNames@SingleNameBinding.1") (by decide)
    exact ⟨[_], rfl, ⟨_, _, _, _, _, _, _, _, rfl⟩, names_by_rule has (proc := n%"BoundNames@SingleNameBinding.1") (kids := [0]) (by decide) (by decide) rfl rfl rfl rfl
      (.sdo (at_ 0) rfl inner fun v σ₁ hk₁ ⟨r, e, hr⟩ => by subst e; exact .ret (at_ 1) (fun E => rfl) (.refl _) ⟨r, rfl, hr⟩)⟩
  | more _ _ ih₁ ih₂ =>
    intro σ' hk
    obtain ⟨own₁, rfl, ⟨_, _, _, _, _, _, _, _, rfl⟩, _⟩ := ih₁ σ' hk
    obtain ⟨own₂, rfl, ⟨_, _, _, _, _, _, _, _, rfl⟩, inner₂⟩ := ih₂ σ' hk
    have at_ := has.fetch (a := n%"BoundNames@FormalParameterList.2") (by decide)
    refine ⟨own₂ ++ own₁, by rw [List.append_assoc], ⟨_, _, _, _, _, _, _, _, rfl⟩, names_by_rule has (proc := n%"BoundNames@FormalParameterList.2") (kids := [0, 2]) (by decide) (by decide)
      rfl rfl rfl rfl (.sdo (at_ 0) rfl inner₂ fun v σ₁ k₁ ⟨r₂, e, h₂⟩ => ?_)⟩
    subst e
    obtain ⟨own', e', _, inner₁⟩ := ih₁ σ₁ (hk.trans k₁)
    obtain rfl := List.append_cancel_right e'
    refine .sdo (at_ 1) rfl inner₁ fun v σ₂ k₂ ⟨r₁, e, h₁⟩ => ?_
    subst e
    refine .ret' (at_ 2) fun E => ?_
    obtain ⟨r, σ₃, h₃, l₃⟩ := ListCorrect.concatenates E σ₂ [r₂, r₁]
    refine ⟨.list r, σ₃, h₃, .list l₃, r, rfl, ?_⟩
    have := listOf_made l₃
    rwa [show [r₂, r₁].flatMap (M.elems σ₂) = M.elems σ₂ r₂ ++ (M.elems σ₂ r₁ ++ []) from rfl, (listOf_is (listOf_keeps h₂ k₂)).2, (listOf_is h₁).2, List.append_nil, ← List.map_append] at this

/-! ## An argument becomes a property (§10.4.4.7, steps 14 and 15) -/

omit has in
/-- [[DefineOwnProperty]] of the arguments object, by its table. -/
theorem _root_.EcmaEngine.ShortcutCorrect.Arguments.IsArguments.method {o map : Ref} (is : IsArguments σ o map) (E : Env M) (_ : E.prog = P) :
    internalMethodOf E σ o n%"DefineOwnProperty" = .alg n%"arguments exotic object.[[DefineOwnProperty]]" := by unfold internalMethodOf; rw [is.defines]

/-- CreateDataPropertyOrThrow (§7.3.7) with a new property of the arguments object. -/
theorem creates_argument {o map : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} (is : ∀ {τ : M.Store}, Keeps σ τ → IsArguments τ o map) (new : M.prop σ o k = none) (there : There σ o)
    (get : hasOrdinary σ map n%"GetOwnProperty" = true) (free : M.prop σ map k = none) (at_map : There σ map) :
    EndsIn P H cx ag σ n%"CreateDataPropertyOrThrow" [.obj o, k.val, v.val] fun x σ' => x = .normal (.enum n%"unused") ∧ ∃ τ, Keeps σ τ ∧ σ' = M.setProp τ o k (.data v true true true) := by
  have at_ := has.fetch (a := n%"CreateDataPropertyOrThrow") (by decide)
  have at₁ := has.properties.fetch (a := n%"CreateDataProperty") (by decide)
  let fs : List (Name × Value M) := [(n%"Value", v.val), (n%"Writable", .bool true), (n%"Enumerable", .bool true), (n%"Configurable", .bool true)]
  let d := (M.alloc σ n%"Property Descriptor" fs).1
  let τ := (M.alloc σ n%"Property Descriptor" fs).2
  have hk : Keeps σ τ := .alloc _ _ _
  have inner : EndsIn P H cx ag σ n%"CreateDataProperty" [.obj o, k.val, v.val] fun x σ' => x = .normal (.bool true) ∧ σ' = M.setProp τ o k (.data v true true true) := by
    refine ⟨_, has.properties.steps n%"CreateDataProperty" (by decide), rfl, rfl, .eval (at₁ 0) (v := .record d) (σ' := τ) (fun E _ => eval_record (vs := [v.val, .bool true, .bool true, .bool true]) rfl
      (evalAll_cons (eval_var rfl (value_there v)) rfl)) (.internal (at₁ 1) (vs := [k.val, .record d]) (fun E _ => rfl) rfl (is hk).method (arguments_defines has (is hk) ((kept_prop hk there k).trans new)
        (by rw [hasOrdinary_same (kept_field hk at_map _)]; exact get) ((kept_prop hk at_map k).trans free) (made_full σ v true true true)) fun x σ₁ ⟨e, k'⟩ => ?_)⟩
    subst e
    exact .unwrap (at₁ 2) rfl (.ret (at₁ 3) (fun E _ => rfl) ⟨rfl, k'⟩)
  refine ⟨_, has.steps n%"CreateDataPropertyOrThrow" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o, k.val, v.val]) (fun E _ => rfl) inner fun x σ₁ ⟨e, k'⟩ => ?_⟩
  subst e
  exact .unwrap (at_ 1) rfl (.no (at_ 2) (fun E _ => rfl) (.ret (at_ 4) (fun E _ => rfl) ⟨rfl, τ, hk, k'⟩))

/-- A property of the arguments object that DefinePropertyOrThrow makes. -/
theorem defines_argument {o map : Ref} {k : Key M.toSorts} {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool} (is : IsArguments σ o map) (new : M.prop σ o k = none)
    (get : hasOrdinary σ map n%"GetOwnProperty" = true) (free : M.prop σ map k = none) (hd : IsFull σ d v w e c) :
    EndsIn P H cx ag σ n%"DefinePropertyOrThrow" [.obj o, k.val, .record d] fun x σ' => x = .normal (.enum n%"unused") ∧ σ' = M.setProp σ o k (.data v w e c) :=
  define_or_throw has is.method (arguments_defines has is new get free hd)

/-! ## The keys of the objects -/

/-- A key that is an index. -/
def IsIndex (k : Key M.toSorts) (i : Nat) : Prop := ∃ s, k = .str s ∧ Prim.arrayIndex? s = some i

omit has in
theorem indexText_is {i : Nat} {s : M.Str} (h : indexText (M := M) i = some s) : textOfNumber (M := M) (M.numOf (.int i)) = some s ∧ IsIndex (M := M) (.str s) i := by
  unfold indexText at h
  cases hs : textOfNumber (M := M) (M.numOf (.int i)) with
  | none => rw [hs] at h; cases h
  | some s' =>
  rw [hs] at h
  unfold readAs at h
  simp only at h
  split at h
  case h_2 => cases h
  next j hj =>
  split at h
  · next e => cases h; obtain rfl := Nat.eq_of_beq_eq_true e; exact ⟨rfl, s, rfl, hj⟩
  · cases h

omit has in
/-- What `argumentProps` says of one argument more. -/
theorem argumentProps_cons {i : Nat} {v : Value M} {vs : List (Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : argumentProps i (v :: vs) = some ps) :
    ∃ s w ps', indexText (M := M) i = some s ∧ v.language? = some w ∧ argumentProps (i + 1) vs = some ps' ∧ ps = (.str s, .data w true true true) :: ps' := by
  unfold argumentProps at h
  split at h
  · next w ps' hv hp =>
    cases hs : indexText (M := M) i with
    | none => rw [hs] at h; cases h
    | some s => rw [hs] at h; cases h; exact ⟨s, w, ps', rfl, hv, hp, rfl⟩
  · cases h

omit has in
/-- What `keysOfMapped` says of one parameter more. -/
theorem keysOfMapped_cons {i : Nat} {name : M.Str} {rest : List (Nat × M.Str)} {ks : List (M.Str × M.Str)} (h : keysOfMapped ((i, name) :: rest) = some ks) :
    ∃ k ks', indexText (M := M) i = some k ∧ keysOfMapped rest = some ks' ∧ ks = (k, name) :: ks' := by
  unfold keysOfMapped at h
  split at h
  · next ks' hr =>
    cases hs : indexText (M := M) i with
    | none => rw [hs] at h; cases h
    | some k => rw [hs] at h; cases h; exact ⟨k, ks', rfl, hr, rfl⟩
  · cases h

omit has in
theorem IsIndex.apart {k k' : Key M.toSorts} {i j : Nat} (h : IsIndex k i) (h' : IsIndex k' j) (ne : i ≠ j) : M.keyIs k k' = false := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨t, rfl, ht⟩ := h'
  refine Bool.eq_false_iff.2 fun e => ne ?_
  cases key_eq e
  exact Option.some.inj (hs.symm.trans ht)

omit has in
/-- The properties of the arguments are at the indices from `i` on. -/
theorem argumentProps_keys : ∀ {vs : List (Value M)} {i : Nat} {ps : List (Key M.toSorts × Property M.toSorts)}, argumentProps i vs = some ps → ∀ q ∈ ps, ∃ j, IsIndex q.1 j ∧ i ≤ j
  | [], _, _, h, q, hq => by cases h; exact absurd hq List.not_mem_nil
  | v :: vs, i, ps, h, q, hq => by
    obtain ⟨s, w, ps', hs, _, hp, rfl⟩ := argumentProps_cons h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨i, (indexText_is hs).2, Nat.le_refl i⟩
    · obtain ⟨j, hj, le⟩ := argumentProps_keys hp q hq; exact ⟨j, hj, by omega⟩

/-! ## The loops -/

omit has in
/-- What an object with the slots of an arguments object is. -/
theorem fields_arguments {o op map el : Ref} {ps : List (Key M.toSorts × Property M.toSorts)} (h : M.contents σ o = objectOf (argumentFields op map el) ps) : IsArguments σ o map := by
  have at_ := field_objectOf h
  refine ⟨kind_objectOf h, at_ _, at_ _, ?_, at_ _, at_ _⟩
  unfold hasOrdinary; rw [at_]; rfl

omit has in
theorem fields_map {map el : Ref} {ps : List (Key M.toSorts × Property M.toSorts)} (h : M.contents σ map = objectOf (mapFields el) ps) : IsPlain σ map true ∧ hasOrdinary σ map n%"DefineOwnProperty" = true := by
  have at_ := field_objectOf h
  refine ⟨⟨kind_objectOf h, ?_, ?_, at_ _⟩, ?_⟩ <;> (unfold hasOrdinary; rw [at_]; rfl)

/-- The first loop: a property for each argument. `values` are all of them, and those from the index `i` on are left. -/
theorem each_argument {σ₀ : M.Store} {r o op map el em : Ref} {values : List (Value M)} {rest : List (Ref × Contents M.toSorts)} {Q : Value M → M.Store → Prop} (hr : values ≠ [] → IsList σ₀ r values) :
    ∀ (vs : List (Value M)) (i : Nat) (ps done : List (Key M.toSorts × Property M.toSorts)) (τ : M.Store) (L : Locals M), argumentProps i vs = some ps → values.drop i = vs → (∀ q ∈ done, ∃ j, IsIndex q.1 j ∧ j < i) →
      News σ₀ τ ((o, objectOf (argumentFields op map el) done) :: (map, objectOf (mapFields em) []) :: rest) → L.size = 17 → local? L 2 = .list r → local? L 4 = Prim.nat values.length → local? L 5 = .obj o →
      local? L 9 = Prim.nat i →
      (∀ (τ' : M.Store) (L' : Locals M), News σ₀ τ' ((o, objectOf (argumentFields op map el) (done ++ ps)) :: (map, objectOf (mapFields em) []) :: rest) → L'.size = 17 →
        (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 15 → y ≠ 16 → local? L' y = local? L y) → (∀ s, s ≠ o → There τ s → M.contents τ' s = M.contents τ s) → Ends P H cx ag K τ' n%"CreateMappedArgumentsObject" 21 L' Q) →
      Ends P H cx ag K τ n%"CreateMappedArgumentsObject" 13 L Q := by
  have at_ := has.fetch (a := n%"CreateMappedArgumentsObject") (by decide)
  intro vs
  induction vs with
  | nil =>
    intro i ps done τ L hp hd _ n hs h2 h4 h5 h9 next
    cases hp
    have le : values.length ≤ i := List.drop_eq_nil_iff.1 hd
    refine .no (at_ 13) (fun E _ => (Dates.test_compare .lt (a := i) (b := values.length) (eval_var h9 nofun) (eval_var h4 nofun)).trans ?_) (next τ L (by rw [List.append_nil]; exact n) hs (fun _ _ _ _ _ => rfl) fun _ _ _ => rfl)
    exact congrArg (Res.ok · τ) (decide_eq_false (by omega))
  | cons v vs ih =>
    intro i ps done τ L hp hd hk n hs h2 h4 h5 h9 next
    obtain ⟨s, w, ps', hi, hv, hp', rfl⟩ := argumentProps_cons hp
    obtain rfl := Val.language?_eq_some.1 hv
    obtain ⟨text, index⟩ := indexText_is hi
    have lt : i < values.length := by
      rcases Nat.lt_or_ge i values.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at hd; cases hd
    have here : values[i]? = some w.val := by
      have := congrArg (·[0]?) hd
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
    refine .yes (at_ 13) (fun E _ => (Dates.test_compare .lt (a := i) (b := values.length) (eval_var h9 nofun) (eval_var h4 nofun)).trans (congrArg (Res.ok · τ) (decide_eq_true (by omega)))) ?_
    refine .eval (at_ 14) (v := w.val) (σ' := τ) (fun E _ => Keys.eval_index h2 (eval_var h9 nofun) ((hr fun e => by rw [e] at lt; exact absurd lt (Nat.not_lt_zero i)).keeps n.keeps) here) ?_
    refine .gives (at_ 15) (vs := [.num (M.numOf (.int i))]) (fun E _ => ?_) (Keys.string_of_number has.properties.keys text).endsIn fun x τ₁ ⟨e, k₁⟩ => ?_
    · refine evalArgs_one (v := .num (M.numOf (.int i))) (σ' := τ) ?_ rfl
      exact Dates.eval_prim (vs := [Prim.nat i]) (args_var (by locals) rfl)
    subst e
    refine .must (at_ 16) (local?_same _ (by simp only [size_setLocal]; omega)) ?_
    have n₁ := n.aside k₁
    have obj := (n₁.has _ (.head _)).1
    have mapped := (n₁.has _ (.tail _ (.head _))).1
    have fresh : ∀ q ∈ done, M.keyIs (.str s) q.1 = false := fun q hq => by obtain ⟨j, hj, l⟩ := hk q hq; exact index.apart hj (by omega)
    refine .gives (at_ 17) (vs := [.obj o, (Key.str s).val, w.val]) (fun E _ => ?_) (creates_argument has (k := .str s) (fun {τ₂} hk₂ => fields_arguments ((hk₂ o (n₁.there (.head _))).trans obj)) ((prop_objectOf obj _).trans (propertyIn_none fresh))
      (n₁.there (.head _)) (fields_map mapped).1.get ((prop_objectOf mapped _).trans (propertyIn_none nofun)) (n₁.there (.tail _ (.head _)))) fun x τ₂ ⟨e, τ₃, k₃, e₂⟩ => ?_
    · exact args_var (by locals) (args_var (by locals) (args_var (by locals) rfl))
    subst e; subst e₂
    refine .must (at_ 18) (local?_same _ (by simp only [size_setLocal]; omega)) ?_
    have n₃ := n₁.aside k₃
    have n₄ : News σ₀ (M.setProp τ₃ o (.str s) (.data w true true true)) ((o, objectOf (argumentFields op map el) (done ++ [(.str s, .data w true true true)])) :: (map, objectOf (mapFields em) []) :: rest) :=
      News.change (as := []) n₃ (changed_prop (n₃.has _ (.head _)).1 fresh (.data w true true true)) nofun
    refine .eval (at_ 19) (v := Prim.nat (i + 1)) (fun E _ => Dates.eval_add (a := i) (b := 1) (by the_local) rfl) (.loop (at_ 20) ?_)
    refine ih (i + 1) ps' (done ++ [(.str s, .data w true true true)]) _ _ hp' ?_ ?_ n₄ (by simp only [size_setLocal]; exact hs) (by locals) (by locals) (by locals) (local?_same _ (by simp only [size_setLocal]; omega)) ?_
    · rw [← List.drop_drop, hd]; rfl
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨j, hj, l⟩ := hk q hq; exact ⟨j, hj, by omega⟩
      · rw [List.mem_singleton.1 hq]; exact ⟨i, index, by omega⟩
    · intro τ' L' n' hs' same others
      refine next τ' L' (by rw [List.append_cons]; exact n') hs' (fun y h₁ h₂ h₃ h₄ => (same y h₁ h₂ h₃ h₄).trans ?_) fun u ne hs => ?_
      · simp only [local?_apart _ (Ne.symm h₁), local?_apart _ (Ne.symm h₂), local?_apart _ (Ne.symm h₃), local?_apart _ (Ne.symm h₄)]
      · have kept := k₁.trans k₃
        have at' : M.contents (M.setProp τ₃ o (.str s) (.data w true true true)) u = M.contents τ u := by
          rw [M.laws.setProp_eq τ₃ o _ _ (kind_objectOf (n₃.has _ (.head _)).1) u, ite_eq_right ne]; exact kept u hs
        exact (others u ne (by show M.contents _ u ≠ _; rw [at']; exact hs)).trans at'

/-! ### The getters and setters -/

/-- What the steps make for one parameter that is mapped: the getter and the setter, each with the List of its private elements. -/
def pairOf (proto realm : Ref) (call : AlgId) (env : Ref) (name : M.Str) (g eg s es : Ref) : List (Ref × Contents M.toSorts) :=
  [(s, accessorObject proto realm es call n%"MakeArgSetter#01" 1 name env), (es, listOf []), (g, accessorObject proto realm eg call n%"MakeArgGetter#01" 0 name env), (eg, listOf [])]

/-- A property of the map: the getter and the setter of a parameter. -/
def mappedProperty (k : M.Str) (g s : Ref) : Key M.toSorts × Property M.toSorts := (.str k, .accessor ⟨.obj g, rfl⟩ ⟨.obj s, rfl⟩ false true)

/-- The properties of the map and all that is made for them, one parameter after the other: `made` has the things of the last one in front. -/
inductive Accessors (proto realm : Ref) (call : AlgId) (env : Ref) : (mapped : List (M.Str × M.Str)) → (ps : List (Key M.toSorts × Property M.toSorts)) → (made : List (Ref × Contents M.toSorts)) → Prop where
  | none : Accessors proto realm call env [] [] []
  | more {mapped : List (M.Str × M.Str)} {ps : List (Key M.toSorts × Property M.toSorts)} {made : List (Ref × Contents M.toSorts)} {k name : M.Str} {g eg s es : Ref} (before : Accessors proto realm call env mapped ps made) :
      Accessors proto realm call env (mapped ++ [(k, name)]) (ps ++ [mappedProperty k g s]) (pairOf proto realm call env name g eg s es ++ made)

omit has in
/-- The names of the keys of the map are those of the parameters that are mapped. -/
theorem Accessors.keys {proto realm : Ref} {call : AlgId} {env : Ref} {mapped : List (M.Str × M.Str)} {ps : List (Key M.toSorts × Property M.toSorts)} {made : List (Ref × Contents M.toSorts)}
    (h : Accessors proto realm call env mapped ps made) : ps.map (·.1) = mapped.map fun p => .str p.1 := by
  induction h with
  | none => rfl
  | more _ ih => rw [List.map_append, List.map_append, ih]; rfl

omit has in
/-- A name is among others when a String with the same code units is. -/
theorem isAmong_names (name : M.Str) (names : List M.Str) : isAmong (M := M) (.str name) (names.map .str) = names.any (M.strIs name) := by
  rw [isAmong_eq, List.any_map]; rfl

omit has in
/-- An element more in a List. -/
theorem push_list {r : Ref} {vs : List (Value M)} (kind : M.kind σ r ≠ none) (h : M.elems σ r = vs) (v : Value M) : M.kind (M.push σ r v) r ≠ none ∧ M.elems (M.push σ r v) r = vs ++ [v] := by
  have at_ := (M.laws.push_eq σ r v kind r).trans (ite_eq_left rfl)
  exact ⟨by rw [show M.kind (M.push σ r v) r = M.kind σ r from congrArg Contents.kind at_]; exact kind, (congrArg Contents.elems at_).trans (by rw [h])⟩

omit has in
/-- `lastOnes` from the last parameter back: one more in front of the names that are behind it. -/
theorem lastOnes_cons (count i : Nat) (name : M.Str) (names : List M.Str) :
    lastOnes count i (name :: names) = lastOnes count (i + 1) names ++ if Nat.blt i count && !names.any (M.strIs name) then [(i, name)] else [] := by
  conv => lhs; unfold lastOnes
  cases Nat.blt i count && !names.any (M.strIs name) <;> simp

omit has in
/-- A new Property Descriptor of an accessor property, as the last step of the loop writes it. -/
theorem made_accessor (σ : M.Store) (g s : LanguageValue M.toSorts) (e c : Bool) :
    IsAccessor (M.alloc σ n%"Property Descriptor" [(n%"Set", s.val), (n%"Get", g.val), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]).2
      (M.alloc σ n%"Property Descriptor" [(n%"Set", s.val), (n%"Get", g.val), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]).1 g s e c := by
  have at_ (f : Name) := descriptor_new σ [(n%"Set", s.val), (n%"Get", g.val), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)] f (by simp only [List.map_cons, List.map_nil]; decide)
  exact ⟨congrArg Contents.kind (alloc_has ..), (at_ _).trans rfl, (at_ _).trans rfl, (at_ _).trans rfl, (at_ _).trans rfl⟩

omit has in
/-- The key of each parameter in a list of those that are mapped. -/
theorem keysOfMapped_append : ∀ {xs ys : List (Nat × M.Str)} {ks : List (M.Str × M.Str)}, keysOfMapped (xs ++ ys) = some ks → ∃ as bs, keysOfMapped xs = some as ∧ keysOfMapped ys = some bs ∧ ks = as ++ bs
  | [], ys, ks, h => ⟨[], ks, rfl, h, rfl⟩
  | (i, n) :: xs, ys, ks, h => by
    obtain ⟨k, rest, hk, hr, rfl⟩ := keysOfMapped_cons h
    obtain ⟨as, bs, ha, hb, e⟩ := keysOfMapped_append hr
    exact ⟨(k, n) :: as, bs, by unfold keysOfMapped; rw [ha, hk]; rfl, hb, by rw [e]; rfl⟩

omit has in
/-- All keys of parameters are indices, each that of its parameter, and the parameters are those from `i` on. -/
theorem lastOnes_from : ∀ {names : List M.Str} {count i : Nat} {p : Nat × M.Str}, p ∈ lastOnes count i names → i ≤ p.1
  | [], _, _, _, h => absurd h List.not_mem_nil
  | n :: names, count, i, p, h => by
    rw [lastOnes_cons] at h
    rcases List.mem_append.1 h with h | h
    · have := lastOnes_from h; omega
    · split at h
      · rw [List.mem_singleton.1 h]; exact Nat.le_refl i
      · exact absurd h List.not_mem_nil

omit has in
theorem keysOfMapped_index : ∀ {xs : List (Nat × M.Str)} {ks : List (M.Str × M.Str)}, keysOfMapped xs = some ks → ∀ k ∈ ks, ∃ p ∈ xs, IsIndex (M := M) (.str k.1) p.1
  | [], _, h, k, hk => by cases h; exact absurd hk List.not_mem_nil
  | (i, n) :: xs, ks, h, k, hk => by
    obtain ⟨s, rest, hs, hr, rfl⟩ := keysOfMapped_cons h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, .head _, (indexText_is hs).2⟩
    · obtain ⟨p, hp, hi⟩ := keysOfMapped_index hr k hk; exact ⟨p, .tail _ hp, hi⟩

/-! ### The loop over the parameters (§10.4.4.7, steps 17 to 19) -/

omit has in
/-- Whether a List has a value in it, which are both in locals. -/
theorem test_contains {E : Env M} {L : Locals M} {a b : Nat} {r : Ref} {v : Value M} (ha : local? L a = .list r) (hb : local? L b = v) (there : v ≠ .absent) :
    test E L (.contains (.var a) (.var b)) σ = .ok (isAmong v (M.elems σ r)) σ := by
  show containsOf (evalAll E L [.var a, .var b] σ) = _
  rw [evalAll_two (eval_var ha nofun) (eval_var hb there)]; rfl

omit has in
theorem changed_push {r : Ref} {es : List (Value M)} (h : M.contents σ r = listOf es) (v : Value M) : M.Changed σ (M.push σ r v) r (listOf (es ++ [v])) := fun s => by
  have kind : M.kind σ r ≠ none := by rw [show M.kind σ r = some n%"List" from congrArg Contents.kind h]; exact nofun
  rw [M.laws.push_eq σ r v kind s, h, show M.elems σ r = es from congrArg Contents.elems h]; rfl

omit has in
/-- The parameters behind a place in the list have their keys, too. -/
theorem keys_at {names : List M.Str} {count : Nat} {all : List (M.Str × M.Str)} (h : keysOfMapped (lastOnes count 0 names) = some all) (i : Nat) (hi : i ≤ names.length) :
    ∃ ks, keysOfMapped (lastOnes count i (names.drop i)) = some ks := by
  suffices ∃ front, lastOnes count 0 names = lastOnes count i (names.drop i) ++ front by
    obtain ⟨front, e⟩ := this
    rw [e] at h
    obtain ⟨as, _, ha, _⟩ := keysOfMapped_append h
    exact ⟨as, ha⟩
  induction i with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ i ih =>
    obtain ⟨front, e⟩ := ih (by omega)
    rw [List.drop_eq_getElem_cons (by omega), lastOnes_cons, List.append_assoc] at e
    exact ⟨_, e⟩

omit has in
/-- One parameter more, with its key when it is mapped. -/
theorem keys_next {names : List M.Str} {name : M.Str} {count i : Nat} {mapped ks : List (M.Str × M.Str)} (h : keysOfMapped (lastOnes count (i + 1) names) = some mapped)
    (hks : keysOfMapped (lastOnes count i (name :: names)) = some ks) :
    (Nat.blt i count && !names.any (M.strIs name)) = false ∧ ks = mapped ∨ (Nat.blt i count && !names.any (M.strIs name)) = true ∧ ∃ k, indexText (M := M) i = some k ∧ ks = mapped ++ [(k, name)] := by
  rw [lastOnes_cons] at hks
  cases hb : Nat.blt i count && !names.any (M.strIs name) with
  | false => rw [hb, ite_eq_right Bool.false_ne_true, List.append_nil, h] at hks; cases hks; exact .inl ⟨rfl, rfl⟩
  | true =>
    rw [hb, ite_eq_left rfl] at hks
    obtain ⟨as, bs, ha, hb', rfl⟩ := keysOfMapped_append hks
    rw [h] at ha; cases ha
    obtain ⟨k, rest, hk, hr, rfl⟩ := keysOfMapped_cons hb'
    cases hr; exact .inr ⟨rfl, k, hk, rfl⟩

omit has in
/-- What two steps make behind the others can stand in front of them, the last one first. -/
theorem in_front {α : Type} (a b : α) (old : List α) (g eg s es : α) : (((a :: b :: old) ++ [g, eg]) ++ [s, es]).Perm (a :: b :: (s :: es :: g :: eg :: old)) := by
  have first : ((old ++ [g, eg]) ++ [s, es]).Perm ([s, es] ++ (old ++ [g, eg])) := List.perm_append_comm
  have second : (old ++ [g, eg]).Perm ([g, eg] ++ old) := List.perm_append_comm
  exact .cons a (.cons b (first.trans (List.Perm.append_left [s, es] second)))

/-- The second loop: a getter and a setter for each parameter that is the last one of its name, from the last one back. `i` parameters are left, and the names of those behind them are in the List `rl`. -/
theorem each_parameter {σ₀ : M.Store} {context realm proto env map em rn rl : Ref} {others : List Ref} {call : AlgId} {names : List M.Str} {count : Nat} {all : List (M.Str × M.Str)}
    {rest : List (Ref × Contents M.toSorts)} {Q : Value M → M.Store → Prop} (at_realm : InRealm σ₀ context realm proto)
    (hc : (P.objects.find? n%"built-in function object").bind (find? n%"Call") = some call) (hall : keysOfMapped (lastOnes count 0 names) = some all) (away : rn ≠ rl ∧ rn ≠ map) :
    ∀ (i : Nat) (mapped : List (M.Str × M.Str)) (ps : List (Key M.toSorts × Property M.toSorts)) (made : List (Ref × Contents M.toSorts)) (seen : List M.Str) (τ : M.Store) (L : Locals M), i ≤ names.length →
      keysOfMapped (lastOnes count i (names.drop i)) = some mapped → (∀ x : M.Str, seen.any (M.strIs x) = (names.drop i).any (M.strIs x)) → Accessors proto realm call env mapped ps made →
      News σ₀ τ ((rl, listOf (seen.map .str)) :: (map, objectOf (mapFields em) ps) :: (made ++ rest)) → M.contents τ rn = listOf (names.map .str) → L.size = 17 → local? L 3 = .record env →
      local? L 4 = Prim.nat count → local? L 6 = .obj map → local? L 7 = .list rn → local? L 9 = Dates.int ((i : Int) - 1) → local? L 11 = .list rl →
      (∀ (τ' : M.Store) (L' : Locals M) (seen' : List M.Str) (ps' : List (Key M.toSorts × Property M.toSorts)) (made' : List (Ref × Contents M.toSorts)), Accessors proto realm call env all ps' made' →
        News σ₀ τ' ((rl, listOf (seen'.map .str)) :: (map, objectOf (mapFields em) ps') :: (made' ++ rest)) → L'.size = 17 →
        (∀ y, y ≠ 9 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → local? L' y = local? L y) → Ends P H (context :: others) ag K τ' n%"CreateMappedArgumentsObject" 38 L' Q) →
      Ends P H (context :: others) ag K τ n%"CreateMappedArgumentsObject" 25 L Q := by
  have at_ := has.fetch (a := n%"CreateMappedArgumentsObject") (by decide)
  intro i
  induction i with
  | zero =>
    intro mapped ps made seen τ L _ hk _ acc n _ hs _ _ _ _ h9 _ next
    rw [List.drop_zero, hall] at hk
    cases hk
    exact .no (at_ 25) (fun E _ => Dates.test_compare .ge (a := -1) (b := 0) (eval_var h9 nofun) rfl) (next τ L seen ps made acc n hs fun _ _ _ _ _ _ _ => rfl)
  | succ i ih =>
    intro mapped ps made seen τ L le hk same acc n hn hs h3 h4 h6 h7 h9 h11 next
    have lt : i < names.length := by omega
    obtain ⟨name, here⟩ : ∃ name, names[i]? = some name := ⟨names[i], List.getElem?_eq_getElem lt⟩
    have split : names.drop i = name :: names.drop (i + 1) := by rw [List.drop_eq_getElem_cons lt, Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans here)]
    have h9' : local? L 9 = Dates.int (i : Int) := h9.trans (congrArg Dates.int (by omega))
    obtain ⟨ks, hks⟩ := keys_at hall i (by omega)
    have way := keys_next hk (split ▸ hks)
    -- the last two steps of a turn, after each of its three ways
    have back : ∀ (ps' : List (Key M.toSorts × Property M.toSorts)) (made' : List (Ref × Contents M.toSorts)) (seen' : List M.Str) (τ₁ : M.Store) (L₁ : Locals M),
        (∀ x : M.Str, seen'.any (M.strIs x) = (names.drop i).any (M.strIs x)) → Accessors proto realm call env ks ps' made' →
        News σ₀ τ₁ ((rl, listOf (seen'.map .str)) :: (map, objectOf (mapFields em) ps') :: (made' ++ rest)) → M.contents τ₁ rn = listOf (names.map .str) → L₁.size = 17 →
        (∀ y, y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → local? L₁ y = local? L y) → Ends P H (context :: others) ag K τ₁ n%"CreateMappedArgumentsObject" 36 L₁ Q := by
      intro ps' made' seen' τ₁ L₁ same' acc' n' hn' hs' alike
      have old (y : Nat) {v w : Value M} (hy : local? L y = v) (a : 9 ≠ y) (b : y ≠ 12) (c : y ≠ 13) (d : y ≠ 14) (e : y ≠ 15) (f : y ≠ 16) : local? (setLocal L₁ 9 w) y = v :=
        (local?_apart _ a).trans ((alike y b c d e f).trans hy)
      refine .eval (at_ 36) (v := Dates.int ((i : Int) - 1)) (σ' := τ₁)
        (fun E _ => Dates.eval_sub (a := i) (b := 1) (eval_var ((alike 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9') nofun) rfl) (.loop (at_ 37) ?_)
      refine ih ks ps' made' seen' τ₁ _ (by omega) hks same' acc' n' hn' (by rw [size_setLocal]; exact hs') (old 3 h3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (old 4 h4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (old 6 h6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (old 7 h7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (local?_same _ (by rw [hs']; decide)) (old 11 h11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
      intro τ' L' seen'' ps'' made'' a'' n'' hs'' same''
      exact next τ' L' seen'' ps'' made'' a'' n'' hs'' fun y h₁ h₂ h₃ h₄ h₅ h₆ => (same'' y h₁ h₂ h₃ h₄ h₅ h₆).trans ((local?_apart _ (Ne.symm h₁)).trans (alike y h₂ h₃ h₄ h₅ h₆))
    refine .yes (at_ 25) (fun E _ => (Dates.test_compare .ge (a := i) (b := 0) (eval_var h9' nofun) rfl).trans (congrArg (Res.ok · τ) (decide_eq_true (by omega)))) ?_
    refine .eval (at_ 26) (v := .str name) (σ' := τ) (fun E _ => Keys.eval_index h7 (eval_var h9' nofun) (listOf_is hn) (by rw [List.getElem?_map, here]; rfl)) ?_
    have list := (n.has _ (.head _)).1
    refine .branch (at_ 27) (b := !(names.drop (i + 1)).any (M.strIs name)) (fun E _ => ?_) (fun isNew => ?_) (fun isOld => ?_)
    · refine test_not (b := (names.drop (i + 1)).any (M.strIs name)) ((test_contains (r := rl) (v := .str name) ((local?_apart _ (by decide)).trans h11) (local?_same _ (by rw [hs]; decide)) nofun).trans ?_)
      rw [show M.elems τ rl = seen.map .str from congrArg Contents.elems list, isAmong_names, same]
    · -- a name that no parameter behind this one has
      have alone : (names.drop (i + 1)).any (M.strIs name) = false := by revert isNew; cases (names.drop (i + 1)).any (M.strIs name) <;> decide
      have seen' : ∀ x : M.Str, (seen ++ [name]).any (M.strIs x) = (names.drop i).any (M.strIs x) := fun x => by
        rw [split, List.any_cons, List.any_append, same, List.any_cons, List.any_nil, Bool.or_false, Bool.or_comm]
      have more : (seen ++ [name]).map (Val.str (S := M.toSorts)) = seen.map .str ++ [.str name] := by rw [List.map_append]; rfl
      have pushed : News σ₀ (M.push τ rl (.str name)) ((rl, listOf ((seen ++ [name]).map .str)) :: (map, objectOf (mapFields em) ps) :: (made ++ rest)) := by
        rw [more]; exact News.change (as := []) n (changed_push list (.str name)) nofun
      have hn₁ : M.contents (M.push τ rl (.str name)) rn = listOf (names.map .str) := ((changed_push list (.str name)) rn).trans ((ite_eq_right away.1).trans hn)
      have hs₁ : (setLocal L 12 (.str name)).size = 17 := by rw [size_setLocal]; exact hs
      refine .act (at_ 28) (vs := [.str name, .list rl]) (σ' := M.push τ rl (.str name)) (fun E _ => args_var (local?_same _ (by rw [hs]; decide)) (args_var ((local?_apart _ (by decide)).trans h11) rfl)) (fun E _ => rfl) ?_
      refine .branch (at_ 29) (b := Nat.blt i count) (fun E _ => ?_) (fun inside => ?_) (fun outside => ?_)
      · refine (Dates.test_compare .lt (a := i) (b := count) (eval_var ((local?_apart _ (by decide)).trans h9') nofun) (eval_var ((local?_apart _ (by decide)).trans h4) nofun)).trans (congrArg (Res.ok · _) ?_)
        rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]; omega
      · -- it got an argument: a getter, a setter, and a property of the map
        obtain ⟨k, hkey, rfl⟩ : ∃ k, indexText (M := M) i = some k ∧ ks = mapped ++ [(k, name)] := by
          rcases way with ⟨h, _⟩ | ⟨_, h⟩
          · rw [inside, alone] at h; cases h
          · exact h
        obtain ⟨text, index⟩ := indexText_is hkey
        refine .gives (at_ 30) (vs := [.str name, .record env]) (fun E _ => args_var (local?_same _ (by rw [hs]; decide)) (args_var ((local?_apart _ (by decide)).trans h3) rfl)) (make_getter has (at_realm.keeps pushed.keeps) hc)
          fun x τ₁ ⟨g, eg, e, n₁⟩ => ?_
        subst e
        refine .gives (at_ 31) (vs := [.str name, .record env])
          (fun E _ => args_var ((local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide))) (args_var ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h3)) rfl))
          (make_setter has (at_realm.keeps (pushed.keeps.trans n₁.keeps)) hc) fun x τ₂ ⟨s, es, e, n₂⟩ => ?_
        subst e
        have kept := n₁.keeps.trans n₂.keeps
        -- the four new things stand before what was made for the parameters behind this one
        have both : News σ₀ τ₂ ((rl, listOf ((seen ++ [name]).map .str)) :: (map, objectOf (mapFields em) ps) :: ((pairOf proto realm call env name g eg s es ++ made) ++ rest)) :=
          ((pushed.append n₁).append n₂).perm (in_front ..)
        refine .gives (at_ 32) (vs := [.num (M.numOf (.int i))]) (fun E _ => ?_) (Keys.string_of_number has.properties.keys text).endsIn fun x τ₃ ⟨e, k₃⟩ => ?_
        · refine evalArgs_one (v := .num (M.numOf (.int i))) (σ' := τ₂) ?_ rfl
          exact Dates.eval_prim (vs := [Prim.nat i]) (args_var ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h9'))) rfl)
        subst e
        refine .must (at_ 33) (local?_same _ (by simp only [size_setLocal]; omega)) ?_
        have n₃ := both.aside k₃
        have mapHas : M.contents τ₃ map = objectOf (mapFields em) ps := (n₃.has _ (.tail _ (.head _))).1
        have fresh : ∀ q ∈ ps, M.keyIs (.str k) q.1 = false := fun q hq => by
          have : q.1 ∈ mapped.map fun p => Key.str p.1 := acc.keys ▸ List.mem_map_of_mem hq
          obtain ⟨p, hp, e⟩ := List.mem_map.1 this
          obtain ⟨at', hat, hi⟩ := keysOfMapped_index hk p hp
          rw [← e]
          exact index.apart hi (by have := lastOnes_from hat; omega)
        let gv : LanguageValue M.toSorts := ⟨.obj g, rfl⟩
        let sv : LanguageValue M.toSorts := ⟨.obj s, rfl⟩
        let fs : List (Name × Value M) := [(n%"Set", sv.val), (n%"Get", gv.val), (n%"Enumerable", .bool false), (n%"Configurable", .bool true)]
        let d := (M.alloc τ₃ n%"Property Descriptor" fs).1
        let τ₄ := (M.alloc τ₃ n%"Property Descriptor" fs).2
        have k₄ : Keeps τ₃ τ₄ := .alloc _ _ _
        have n₄ := n₃.aside k₄
        have mapHas₄ : M.contents τ₄ map = objectOf (mapFields em) ps := (n₄.has _ (.tail _ (.head _))).1
        have plain := fields_map mapHas₄
        refine .internalMakes (at_ 34) (vs := [.str k, .record d]) (σ₁ := τ₄) (fun E _ => ?_) rfl (ordinary_method has.properties plain.2 rfl)
          (defines_accessor has (k := .str k) plain.1 ((prop_objectOf mapHas₄ _).trans (propertyIn_none fresh)) (made_accessor τ₃ gv sv false true)) fun x τ₅ ⟨e, e'⟩ => ?_
        · refine args_var (by locals) (args_var (by locals) (evalArgs_one (v := .record d) (σ' := τ₄) ?_ rfl))
          exact eval_record (vs := [sv.val, gv.val, .bool false, .bool true]) rfl (evalAll_cons (by the_local) (evalAll_cons (by the_local) rfl))
        subst e; subst e'
        refine .must (at_ 35) (local?_same _ (by simp only [size_setLocal]; omega)) ?_
        have n₅ : News σ₀ (M.setProp τ₄ map (.str k) (.accessor gv sv false true))
            ((rl, listOf ((seen ++ [name]).map .str)) :: (map, objectOf (mapFields em) (ps ++ [mappedProperty k g s])) :: ((pairOf proto realm call env name g eg s es ++ made) ++ rest)) :=
          News.change (as := [(rl, listOf ((seen ++ [name]).map .str))]) n₄ (changed_prop mapHas₄ fresh (.accessor gv sv false true)) nofun
        have hn₅ : M.contents (M.setProp τ₄ map (.str k) (.accessor gv sv false true)) rn = listOf (names.map .str) := by
          rw [M.laws.setProp_eq τ₄ map _ _ (kind_objectOf mapHas₄) rn, ite_eq_right away.2]
          exact listOf_keeps hn₁ ((kept.trans k₃).trans k₄)
        refine back (ps ++ [mappedProperty k g s]) _ (seen ++ [name]) _ _ seen' (.more acc) n₅ hn₅ (by simp only [size_setLocal]; exact hs) fun y a b c d e => ?_
        simp only [local?_apart _ (Ne.symm a), local?_apart _ (Ne.symm b), local?_apart _ (Ne.symm c), local?_apart _ (Ne.symm d), local?_apart _ (Ne.symm e)]
      · have : ks = mapped := by
          rcases way with ⟨_, e⟩ | ⟨h, _⟩
          · exact e
          · rw [outside] at h; cases h
        subst this
        exact back ps made (seen ++ [name]) _ _ seen' acc pushed hn₁ hs₁ fun y a _ _ _ _ => local?_apart _ (Ne.symm a)
    · have mappedToo : (names.drop (i + 1)).any (M.strIs name) = true := by revert isOld; cases (names.drop (i + 1)).any (M.strIs name) <;> decide
      have : ks = mapped := by
        rcases way with ⟨_, e⟩ | ⟨h, _⟩
        · exact e
        · rw [mappedToo, Bool.not_true, Bool.and_false] at h; cases h
      subst this
      refine back ps made seen τ _ (fun x => ?_) acc n hn (by rw [size_setLocal]; exact hs) fun y a _ _ _ _ => local?_apart _ (Ne.symm a)
      rw [split, List.any_cons, same]
      cases hx : M.strIs x name with
      | false => rfl
      | true => rw [M.laws.strUnits_inj _ _ ((M.laws.strIs_iff _ _).1 hx), mappedToo]; rfl

/-! ## What the function makes -/

omit has in
/-- The function makes for one parameter what the steps make for it. -/
theorem made_function {x : Mapped M} {τ τ₁ : M.Store} {ts : List (Ref × Contents M.toSorts)} {b : AlgId} {count : Nat} {name : M.Str} (n : News τ τ₁ ts) :
    ∃ el, News τ (x.makeAccessor b count name τ₁).2 (((x.makeAccessor b count name τ₁).1, accessorObject x.functionPrototype x.realm el x.call b count name x.env) :: (el, listOf []) :: ts) := by
  let el := (M.alloc τ₁ n%"List" []).1
  let τ₂ := (M.alloc τ₁ n%"List" []).2
  let fs : List (Name × Value M) := functionFields x.functionPrototype x.realm el x.call (.closure b [.str name, .record x.env]) (.str (M.strLit u%""))
  let f := (M.alloc τ₂ n%"Object" fs).1
  let τ₃ := (M.alloc τ₂ n%"Object" fs).2
  have n₁ : News τ τ₂ ((el, listOf []) :: ts) := n.add (M.laws.alloc_new ..) (Keeps.alloc _ _ _) (alloc_has ..) nofun
  have n₂ : News τ τ₃ ((f, objectOf fs []) :: (el, listOf []) :: ts) := n₁.add (M.laws.alloc_new ..) (Keeps.alloc _ _ _) (alloc_has ..) nofun
  have apart : Apart (accessorProps (M := M) count) := .cons (fun q hq => by rw [List.mem_singleton.1 hq]; exact (keyIs_lit _ _).trans (by decide)) (.cons nofun .nil)
  exact ⟨el, News.change (as := []) n₂ (objectOf_setProps (n₂.has _ (.head _)).1 apart) nofun⟩

omit has in
/-- For all parameters that are mapped, behind those of `before`. -/
theorem made_accessors {x : Mapped M} {τ : M.Store} : ∀ (more before : List (M.Str × M.Str)) (ps : List (Key M.toSorts × Property M.toSorts)) (made : List (Ref × Contents M.toSorts)) (τ₁ : M.Store),
    Accessors x.functionPrototype x.realm x.call x.env before ps made → News τ τ₁ made →
    ∃ made', Accessors x.functionPrototype x.realm x.call x.env (before ++ more) (ps ++ (x.makeAccessors more τ₁).1) made' ∧ News τ (x.makeAccessors more τ₁).2 made'
  | [], before, ps, made, τ₁, a, n => ⟨made, by rw [List.append_nil]; exact (List.append_nil ps).symm ▸ a, n⟩
  | (k, name) :: more, before, ps, made, τ₁, a, n => by
    obtain ⟨eg, n₁⟩ := made_function (x := x) (b := n%"MakeArgGetter#01") (count := 0) (name := name) n
    obtain ⟨es, n₂⟩ := made_function (x := x) (b := n%"MakeArgSetter#01") (count := 1) (name := name) n₁
    obtain ⟨made', a', n'⟩ := made_accessors more (before ++ [(k, name)]) _ _ _ (.more a (k := k)) n₂
    refine ⟨made', ?_, n'⟩
    rw [List.append_assoc, List.append_assoc] at a'
    exact a'

omit has in
/-- Properties with different keys, by their keys alone. -/
theorem apart_keys {ps : List (Key M.toSorts × Property M.toSorts)} (h : (ps.map (·.1)).Pairwise fun a b => M.keyIs b a = false) : Apart ps := List.pairwise_map.1 h

omit has in
/-- The arguments object, the map, and all else that the function makes for them. -/
theorem made_arguments {x : Mapped M} (props : Apart x.props) (keys : (x.mapped.map fun p => (Key.str p.1 : Key M.toSorts)).Pairwise fun a b => M.keyIs b a = false) :
    ∃ map em el ps made, Accessors x.functionPrototype x.realm x.call x.env x.mapped ps made ∧
      News σ (x.make σ).2 ((map, objectOf (mapFields em) ps) :: (made ++ [((x.make σ).1, objectOf (argumentFields x.objectPrototype map el) x.props), (el, listOf []), (em, listOf [])])) := by
  obtain ⟨made, a, n⟩ := made_accessors (x := x) (τ := σ) x.mapped [] [] [] σ .none (.none σ)
  rw [List.nil_append, List.nil_append] at a
  let ps := (x.makeAccessors x.mapped σ).1
  let σ₁ := (x.makeAccessors x.mapped σ).2
  let em := (M.alloc σ₁ n%"List" []).1
  let σ₂ := (M.alloc σ₁ n%"List" []).2
  let map := (M.alloc σ₂ n%"Object" (mapFields em)).1
  let σ₃ := (M.alloc σ₂ n%"Object" (mapFields em)).2
  let σ₄ := M.setProps σ₃ map ps
  let el := (M.alloc σ₄ n%"List" []).1
  let σ₅ := (M.alloc σ₄ n%"List" []).2
  let o := (M.alloc σ₅ n%"Object" (argumentFields x.objectPrototype map el)).1
  let σ₆ := (M.alloc σ₅ n%"Object" (argumentFields x.objectPrototype map el)).2
  have n₂ : News σ σ₂ ((em, listOf []) :: made) := n.add (M.laws.alloc_new ..) (Keeps.alloc _ _ _) (alloc_has ..) nofun
  have n₃ : News σ σ₃ ((map, objectOf (mapFields em) []) :: (em, listOf []) :: made) := n₂.add (M.laws.alloc_new ..) (Keeps.alloc _ _ _) (alloc_has ..) nofun
  have n₄ : News σ σ₄ ((map, objectOf (mapFields em) ps) :: (em, listOf []) :: made) := News.change (as := []) n₃ (objectOf_setProps (n₃.has _ (.head _)).1 (apart_keys (by rw [List.nil_append, a.keys]; exact keys))) nofun
  have n₅ : News σ σ₅ ((el, listOf []) :: (map, objectOf (mapFields em) ps) :: (em, listOf []) :: made) := n₄.add (M.laws.alloc_new ..) (Keeps.alloc _ _ _) (alloc_has ..) nofun
  have n₆ : News σ σ₆ ((o, objectOf (argumentFields x.objectPrototype map el) []) :: (el, listOf []) :: (map, objectOf (mapFields em) ps) :: (em, listOf []) :: made) :=
    n₅.add (M.laws.alloc_new ..) (Keeps.alloc _ _ _) (alloc_has ..) nofun
  have n₇ : News σ (M.setProps σ₆ o x.props) ((o, objectOf (argumentFields x.objectPrototype map el) x.props) :: (el, listOf []) :: (map, objectOf (mapFields em) ps) :: (em, listOf []) :: made) :=
    News.change (as := []) n₆ (objectOf_setProps (n₆.has _ (.head _)).1 props) nofun
  refine ⟨map, em, el, ps, made, a, n₇.perm ?_⟩
  refine (List.perm_middle (l₁ := [_, _])).trans (.cons _ ?_)
  exact List.perm_append_comm (l₁ := [_, _, _])

/-! ## Both have made the same -/

omit has in
theorem Accessors.empty {proto realm : Ref} {call : AlgId} {env : Ref} {all : List (M.Str × M.Str)} {ps : List (Key M.toSorts × Property M.toSorts)} {made : List (Ref × Contents M.toSorts)}
    (h : Accessors proto realm call env all ps made) (e : all = []) : ps = [] ∧ made = [] := by
  cases h with
  | none => exact ⟨rfl, rfl⟩
  | more => exact absurd e (by simp)

omit has in
theorem Accessors.last {proto realm : Ref} {call : AlgId} {env : Ref} {all : List (M.Str × M.Str)} {ps : List (Key M.toSorts × Property M.toSorts)} {made : List (Ref × Contents M.toSorts)}
    (h : Accessors proto realm call env all ps made) {before : List (M.Str × M.Str)} {k name : M.Str} (e : all = before ++ [(k, name)]) :
    ∃ g eg s es ps₀ made₀, ps = ps₀ ++ [mappedProperty k g s] ∧ made = pairOf proto realm call env name g eg s es ++ made₀ ∧ Accessors proto realm call env before ps₀ made₀ := by
  induction h with
  | none => exact absurd e (by simp)
  | more a _ =>
    obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
    cases e₂
    subst e₁
    exact ⟨_, _, _, _, _, _, rfl, rfl, a⟩

omit has in
/-- Two getters or setters with the same behaviour are the same when the Lists of their private elements are related. -/
theorem same_accessor {R : Ref → Ref → Prop} {proto realm el el' env : Ref} {call b : AlgId} {count : Nat} {name : M.Str} (hp : R proto proto) (hr : R realm realm) (he : R env env) (hl : R el el') :
    (accessorObject proto realm el call b count name env).Same R (accessorObject proto realm el' call b count name env) := by
  refine same_object ?_ (.refl fun p hp => ?_)
  · refine .cons ⟨rfl, same_obj hp⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, same_record hr⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, same_list hl⟩ .nil)))))))
    exact same_closure (.cons (.plain rfl) (.cons (same_record he) .nil))
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨rfl, .plain rfl, .data (.plain rfl)⟩
    · rw [List.mem_singleton.1 hp]; exact ⟨rfl, .plain rfl, .data (.plain rfl)⟩

omit has in
/-- What two sides have made for the same parameters is the same, thing by thing, and so are the properties of the two maps. -/
theorem Accessors.same {proto realm : Ref} {call : AlgId} {env : Ref} {all : List (M.Str × M.Str)} {ps ps' : List (Key M.toSorts × Property M.toSorts)} {made made' : List (Ref × Contents M.toSorts)}
    {R : Ref → Ref → Prop} (h : Accessors proto realm call env all ps made) (h' : Accessors proto realm call env all ps' made') (hp : R proto proto) (hr : R realm realm) (he : R env env)
    (hb : ∀ s t, Beside made made' s t → R s t) :
    Pairs (fun t t' => t.2.Same R t'.2) made made' ∧ Pairs (fun p q : Key M.toSorts × Property M.toSorts => p.1 = q.1 ∧ p.1.val.Same R p.1.val ∧ PropertySame R p.2 q.2) ps ps' := by
  induction h generalizing ps' made' with
  | none => obtain ⟨rfl, rfl⟩ := h'.empty rfl; exact ⟨.nil, .nil⟩
  | @more mapped ps made k name g eg s es a ih =>
    obtain ⟨g', eg', s', es', ps₀, made₀, rfl, rfl, a'⟩ := h'.last rfl
    obtain ⟨m, q⟩ := ih a' fun s t h => hb s t (Beside.behind (as := pairOf proto realm call env name g eg _ es) (as' := pairOf proto realm call env name g' eg' s' es') rfl h)
    have hs : R s s' := hb _ _ .here
    have hes : R es es' := hb _ _ (.next .here)
    have hg : R g g' := hb _ _ (.next (.next .here))
    have heg : R eg eg' := hb _ _ (.next (.next (.next .here)))
    exact ⟨.cons (same_accessor hp hr he hes) (.cons (same_listOf .nil) (.cons (same_accessor hp hr he heg) (.cons (same_listOf .nil) m))), q.append (.cons ⟨rfl, .plain rfl, .accessor (same_obj hg) (same_obj hs)⟩ .nil)⟩

/-! ## The whole (§10.4.4.7) -/

omit has in
/-- What `mappedOf` has found. -/
theorem mappedOf_is {P' : Machine.Program} {context func t env : Ref} {formals : ParseNode} {values : List (Value M)} {x : Mapped M} (h : mappedOf P' context ag σ func t formals values env = some x) :
    ∃ is iterator valuesOf names ps, M.field σ context n%"Realm" = .record x.realm ∧ M.field σ x.realm n%"Intrinsics" = .record is ∧ M.field σ is n%"Object.prototype" = .obj x.objectPrototype ∧
      M.field σ is n%"Function.prototype" = .obj x.functionPrototype ∧ M.field σ is n%"Array.prototype.values" = LanguageValue.val valuesOf ∧ M.field σ ag n%"Symbol.iterator" = .sym iterator ∧
      parameterNames σ t [] formals = some names ∧ argumentProps 0 values = some ps ∧ (P'.objects.find? n%"built-in function object").bind (find? n%"Call") = some x.call ∧
      keysOfMapped (lastOnes values.length 0 names) = some x.mapped ∧ x.env = env ∧
      x.props = ps ++ [(lengthKey (M := M), .data (.num (M.numOf (.int values.length))) true false true), (.sym iterator, .data valuesOf true false true), (.str (M.strLit u%"callee"), .data ⟨.obj func, rfl⟩ true false true)] := by
  unfold mappedOf at h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  next realm iterator names ps h₁ h₂ h₃ h₄ =>
  split at h
  case h_2 => cases h
  next is h₅ =>
  split at h
  case h_2 => cases h
  next op fp valuesOf call mapped h₆ h₇ h₈ h₉ h₁₀ =>
  cases h
  exact ⟨is, iterator, valuesOf, names, ps, h₁, h₅, h₆, h₇, (Val.language?_eq_some.1 h₈).symm, h₂, h₃, h₄, h₉, h₁₀, rfl, rfl⟩

omit has in
/-- An intrinsic object of the running execution context's realm. -/
theorem eval_intrinsic {E : Env M} {L : Locals M} {context realm is : Ref} {others : List Ref} {name : Name} {v : Value M} (hE : E.context = context :: others) (h₁ : M.field σ context n%"Realm" = .record realm)
    (h₂ : M.field σ realm n%"Intrinsics" = .record is) (h₃ : M.field σ is name = v) (there : v ≠ .absent) : eval E L (.lit (.intrinsic name)) σ = .ok v σ := by
  have : Prim.intrinsic E name σ = some v := by
    unfold Prim.intrinsic Prim.realmOf
    rw [hE]
    simp only [h₁, h₂, h₃]
  show readLiteral (Prim.literal E σ (.intrinsic name)) σ = _
  unfold Prim.literal
  simp only [this]; rfl

omit has in
/-- A well-known Symbol, which the Agent Record has. -/
theorem eval_symbol {E : Env M} {L : Locals M} {name : Name} {r : Ref} (hE : E.agent = ag) (h : M.field σ ag name = .sym r) : eval E L (.lit (.symbol name)) σ = .ok (.sym r) σ := by
  show readLiteral (Prim.literal E σ (.symbol name)) σ = _
  unfold Prim.literal
  simp only [hE, h]; rfl

omit has in
/-- The keys "length" and "callee" and a Symbol are no indices, and different from each other. -/
theorem not_an_index {u : Utf16} {i : Nat} {k : Key M.toSorts} (h : IsIndex k i) (hu : Prim.arrayIndex? (M := M) (M.strLit u) = none) : M.keyIs k (.str (M.strLit u)) = false := by
  obtain ⟨s, rfl, hs⟩ := h
  refine Bool.eq_false_iff.2 fun e => ?_
  cases key_eq e
  rw [hs] at hu; cases hu

omit has in
/-- A text that doesn't begin with a digit is no index. -/
theorem no_array_index {u : Utf16} {a : Nat} {us : List Nat} (h : u.units = a :: us) (digit : (Nat.ble 0x30 a && Nat.ble a 0x39) = false) : Prim.arrayIndex? (M := M) (M.strLit u) = none := by
  unfold Prim.arrayIndex? Prim.indexBelow?
  split
  · rfl
  · rw [M.laws.strUnits_lit, h]
    simp only
    split
    · next e => obtain rfl := Nat.eq_of_beq_eq_true e; cases digit
    · next e => obtain rfl := Nat.eq_of_beq_eq_true e; cases digit
    · next hz => unfold Prim.decimal; rw [digit]

/-- What the steps have made when they return the arguments object `o`, but for what nobody has. -/
def MadeBySteps (σ : M.Store) (x : Mapped M) (o : Ref) (σ' : M.Store) : Prop := ∃ map em el ps made, Accessors x.functionPrototype x.realm x.call x.env x.mapped ps made ∧
  News σ σ' ((map, objectOf (mapFields em) ps) :: (made ++ [(o, objectOf (argumentFields x.objectPrototype map el) x.props), (el, listOf []), (em, listOf [])]))

/-- The last three steps, with the last two properties (§10.4.4.7, steps 20 to 22). -/
theorem last_properties {context func map em rl : Ref} {others : List Ref} {σ₀ : M.Store} {x : Mapped M} {is iterator o el : Ref} {valuesOf : LanguageValue M.toSorts} {L : Locals M} {seen : List M.Str}
    {ps args : List (Key M.toSorts × Property M.toSorts)} {made : List (Ref × Contents M.toSorts)} {count : Nat} (h₁ : M.field σ₀ context n%"Realm" = .record x.realm)
    (h₂ : M.field σ₀ x.realm n%"Intrinsics" = .record is) (h₅ : M.field σ₀ is n%"Array.prototype.values" = LanguageValue.val valuesOf) (h₆ : M.field σ₀ ag n%"Symbol.iterator" = .sym iterator)
    (index : ∀ q ∈ args, ∃ j, IsIndex q.1 j) (mapped : ∀ q ∈ ps, ∃ j, IsIndex q.1 j) (acc : Accessors x.functionPrototype x.realm x.call x.env x.mapped ps made)
    (hx : x.props = args ++ [(lengthKey (M := M), .data (.num (M.numOf (.int count))) true false true), (.sym iterator, .data valuesOf true false true), (.str (M.strLit u%"callee"), .data ⟨.obj func, rfl⟩ true false true)])
    (n : News σ₀ σ ((rl, listOf (seen.map .str)) :: (map, objectOf (mapFields em) ps) :: (made ++
      [(o, objectOf (argumentFields x.objectPrototype map el) (args ++ [(lengthKey (M := M), .data (.num (M.numOf (.int count))) true false true)])), (el, listOf []), (em, listOf [])])))
    (hs : L.size = 17) (hf : local? L 0 = .obj func) (ho : local? L 5 = .obj o) :
    Ends P H (context :: others) ag K σ n%"CreateMappedArgumentsObject" 38 L fun v σ' => ∃ o, v = .obj o ∧ MadeBySteps σ₀ x o σ' := by
  have at_ := has.fetch (a := n%"CreateMappedArgumentsObject") (by decide)
  let front : List (Ref × Contents M.toSorts) := (rl, listOf (seen.map .str)) :: (map, objectOf (mapFields em) ps) :: made
  let back : List (Ref × Contents M.toSorts) := [(el, listOf []), (em, listOf [])]
  let argFields : List (Name × Value M) := argumentFields x.objectPrototype map el
  let one : List (Key M.toSorts × Property M.toSorts) := args ++ [(lengthKey (M := M), .data (.num (M.numOf (.int count))) true false true)]
  have n₀ : News σ₀ σ (front ++ (o, objectOf argFields one) :: back) := n
  have keeps := n₀.keeps
  -- %Symbol.iterator%
  let fs : List (Name × Value M) := [(n%"Value", valuesOf.val), (n%"Writable", .bool true), (n%"Enumerable", .bool false), (n%"Configurable", .bool true)]
  let d := (M.alloc σ n%"Property Descriptor" fs).1
  let σ₁ := (M.alloc σ n%"Property Descriptor" fs).2
  have k₁ : Keeps σ σ₁ := .alloc _ _ _
  have n₁ := n₀.aside k₁
  have oIn : ∀ {ps' : List (Key M.toSorts × Property M.toSorts)}, (o, objectOf argFields ps') ∈ front ++ (o, objectOf argFields ps') :: back := List.mem_append_right _ (.head _)
  have mapIn : ∀ {ps' : List (Key M.toSorts × Property M.toSorts)}, (map, objectOf (mapFields em) ps) ∈ front ++ (o, objectOf argFields ps') :: back := List.mem_append_left _ (.tail _ (.head _))
  have oHas := (n₁.has _ oIn).1
  have mapHas := (n₁.has _ mapIn).1
  have sym_free : ∀ (qs : List (Key M.toSorts × Property M.toSorts)), (∀ q ∈ qs, ∃ j, IsIndex q.1 j) → ∀ q ∈ qs, M.keyIs (.sym iterator) q.1 = false := fun qs h q hq => by
    obtain ⟨j, s, e, _⟩ := h q hq; rw [e]; rfl
  have fresh₁ : ∀ q ∈ one, M.keyIs (.sym iterator) q.1 = false := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact sym_free args index q hq
    · rw [List.mem_singleton.1 hq]; rfl
  refine .makes (at_ 38) (vs := [.obj o, .sym iterator, .record d]) (vs' := [.obj o, .sym iterator, .record d]) (σ₁ := σ₁) (fun E hE => ?_) (fun q hq => ?_)
    (defines_argument has (k := .sym iterator) (fields_arguments oHas) ((prop_objectOf oHas _).trans (propertyIn_none fresh₁)) (fields_map mapHas).1.get
      ((prop_objectOf mapHas _).trans (propertyIn_none (sym_free ps mapped))) (made_full σ valuesOf true false true)) fun y σ₂ ⟨e, e'⟩ => ?_
  · refine args_var ho (evalArgs_one (v := .sym iterator) (σ' := σ) (eval_symbol hE.agent (keeps.field h₆ nofun)) (evalArgs_one (v := .record d) (σ' := σ₁) ?_ rfl))
    exact eval_record (vs := [valuesOf.val, .bool true, .bool false, .bool true]) rfl
      (evalAll_cons (eval_intrinsic hE.context (keeps.field h₁ nofun) (keeps.field h₂ nofun) (keeps.field h₅ (value_there valuesOf)) (value_there valuesOf)) rfl)
  · rw [has.steps n%"DefinePropertyOrThrow" (by decide)] at hq; cases hq; rfl
  subst e; subst e'
  let two := one ++ [((.sym iterator : Key M.toSorts), (.data valuesOf true false true : Property M.toSorts))]
  have n₂ : News σ₀ (M.setProp σ₁ o (.sym iterator) (.data valuesOf true false true)) (front ++ (o, objectOf argFields two) :: back) := News.change n₁ (changed_prop oHas fresh₁ (.data valuesOf true false true)) nofun
  refine .must (at_ 39) (local?_same _ (by rw [hs]; decide)) ?_
  -- "callee"
  let v : LanguageValue M.toSorts := ⟨.obj func, rfl⟩
  let gs : List (Name × Value M) := [(n%"Value", v.val), (n%"Writable", .bool true), (n%"Enumerable", .bool false), (n%"Configurable", .bool true)]
  let σ₂ := M.setProp σ₁ o (.sym iterator) (.data valuesOf true false true)
  let d' := (M.alloc σ₂ n%"Property Descriptor" gs).1
  let σ₃ := (M.alloc σ₂ n%"Property Descriptor" gs).2
  have n₃ := n₂.aside (Keeps.alloc σ₂ n%"Property Descriptor" gs)
  have oHas₃ := (n₃.has _ oIn).1
  have mapHas₃ := (n₃.has _ mapIn).1
  have callee : Prim.arrayIndex? (M := M) (M.strLit u%"callee") = none := no_array_index rfl rfl
  have index_free : ∀ (qs : List (Key M.toSorts × Property M.toSorts)), (∀ q ∈ qs, ∃ j, IsIndex q.1 j) → ∀ q ∈ qs, M.keyIs (.str (M.strLit u%"callee")) q.1 = false := fun qs h q hq => by
    obtain ⟨j, hj⟩ := h q hq; rw [keyIs_comm]; exact not_an_index hj callee
  have fresh₂ : ∀ q ∈ two, M.keyIs (.str (M.strLit u%"callee")) q.1 = false := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact index_free args index q hq
      · rw [List.mem_singleton.1 hq]; exact (keyIs_lit _ _).trans (by decide)
    · rw [List.mem_singleton.1 hq]; rfl
  refine .makes (at_ 40) (vs := [.obj o, .str (M.strLit u%"callee"), .record d']) (vs' := [.obj o, .str (M.strLit u%"callee"), .record d']) (σ₁ := σ₃) (fun E hE => ?_) (fun q hq => ?_)
    (defines_argument has (k := .str (M.strLit u%"callee")) (fields_arguments oHas₃) ((prop_objectOf oHas₃ _).trans (propertyIn_none fresh₂)) (fields_map mapHas₃).1.get
      ((prop_objectOf mapHas₃ _).trans (propertyIn_none (index_free ps mapped))) (made_full σ₂ v true false true)) fun y σ₄ ⟨e, e'⟩ => ?_
  · refine args_var (by locals) (evalArgs_one (v := .str (M.strLit u%"callee")) (σ' := σ₂) rfl (evalArgs_one (v := .record d') (σ' := σ₃) ?_ rfl))
    exact eval_record (vs := [v.val, .bool true, .bool false, .bool true]) rfl (evalAll_cons (by the_local) rfl)
  · rw [has.steps n%"DefinePropertyOrThrow" (by decide)] at hq; cases hq; rfl
  subst e; subst e'
  have n₄ : News σ₀ (M.setProp σ₃ o (.str (M.strLit u%"callee")) (.data v true false true)) (front ++ (o, objectOf argFields (two ++ [(.str (M.strLit u%"callee"), .data v true false true)])) :: back) :=
    News.change n₃ (changed_prop oHas₃ fresh₂ (.data v true false true)) nofun
  have props : two ++ [((.str (M.strLit u%"callee") : Key M.toSorts), (.data v true false true : Property M.toSorts))] = x.props := by rw [hx]; simp only [two, one, List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [props] at n₄
  refine .must (at_ 41) (local?_same _ (by simp only [size_setLocal]; omega)) (.ret (at_ 42) (v := .obj o) (fun E _ => by the_local) ⟨o, rfl, map, em, el, ps, made, acc, ?_⟩)
  exact n₄.these (List.nodup_cons.1 n₄.apart).2 fun t ht => .tail _ ht

/-- The first eleven steps: the arguments object with its internal methods, and the map (§10.4.4.7, steps 1 to 11). -/
theorem two_objects {context func t r env : Ref} {others : List Ref} {formals : ParseNode} {realm is op : Ref} {Q : Value M → M.Store → Prop} (h₁ : M.field σ context n%"Realm" = .record realm)
    (h₂ : M.field σ realm n%"Intrinsics" = .record is) (h₃ : M.field σ is n%"Object.prototype" = .obj op)
    (next : ∀ (σ' : M.Store) (L : Locals M) (o el map em : Ref), News σ σ' [(o, objectOf (argumentFields op map el) []), (map, objectOf (mapFields em) []), (el, listOf []), (em, listOf [])] → L.size = 17 →
      local? L 0 = .obj func → local? L 1 = .node t formals → local? L 2 = .list r → local? L 3 = .record env → local? L 4 = Prim.nat (M.elems σ r).length → local? L 5 = .obj o → local? L 6 = .obj map →
      Ends P H (context :: others) ag K σ' n%"CreateMappedArgumentsObject" 10 L Q) :
    Ends P H (context :: others) ag K σ n%"CreateMappedArgumentsObject" 0 (initialLocals [.obj func, .node t formals, .list r, .record env] 17) Q := by
  have at_ := has.fetch (a := n%"CreateMappedArgumentsObject") (by decide)
  refine .eval (at_ 0) (v := Prim.nat (M.elems σ r).length) (σ' := σ) (fun E _ => ?_) ?_
  · show Res.ok (Prim.nat (M.length σ r)) σ = _; rw [M.laws.length_eq]
  obtain ⟨s, σ₁, made₁, l₁⟩ := newList_makes σ [(.enum n%"Prototype" : Value M), .enum n%"Extensible", .enum n%"ParameterMap"]
  refine .makes (at_ 1) (vs := [.list s]) (vs' := [.list s]) (σ₁ := σ₁) (fun E _ => evalArgs_one (v := .list s) (σ' := σ₁) made₁ rfl) (fun q hq => ?_)
    (basic_object has (fs := [n%"Prototype", n%"Extensible", n%"ParameterMap"]) (.of l₁) rfl rfl fun _ => rfl) fun x σ₂ ⟨o, el, e, n'⟩ => ?_
  · rw [has.steps n%"MakeBasicObject" (by decide)] at hq; cases hq; rfl
  subst e
  have n₂ : News σ σ₂ [(el, listOf []), (o, objectOf (basicFields [n%"Prototype", n%"Extensible", n%"ParameterMap"] el) [])] := .append ((News.none σ).aside (.list l₁)) n'
  -- one internal method after the other
  have step {τ : M.Store} {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} (h : News σ τ [(el, listOf []), (o, objectOf fs ps)]) (f : Name) (v : Value M) :
      News σ (M.setField τ o f v) [(el, listOf []), (o, objectOf (setIn f v fs) ps)] := News.change (as := [(el, listOf [])]) (bs := []) h (changed_slot (h.has _ (.tail _ (.head _))).1 f v) nofun
  have n₃ := step n₂ n%"GetOwnProperty" (.alg n%"arguments exotic object.[[GetOwnProperty]]")
  have n₄ := step n₃ n%"DefineOwnProperty" (.alg n%"arguments exotic object.[[DefineOwnProperty]]")
  have n₅ := step n₄ n%"Get" (.alg n%"arguments exotic object.[[Get]]")
  have n₆ := step n₅ n%"Set" (.alg n%"arguments exotic object.[[Set]]")
  have n₇ := step n₆ n%"Delete" (.alg n%"arguments exotic object.[[Delete]]")
  have n₈ := step n₇ n%"Prototype" (.obj op)
  refine .act (at_ 2) (vs := [.obj o, .enum n%"GetOwnProperty", .alg n%"arguments exotic object.[[GetOwnProperty]]"]) (fun E _ => rfl) (fun E _ => rfl)
    (.act (at_ 3) (vs := [.obj o, .enum n%"DefineOwnProperty", .alg n%"arguments exotic object.[[DefineOwnProperty]]"]) (fun E _ => rfl) (fun E _ => rfl)
    (.act (at_ 4) (vs := [.obj o, .enum n%"Get", .alg n%"arguments exotic object.[[Get]]"]) (fun E _ => rfl) (fun E _ => rfl)
    (.act (at_ 5) (vs := [.obj o, .enum n%"Set", .alg n%"arguments exotic object.[[Set]]"]) (fun E _ => rfl) (fun E _ => rfl)
    (.act (at_ 6) (vs := [.obj o, .enum n%"Delete", .alg n%"arguments exotic object.[[Delete]]"]) (fun E _ => rfl) (fun E _ => rfl)
    (.slot (at_ 7) (v := .obj op) (fun E hE => evalAll_two rfl (eval_intrinsic hE.context (n₇.keeps.field h₁ nofun) (n₇.keeps.field h₂ nofun) (n₇.keeps.field h₃ nofun) nofun))
      (by rw [field_objectOf (n₇.has _ (.tail _ (.head _))).1]; rfl) (.makes (at_ 8) (vs := [.null]) (vs' := [.null, .absent]) (fun E _ => rfl) (fun q hq => ?_) (create_map has) fun x σ₉ ⟨map, em, e, n''⟩ => ?_))))))
  · rw [has.steps n%"OrdinaryObjectCreate" (by decide)] at hq; cases hq; rfl
  subst e
  have n₉ := n₈.append n''
  have oHas := (n₉.has _ (.tail _ (.head _))).1
  refine .slot (at_ 9) (v := .obj map) (fun E _ => rfl) (by rw [field_objectOf oHas]; rfl) (next _ _ o el map em ?_ rfl rfl rfl rfl rfl rfl rfl rfl)
  have n₁₀ := News.change (as := [(el, listOf [])]) n₉ (changed_slot oHas n%"ParameterMap" (.obj map)) nofun
  exact n₁₀.perm (((List.Perm.swap ..).trans (.cons _ (((List.Perm.swap ..).cons _).trans ((List.Perm.swap ..))))))

omit has in
/-- The keys of all parameters that are mapped are indices. -/
theorem mapped_keys {names : List M.Str} {count i : Nat} {ks : List (M.Str × M.Str)} (h : keysOfMapped (lastOnes count i names) = some ks) : ∀ k ∈ ks, ∃ j, IsIndex (M := M) (.str k.1) j := fun k hk => by
  obtain ⟨p, _, hi⟩ := keysOfMapped_index h k hk; exact ⟨p.1, hi⟩

/-- The steps of CreateMappedArgumentsObject make what `mappedOf` says. -/
theorem creates_arguments {context func t r env : Ref} {others : List Ref} {formals : ParseNode} {x : Mapped M} (h : mappedOf P context ag σ func t formals (M.elems σ r) env = some x) :
    EndsIn P H (context :: others) ag σ n%"CreateMappedArgumentsObject" [.obj func, .node t formals, .list r, .record env] fun v σ' => ∃ o, v = .obj o ∧ MadeBySteps σ x o σ' := by
  have at_ := has.fetch (a := n%"CreateMappedArgumentsObject") (by decide)
  obtain ⟨is, iterator, valuesOf, names, args, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, rfl, h₁₂⟩ := mappedOf_is h
  let values := M.elems σ r
  refine ⟨_, has.steps n%"CreateMappedArgumentsObject" (by decide), rfl, rfl, two_objects has h₁ h₂ h₃ fun σ₁ L o el map em n hs l0 l1 l2 l3 l4 l5 l6 => ?_⟩
  -- the names of the parameters
  obtain ⟨own, e, _, names_⟩ := names_are (H := H) has (parameterNames_reads _ _ _ h₇) σ₁ n.keeps
  obtain rfl : names = own := e.trans (List.append_nil own)
  refine .sdo (at_ 10) l1 names_ fun v σ₂ k₂ ⟨rn, e, hn⟩ => ?_
  subst e
  have n₂ := n.aside k₂
  refine .eval (at_ 11) (v := Prim.nat names.length) (σ' := σ₂) (fun E _ => ?_) (.eval (at_ 12) (v := Prim.nat 0) (σ' := σ₂) (fun E _ => rfl) ?_)
  · refine (Dates.eval_prim (vs := [.list rn]) (args_var (local?_same _ (by rw [hs]; decide)) rfl)).trans ?_
    show Res.ok (Prim.nat (M.length σ₂ rn)) σ₂ = _
    rw [M.laws.length_eq, show M.elems σ₂ rn = names.map .str from (listOf_is hn).2, List.length_map]
  have size : (setLocal (setLocal (setLocal L 7 (.list rn)) 8 (Prim.nat names.length)) 9 (Prim.nat 0)).size = 17 := by simp only [size_setLocal]; exact hs
  have old (y : Nat) {v : Value M} (hy : local? L y = v) (a : 9 ≠ y) (b : 8 ≠ y) (c : 7 ≠ y) : local? (setLocal (setLocal (setLocal L 7 (.list rn)) 8 (Prim.nat names.length)) 9 (Prim.nat 0)) y = v := by
    rw [local?_apart _ a, local?_apart _ b, local?_apart _ c]; exact hy
  have l7 : local? (setLocal (setLocal (setLocal L 7 (.list rn)) 8 (Prim.nat names.length)) 9 (Prim.nat 0)) 7 = .list rn := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide)))
  have l8 : local? (setLocal (setLocal (setLocal L 7 (.list rn)) 8 (Prim.nat names.length)) 9 (Prim.nat 0)) 8 = Prim.nat names.length :=
    (local?_apart _ (by decide)).trans (local?_same _ (by rw [size_setLocal, hs]; decide))
  -- a property for each argument
  refine each_argument has (r := r) (values := values) (fun ne => ⟨fun e => ne (congrArg Contents.elems e), rfl⟩) values 0 args [] σ₂ _ h₈ rfl nofun n₂ size (old 2 l2 (by decide) (by decide) (by decide))
    (old 4 l4 (by decide) (by decide) (by decide)) (old 5 l5 (by decide) (by decide) (by decide)) (local?_same _ (by simp only [size_setLocal]; omega)) fun σ₃ L₃ n₃ hs₃ same₃ others₃ => ?_
  rw [List.nil_append] at n₃
  have at₃ (y : Nat) {v : Value M} (hy : local? (setLocal (setLocal (setLocal L 7 (.list rn)) 8 (Prim.nat names.length)) 9 (Prim.nat 0)) y = v) (a : y ≠ 9) (b : y ≠ 10) (c : y ≠ 15) (d : y ≠ 16) : local? L₃ y = v :=
    (same₃ y a b c d).trans hy
  have list_object : ∀ {fs : List (Name × Value M)} {ps : List (Key M.toSorts × Property M.toSorts)} {es : List (Value M)}, objectOf fs ps ≠ listOf es := fun e =>
    absurd (Option.some.inj (congrArg Contents.kind e)) (show ¬ n%"Object" = n%"List" by decide)
  have names₃ : M.contents σ₃ rn = listOf (names.map .str) :=
    (others₃ rn (fun e => list_object ((n₂.has _ (.head _)).1.symm.trans (e ▸ hn))) (listOf_is hn).1).trans hn
  have oHas := (n₃.has _ (.head _)).1
  have mapHas := (n₃.has _ (.tail _ (.head _))).1
  have index : ∀ q ∈ args, ∃ j, IsIndex q.1 j := fun q hq => by obtain ⟨j, hj, _⟩ := argumentProps_keys h₈ q hq; exact ⟨j, hj⟩
  -- `length`
  let v : LanguageValue M.toSorts := .num (M.numOf (.int values.length))
  let fs : List (Name × Value M) := [(n%"Value", v.val), (n%"Writable", .bool true), (n%"Enumerable", .bool false), (n%"Configurable", .bool true)]
  let d := (M.alloc σ₃ n%"Property Descriptor" fs).1
  let σ₄ := (M.alloc σ₃ n%"Property Descriptor" fs).2
  have k₄ : Keeps σ₃ σ₄ := .alloc _ _ _
  have n₄ := n₃.aside k₄
  have oHas₄ := (n₄.has _ (.head _)).1
  have mapHas₄ := (n₄.has _ (.tail _ (.head _))).1
  have fresh : ∀ q ∈ args, M.keyIs (lengthKey (M := M)) q.1 = false := fun q hq => by
    obtain ⟨j, hj⟩ := index q hq; rw [keyIs_comm]; exact not_an_index hj (no_array_index rfl rfl)
  refine .makes (at_ 21) (vs := [.obj o, (lengthKey (M := M)).val, .record d]) (vs' := [.obj o, (lengthKey (M := M)).val, .record d]) (σ₁ := σ₄) (fun E _ => ?_) (fun q hq => ?_)
    (defines_argument has (k := lengthKey (M := M)) (fields_arguments oHas₄) ((prop_objectOf oHas₄ _).trans (propertyIn_none fresh)) (fields_map mapHas₄).1.get ((prop_objectOf mapHas₄ _).trans (propertyIn_none nofun))
      (made_full σ₃ v true false true)) fun y σ₅ ⟨e, e'⟩ => ?_
  · refine args_var (at₃ 5 (old 5 l5 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (evalArgs_one (v := (lengthKey (M := M)).val) (σ' := σ₃) rfl (evalArgs_one (v := .record d) (σ' := σ₄) ?_ rfl))
    refine eval_record (vs := [v.val, .bool true, .bool false, .bool true]) rfl (evalAll_cons ?_ rfl)
    exact Dates.eval_prim (vs := [Prim.nat values.length]) (args_var (at₃ 4 (old 4 l4 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) rfl)
  · rw [has.steps n%"DefinePropertyOrThrow" (by decide)] at hq; cases hq; rfl
  subst e; subst e'
  refine .must (at_ 22) (local?_same _ (by rw [hs₃]; decide)) ?_
  have n₅ : News σ (M.setProp σ₄ o (lengthKey (M := M)) (.data v true false true))
      ((o, objectOf (argumentFields x.objectPrototype map el) (args ++ [(lengthKey (M := M), .data v true false true)])) :: (map, objectOf (mapFields em) []) :: [(el, listOf []), (em, listOf [])]) :=
    News.change (as := []) n₄ (changed_prop oHas₄ fresh (.data v true false true)) nofun
  have names₅ : M.contents (M.setProp σ₄ o (lengthKey (M := M)) (.data v true false true)) rn = listOf (names.map .str) := by
    rw [M.laws.setProp_eq σ₄ o _ _ (kind_objectOf oHas₄) rn, ite_eq_right (fun e => list_object (oHas.symm.trans (e ▸ names₃)))]
    exact listOf_keeps names₃ k₄
  -- the List of the names that are mapped
  obtain ⟨rl, σ₆, made₆, l₆⟩ := newList_makes (M.setProp σ₄ o (lengthKey (M := M)) (.data v true false true)) ([] : List (Value M))
  have n₆ := n₅.makes l₆
  have names₆ := listOf_keeps names₅ (.list l₆)
  refine .eval (at_ 23) (v := .list rl) (σ' := σ₆) (fun E _ => made₆) (.eval (at_ 24) (v := Dates.int ((names.length : Int) - 1)) (σ' := σ₆)
    (fun E _ => Dates.eval_sub (a := names.length) (b := 1) (eval_var ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans (at₃ 8 l8 (by decide) (by decide) (by decide) (by decide))))) nofun) rfl) ?_)
  have now (y : Nat) {w w₁ w₂ w₃ w₄ : Value M} (hy : local? L₃ y = w) (a : 9 ≠ y) (b : 11 ≠ y) (c : 15 ≠ y) : local? (setLocal (setLocal (setLocal (setLocal L₃ 15 w₁) 15 w₂) 11 w₃) 9 w₄) y = w := by
    rw [local?_apart _ a, local?_apart _ b, local?_apart _ c, local?_apart _ c]; exact hy
  have away : rn ≠ rl ∧ rn ≠ map := by
    exact ⟨fun e => (listOf_is names₅).1 (by rw [e]; exact l₆.1), fun e => list_object (mapHas.symm.trans (e ▸ names₃))⟩
  have none_ : ∀ i, names.length ≤ i → lastOnes (M := M) values.length i (names.drop i) = [] := fun i hi => by rw [List.drop_eq_nil_of_le hi]; unfold lastOnes; exact rfl
  refine each_parameter has (names := names) (count := values.length) (all := x.mapped) (rest := [(o, objectOf (argumentFields x.objectPrototype map el) (args ++ [(lengthKey (M := M), .data v true false true)])), (el, listOf []), (em, listOf [])])
    ⟨h₁, is, h₂, h₄⟩ h₉ h₁₀ away names.length [] [] [] [] σ₆ _ (Nat.le_refl _) (by rw [none_ _ (Nat.le_refl _)]; rfl) (fun y => by rw [List.drop_length]) .none (n₆.perm (.cons _ (List.Perm.swap ..))) names₆
    (by simp only [size_setLocal]; exact hs₃) (now 3 (at₃ 3 (old 3 l3 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
    (now 4 (at₃ 4 (old 4 l4 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
    (now 6 (at₃ 6 (old 6 l6 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
    (now 7 (at₃ 7 l7 (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (local?_same _ (by simp only [size_setLocal]; omega))
    ((local?_apart _ (by decide)).trans (local?_same _ (by simp only [size_setLocal]; omega))) fun σ₇ L₇ seen ps made acc n₇ hs₇ same₇ => ?_
  have mapped : ∀ q ∈ ps, ∃ j, IsIndex q.1 j := fun q hq => by
    have : q.1 ∈ x.mapped.map fun p => Key.str p.1 := acc.keys ▸ List.mem_map_of_mem hq
    obtain ⟨p, hp, e⟩ := List.mem_map.1 this
    rw [← e]; exact mapped_keys h₁₀ p hp
  exact last_properties has h₁ h₂ h₅ h₆ index mapped acc h₁₂ n₇ hs₇
    ((same₇ 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (now 0 (at₃ 0 (old 0 l0 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)))
    ((same₇ 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (now 5 (at₃ 5 (old 5 l5 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)))

/-! ## The function in place of the steps -/

omit has in
/-- The keys of the properties of the arguments are all different. -/
theorem argumentProps_apart : ∀ {vs : List (Value M)} {i : Nat} {ps : List (Key M.toSorts × Property M.toSorts)}, argumentProps i vs = some ps → Apart ps
  | [], _, _, h => by cases h; exact .nil
  | v :: vs, i, ps, h => by
    obtain ⟨s, w, ps', hs, _, hp, rfl⟩ := argumentProps_cons h
    refine .cons (fun q hq => ?_) (argumentProps_apart hp)
    obtain ⟨j, hj, le⟩ := argumentProps_keys hp q hq
    exact hj.apart (indexText_is hs).2 (by omega)

omit has in
/-- So are those of the parameters that are mapped. -/
theorem keysOfMapped_apart {count : Nat} : ∀ {names : List M.Str} {i : Nat} {ks : List (M.Str × M.Str)}, keysOfMapped (lastOnes count i names) = some ks →
    (ks.map fun p => (Key.str p.1 : Key M.toSorts)).Pairwise fun a b => M.keyIs b a = false
  | [], _, _, h => by cases h; exact .nil
  | name :: names, i, ks, h => by
    rw [lastOnes_cons] at h
    obtain ⟨as, bs, ha, hb, rfl⟩ := keysOfMapped_append h
    rw [List.map_append, List.pairwise_append]
    refine ⟨keysOfMapped_apart ha, ?_, fun a ha' b hb' => ?_⟩
    · split at hb
      · obtain ⟨k, rest, _, hr, rfl⟩ := keysOfMapped_cons hb
        cases hr; exact .cons nofun .nil
      · cases hb; exact .nil
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨at₁, h₁, i₁⟩ := keysOfMapped_index ha p hp
      obtain ⟨at₂, h₂, i₂⟩ := keysOfMapped_index hb q hq
      refine i₂.apart i₁ ?_
      have := lastOnes_from h₁
      split at h₂
      · rw [List.mem_singleton.1 h₂]; simp only; omega
      · exact absurd h₂ List.not_mem_nil

omit has in
/-- The properties of the arguments object are all different: those of the arguments are at indices. -/
theorem props_apart {args : List (Key M.toSorts × Property M.toSorts)} {values : List (Value M)} {iterator : Ref} {p₁ p₂ p₃ : Property M.toSorts} (h : argumentProps 0 values = some args) :
    Apart (args ++ [(lengthKey (M := M), p₁), (.sym iterator, p₂), (.str (M.strLit u%"callee"), p₃)]) := by
  refine List.pairwise_append.2 ⟨argumentProps_apart h, .cons (fun q hq => ?_) (.cons (fun q hq => ?_) (.cons nofun .nil)), fun p hp q hq => ?_⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · rw [List.mem_singleton.1 hq]; exact (keyIs_lit _ _).trans (by decide)
  · rw [List.mem_singleton.1 hq]; rfl
  · obtain ⟨j, hj, _⟩ := argumentProps_keys h p hp
    rcases List.mem_cons.1 hq with rfl | hq
    · show M.keyIs (lengthKey (M := M)) p.1 = false; rw [keyIs_comm]; exact not_an_index hj (no_array_index rfl rfl)
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨s, e, _⟩ := hj; show M.keyIs (.sym iterator) p.1 = false; rw [e]; rfl
    · rw [List.mem_singleton.1 hq]; show M.keyIs (.str (M.strLit u%"callee")) p.1 = false; rw [keyIs_comm]; exact not_an_index hj (no_array_index rfl rfl)

omit has in
/-- Each property of an argument has a value of the List, at an index. -/
theorem argumentProps_values : ∀ {vs : List (Value M)} {i : Nat} {ps : List (Key M.toSorts × Property M.toSorts)}, argumentProps i vs = some ps →
    ∀ q ∈ ps, ∃ (j : Nat) (w : LanguageValue M.toSorts), w.val ∈ vs ∧ (∃ j, IsIndex q.1 j) ∧ q.2 = .data w true true true ∧ i ≤ j
  | [], _, _, h, q, hq => by cases h; exact absurd hq List.not_mem_nil
  | v :: vs, i, ps, h, q, hq => by
    obtain ⟨s, w, ps', hs, hv, hp, rfl⟩ := argumentProps_cons h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨i, w, by rw [← Val.language?_eq_some.1 hv]; exact .head _, ⟨i, (indexText_is hs).2⟩, rfl, Nat.le_refl i⟩
    · obtain ⟨j, w', hw, hk, e, le⟩ := argumentProps_values hp q hq; exact ⟨j, w', .tail _ hw, hk, e, by omega⟩

omit has in
/-- An address in a value that a field has was known. -/
theorem known_field {vs : List (Value M)} {r s : Ref} {f : Name} {v : Value M} (h : M.field σ r f = v) (ne : v ≠ .absent) (hs : s ∈ v.refs) : Known σ vs s := by
  rw [M.laws.fields_eq] at h
  cases hf : find? f (M.fields σ r) with
  | none => rw [hf] at h; exact absurd h.symm ne
  | some w => rw [hf] at h; cases h; exact .from_ (.field (mem_of_find? hf) hs)

/-- spec 011 FR4, spec 002 FR3 (§10.4.4.7): where the function has the arguments object of a call, the steps return one that says the same: the same properties, the same getters and setters for the same parameters, and the
same between them. -/
theorem arguments_are_the_steps {P' : Machine.Program} (hP : P'.objects = P.objects) {vs : List (Value M)} {v : Value M} (ha : Shortcut.mappedArguments.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"CreateMappedArgumentsObject" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  case h_2 => cases ha
  next func t formals r env context others =>
  split at ha
  case h_2 => cases ha
  next x hx =>
  have hx : mappedOf P context ag σ func t formals (M.elems σ r) env = some x := by unfold mappedOf at hx ⊢; rw [← hP]; exact hx
  cases ha
  obtain ⟨is, iterator, valuesOf, names, args, h₁, h₂, h₃, h₄, h₅, h₆, _, h₈, _, h₁₀, h₁₁, h₁₂⟩ := mappedOf_is hx
  refine EndsIn.steps ((creates_arguments has hx).imp fun w σ₁ ⟨o, e, map', em', el', ps', made', a', n'⟩ => ?_)
  subst e
  obtain ⟨map, em, el, ps, made, a, n⟩ := made_arguments (σ := σ) (x := x) (h₁₂ ▸ props_apart h₈) (keysOfMapped_apart h₁₀)
  let vs : List (Value M) := [.obj func, .node t formals, .list r, .record env]
  let ts : List (Ref × Contents M.toSorts) := (map, objectOf (mapFields em) ps) :: (made ++ [((x.make σ).1, objectOf (argumentFields x.objectPrototype map el) x.props), (el, listOf []), (em, listOf [])])
  let ts' : List (Ref × Contents M.toSorts) := (map', objectOf (mapFields em') ps') :: (made' ++ [(o, objectOf (argumentFields x.objectPrototype map' el') x.props), (el', listOf []), (em', listOf [])])
  let R := orLost σ vs (also (itself σ) ts ts')
  have start := Agree.start σ vs
  have known : ∀ {s : Ref}, Known σ vs s → R s s := fun h => (orLost_known (fun h => .inl ⟨rfl, h⟩) h)
  have beside : ∀ {s s' : Ref}, Beside ts ts' s s' → R s s' := fun h => .inl (.inr h)
  -- as many things were made for the parameters
  have long : ∀ {all : List (M.Str × M.Str)} {ps₁ ps₂ : List (Key M.toSorts × Property M.toSorts)} {m₁ m₂ : List (Ref × Contents M.toSorts)}, Accessors x.functionPrototype x.realm x.call x.env all ps₁ m₁ →
      Accessors x.functionPrototype x.realm x.call x.env all ps₂ m₂ → m₁.length = m₂.length := fun h h' =>
    (h.same (R := fun _ _ => True) h' trivial trivial trivial fun _ _ _ => trivial).1.length
  have len := long a a'
  have hmap : R map map' := beside .here
  have ho : R (x.make σ).1 o := beside (.next (Beside.behind len .here))
  have hel : R el el' := beside (.next (Beside.behind len (.next .here)))
  have hem : R em em' := beside (.next (Beside.behind len (.next (.next .here))))
  obtain ⟨accessors, properties⟩ := a.same (R := R) a' (known (known_field h₄ nofun (.head _))) (known (known_field h₁ nofun (.head _))) (known (.argument (v := .record x.env) (by rw [h₁₁]; simp [vs]) (.head _)))
    fun s s' h => beside (.next h.before)
  have same : Pairs (fun t t' : Ref × Contents M.toSorts => t.2.Same R t'.2) ts ts' := by
    refine .cons (same_object ?_ properties) (accessors.append (.cons (same_object ?_ (.refl fun p hp => ?_)) (.cons (same_listOf .nil) (.cons (same_listOf .nil) .nil))))
    · exact .cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, same_list hem⟩ .nil))
    · exact .cons ⟨rfl, same_obj (known (known_field h₃ nofun (.head _)))⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, same_obj hmap⟩ (.cons ⟨rfl, same_list hel⟩
        (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, .plain rfl⟩ (.cons ⟨rfl, .plain rfl⟩ .nil))))))))
    · -- each value was known: an argument, %Array.prototype.values%, the function
      have hf : ∀ s ∈ (Val.obj func : Value M).refs, R s s := fun s hs => known (.argument (v := .obj func) (.head _) hs)
      have hv : ∀ s ∈ valuesOf.val.refs, R s s := fun s hs => known (known_field h₅ (value_there valuesOf) hs)
      rw [h₁₂] at hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨_, w, hw, hk, e, _⟩ := argumentProps_values h₈ p hp
        obtain ⟨j, s, hk', _⟩ := hk
        refine ⟨rfl, by rw [hk']; exact .plain rfl, ?_⟩
        rw [e]
        refine .data (.refl fun u hu => known (.from_ (t := r) (.elem (v := w.val) ?_ hu)))
        exact hw
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨rfl, .plain rfl, .data (.plain rfl)⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨rfl, same_sym (known (known_field h₆ nofun (.head _))), .data (.refl hv)⟩
      · rw [List.mem_singleton.1 hp]; exact ⟨rfl, .plain rfl, .data (.refl hf)⟩
  exact .but (start.news n n' same) (same_obj ho)

end

end EcmaEngine.ShortcutCorrect.Arguments
