import EcmaEngine.KeyCorrect
import EcmaEngine.VariableCorrect

/-!
# Properties: what the steps do when an object with the ordinary internal methods, or an array, gets one

`o.x = v` goes from PutValue (§6.2.5.6) through OrdinarySet (§10.1.9.1) to ValidateAndApplyPropertyDescriptor (§10.1.6.3), and an array looks at its `length` on the way (§10.4.2.1).
Here these steps are run, as ES2026 has them: they leave the property that `Ecma.Machine.propertySet` says, and the length that `Ecma.Machine.lengthSet` says. They make Property
Descriptors on the way, which nobody has afterwards.
-/

namespace EcmaEngine.ShortcutCorrect.Properties

open Ecma Ecma.Machine KernelTest
open EcmaEngine.ShortcutCorrect.Dates (args_var eval_field eval_record evalAll_two evalAll_cons eval_var test_is test_not test_and evalArgs_one)
open Keys (HasKeys)
open Variables (HasVariables)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ₁ σ₂ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop}

/-! ## The program -/

/-- A program has the steps of ES2026 that write properties, and its internal methods of ordinary objects. -/
structure HasProperties (P : Machine.Program) : Prop where
  steps : ∀ a ∈ writing, P.def? a = (Es2026.def? a).map Def.plain
  objects : P.objects.find? n%"ordinary object" = Es2026.objects.find? n%"ordinary object"
  keys : HasKeys P
  variables : HasVariables P

theorem HasProperties.fetch (has : HasProperties P) {a : AlgId} (ha : a ∈ writing) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-! ## Places in the store -/

theorem kept_field (h : Keeps σ σ') {r : Ref} (hr : There σ r) (f : Name) : M.field σ' r f = M.field σ r f := by
  rw [M.laws.fields_eq, M.laws.fields_eq, show M.fields σ' r = M.fields σ r from congrArg Contents.fields (h r hr)]

theorem kept_kind (h : Keeps σ σ') {r : Ref} (hr : There σ r) : M.kind σ' r = M.kind σ r := congrArg Contents.kind (h r hr)

theorem kept_prop (h : Keeps σ σ') {r : Ref} (hr : There σ r) (k : Key M.toSorts) : M.prop σ' r k = M.prop σ r k := congrFun (congrArg Contents.prop (h r hr)) k

/-- Setting the same property in both of two stores: what the first one has stays the same in the second one. -/
theorem kept_setProp (h : Keeps σ σ') {o : Ref} (ho : M.kind σ o ≠ none) (k : Key M.toSorts) (p : Property M.toSorts) : Keeps (M.setProp σ o k p) (M.setProp σ' o k p) := fun r hr => by
  have same := h o (there_of_kind ho)
  have ho' : M.kind σ' o ≠ none := by rw [kept_kind h (there_of_kind ho)]; exact ho
  rw [M.laws.setProp_eq σ o k p ho r] at hr ⊢
  rw [M.laws.setProp_eq σ' o k p ho' r]
  split
  · rw [show M.prop σ' o = M.prop σ o from congrArg Contents.prop same, show M.propKeys σ' o = M.propKeys σ o from congrArg Contents.propKeys same, same]
  · next ne => rw [ite_eq_right ne] at hr; exact h r hr

theorem kept_setField (h : Keeps σ σ') {o : Ref} (ho : M.kind σ o ≠ none) (f : Name) (v : Value M) : Keeps (M.setField σ o f v) (M.setField σ' o f v) := fun r hr => by
  have same := h o (there_of_kind ho)
  have ho' : M.kind σ' o ≠ none := by rw [kept_kind h (there_of_kind ho)]; exact ho
  rw [M.laws.setField_eq σ o f v ho r] at hr ⊢
  rw [M.laws.setField_eq σ' o f v ho' r]
  split
  · rw [show M.fields σ' o = M.fields σ o from congrArg Contents.fields same, same]
  · next ne => rw [ite_eq_right ne] at hr; exact h r hr

/-- A Record that is new since `σ` gets a field. -/
theorem kept_new (h : Keeps σ σ') {d : Ref} (new : M.contents σ d = .none M.toSorts) (hd : M.kind σ' d ≠ none) (f : Name) (v : Value M) : Keeps σ (M.setField σ' d f v) := fun r hr => by
  rw [M.laws.setField_eq σ' d f v hd r, ite_eq_right (by rintro rfl; exact hr new)]; exact h r hr

theorem kind_setField {d : Ref} (hd : M.kind σ d ≠ none) (f : Name) (v : Value M) (r : Ref) : M.kind (M.setField σ d f v) r = M.kind σ r := by
  show (M.contents _ r).kind = _
  rw [M.laws.setField_eq σ d f v hd r]; split
  · next e => subst e; rfl
  · rfl

theorem kind_setProp {o : Ref} (ho : M.kind σ o ≠ none) (k : Key M.toSorts) (p : Property M.toSorts) (r : Ref) : M.kind (M.setProp σ o k p) r = M.kind σ r := by
  show (M.contents _ r).kind = _
  rw [M.laws.setProp_eq σ o k p ho r]; split
  · next e => subst e; rfl
  · rfl

theorem field_setProp {o : Ref} (ho : M.kind σ o ≠ none) (k : Key M.toSorts) (p : Property M.toSorts) (r : Ref) (f : Name) : M.field (M.setProp σ o k p) r f = M.field σ r f := by
  rw [M.laws.fields_eq, M.laws.fields_eq]
  have : M.fields (M.setProp σ o k p) r = M.fields σ r := by
    show (M.contents _ r).fields = _
    rw [M.laws.setProp_eq σ o k p ho r]; split
    · next e => subst e; rfl
    · rfl
  rw [this]

theorem prop_setProp {o : Ref} (ho : M.kind σ o ≠ none) (k k' : Key M.toSorts) (p : Property M.toSorts) : M.prop (M.setProp σ o k p) o k' = if M.keyIs k' k then some p else M.prop σ o k' := by
  show (M.contents _ o).prop k' = _
  rw [M.laws.setProp_eq σ o k p ho o, ite_eq_left rfl]

/-! ## Values and conditions -/

theorem value_there (v : LanguageValue M.toSorts) : v.val ≠ .absent := fun h => by have := v.isLanguageValue; rw [h] at this; cases this

theorem key_there (k : Key M.toSorts) : k.val ≠ .absent := by cases k <;> nofun

theorem key_key (k : Key M.toSorts) : k.val.key? = some k := by cases k <;> rfl

/-- A property of an object in the store that a step looks at. -/
theorem property_of {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : M.prop σ o k = some p) : Prim.propertyOf σ o k.val = some p := by
  unfold Prim.propertyOf; rw [key_key]; exact h

/-- An internal slot of an object. -/
theorem eval_slot {E : Env M} {L : Locals M} {e : Exp} {o : Ref} {f : Name} {v : Value M} (he : eval E L e σ = .ok (.obj o) σ) (hf : M.field σ o f = v) (ha : v ≠ .absent) :
    eval E L (.field e f) σ = .ok v σ := by
  show getField E f (eval E L e σ) = _
  rw [he]
  show (match internalMethodOf E σ o f with | .absent => _ | v => Res.ok v σ) = _
  have : internalMethodOf E σ o f = v := by
    unfold internalMethodOf; rw [hf]
    split
    · exact absurd rfl ha
    · rfl
  rw [this]
  split
  · exact absurd rfl ha
  · rfl

theorem test_pred {E : Env M} {L : Locals M} {p : Notation.Pred} {es : List Exp} {vs : List (Value M)} {b : Bool} (he : evalAll E L es σ = .ok vs σ) (hp : predicate E σ p vs = .ok b) :
    test E L (.pred p es) σ = .ok b σ := by
  show aboutAll (fun vs σ => predicate E σ p vs) (evalAll E L es σ) = _
  rw [he]
  show Res.ofExcept σ (predicate E σ p vs) = _
  rw [hp]; rfl

/-- "`x` has a [[f]] field", of a Record that has it, and of one that has it not. -/
theorem test_has {E : Env M} {L : Locals M} {x : Nat} {d : Ref} {f : Name} {v : Value M} (hx : local? L x = .record d) (hf : M.field σ d f = v) (hv : v ≠ .absent) :
    test E L (.hasField (.var x) f) σ = .ok true σ := by
  show about (hasFieldOf f) (readLocal (local? L x) σ) = _
  rw [hx]
  show Res.ofExcept σ (Prim.hasField σ d f) = _
  unfold Prim.hasField
  rw [hf]
  split
  · exact absurd rfl hv
  · rfl

theorem test_hasnt {E : Env M} {L : Locals M} {x : Nat} {d : Ref} {f : Name} (hx : local? L x = .record d) (hf : M.field σ d f = .absent) (ha : M.field σ d Prim.askedBy = .absent) :
    test E L (.hasField (.var x) f) σ = .ok false σ := by
  show about (hasFieldOf f) (readLocal (local? L x) σ) = _
  rw [hx]
  show Res.ofExcept σ (Prim.hasField σ d f) = _
  unfold Prim.hasField
  rw [hf, ha]; rfl

/-- "`x`.[[f]] is *true*", and "is *false*". -/
theorem test_flag {E : Env M} {L : Locals M} {x : Nat} {d : Ref} {f : Name} {b c : Bool} (hx : local? L x = .record d) (hf : M.field σ d f = .bool b) :
    test E L (.is (.field (.var x) f) (.lit (.bool c))) σ = .ok (b == c) σ :=
  (test_is (v := .bool b) (w := .bool c) (eval_field (eval_var hx nofun) hf nofun) rfl).trans (by cases b <;> cases c <;> rfl)

/-! ## Property Descriptors -/

/-- A Property Descriptor with a [[Value]], and without what an accessor property has. -/
structure IsData (σ : M.Store) (d : Ref) (v : LanguageValue M.toSorts) : Prop where
  kind : M.kind σ d = some n%"Property Descriptor"
  get : M.field σ d n%"Get" = .absent
  set : M.field σ d n%"Set" = .absent
  asked : M.field σ d Prim.askedBy = .absent
  value : M.field σ d n%"Value" = v.val

/-- One that says all of a data property. -/
structure IsFull (σ : M.Store) (d : Ref) (v : LanguageValue M.toSorts) (w e c : Bool) : Prop extends IsData σ d v where
  writable : M.field σ d n%"Writable" = .bool w
  enumerable : M.field σ d n%"Enumerable" = .bool e
  configurable : M.field σ d n%"Configurable" = .bool c

/-- One that says nothing else of a writable data property than what it is, but for its value. -/
structure IsChange (σ : M.Store) (d : Ref) (v : LanguageValue M.toSorts) (e c : Bool) : Prop extends IsData σ d v where
  writable : M.field σ d n%"Writable" = .absent ∨ M.field σ d n%"Writable" = .bool true
  enumerable : M.field σ d n%"Enumerable" = .absent ∨ M.field σ d n%"Enumerable" = .bool e
  configurable : M.field σ d n%"Configurable" = .absent ∨ M.field σ d n%"Configurable" = .bool c

section
variable {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool}

theorem IsData.there (h : IsData σ d v) : There σ d := there_of_kind (by rw [h.kind]; exact nofun)

theorem IsData.keeps (h : IsData σ d v) (hk : Keeps σ σ') : IsData σ' d v :=
  ⟨(kept_kind hk h.there).trans h.kind, (kept_field hk h.there _).trans h.get, (kept_field hk h.there _).trans h.set, (kept_field hk h.there _).trans h.asked, (kept_field hk h.there _).trans h.value⟩

theorem IsFull.keeps (h : IsFull σ d v w e c) (hk : Keeps σ σ') : IsFull σ' d v w e c :=
  ⟨h.toIsData.keeps hk, (kept_field hk h.there _).trans h.writable, (kept_field hk h.there _).trans h.enumerable, (kept_field hk h.there _).trans h.configurable⟩

theorem IsChange.keeps (h : IsChange σ d v e c) (hk : Keeps σ σ') : IsChange σ' d v e c :=
  ⟨h.toIsData.keeps hk, by rw [kept_field hk h.there]; exact h.writable, by rw [kept_field hk h.there]; exact h.enumerable, by rw [kept_field hk h.there]; exact h.configurable⟩

theorem IsFull.change (h : IsFull σ d v true e c) : IsChange σ d v e c := ⟨h.toIsData, .inr h.writable, .inr h.enumerable, .inr h.configurable⟩

/-- A Property Descriptor with these fields. -/
theorem isFull_of (hk : M.kind σ d = some n%"Property Descriptor")
    (hf : M.fields σ d = [(n%"Value", v.val), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]) : IsFull σ d v w e c := by
  have at_ (f : Name) : M.field σ d f = (find? f [(n%"Value", v.val), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]).getD .absent := by
    rw [M.laws.fields_eq, hf]
  exact ⟨⟨hk, at_ _, at_ _, at_ _, at_ _⟩, at_ _, at_ _, at_ _⟩
end

theorem present_value (v : LanguageValue M.toSorts) (f : Name) (fs : List (Name × Value M)) : present ((f, v.val) :: fs) = (f, v.val) :: present fs := by
  conv => lhs; unfold present
  have := v.isLanguageValue
  cases hv : v.val <;> first | rfl | (rw [hv] at this; cases this)

section
variable (has : HasProperties P)
include has

/-- §6.2.6.1 and §6.2.6.2, of the Property Descriptor of a data property. -/
theorem not_accessor {d : Ref} {v : LanguageValue M.toSorts} (h : IsData σ d v) : EndsIn P H cx ag σ n%"IsAccessorDescriptor" [.record d] fun w σ' => w = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsAccessorDescriptor") (by decide)
  exact ⟨_, has.steps n%"IsAccessorDescriptor" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_hasnt rfl h.get h.asked) (.no (at_ 2) (fun E _ => test_hasnt rfl h.set h.asked)
    (.ret (at_ 4) (fun E _ => rfl) ⟨rfl, rfl⟩))⟩

theorem is_data {d : Ref} {v : LanguageValue M.toSorts} (h : IsData σ d v) : EndsIn P H cx ag σ n%"IsDataDescriptor" [.record d] fun w σ' => w = .bool true ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsDataDescriptor") (by decide)
  exact ⟨_, has.steps n%"IsDataDescriptor" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => test_has rfl h.value (value_there v)) (.ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩

theorem not_generic {d : Ref} {v : LanguageValue M.toSorts} (h : IsData σ d v) : EndsIn P H cx ag σ n%"IsGenericDescriptor" [.record d] fun w σ' => w = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsGenericDescriptor") (by decide)
  refine ⟨_, has.steps n%"IsGenericDescriptor" (by decide), rfl, rfl, .gives (at_ 0) (fun E _ => rfl) (not_accessor has h) fun w σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .no (at_ 1) (fun E _ => rfl) (.gives (at_ 3) (fun E _ => rfl) (is_data has h) fun w σ₁ ⟨e, k⟩ => ?_)
  subst e; subst k
  exact .yes (at_ 4) (fun E _ => rfl) (.ret (at_ 5) (fun E _ => rfl) ⟨rfl, rfl⟩)

/-! ## The own property of an object (§10.1.5.1) -/

theorem get_nothing {o : Ref} {k : Key M.toSorts} (h : M.prop σ o k = none) : EndsIn P H cx ag σ n%"OrdinaryGetOwnProperty" [.obj o, k.val] fun v σ' => v = .undefined ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"OrdinaryGetOwnProperty") (by decide)
  refine ⟨_, has.steps n%"OrdinaryGetOwnProperty" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => test_not (b := false) (test_pred (evalAll_two rfl (eval_var rfl (key_there k))) ?_))
    (.ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
  show (match k.val.key? with | some k => Except.ok (M.prop σ o k).isSome | none => _) = _
  rw [key_key]; show Except.ok (M.prop σ o k).isSome = _; rw [h]; rfl

/-- The Property Descriptor that is made for a data property is new, and says all of it. -/
theorem get_data {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {w e c : Bool} (there : There σ o) (h : M.prop σ o k = some (.data v w e c)) :
    EndsIn P H cx ag σ n%"OrdinaryGetOwnProperty" [.obj o, k.val] fun x σ' => Keeps σ σ' ∧ ∃ d, x = .record d ∧ M.contents σ d = .none M.toSorts ∧ IsFull σ' d v w e c := by
  have at_ := has.fetch (a := n%"OrdinaryGetOwnProperty") (by decide)
  let d := (M.alloc σ n%"Property Descriptor" []).1
  let σ₁ := (M.alloc σ n%"Property Descriptor" []).2
  have new : M.contents σ d = .none M.toSorts := M.laws.alloc_new ..
  have made : M.contents σ₁ d = { Contents.none M.toSorts with kind := some n%"Property Descriptor" } := (M.laws.alloc_contents ..).trans (ite_eq_left rfl)
  have k₁ : Keeps σ σ₁ := Keeps.alloc _ _ _
  have kind₁ : M.kind σ₁ d = some n%"Property Descriptor" := congrArg Contents.kind made
  -- one field after the other
  have step {τ : M.Store} (hk : Keeps σ τ) (hd : M.kind τ d = some n%"Property Descriptor") (f : Name) (x : Value M) : Keeps σ (M.setField τ d f x) ∧
      M.kind (M.setField τ d f x) d = some n%"Property Descriptor" ∧ M.fields (M.setField τ d f x) d = setIn f x (M.fields τ d) := by
    have ne : M.kind τ d ≠ none := by rw [hd]; exact nofun
    refine ⟨kept_new hk new ne f x, (kind_setField ne f x d).trans hd, ?_⟩
    show (M.contents _ d).fields = _
    rw [M.laws.setField_eq τ d f x ne d, ite_eq_left rfl]
  obtain ⟨k₂, kind₂, f₂⟩ := step k₁ kind₁ n%"Value" v.val
  obtain ⟨k₃, kind₃, f₃⟩ := step k₂ kind₂ n%"Writable" (.bool w)
  obtain ⟨k₄, kind₄, f₄⟩ := step k₃ kind₃ n%"Enumerable" (.bool e)
  obtain ⟨k₅, kind₅, f₅⟩ := step k₄ kind₄ n%"Configurable" (.bool c)
  have says {τ : M.Store} (hk : Keeps σ τ) {E : Env M} {L : Locals M} {a : Name} {x : Value M} (h2 : local? L 2 = .record d) (h3 : local? L 3 = .prop o k.val)
      (ha : Prim.attributeOf (.data v w e c) a = some x) : evalAll E L [.var 2, .prim .attribute [.var 3, .lit (.field a)]] τ = .ok [.record d, x] τ := by
    refine evalAll_two (eval_var h2 nofun) ?_
    show runPrim .attribute E (prependTo (local? L 3) (.ok [.enum a] τ)) = _
    rw [h3]
    show (match Prim.propertyOf τ o k.val with | some p => _ | none => _) = _
    rw [property_of ((kept_prop hk there k).trans h)]
    show (match Prim.attributeOf (.data v w e c) a with | some v => Prim.pure v τ | none => _) = _
    rw [ha]; rfl
  refine ⟨_, has.steps n%"OrdinaryGetOwnProperty" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_not (b := true) (test_pred (evalAll_two rfl (eval_var rfl (key_there k))) ?_)) ?_⟩
  · show (match k.val.key? with | some k => Except.ok (M.prop σ o k).isSome | none => _) = _
    rw [key_key]; show Except.ok (M.prop σ o k).isSome = _; rw [h]; rfl
  refine .eval (at_ 2) (v := .record d) (σ' := σ₁) (fun E _ => rfl) (.eval (at_ 3) (v := .prop o k.val) (fun E _ => rfl) (.yes (at_ 4) (fun E _ => test_pred (vs := [.prop o k.val]) rfl ?_) ?_))
  · show (match Prim.propertyOf σ₁ o k.val with | some p => _ | none => _) = _
    rw [property_of ((kept_prop k₁ there k).trans h)]
  refine .put (at_ 5) (fun E _ => says k₁ rfl rfl rfl) (.put (at_ 6) (fun E _ => says k₂ rfl rfl rfl) (.jump (at_ 7) (.put (at_ 11) (fun E _ => says k₃ rfl rfl rfl)
    (.put (at_ 12) (fun E _ => says k₄ rfl rfl rfl) (.ret (at_ 13) (fun E _ => rfl) ⟨k₅, d, rfl, new, isFull_of kind₅ ?_⟩)))))
  rw [f₅, f₄, f₃, f₂, show M.fields σ₁ d = [] from congrArg Contents.fields made]
  have : setIn n%"Value" v.val [] = [(n%"Value", v.val)] := by
    have := v.isLanguageValue
    cases hv : v.val <;> first | rfl | (rw [hv] at this; cases this)
  rw [this]; rfl

end

/-! ## Objects with the ordinary internal methods (§10.1) -/

/-- An internal method of an object that is the one of ordinary objects. -/
theorem ordinary_method (has : HasProperties P) {o : Ref} {m : Name} {a : AlgId} (h : hasOrdinary σ o m = true)
    (hm : (Es2026.objects.find? n%"ordinary object").bind (find? m) = some a) (E : Env M) (hE : E.prog = P) : internalMethodOf E σ o m = .alg a := by
  unfold hasOrdinary at h
  split at h
  case h_2 => cases h
  next hf =>
  unfold internalMethodOf Prim.methodOf
  rw [hf, hE, has.objects]
  cases ho : Es2026.objects.find? n%"ordinary object" with
  | none => rw [ho] at hm; cases hm
  | some ms => rw [ho] at hm; simp only; rw [show find? m ms = some a from hm]

/-- An object whose [[GetOwnProperty]] and [[IsExtensible]] are the ordinary ones. -/
structure IsPlain (σ : M.Store) (o : Ref) (extensible : Bool) : Prop where
  kind : M.kind σ o ≠ none
  get : hasOrdinary σ o n%"GetOwnProperty" = true
  asks : hasOrdinary σ o n%"IsExtensible" = true
  slot : M.field σ o n%"Extensible" = .bool extensible

theorem hasOrdinary_same {o : Ref} {m : Name} (h : M.field σ' o m = M.field σ o m) : hasOrdinary σ' o m = hasOrdinary σ o m := by unfold hasOrdinary; rw [h]

theorem IsPlain.same {o : Ref} {b : Bool} (h : IsPlain σ o b) (hk : M.kind σ' o = M.kind σ o) (hf : ∀ f, M.field σ' o f = M.field σ o f) : IsPlain σ' o b :=
  ⟨by rw [hk]; exact h.kind, by rw [hasOrdinary_same (hf _)]; exact h.get, by rw [hasOrdinary_same (hf _)]; exact h.asks, (hf _).trans h.slot⟩

theorem IsPlain.keeps {o : Ref} {b : Bool} (h : IsPlain σ o b) (hk : Keeps σ σ') : IsPlain σ' o b :=
  h.same (kept_kind hk (there_of_kind h.kind)) (kept_field hk (there_of_kind h.kind))

/-- What a Property Descriptor makes of the property that an object has for a key: a new property, or a writable one with another value. -/
inductive Makes (σ : M.Store) (o : Ref) (k : Key M.toSorts) (d : Ref) (extensible : Bool) : Property M.toSorts → Prop where
  | new {v : LanguageValue M.toSorts} {w e c : Bool} (hx : extensible = true) (h : M.prop σ o k = none) (hd : IsFull σ d v w e c) : Makes σ o k d extensible (.data v w e c)
  | old {v₀ v : LanguageValue M.toSorts} {e c : Bool} (h : M.prop σ o k = some (.data v₀ true e c)) (hd : IsChange σ d v e c) : Makes σ o k d extensible (.data v true e c)

theorem fieldOr_is {d : Ref} {f : Name} {v v₀ : LanguageValue M.toSorts} (h : M.field σ d f = v.val) : Act.fieldOr σ d f v₀ = some v := by
  unfold Act.fieldOr
  rw [h]
  split
  · next e => exact absurd e (value_there v)
  · exact Val.language?_eq_some.2 rfl

theorem written_is {d : Ref} {v v₀ : LanguageValue M.toSorts} {e c : Bool} (h : IsChange σ d v e c) : Act.written σ d (.data v₀ true e c) = some (.data v true e c) := by
  unfold Act.written
  simp only [h.get, h.set, fieldOr_is h.value]
  rcases h.writable with hw | hw <;> rcases h.enumerable with he | he <;> rcases h.configurable with hc | hc <;> simp only [hw, he, hc]

theorem test_isA {E : Env M} {L : Locals M} {e : Exp} {t : Notation.Ty} {v : Value M} {b : Bool} (he : eval E L e σ = .ok v σ) (hb : isA E σ t v = b) : test E L (.isA e t) σ = .ok b σ := by
  show isAOf E t (eval E L e σ) = _
  rw [he]
  show Res.ok (isA E σ t v) σ = _
  rw [hb]

section
variable (has : HasProperties P)
include has

/-- §7.2.5, §10.1.3 -/
theorem is_extensible {o : Ref} {b : Bool} (h : IsPlain σ o b) : EndsIn P H cx ag σ n%"IsExtensible" [.obj o] fun v σ' => v = .normal (.bool b) ∧ σ' = σ := by
  have at₁ := has.fetch (a := n%"IsExtensible") (by decide)
  have at₂ := has.fetch (a := n%"ordinary object.[[IsExtensible]]") (by decide)
  have at₃ := has.fetch (a := n%"OrdinaryIsExtensible") (by decide)
  have slot : EndsIn P H cx ag σ n%"OrdinaryIsExtensible" [.obj o] fun v σ' => v = .bool b ∧ σ' = σ :=
    ⟨_, has.steps n%"OrdinaryIsExtensible" (by decide), rfl, rfl, .ret (at₃ 0) (fun E _ => eval_slot rfl h.slot nofun) ⟨rfl, rfl⟩⟩
  have method : EndsIn P H cx ag σ n%"ordinary object.[[IsExtensible]]" [.obj o] fun v σ' => v = .normal (.bool b) ∧ σ' = σ := by
    refine ⟨_, has.steps n%"ordinary object.[[IsExtensible]]" (by decide), rfl, rfl, .gives (at₂ 0) (fun E _ => rfl) slot fun v σ₁ ⟨e, k⟩ => ?_⟩
    subst e; subst k
    exact .ret (at₂ 1) (fun E _ => rfl) ⟨rfl, rfl⟩
  refine ⟨_, has.steps n%"IsExtensible" (by decide), rfl, rfl, .internal (at₁ 0) (fun E _ => rfl) rfl (ordinary_method has h.asks rfl) method fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  exact .unwrap (at₁ 1) rfl (.ret (at₁ 2) (fun E _ => rfl) ⟨rfl, rfl⟩)

/-- [[GetOwnProperty]] of an ordinary object (§10.1.5), when it has no such property. -/
theorem own_nothing {o : Ref} {k : Key M.toSorts} (h : M.prop σ o k = none) : EndsIn P H cx ag σ n%"ordinary object.[[GetOwnProperty]]" [.obj o, k.val] fun v σ' => v = .normal .undefined ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ordinary object.[[GetOwnProperty]]") (by decide)
  refine ⟨_, has.steps n%"ordinary object.[[GetOwnProperty]]" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o, k.val]) (fun E _ => rfl) (get_nothing has h) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  exact .ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩

/-- The same, when it has a data property. -/
theorem own_data {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {w e c : Bool} (there : There σ o) (h : M.prop σ o k = some (.data v w e c)) :
    EndsIn P H cx ag σ n%"ordinary object.[[GetOwnProperty]]" [.obj o, k.val] fun x σ' => Keeps σ σ' ∧ ∃ d, x = .normal (.record d) ∧ M.contents σ d = .none M.toSorts ∧ IsFull σ' d v w e c := by
  have at_ := has.fetch (a := n%"ordinary object.[[GetOwnProperty]]") (by decide)
  refine ⟨_, has.steps n%"ordinary object.[[GetOwnProperty]]" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.obj o, k.val]) (fun E _ => rfl) (get_data has there h) fun x σ₁ ⟨hk, d, e, new, hd⟩ => ?_⟩
  subst e
  exact .ret (at_ 1) (fun E _ => rfl) ⟨hk, d, rfl, new, hd⟩

/-- ValidateAndApplyPropertyDescriptor (§10.1.6.3) for a new property. -/
theorem applied_new {o : Ref} {k : Key M.toSorts} {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool} (hd : IsFull σ d v w e c) :
    EndsIn P H cx ag σ n%"ValidateAndApplyPropertyDescriptor" [.obj o, k.val, .bool true, .record d, .undefined] fun x σ' => x = .bool true ∧ σ' = M.setProp σ o k (.data v w e c) := by
  have at_ := has.fetch (a := n%"ValidateAndApplyPropertyDescriptor") (by decide)
  refine ⟨_, has.steps n%"ValidateAndApplyPropertyDescriptor" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_isA (eval_var rfl (key_there k)) (by cases k <;> rfl)) ?_⟩
  refine .yes (at_ 1) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.gives (at_ 6) (vs := [.record d]) (fun E _ => rfl) (not_accessor has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_)))
  subst e; subst k'
  refine .no (at_ 7) (fun E _ => rfl) (.act (at_ 10) (vs := [k.val, .obj o, .record d]) (fun E _ => rfl) (fun E _ => ?_) (.ret (at_ 11) (fun E _ => rfl) ⟨rfl, rfl⟩))
  show (match k.val.key?, Act.fieldOr σ₁ d n%"Value" .undefined with | some k, some v => Acted.ok (M.setProp σ₁ o k _) cx | some _, none => _ | none, _ => _) = _
  rw [key_key, fieldOr_is hd.value]
  unfold Act.flag
  rw [hd.writable, hd.enumerable, hd.configurable]

/-- The same, when the property is writable and gets another value. -/
theorem applied_old {o : Ref} {k : Key M.toSorts} {d d₀ : Ref} {v v₀ : LanguageValue M.toSorts} {b e c : Bool} (h : M.prop σ o k = some (.data v₀ true e c)) (hd : IsChange σ d v e c)
    (h₀ : IsFull σ d₀ v₀ true e c) : EndsIn P H cx ag σ n%"ValidateAndApplyPropertyDescriptor" [.obj o, k.val, .bool b, .record d, .record d₀] fun x σ' =>
      x = .bool true ∧ σ' = M.setProp σ o k (.data v true e c) := by
  have at_ := has.fetch (a := n%"ValidateAndApplyPropertyDescriptor") (by decide)
  -- from step 5 on
  have last {L : Locals M} (hs : L.size = 13) (h0 : local? L 0 = .obj o) (h1 : local? L 1 = k.val) (h3 : local? L 3 = .record d) (h4 : local? L 4 = .record d₀) :
      Ends P H cx ag anywhere σ n%"ValidateAndApplyPropertyDescriptor" 44 L fun x σ' => x = .bool true ∧ σ' = M.setProp σ o k (.data v true e c) := by
    refine .yes (at_ 44) (fun E _ => test_not (b := false) (test_is (v := .obj o) (w := .undefined) (eval_var h0 nofun) rfl)) (.gives (at_ 45) (vs := [.record d₀]) (fun E _ => ?_) (is_data has h₀.toIsData)
      fun x σ₁ ⟨e, k'⟩ => ?_)
    · show prependTo (local? L 4) (.ok [] σ) = _; rw [h4]; rfl
    subst e; subst k'
    refine .yes (at_ 46) (fun E _ => Dates.test_bool (b := true) (local?_same _ (by rw [hs]; decide))) (.gives (at_ 47) (vs := [.record d]) (fun E _ => ?_) (not_accessor has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_)
    · show prependTo (local? _ 3) (.ok [] σ₁) = _; rw [local?_apart _ (by decide), h3]; rfl
    subst e; subst k'
    refine .no (at_ 48) (fun E _ => Dates.test_bool (b := false) (local?_same _ (by rw [size_setLocal, hs]; decide))) (.eval (at_ 51) (v := .bool false) (fun E _ => rfl) (.jump (at_ 52)
      (.no (at_ 54) (fun E _ => Dates.test_bool (b := false) (local?_same _ (by rw [size_setLocal, size_setLocal, hs]; decide))) (.gives (at_ 65) (vs := [.record d₀]) (fun E _ => ?_)
        (not_accessor has h₀.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_))))
    · show prependTo (local? _ 4) (.ok [] σ₁) = _; rw [local?_apart _ (by decide), local?_apart _ (by decide), local?_apart _ (by decide), h4]; rfl
    subst e; subst k'
    refine .no (at_ 66) (fun E _ => Dates.test_bool (b := false) (local?_same _ (by simp only [size_setLocal, hs]; decide))) (.eval (at_ 73) (v := .bool false) (fun E _ => rfl)
      (.no (at_ 74) (fun E _ => Dates.test_bool (b := false) (local?_same _ (by simp only [size_setLocal, hs]; decide))) (.act (at_ 85) (vs := [k.val, .obj o, .record d]) (fun E _ => ?_) (fun E _ => ?_)
        (.ret (at_ 86) (fun E _ => rfl) ⟨rfl, rfl⟩))))
    · show prependTo (local? _ 1) (prependTo (local? _ 0) (prependTo (local? _ 3) (.ok [] σ₁))) = _
      simp only [local?_apart _ (show (12 : Nat) ≠ 1 by decide), local?_apart _ (show (10 : Nat) ≠ 1 by decide), local?_apart _ (show (9 : Nat) ≠ 1 by decide), local?_apart _ (show (8 : Nat) ≠ 1 by decide),
        local?_apart _ (show (7 : Nat) ≠ 1 by decide), local?_apart _ (show (12 : Nat) ≠ 0 by decide), local?_apart _ (show (10 : Nat) ≠ 0 by decide), local?_apart _ (show (9 : Nat) ≠ 0 by decide),
        local?_apart _ (show (8 : Nat) ≠ 0 by decide), local?_apart _ (show (7 : Nat) ≠ 0 by decide), local?_apart _ (show (12 : Nat) ≠ 3 by decide), local?_apart _ (show (10 : Nat) ≠ 3 by decide),
        local?_apart _ (show (9 : Nat) ≠ 3 by decide), local?_apart _ (show (8 : Nat) ≠ 3 by decide), local?_apart _ (show (7 : Nat) ≠ 3 by decide), h0, h1, h3]
      rfl
    · show (match k.val.key? with | some k => (match M.prop σ₁ o k with | some p => (match Act.written σ₁ d p with | some p => Acted.ok (M.setProp σ₁ o k p) cx | none => _) | none => _) | none => _) = _
      rw [key_key]
      simp only [h, written_is hd]
  refine ⟨_, has.steps n%"ValidateAndApplyPropertyDescriptor" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_isA (eval_var rfl (key_there k)) (by cases k <;> rfl)) ?_⟩
  refine .no (at_ 1) (fun E _ => rfl) (.assert (at_ 12) (fun E _ => test_pred (vs := [.record d₀]) rfl ?_) (.no (at_ 13) (fun E _ => test_pred (vs := [.record d]) rfl ?_) ?_))
  · show Except.ok (isFullyPopulated σ d₀) = _
    unfold isFullyPopulated
    simp only [h₀.enumerable, h₀.configurable, h₀.value, h₀.writable]
    have := h₀.value ▸ value_there v₀
    have there : Machine.isThere v₀.val = true := by
      have := v₀.isLanguageValue
      cases hv : v₀.val <;> first | rfl | (rw [hv] at this; cases this)
    rw [there]; simp [Machine.isThere]
  · show (Prim.allFieldsOf σ d).map (·.isEmpty) = _
    unfold Prim.allFieldsOf
    rw [hd.asked]
    show Except.ok (M.fields σ d).isEmpty = _
    cases hf : M.fields σ d with
    | nil => exact absurd (by rw [← hd.value, M.laws.fields_eq, hf]; rfl) (value_there v)
    | cons f fs => rfl
  refine .branch (at_ 15) (fun E _ => test_flag (b := c) (c := false) rfl h₀.configurable) (fun hc => ?_) fun _ => last rfl rfl rfl rfl rfl
  obtain rfl : c = false := by cases c <;> first | rfl | cases hc
  refine .no (at_ 16) (fun E _ => ?_) (.no (at_ 18) (fun E _ => ?_) (.gives (at_ 20) (vs := [.record d]) (fun E _ => rfl) (not_generic has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_))
  · rcases hd.configurable with hc | hc
    · exact test_and (b := false) (b' := false) (test_hasnt rfl hc hd.asked) nofun fun _ => rfl
    · exact test_and (b := true) (b' := false) (test_has rfl hc nofun) (fun _ => test_flag (b := false) (c := true) rfl hc) nofun
  · rcases hd.enumerable with he | he
    · exact test_and (b := false) (b' := false) (test_hasnt rfl he hd.asked) nofun fun _ => rfl
    · refine test_and (b := true) (b' := false) (test_has rfl he nofun) (fun _ => test_not (b := true) ?_) nofun
      refine (test_is (v := .bool e) (w := .bool e) (eval_field rfl he nofun) (eval_field rfl h₀.enumerable nofun)).trans ?_
      cases e <;> rfl
  subst e; subst k'
  refine .yes (at_ 21) (fun E _ => rfl) (.gives (at_ 22) (vs := [.record d]) (fun E _ => rfl) (not_accessor has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_)
  subst e; subst k'
  refine .gives (at_ 23) (vs := [.record d₀]) (fun E _ => rfl) (not_accessor has h₀.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_
  subst e; subst k'
  refine .no (at_ 24) (fun E _ => rfl) (.eval (at_ 27) (v := .bool false) (fun E _ => rfl) (.jump (at_ 28) (.no (at_ 30) (fun E _ => rfl) (.gives (at_ 32) (vs := [.record d₀]) (fun E _ => rfl)
    (not_accessor has h₀.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_))))
  subst e; subst k'
  exact .no (at_ 33) (fun E _ => rfl) (.no (at_ 39) (fun E _ => test_flag (b := true) (c := false) rfl h₀.writable) (last rfl rfl rfl rfl rfl))

/-- OrdinaryDefineOwnProperty (§10.1.6.1). The steps make a Property Descriptor of the property that is there. -/
theorem defined {o : Ref} {k : Key M.toSorts} {d : Ref} {b : Bool} {p : Property M.toSorts} (plain : IsPlain σ o b) (h : Makes σ o k d b p) :
    EndsIn P H cx ag σ n%"OrdinaryDefineOwnProperty" [.obj o, k.val, .record d] fun x σ' => x = .normal (.bool true) ∧ Keeps (M.setProp σ o k p) σ' := by
  have at_ := has.fetch (a := n%"OrdinaryDefineOwnProperty") (by decide)
  refine ⟨_, has.steps n%"OrdinaryDefineOwnProperty" (by decide), rfl, rfl, ?_⟩
  cases h with
  | new hx h hd =>
    subst hx
    refine .internal (at_ 0) (vs := [k.val]) (fun E _ => rfl) rfl (ordinary_method has plain.get rfl) (own_nothing has h) fun x σ₁ ⟨e, k'⟩ => ?_
    subst e; subst k'
    refine .unwrap (at_ 1) rfl (.gives (at_ 2) (vs := [.obj o]) (fun E _ => rfl) (is_extensible has plain) fun x σ₁ ⟨e, k'⟩ => ?_)
    subst e; subst k'
    refine .unwrap (at_ 3) rfl (.gives (at_ 4) (vs := [.obj o, k.val, .bool true, .record d, .undefined]) (fun E _ => rfl) (applied_new has hd) fun x σ₁ ⟨e, k'⟩ => ?_)
    subst e; subst k'
    exact .ret (at_ 5) (fun E _ => rfl) ⟨rfl, .refl _⟩
  | old h hd =>
    refine .internal (at_ 0) (vs := [k.val]) (fun E _ => rfl) rfl (ordinary_method has plain.get rfl) (own_data has (there_of_kind plain.kind) h) fun x σ₁ ⟨hk, d₀, e, new, h₀⟩ => ?_
    subst e
    refine .unwrap (at_ 1) rfl (.gives (at_ 2) (vs := [.obj o]) (fun E _ => rfl) (is_extensible has (plain.keeps hk)) fun x σ₂ ⟨e, k'⟩ => ?_)
    subst e; subst k'
    refine .unwrap (at_ 3) rfl (.gives (at_ 4) (vs := [.obj o, k.val, .bool b, .record d, .record d₀]) (fun E _ => rfl)
      (applied_old has ((kept_prop hk (there_of_kind plain.kind) k).trans h) (hd.keeps hk) h₀) fun x σ₂ ⟨e, k'⟩ => ?_)
    subst e; subst k'
    exact .ret (at_ 5) (fun E _ => rfl) ⟨rfl, kept_setProp hk plain.kind _ _⟩
end

/-! ## [[DefineOwnProperty]] of an ordinary object and of an array (§10.1.6, §10.4.2.1) -/

/-- Two stores say the same of all that is in the first one, but for what a Reference Record is about. -/
structure Alike (σ σ' : M.Store) : Prop where
  there : ∀ r, There σ r → There σ' r
  kind : ∀ r, There σ r → M.kind σ' r = M.kind σ r
  field : ∀ r, There σ r → ∀ f, f ≠ n%"ReferencedName" → M.field σ' r f = M.field σ r f
  prop : ∀ r, There σ r → ∀ k, M.prop σ' r k = M.prop σ r k

theorem alike_of_keeps (h : Keeps σ σ') : Alike σ σ' :=
  ⟨fun r hr => by show M.contents σ' r ≠ _; rw [h r hr]; exact hr, fun _ hr => kept_kind h hr, fun _ hr f _ => kept_field h hr f, fun _ hr k => kept_prop h hr k⟩

theorem Alike.trans (h : Alike σ σ') (h' : Alike σ' σ'') : Alike σ σ'' :=
  ⟨fun r hr => h'.there r (h.there r hr), fun r hr => (h'.kind r (h.there r hr)).trans (h.kind r hr), fun r hr f hf => (h'.field r (h.there r hr) f hf).trans (h.field r hr f hf),
    fun r hr k => (h'.prop r (h.there r hr) k).trans (h.prop r hr k)⟩

theorem alike_named {ref : Ref} (hr : M.kind σ ref ≠ none) (v : Value M) : Alike σ (M.setField σ ref n%"ReferencedName" v) where
  there r h := by
    show M.contents _ r ≠ _
    rw [M.laws.setField_eq σ ref _ v hr r]; split
    · intro e; exact hr (congrArg Contents.kind e)
    · exact h
  kind r _ := kind_setField hr _ v r
  field r _ f hf := by
    by_cases e : r = ref
    · subst e; rw [M.laws.field_setField σ r _ f v hr, ite_eq_right hf]
    · rw [M.laws.fields_eq, M.laws.fields_eq]
      have : M.fields (M.setField σ ref n%"ReferencedName" v) r = M.fields σ r := by
        show (M.contents _ r).fields = _
        rw [M.laws.setField_eq σ ref _ v hr r, ite_eq_right e]; rfl
      rw [this]
  prop r _ k := by
    show (M.contents _ r).prop k = _
    rw [M.laws.setField_eq σ ref _ v hr r]; split
    · next e => subst e; rfl
    · rfl

theorem IsPlain.there {o : Ref} {b : Bool} (h : IsPlain σ o b) : There σ o := there_of_kind h.kind

theorem IsPlain.alike {o : Ref} {b : Bool} (h : IsPlain σ o b) (ha : Alike σ σ') : IsPlain σ' o b :=
  ⟨by rw [ha.kind o h.there]; exact h.kind, by rw [hasOrdinary_same (ha.field o h.there _ (by decide))]; exact h.get,
    by rw [hasOrdinary_same (ha.field o h.there _ (by decide))]; exact h.asks, (ha.field o h.there _ (by decide)).trans h.slot⟩

theorem lengthSet_alike (ha : Alike σ σ') {o : Ref} (ho : There σ o) (k : Key M.toSorts) : lengthSet P σ' o k = lengthSet P σ o k := by
  unfold lengthSet
  rw [ha.field o ho _ (by decide)]
  cases k with
  | str s => simp only [lengthAt, ha.prop o ho]
  | sym r => split <;> first | rfl | (next a _ => cases Nat.beq a n%"Array exotic object.[[DefineOwnProperty]]" <;> rfl)

/-- The parser is all that `lengthSet` asks a program for. -/
theorem lengthSet_parser {P' : Machine.Program} (hp : P'.parser = P.parser) (o : Ref) (k : Key M.toSorts) : lengthSet P' σ o k = lengthSet P σ o k := by
  unfold lengthSet lengthAt parsedIndex; rw [hp]

theorem Makes.keeps {o : Ref} {k : Key M.toSorts} {d : Ref} {b : Bool} {p : Property M.toSorts} (h : Makes σ o k d b p) (there : There σ o) (hk : Keeps σ σ') : Makes σ' o k d b p := by
  cases h with
  | new hx h hd => exact .new hx ((kept_prop hk there k).trans h) (hd.keeps hk)
  | old h hd => exact .old ((kept_prop hk there k).trans h) (hd.keeps hk)

theorem kept_writeBoth (h : Keeps σ σ') {o : Ref} (ho : M.kind σ o ≠ none) (k : Key M.toSorts) (p : Property M.toSorts) (length : Option (Property M.toSorts)) :
    Keeps (writeBoth σ o k p length) (writeBoth σ' o k p length) := by
  cases length with
  | none => exact kept_setProp h ho k p
  | some l => exact kept_setProp (kept_setProp h ho k p) (by rw [kind_setProp ho]; exact ho) _ l

theorem IsFull.same {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool} (h : IsFull σ d v w e c) (hk : M.kind σ' d = M.kind σ d) (hf : ∀ f, M.field σ' d f = M.field σ d f) : IsFull σ' d v w e c :=
  ⟨⟨hk.trans h.kind, (hf _).trans h.get, (hf _).trans h.set, (hf _).trans h.asked, (hf _).trans h.value⟩, (hf _).trans h.writable, (hf _).trans h.enumerable, (hf _).trans h.configurable⟩

/-- A Property Descriptor that gets another value. -/
theorem IsFull.revalued {d : Ref} {v : LanguageValue M.toSorts} {w e c : Bool} (h : IsFull σ d v w e c) (v' : LanguageValue M.toSorts) : IsFull (M.setField σ d n%"Value" v'.val) d v' w e c := by
  have hk : M.kind σ d ≠ none := by rw [h.kind]; exact nofun
  have at_ (f : Name) := M.laws.field_setField σ d n%"Value" f v'.val hk
  have other {f : Name} (hf : f ≠ n%"Value") := (at_ f).trans (ite_eq_right hf)
  exact ⟨⟨(kind_setField hk ..).trans h.kind, (other (by decide)).trans h.get, (other (by decide)).trans h.set, (other (by decide)).trans h.asked, (at_ _).trans (ite_eq_left rfl)⟩,
    (other (by decide)).trans h.writable, (other (by decide)).trans h.enumerable, (other (by decide)).trans h.configurable⟩

/-- "`e` ≥ `f`", of Numbers. -/
theorem test_reaches {E : Env M} {L : Locals M} {e f : Exp} {a b : M.Number} (he : eval E L e σ = .ok (.num a) σ) (hf : eval E L f σ = .ok (.num b) σ) :
    test E L (.compare .ge e f) σ = .ok (reaches a b) σ := by
  show aboutAll (compareTwo .ge) (evalAll E L [e, f] σ) = _
  rw [evalAll_two he hf]; rfl

/-- What is known after a property was written: the result is *true*, and what was in the store is as the function leaves it. -/
def Left (σ : M.Store) (o : Ref) (k : Key M.toSorts) (p : Property M.toSorts) (length : Option (Property M.toSorts)) (x : Value M) (σ' : M.Store) : Prop :=
  x = .normal (.bool true) ∧ Keeps (writeBoth σ o k p length) σ'

section
variable (has : HasProperties P)
include has

/-- An array has a key that is not the length and no array index (§10.4.2.1, step 3). -/
theorem array_other {o : Ref} {k : Key M.toSorts} {d : Ref} {b : Bool} {p : Property M.toSorts} (plain : IsPlain σ o b) (h : Makes σ o k d b p)
    (h₁ : isSame (M := M) k.val (.str (M.strLit u%"length")) = false) (h₂ : ∀ E : Env M, isKind E σ k.val .arrayIndex = false) :
    EndsIn P H cx ag σ n%"Array exotic object.[[DefineOwnProperty]]" [.obj o, k.val, .record d] (Left σ o k p none) := by
  have at_ := has.fetch (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide)
  refine ⟨_, has.steps n%"Array exotic object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.no (at_ 4) (fun E _ => test_isA (eval_var rfl (key_there k)) (h₂ E))
    (.gives (at_ 26) (vs := [.obj o, k.val, .record d]) (fun E _ => rfl) (defined has plain h) fun x σ₁ ⟨e, hk⟩ => ?_))⟩
  · exact (test_is (v := k.val) (w := .str (M.strLit u%"length")) (eval_var rfl (key_there k)) rfl).trans (congrArg (Res.ok · σ) h₁)
  subst e
  exact .unwrap (at_ 27) rfl (.ret (at_ 28) (fun E _ => rfl) ⟨rfl, hk⟩)

/-- An array has an array index (§10.4.2.1, step 2): its length is the greater one of what it was and the index and one. -/
theorem array_index {o : Ref} {s : M.Str} {d : Ref} {b : Bool} {p : Property M.toSorts} {i : Nat} {n m : Nat} {x : M.Number} {hx : (Val.num x : Value M).isLanguageValue = true} {w e : Bool}
    (plain : IsPlain σ o b) (h : Makes σ o (.str s) d b p) (h₁ : M.strIs s (M.strLit u%"length") = false) (hi : Prim.arrayIndex? s = some i) (hp : parsedIndex P s = some n)
    (hl : M.prop σ o (lengthKey (M := M)) = some (.data ⟨.num x, hx⟩ w e false)) (hm : Prim.intOfNum x = some (.ofNat m)) {length : Option (Property M.toSorts)}
    (small : reaches (M.numOf (.int n)) x = false → length = none)
    (large : reaches (M.numOf (.int n)) x = true → w = true ∧ length = some (.data (.num (M.numAdd (M.numOf (.int n)) (M.numOf (.int 1)))) true e false)) :
    EndsIn P H cx ag σ n%"Array exotic object.[[DefineOwnProperty]]" [.obj o, .str s, .record d] (Left σ o (.str s) p length) := by
  have at_ := has.fetch (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide)
  refine ⟨_, has.steps n%"Array exotic object.[[DefineOwnProperty]]" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.yes (at_ 4) (fun E _ => ?_) (.gives (at_ 5) (vs := [.obj o, (lengthKey (M := M)).val])
    (fun E _ => rfl) (get_data has plain.there hl) fun y σ₁ ⟨k₁, d₃, e₃, new₃, full₁⟩ => ?_))⟩
  · exact (test_is (v := .str s) (w := .str (M.strLit u%"length")) rfl rfl).trans (congrArg (Res.ok · σ) h₁)
  · show Res.ok (Prim.arrayIndex? s).isSome σ = _
    rw [hi]; rfl
  subst e₃
  refine .assert (at_ 6) (fun E _ => rfl) (.gives (at_ 7) (vs := [.record d₃]) (fun E _ => rfl) (is_data has full₁.toIsData) fun y σ₂ ⟨e', k'⟩ => ?_)
  subst e'; subst k'
  refine .assert (at_ 8) (fun E _ => rfl) (.assert (at_ 9) (fun E _ => test_flag (b := false) (c := false) rfl full₁.configurable) (.eval (at_ 10) (v := .num x)
    (fun E _ => eval_field rfl full₁.value nofun) (.assert (at_ 11) (fun E _ => ?_) ?_)))
  · show Res.ok (match Prim.intOfNum x with | some (.ofNat _) => true | _ => false) σ₂ = _
    rw [hm]
  refine .gives (at_ 12) (vs := [.str s]) (fun E _ => rfl) (Keys.index_of has.keys hp).endsIn fun y σ₃ ⟨k₂, e'⟩ => ?_
  subst e'
  have full₂ := full₁.keeps k₂
  have kept := k₁.trans k₂
  refine .must (at_ 13) rfl (.no (at_ 14) (fun E _ => ?_) (.gives (at_ 16) (vs := [.obj o, .str s, .record d]) (fun E _ => rfl) (defined has (plain.keeps kept) (h.keeps plain.there kept)) fun y σ₄ ⟨e', k₃⟩ => ?_))
  · cases hr : reaches (M.numOf (.int n)) x with
    | false => exact test_and (b := false) (b' := false) ((test_reaches rfl rfl).trans (congrArg (Res.ok · σ₃) hr)) nofun fun _ => rfl
    | true =>
      obtain ⟨rfl, _⟩ := large hr
      exact test_and (b := true) (b' := false) ((test_reaches rfl rfl).trans (congrArg (Res.ok · σ₃) hr)) (fun _ => test_flag (b := true) (c := false) rfl full₂.writable) nofun
  subst e'
  have through : Keeps (M.setProp σ o (.str s) p) σ₄ := (kept_setProp kept plain.kind _ _).trans k₃
  refine .must (at_ 17) rfl (.no (at_ 18) (fun E _ => rfl) (.branch (at_ 20) (fun E _ => test_reaches rfl rfl) (fun hr => ?_) fun hr => ?_))
  · obtain ⟨rfl, rfl⟩ := large hr
    let y : LanguageValue M.toSorts := .num (M.numAdd (M.numOf (.int n)) (M.numOf (.int 1)))
    have apart : d₃ ≠ o := by rintro rfl; exact plain.there new₃
    have ho : M.kind σ₃ o ≠ none := (plain.keeps kept).kind
    have full₄ : IsFull σ₄ d₃ ⟨.num x, hx⟩ true e false := (full₂.same (kind_setProp ho _ _ d₃) (field_setProp ho _ _ d₃)).keeps k₃
    have kind₄ : M.kind σ₄ d₃ ≠ none := by rw [full₄.kind]; exact nofun
    have at_o : M.contents (M.setField σ₄ d₃ n%"Value" y.val) o = M.contents σ₄ o := by rw [M.laws.setField_eq σ₄ d₃ _ _ kind₄ o, ite_eq_right (Ne.symm apart)]
    have plain₄ : IsPlain σ₄ o b := ((plain.keeps kept).same (kind_setProp ho _ _ o) (field_setProp ho _ _ o)).keeps k₃
    have plain₅ : IsPlain (M.setField σ₄ d₃ n%"Value" y.val) o b :=
      plain₄.same (congrArg Contents.kind at_o) fun f => by rw [M.laws.fields_eq, M.laws.fields_eq, show M.fields (M.setField σ₄ d₃ n%"Value" y.val) o = M.fields σ₄ o from congrArg Contents.fields at_o]
    have there₃ : There (M.setProp σ₃ o (.str s) p) o := there_of_kind (by rw [kind_setProp ho]; exact ho)
    have old : M.prop (M.setField σ₄ d₃ n%"Value" y.val) o (lengthKey (M := M)) = some (.data ⟨.num x, hx⟩ true e false) := by
      rw [show M.prop (M.setField σ₄ d₃ n%"Value" y.val) o = M.prop σ₄ o from congrArg Contents.prop at_o, kept_prop k₃ there₃, prop_setProp ho]
      have : M.keyIs (lengthKey (M := M)) (.str s) = false := by
        show M.strIs (M.strLit u%"length") s = false
        rw [← Bool.not_eq_true, M.laws.strIs_iff] at h₁ ⊢
        exact fun e => h₁ e.symm
      rw [this]
      exact (kept_prop kept plain.there _).trans hl
    refine .put (at_ 21) (r := d₃) (v := y.val) (fun E _ => rfl) (.gives (at_ 22) (vs := [.obj o, (lengthKey (M := M)).val, .record d₃]) (fun E _ => rfl)
      (defined has plain₅ (.old old (full₄.revalued y).change)) fun z σ₅ ⟨e', k₅⟩ => ?_)
    subst e'
    refine .must (at_ 23) rfl (.assert (at_ 24) (fun E _ => rfl) (.ret (at_ 25) (fun E _ => rfl) ⟨rfl, (kept_setProp (kept_new through ?_ kind₄ _ _) ?_ _ _).trans k₅⟩))
    · rw [M.laws.setProp_eq σ o _ _ plain.kind d₃, ite_eq_right apart]; exact new₃
    · rw [kind_setProp plain.kind]; exact plain.kind
  · obtain rfl := small hr
    exact .ret (at_ 25) (fun E _ => rfl) ⟨rfl, through⟩

/-- The [[DefineOwnProperty]] of an ordinary object, and of an array, writes the property and the length that `lengthSet` says. -/
theorem defines_own {o : Ref} {k : Key M.toSorts} {d : Ref} {b : Bool} {p : Property M.toSorts} {length : Option (Property M.toSorts)} (plain : IsPlain σ o b) (h : Makes σ o k d b p)
    (hl : lengthSet P σ o k = some length) : ∃ a, (∀ E : Env M, E.prog = P → internalMethodOf E σ o n%"DefineOwnProperty" = .alg a) ∧
      EndsIn P H cx ag σ a [.obj o, k.val, .record d] (Left σ o k p length) ∧ isOnlyNamed a = false := by
  unfold lengthSet at hl
  split at hl
  case h_3 => cases hl
  · next hm =>
    cases hl
    have at_ := has.fetch (a := n%"ordinary object.[[DefineOwnProperty]]") (by decide)
    refine ⟨n%"ordinary object.[[DefineOwnProperty]]", ordinary_method has (by unfold hasOrdinary; rw [hm]) rfl, ⟨_, has.steps n%"ordinary object.[[DefineOwnProperty]]" (by decide), rfl, rfl,
      .gives (at_ 0) (vs := [.obj o, k.val, .record d]) (fun E _ => rfl) (defined has plain h) fun x σ₁ ⟨e, hk⟩ => ?_⟩, by decide⟩
    subst e
    exact .unwrap (at_ 1) rfl (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, hk⟩)
  next a hm =>
  have method : a = n%"Array exotic object.[[DefineOwnProperty]]" → ∀ E : Env M, E.prog = P → internalMethodOf E σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]" := by
    rintro rfl E _; unfold internalMethodOf; rw [hm]
  split at hl
  case h_3 => cases hl
  · next s ha =>
    have method := method (Nat.eq_of_beq_eq_true ha)
    unfold lengthAt at hl
    split at hl
    · cases hl
    · next h₁ hi => cases hl; exact ⟨_, method, array_other has plain h h₁ fun _ => by show (Prim.arrayIndex? s).isSome = _; rw [hi]; rfl, by decide⟩
    · next i h₁ hi =>
      split at hl
      case h_2 => cases hl
      next n q hp hlen =>
      unfold lengthWith at hl
      split at hl
      case h_2 => cases hl
      next x hx w e =>
      split at hl
      case h_2 => cases hl
      next m hm' =>
      unfold grown at hl
      split at hl
      · next hr => cases hl; exact ⟨_, method, array_index has plain h h₁ hi hp hlen hm' (fun _ => rfl) (fun ht => by rw [hr] at ht; cases ht), by decide⟩
      · next hr => cases hl; exact ⟨_, method, array_index has plain h h₁ hi hp hlen hm' (fun ht => by rw [hr] at ht; cases ht) fun _ => ⟨rfl, rfl⟩, by decide⟩
      · cases hl
  · next r ha => cases hl; exact ⟨_, method (Nat.eq_of_beq_eq_true ha), array_other has plain h rfl fun _ => rfl, by decide⟩
end

/-! ## [[Set]] (§10.1.9) -/

theorem eval_completion {E : Env M} {L : Locals M} {x : Nat} {b : Bool} (hx : local? L x = .bool b) : eval E L (.asCompletion (.var x)) σ = .ok (.normal (.bool b)) σ := by
  show toCompletion (readLocal (local? L x) σ) = _
  rw [hx]; rfl

/-- The property that a [[Set]] of `v` leaves on its receiver: the one that is there and writable, with this value, or a new one. -/
inductive Sets (σ : M.Store) (o : Ref) (k : Key M.toSorts) (v : LanguageValue M.toSorts) (extensible : Bool) : Property M.toSorts → Prop where
  | old {v₀ : LanguageValue M.toSorts} {e c : Bool} (h : M.prop σ o k = some (.data v₀ true e c)) : Sets σ o k v extensible (.data v true e c)
  | new (hx : extensible = true) (h : M.prop σ o k = none) : Sets σ o k v extensible (.data v true true true)

theorem Sets.alike {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {b : Bool} {p : Property M.toSorts} (h : Sets σ o k v b p) (there : There σ o) (ha : Alike σ σ') : Sets σ' o k v b p := by
  cases h with
  | old h => exact .old ((ha.prop o there k).trans h)
  | new hx h => exact .new hx ((ha.prop o there k).trans h)

theorem Left.keeps {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} {length : Option (Property M.toSorts)} {x : Value M} (h : Left σ₁ o k p length x σ₂) (hk : Keeps σ σ₁)
    (ho : M.kind σ o ≠ none) : Left σ o k p length x σ₂ := ⟨h.1, (kept_writeBoth hk ho k p length).trans h.2⟩

/-- A new Property Descriptor of all of a data property. -/
theorem made_full (σ : M.Store) (v : LanguageValue M.toSorts) (w e c : Bool) :
    IsFull (M.alloc σ n%"Property Descriptor" [(n%"Value", v.val), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]).2
      (M.alloc σ n%"Property Descriptor" [(n%"Value", v.val), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]).1 v w e c := by
  have made := (M.laws.alloc_contents σ n%"Property Descriptor" [(n%"Value", v.val), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)] _).trans (ite_eq_left rfl)
  exact isFull_of (congrArg Contents.kind made) ((congrArg Contents.fields made).trans (present_value ..))

/-- A new Property Descriptor of a value alone. -/
theorem made_change (σ : M.Store) (v : LanguageValue M.toSorts) (e c : Bool) :
    IsChange (M.alloc σ n%"Property Descriptor" [(n%"Value", v.val)]).2 (M.alloc σ n%"Property Descriptor" [(n%"Value", v.val)]).1 v e c := by
  have made := (M.laws.alloc_contents σ n%"Property Descriptor" [(n%"Value", v.val)] _).trans (ite_eq_left rfl)
  have at_ (f : Name) : M.field (M.alloc σ n%"Property Descriptor" [(n%"Value", v.val)]).2 (M.alloc σ n%"Property Descriptor" [(n%"Value", v.val)]).1 f =
      (find? f [(n%"Value", v.val)]).getD .absent := by
    rw [M.laws.fields_eq]; exact congrArg (fun fs => (find? f fs).getD .absent) ((congrArg Contents.fields made).trans (present_value ..))
  exact ⟨⟨congrArg Contents.kind made, at_ _, at_ _, at_ _, at_ _⟩, .inl (at_ _), .inl (at_ _), .inl (at_ _)⟩

/-- An object that `isFreeAbove` has looked at is in the store. -/
theorem there_of_free {k : Key M.toSorts} {fuel : Nat} {c : Ref} (h : isFreeAbove σ k (fuel + 1) (.obj c) = true) : There σ c := fun e => by
  have hp : M.prop σ c k = none := by rw [show M.prop σ c = fun _ => none from congrArg Contents.prop e]
  have hf : M.field σ c n%"Prototype" = .absent := by rw [M.laws.fields_eq, show M.fields σ c = [] from congrArg Contents.fields e]; rfl
  unfold isFreeAbove at h
  rw [hp, hf] at h
  have : isFreeAbove σ k fuel .absent = false := by cases fuel <;> rfl
  rw [this] at h
  cases h₁ : hasOrdinary σ c n%"GetPrototypeOf" <;> cases h₂ : (hasOrdinary σ c n%"Set" && hasOrdinary σ c n%"GetOwnProperty") <;> (rw [h₁, h₂] at h; cases h)

theorem isFreeAbove_alike (ha : Alike σ σ') {k : Key M.toSorts} : ∀ (fuel : Nat) (v : Value M), isFreeAbove σ k fuel v = true → isFreeAbove σ' k fuel v = true
  | _, .null, _ => by unfold isFreeAbove; rfl
  | 0, .obj _, h => by unfold isFreeAbove at h; cases h
  | fuel + 1, .obj c, h => by
    have there := there_of_free h
    have same (m : Name) (hm : m ≠ n%"ReferencedName") : hasOrdinary σ' c m = hasOrdinary σ c m := hasOrdinary_same (ha.field c there m hm)
    unfold isFreeAbove at h ⊢
    rw [same _ (by decide), same _ (by decide), same _ (by decide), ha.prop c there k, ha.field c there _ (by decide)]
    split at h
    · next hm =>
      split at h
      · exact h
      · cases h
      · split at h
        · exact isFreeAbove_alike ha fuel _ h
        · cases h
    · cases h
  | fuel, .undefined, h | fuel, .bool _, h | fuel, .str _, h | fuel, .sym _, h | fuel, .num _, h | fuel, .big _, h | fuel, .math _, h | fuel, .enum _, h | fuel, .list _, h |
    fuel, .record _, h | fuel, .completion .., h | fuel, .closure .., h | fuel, .alg _, h | fuel, .node .., h | fuel, .text _, h | fuel, .real _, h | fuel, .charSet _, h |
    fuel, .rest _, h | fuel, .interval .., h | fuel, .prop .., h | fuel, .absent, h => by cases fuel <;> (unfold isFreeAbove at h; cases h)

/-- What `propertySet` has found. -/
theorem propertySet_is {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {p : Property M.toSorts} (h : propertySet σ o k v = some p) :
    ∃ b, IsPlain σ o b ∧ Sets σ o k v b p ∧ hasOrdinary σ o n%"Set" = true ∧ isFreeAbove σ k (deepest + 1) (.obj o) = true := by
  have free (fuel : Nat) : isFreeAbove σ k (fuel + 1) (.obj o) = match hasOrdinary σ o n%"Set" && hasOrdinary σ o n%"GetOwnProperty" with
    | true => match M.prop σ o k with
      | some (.data _ writable _ _) => writable
      | some (.accessor ..) => false
      | none => match hasOrdinary σ o n%"GetPrototypeOf" with
        | true => isFreeAbove σ k fuel (M.field σ o n%"Prototype")
        | false => false
    | false => false := by conv => lhs; unfold isFreeAbove
                           rfl
  rw [free]
  unfold propertySet at h
  split at h
  case h_2 => cases h
  next kind b hk hm hx =>
  simp only [Bool.and_eq_true] at hm
  have plain : IsPlain σ o b := ⟨by rw [hk]; exact nofun, hm.1.2, hm.2, hx⟩
  rw [hm.1.1, hm.1.2]
  split at h
  · next v₀ e c hp => cases h; exact ⟨b, plain, .old hp, rfl, by rw [hp]; rfl⟩
  · cases h
  · next hp =>
    split at h
    · next hf =>
      cases h
      simp only [Bool.and_eq_true] at hf
      exact ⟨b, plain, .new hf.1.1 hp, rfl, by rw [hp, hf.1.2]; exact hf.2⟩
    · cases h

section
variable (has : HasProperties P)
include has

/-- §10.1.1 -/
theorem prototype_of {c : Ref} {v : Value M} (h : M.field σ c n%"Prototype" = v) (hv : v = .null ∨ ∃ c', v = .obj c') :
    EndsIn P H cx ag σ n%"ordinary object.[[GetPrototypeOf]]" [.obj c] fun x σ' => x = .normal v ∧ σ' = σ := by
  have at₁ := has.fetch (a := n%"ordinary object.[[GetPrototypeOf]]") (by decide)
  have at₂ := has.fetch (a := n%"OrdinaryGetPrototypeOf") (by decide)
  refine ⟨_, has.steps n%"ordinary object.[[GetPrototypeOf]]" (by decide), rfl, rfl, .gives (at₁ 0) (vs := [.obj c]) (Q₁ := fun x σ' => x = v ∧ σ' = σ) (fun E _ => rfl)
    ⟨_, has.steps n%"OrdinaryGetPrototypeOf" (by decide), rfl, rfl, .ret (at₂ 0) (fun E _ => eval_slot rfl h (by rcases hv with rfl | ⟨_, rfl⟩ <;> nofun)) ⟨rfl, rfl⟩⟩ fun x σ₁ ⟨e, k'⟩ => ?_⟩
  subst e; subst k'
  exact .ret (at₁ 1) (fun E _ => by rcases hv with rfl | ⟨_, rfl⟩ <;> rfl) ⟨rfl, rfl⟩

/-- CreateDataProperty (§7.3.5) -/
theorem creates {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {length : Option (Property M.toSorts)} (plain : IsPlain σ o true) (h : M.prop σ o k = none)
    (hl : lengthSet P σ o k = some length) : EndsIn P H cx ag σ n%"CreateDataProperty" [.obj o, k.val, v.val] (Left σ o k (.data v true true true) length) := by
  have at_ := has.fetch (a := n%"CreateDataProperty") (by decide)
  have full := made_full σ v true true true
  have hk : Keeps σ (M.alloc σ n%"Property Descriptor" [(n%"Value", v.val), (n%"Writable", .bool true), (n%"Enumerable", .bool true), (n%"Configurable", .bool true)]).2 := Keeps.alloc _ _ _
  obtain ⟨a, method, inner, named⟩ := defines_own (H := H) (cx := cx) has (plain.keeps hk) (.new rfl ((kept_prop hk plain.there k).trans h) full) ((lengthSet_alike (alike_of_keeps hk) plain.there k).trans hl)
  refine ⟨_, has.steps n%"CreateDataProperty" (by decide), rfl, rfl, .eval (at_ 0) (fun E _ => eval_record (vs := [v.val, .bool true, .bool true, .bool true]) rfl
    (evalAll_cons (eval_var rfl (value_there v)) rfl)) (.internal (at_ 1) (vs := [k.val, _]) (fun E _ => rfl) rfl method inner (fun x σ₁ left => ?_) named)⟩
  obtain ⟨e, kept⟩ := left.keeps hk plain.kind
  subst e
  exact .unwrap (at_ 2) rfl (.ret (at_ 3) (fun E _ => rfl) ⟨rfl, kept⟩)

/-- OrdinarySetWithOwnDescriptor (§10.1.9.2) from its step 2 on, when the property that was found is a writable data property. -/
theorem sets_own {o : Ref} {k : Key M.toSorts} {v v₄ : LanguageValue M.toSorts} {p : Property M.toSorts} {b e₄ c₄ : Bool} {length : Option (Property M.toSorts)} {d : Ref} {L : Locals M}
    (plain : IsPlain σ o b) (h : Sets σ o k v b p) (hl : lengthSet P σ o k = some length) (hd : IsFull σ d v₄ true e₄ c₄) (hs : L.size = 11) (h1 : local? L 1 = k.val) (h2 : local? L 2 = v.val)
    (h3 : local? L 3 = .obj o) (h4 : local? L 4 = .record d) : Ends P H cx ag K σ n%"OrdinarySetWithOwnDescriptor" 8 L (Left σ o k p length) := by
  have at_ := has.fetch (a := n%"OrdinarySetWithOwnDescriptor") (by decide)
  refine .gives (at_ 8) (vs := [.record d]) (fun E _ => args_var h4 rfl) (is_data has hd.toIsData) fun x σ₁ ⟨e, k'⟩ => ?_
  subst e; subst k'
  refine .yes (at_ 9) (fun E _ => Dates.test_bool (b := true) (by locals)) (.no (at_ 10) (fun E _ => test_flag (b := true) (c := false) (by locals) hd.writable)
    (.no (at_ 12) (fun E _ => test_not (b := true) (test_isA (eval_var (v := .obj o) (by locals) nofun) rfl)) ?_))
  cases h with
  | new hx h =>
    subst hx
    refine .internal (at_ 14) (vs := [k.val]) (fun E _ => args_var (by locals) (args_var (by locals) rfl)) rfl (ordinary_method has plain.get rfl) (own_nothing has h) fun x σ₂ ⟨e, k'⟩ => ?_
    subst e; subst k'
    refine .unwrap (v := .undefined) (at_ 15) (by locals) (.yes (at_ 16) (fun E _ => test_is (v := .undefined) (w := .undefined) (eval_var (by locals) nofun) rfl) (.assert (at_ 17) (fun E _ => ?_)
      (.gives (at_ 18) (vs := [.obj o, k.val, v.val]) (fun E _ => args_var (by locals) (args_var (by locals) (args_var (by locals) rfl))) (creates has plain h hl) fun x σ₃ ⟨e, hk⟩ => ?_)))
    · refine test_not (b := false) (test_pred (evalAll_two (eval_var (v := .obj o) (by locals) nofun) (eval_var (v := k.val) (by locals) (key_there k))) ?_)
      show (match k.val.key? with | some k => Except.ok (M.prop σ₂ o k).isSome | none => _) = _
      rw [key_key]; show Except.ok (M.prop σ₂ o k).isSome = _; rw [h]; rfl
    subst e
    exact .unwrap (v := .bool true) (at_ 19) (by locals) (.ret (at_ 20) (fun E _ => eval_completion (by locals)) ⟨rfl, hk⟩)
  | @old v₀ e c h =>
    refine .internal (at_ 14) (vs := [k.val]) (fun E _ => args_var (by locals) (args_var (by locals) rfl)) rfl (ordinary_method has plain.get rfl) (own_data has plain.there h)
      fun x σ₂ ⟨hk₂, d₆, e', new, h₆⟩ => ?_
    subst e'
    refine .unwrap (v := .record d₆) (at_ 15) (by locals) (.no (at_ 16) (fun E _ => test_is (v := .record d₆) (w := .undefined) (eval_var (by locals) nofun) rfl)
      (.gives (at_ 21) (vs := [.record d₆]) (fun E _ => args_var (by locals) rfl) (not_accessor has h₆.toIsData) fun x σ₃ ⟨e', k'⟩ => ?_))
    subst e'; subst k'
    have hk₄ : Keeps σ₃ (M.alloc σ₃ n%"Property Descriptor" [(n%"Value", v.val)]).2 := Keeps.alloc _ _ _
    have hk := hk₂.trans hk₄
    obtain ⟨a, method, inner, named⟩ := defines_own (H := H) (cx := cx) has (plain.keeps hk) (.old ((kept_prop hk plain.there k).trans h) (made_change σ₃ v e c))
      ((lengthSet_alike (alike_of_keeps hk) plain.there k).trans hl)
    refine .no (at_ 22) (fun E _ => Dates.test_bool (b := false) (by locals)) (.no (at_ 24) (fun E _ => test_flag (b := true) (c := false) (by locals) h₆.writable) (.eval (at_ 26)
      (fun E _ => eval_record (vs := [v.val]) rfl (evalAll_cons (eval_var (by locals) (value_there v)) rfl)) (.internal (at_ 27) (vs := [k.val, _]) (fun E _ => args_var (by locals) (args_var (by locals)
        (args_var (by locals) rfl))) rfl method inner (fun x σ₅ left => ?_) named)))
    obtain ⟨e', kept⟩ := left.keeps hk plain.kind
    subst e'
    exact .unwrap (v := .bool true) (at_ 28) (by locals) (.ret (at_ 29) (fun E _ => eval_completion (by locals)) ⟨rfl, kept⟩)

/-- [[Set]] of an ordinary object (§10.1.9), for the receiver `o`: from `c` on up nothing keeps the property from being written there. -/
theorem sets {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {p : Property M.toSorts} {b : Bool} {length : Option (Property M.toSorts)} (plain : IsPlain σ o b) (h : Sets σ o k v b p)
    (hl : lengthSet P σ o k = some length) : ∀ (fuel : Nat) (c : Ref), isFreeAbove σ k fuel (.obj c) = true →
      EndsIn P H cx ag σ n%"ordinary object.[[Set]]" [.obj c, k.val, v.val, .obj o] (Left σ o k p length)
  | 0, _, hf => by unfold isFreeAbove at hf; cases hf
  | fuel + 1, c, hf => by
    have at₁ := has.fetch (a := n%"ordinary object.[[Set]]") (by decide)
    have at₂ := has.fetch (a := n%"OrdinarySet") (by decide)
    have at₃ := has.fetch (a := n%"OrdinarySetWithOwnDescriptor") (by decide)
    have there := there_of_free hf
    unfold isFreeAbove at hf
    split at hf
    case h_2 => cases hf
    next hm =>
    rw [Bool.and_eq_true] at hm
    refine ⟨_, has.steps n%"ordinary object.[[Set]]" (by decide), rfl, rfl, .gives (at₁ 0) (vs := [.obj c, k.val, v.val, .obj o]) (Q₁ := Left σ o k p length) (fun E _ => rfl) ?_
      fun x σ₁ ⟨e, hk⟩ => ?_⟩
    case refine_2 => subst e; exact .unwrap (at₁ 1) rfl (.ret (at₁ 2) (fun E _ => rfl) ⟨rfl, hk⟩)
    split at hf
    · next v₄ w₄ e₄ c₄ hp =>
      obtain rfl : w₄ = true := hf
      refine ⟨_, has.steps n%"OrdinarySet" (by decide), rfl, rfl, .internal (at₂ 0) (vs := [k.val]) (fun E _ => rfl) rfl (ordinary_method has hm.2 rfl) (own_data has there hp)
        fun x σ₁ ⟨hk, d, e, new, hd⟩ => ?_⟩
      subst e
      refine .unwrap (at₂ 1) rfl (.gives (at₂ 2) (vs := [.obj c, k.val, v.val, .obj o, .record d]) (Q₁ := Left σ o k p length) (fun E _ => rfl)
        ⟨_, has.steps n%"OrdinarySetWithOwnDescriptor" (by decide), rfl, rfl, .no (at₃ 0) (fun E _ => rfl) (.imp (sets_own has (plain.keeps hk) (h.alike plain.there (alike_of_keeps hk))
          ((lengthSet_alike (alike_of_keeps hk) plain.there k).trans hl) hd rfl rfl rfl rfl rfl) fun x σ₂ left => left.keeps hk plain.kind)⟩ fun x σ₂ ⟨e, hk₂⟩ => ?_)
      subst e
      exact .unwrap (at₂ 3) rfl (.ret (at₂ 4) (fun E _ => rfl) ⟨rfl, hk₂⟩)
    · cases hf
    · next hp =>
      split at hf
      case h_2 => cases hf
      next hg =>
      refine ⟨_, has.steps n%"OrdinarySet" (by decide), rfl, rfl, .internal (at₂ 0) (vs := [k.val]) (fun E _ => rfl) rfl (ordinary_method has hm.2 rfl) (own_nothing has hp)
        fun x σ₁ ⟨e, k'⟩ => ?_⟩
      subst e; replace k' := k'.symm; subst k'
      have proto : M.field σ c n%"Prototype" = .null ∨ ∃ c', M.field σ c n%"Prototype" = .obj c' := by
        cases hv : M.field σ c n%"Prototype" with
        | null => exact .inl rfl
        | obj c' => exact .inr ⟨c', rfl⟩
        | _ => rw [hv] at hf; cases fuel <;> (unfold isFreeAbove at hf; cases hf)
      refine .unwrap (at₂ 1) rfl (.gives (at₂ 2) (vs := [.obj c, k.val, v.val, .obj o, .undefined]) (Q₁ := Left σ o k p length) (fun E _ => rfl)
        ⟨_, has.steps n%"OrdinarySetWithOwnDescriptor" (by decide), rfl, rfl, .yes (at₃ 0) (fun E _ => rfl) (.internal (at₃ 1) (vs := []) (fun E _ => rfl) rfl (ordinary_method has hg rfl)
          (prototype_of has rfl proto) fun x σ₂ ⟨e, k'⟩ => ?_)⟩ fun x σ₂ ⟨e, hk₂⟩ => ?_)
      case refine_2 => subst e; exact .unwrap (at₂ 3) rfl (.ret (at₂ 4) (fun E _ => rfl) ⟨rfl, hk₂⟩)
      subst e; replace k' := k'.symm; subst k'
      refine .unwrap (at₃ 2) rfl ?_
      rcases proto with hv | ⟨c', hv⟩
      · rw [hv]
        have hk : Keeps σ (M.alloc σ n%"Property Descriptor" [(n%"Value", (LanguageValue.undefined : LanguageValue M.toSorts).val), (n%"Writable", .bool true), (n%"Enumerable", .bool true),
          (n%"Configurable", .bool true)]).2 := Keeps.alloc _ _ _
        refine .no (at₃ 3) (fun E _ => rfl) (.eval (at₃ 7) (fun E _ => eval_record (vs := [.undefined, .bool true, .bool true, .bool true]) rfl rfl) (.imp (sets_own has (plain.keeps hk)
          (h.alike plain.there (alike_of_keeps hk)) ((lengthSet_alike (alike_of_keeps hk) plain.there k).trans hl) (made_full σ .undefined true true true) rfl rfl rfl rfl rfl)
            fun x σ₂ left => left.keeps hk plain.kind))
      · rw [hv] at hf ⊢
        obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := by cases fuel with
          | zero => unfold isFreeAbove at hf; cases hf
          | succ n => exact ⟨n, rfl⟩
        have method : hasOrdinary σ c' n%"Set" = true := by
          have hf := hf
          unfold isFreeAbove at hf
          split at hf
          · next hm => rw [Bool.and_eq_true] at hm; exact hm.1
          · cases hf
        refine .yes (at₃ 3) (fun E _ => rfl) (.internal (at₃ 4) (vs := [k.val, v.val, .obj o]) (fun E _ => rfl) rfl (ordinary_method has method rfl) (sets plain h hl (fuel + 1) c' hf)
          fun x σ₃ ⟨e, hk₃⟩ => ?_)
        subst e
        exact .unwrap (at₃ 5) rfl (.ret (at₃ 6) (fun E _ => rfl) ⟨rfl, hk₃⟩)
end

/-! ## PutValue of a reference to a property (§6.2.5.6) -/

/-- What `propertyPut` has found: a Reference Record to a property of an object, and a key that its name is or becomes. -/
structure IsProperty (σ : M.Store) (ref o : Ref) (k : Key M.toSorts) (isNew : Bool) : Prop where
  kind : M.kind σ ref = some n%"Reference Record"
  base : M.field σ ref n%"Base" = .obj o
  this : M.field σ ref n%"ThisValue" = .enum n%"empty"
  name : match isNew with
    | true => ∃ x s, M.field σ ref n%"ReferencedName" = .num x ∧ textOfNumber x = some s ∧ k = .str s
    | false => M.field σ ref n%"ReferencedName" = k.val

theorem propertyPut_is {ref o : Ref} {k : Key M.toSorts} {isNew : Bool} {v : LanguageValue M.toSorts} {p : Property M.toSorts} {length : Option (Property M.toSorts)}
    (h : propertyPut P σ ref v = some (o, k, isNew, p, length)) : IsProperty σ ref o k isNew ∧ propertySet σ o k v = some p ∧ lengthSet P σ o k = some length := by
  unfold propertyPut at h
  split at h
  case h_2 => cases h
  next kind o' k' new' this hk hb hn ht =>
  split at h
  case h_2 => cases h
  next hm =>
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  split at h
  case h_2 => cases h
  next p' length' hp hl =>
  cases h
  refine ⟨⟨hk, hb, ht, ?_⟩, hp, hl⟩
  unfold Machine.keyOf at hn
  split at hn
  · next x hx =>
    split at hn
    · next s hs => cases hn; exact ⟨x, s, hx, hs, rfl⟩
    · cases hn
  · split at hn
    · next k' hk' =>
      cases hn
      show _ = k.val
      generalize M.field σ ref n%"ReferencedName" = v at hk' ⊢
      unfold Val.key? at hk'
      split at hk' <;> first | (cases hk'; rfl) | cases hk'
    · cases hn

section
variable (has : HasProperties P)
include has

/-- §6.2.5.1 to §6.2.5.4 and §7.1.18, of such a reference -/
theorem resolvable {ref o : Ref} (hb : M.field σ ref n%"Base" = .obj o) : EndsIn P H cx ag σ n%"IsUnresolvableReference" [.record ref] fun v σ' => v = .bool false ∧ σ' = σ := by
  have at_ := has.variables.fetch (a := n%"IsUnresolvableReference") (by decide)
  exact ⟨_, has.variables.steps n%"IsUnresolvableReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_is (v := .obj o) (w := .enum n%"unresolvable") (eval_field rfl hb nofun) rfl)
    (.ret (at_ 2) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩

theorem is_property {ref o : Ref} (hb : M.field σ ref n%"Base" = .obj o) : EndsIn P H cx ag σ n%"IsPropertyReference" [.record ref] fun v σ' => v = .bool true ∧ σ' = σ := by
  have at_ := has.variables.fetch (a := n%"IsPropertyReference") (by decide)
  exact ⟨_, has.variables.steps n%"IsPropertyReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_is (v := .obj o) (w := .enum n%"unresolvable") (eval_field rfl hb nofun) rfl)
    (.no (at_ 2) (fun E _ => test_isA (eval_field rfl hb nofun) rfl) (.ret (at_ 4) (fun _ _ => rfl) ⟨rfl, rfl⟩))⟩

theorem is_not_private {ref : Ref} {v : Value M} (hn : M.field σ ref n%"ReferencedName" = v) (hv : v.key? ≠ none ∨ ∃ x, v = .num x) :
    EndsIn P H cx ag σ n%"IsPrivateReference" [.record ref] fun v σ' => v = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsPrivateReference") (by decide)
  refine ⟨_, has.steps n%"IsPrivateReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_isA (eval_field rfl hn ?_) ?_) (.ret (at_ 2) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩
  · rcases hv with hv | ⟨x, rfl⟩
    · rintro rfl; exact hv rfl
    · nofun
  · rcases hv with hv | ⟨x, rfl⟩
    · cases v <;> first | rfl | exact absurd rfl hv
    · rfl

theorem to_object {o : Ref} : EndsIn P H cx ag σ n%"ToObject" [.obj o] fun v σ' => v = .normal (.obj o) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ToObject") (by decide)
  exact ⟨_, has.steps n%"ToObject" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.no (at_ 2) (fun E _ => rfl) (.no (at_ 4) (fun E _ => rfl) (.no (at_ 6) (fun E _ => rfl)
    (.no (at_ 9) (fun E _ => rfl) (.no (at_ 11) (fun E _ => rfl) (.assert (at_ 13) (fun E _ => rfl) (.ret (at_ 14) (fun E _ => rfl) ⟨rfl, rfl⟩)))))))⟩

theorem this_value {ref o : Ref} (hb : M.field σ ref n%"Base" = .obj o) (ht : M.field σ ref n%"ThisValue" = .enum n%"empty") :
    EndsIn P H cx ag σ n%"GetThisValue" [.record ref] fun v σ' => v = .obj o ∧ σ' = σ := by
  have at₁ := has.fetch (a := n%"GetThisValue") (by decide)
  have at₂ := has.fetch (a := n%"IsSuperReference") (by decide)
  refine ⟨_, has.steps n%"GetThisValue" (by decide), rfl, rfl, .gives (at₁ 0) (fun E _ => rfl) (is_property has hb) fun v σ₁ ⟨e, k'⟩ => ?_⟩
  subst e; subst k'
  refine .assert (at₁ 1) (fun E _ => rfl) (.gives (at₁ 2) (vs := [.record ref]) (Q₁ := fun v σ' => v = .bool false ∧ σ' = σ₁) (fun E _ => rfl)
    ⟨_, has.steps n%"IsSuperReference" (by decide), rfl, rfl, .yes (at₂ 0) (fun E _ => test_is (v := .enum n%"empty") (w := .enum n%"empty") (eval_field rfl ht nofun) rfl)
      (.ret (at₂ 1) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩ fun v σ₂ ⟨e, k'⟩ => ?_)
  subst e; subst k'
  exact .no (at₁ 3) (fun E _ => rfl) (.ret (at₁ 5) (fun E _ => eval_field rfl hb nofun) ⟨rfl, rfl⟩)

/-- PutValue of a reference to a property. -/
theorem put_in_property {ref o : Ref} {k : Key M.toSorts} {isNew : Bool} {v : LanguageValue M.toSorts} {p : Property M.toSorts} {length : Option (Property M.toSorts)}
    (h : propertyPut P σ ref v = some (o, k, isNew, p, length)) :
    EndsIn P H cx ag σ n%"PutValue" [.record ref, v.val] fun x σ' => x = .normal (.enum n%"unused") ∧ Keeps (writeBoth (keepKey σ ref k isNew) o k p length) σ' := by
  have at_ := has.variables.fetch (a := n%"PutValue") (by decide)
  obtain ⟨hr, hp, hl⟩ := propertyPut_is h
  obtain ⟨b, plain, sets_, method, free⟩ := propertySet_is hp
  have there : M.kind σ ref ≠ none := by rw [hr.kind]; exact nofun
  -- from step 3.e on, when the reference has the key
  have last {τ : M.Store} {L : Locals M} (ha : Alike σ τ) (hk : Keeps (keepKey σ ref k isNew) τ) (hn : M.field τ ref n%"ReferencedName" = k.val) (hs : L.size = 10) (h0 : local? L 0 = .record ref)
      (h1 : local? L 1 = v.val) (h3 : local? L 3 = .obj o) : Ends P H cx ag anywhere τ n%"PutValue" 23 L fun x σ' =>
        x = .normal (.enum n%"unused") ∧ Keeps (writeBoth (keepKey σ ref k isNew) o k p length) σ' := by
    have same (f : Name) (hf : f ≠ n%"ReferencedName") := ha.field ref (there_of_kind there) f hf
    have kind : M.kind (keepKey σ ref k isNew) o ≠ none := by
      cases isNew with
      | true => show M.kind (M.setField ..) o ≠ none; rw [kind_setField there]; exact plain.kind
      | false => exact plain.kind
    refine .eval (at_ 23) (v := k.val) (fun E _ => eval_field (eval_var h0 nofun) hn (key_there k)) (.gives (at_ 24) (vs := [.record ref]) (fun E _ => args_var (by locals) rfl)
      (this_value has ((same _ (by decide)).trans hr.base) ((same _ (by decide)).trans hr.this)) fun x σ₁ ⟨e, k'⟩ => ?_)
    subst e; replace k' := k'.symm; subst k'
    refine .internal (at_ 25) (vs := [k.val, v.val, .obj o]) (fun E _ => args_var (by locals) (args_var (by locals) (args_var (by locals) (args_var (by locals) rfl)))) rfl
      (ordinary_method has ((hasOrdinary_same (ha.field o plain.there _ (by decide))).trans method) rfl) (sets has (plain.alike ha) (sets_.alike plain.there ha) ((lengthSet_alike ha plain.there k).trans hl)
        _ o (isFreeAbove_alike ha _ _ free)) fun x σ₂ left => ?_
    obtain ⟨e, kept⟩ := left.keeps hk kind
    subst e
    refine .unwrap (v := .bool true) (at_ 26) (by locals) (.no (at_ 27) (fun E _ => ?_) (.ret (at_ 29) (fun E _ => rfl) ⟨rfl, kept⟩))
    exact test_and (b := false) (b' := false) (Dates.test_bool (b := true) (c := false) (by locals)) nofun fun _ => rfl
  have key_name : (M.field σ ref n%"ReferencedName").key? ≠ none ∨ ∃ x, M.field σ ref n%"ReferencedName" = .num x := by
    have := hr.name
    cases isNew with
    | true => obtain ⟨x, _, hx, _⟩ := this; exact .inr ⟨x, hx⟩
    | false => exact .inl (by rw [show M.field σ ref n%"ReferencedName" = k.val from this, key_key]; exact nofun)
  refine ⟨_, has.variables.steps n%"PutValue" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_not (b := true) (Variables.test_record rfl (Variables.isReference hr.kind)))
    (.gives (at_ 2) (fun _ _ => rfl) (resolvable has hr.base) fun x σ₁ ⟨e, k'⟩ => ?_)⟩
  subst e; replace k' := k'.symm; subst k'
  refine .no (at_ 3) (fun E _ => rfl) (.gives (at_ 10) (fun _ _ => rfl) (is_property has hr.base) fun x σ₁ ⟨e, k'⟩ => ?_)
  subst e; replace k' := k'.symm; subst k'
  refine .yes (at_ 11) (fun E _ => rfl) (.gives (at_ 12) (vs := [.obj o]) (fun E _ => evalArgs_one (eval_field rfl hr.base nofun) rfl) (to_object has) fun x σ₁ ⟨e, k'⟩ => ?_)
  subst e; replace k' := k'.symm; subst k'
  refine .unwrap (at_ 13) rfl (.gives (at_ 14) (vs := [.record ref]) (fun E _ => rfl) (is_not_private has rfl key_name) fun x σ₁ ⟨e, k'⟩ => ?_)
  subst e; replace k' := k'.symm; subst k'
  refine .no (at_ 15) (fun E _ => rfl) ?_
  have hn := hr.name
  cases isNew with
  | false =>
    refine .no (at_ 19) (fun E _ => test_not (b := true) (test_isA (eval_field rfl hn (key_there k)) (by cases k <;> rfl))) (last (alike_of_keeps (.refl _)) (.refl _) hn rfl rfl rfl rfl)
  | true =>
    obtain ⟨x, s, hx, hs, rfl⟩ := hn
    refine .yes (at_ 19) (fun E _ => test_not (b := false) (test_isA (eval_field rfl hx nofun) rfl)) (.gives (at_ 20) (vs := [.num x]) (fun E _ => evalArgs_one (eval_field rfl hx nofun) rfl)
      (Keys.key_of_number has.keys hs).endsIn fun y σ₁ ⟨e, hk⟩ => ?_)
    subst e
    have there₁ : M.kind σ₁ ref ≠ none := by rw [kept_kind hk (there_of_kind there)]; exact there
    refine .unwrap (at_ 21) rfl (.put (at_ 22) (r := ref) (v := .str s) (fun E _ => rfl) (last ((alike_of_keeps hk).trans (alike_named there₁ _)) (kept_setField hk there _ _) ?_ rfl rfl rfl rfl))
    rw [M.laws.field_setField σ₁ ref _ _ _ there₁]; exact ite_eq_left rfl
end

/-! ## What the functions answer -/

/-- What a property that was set refers to: what the value refers to, or what was there. -/
theorem sets_refs {o : Ref} {k : Key M.toSorts} {v : LanguageValue M.toSorts} {b : Bool} {p : Property M.toSorts} (h : Sets σ o k v b p) : p.refs = v.val.refs := by cases h <;> rfl

theorem length_refs {o : Ref} {k : Key M.toSorts} {p : Property M.toSorts} (h : lengthSet P σ o k = some (some p)) : p.refs = [] := by
  unfold lengthSet at h
  split at h
  case h_3 => cases h
  · cases h
  split at h
  case h_3 => cases h
  · unfold lengthAt at h
    split at h
    · cases h
    · cases h
    · split at h
      case h_2 => cases h
      unfold lengthWith at h
      split at h
      case h_2 => cases h
      split at h
      case h_2 => cases h
      unfold grown at h
      split at h <;> cases h
      rfl
  · cases h

/-- A field that is there after one was set was there before, or is that one. -/
theorem mem_setIn {f : Name} {v : Value M} {q : Name × Value M} : ∀ {fs : List (Name × Value M)}, q ∈ setIn f v fs → q ∈ fs ∨ q.2 = v := by
  have dropped : ∀ {fs : List (Name × Value M)}, q ∈ without f fs → q ∈ fs := by
    intro fs
    induction fs with
    | nil => exact id
    | cons g fs ih =>
      intro h
      unfold without at h
      split at h
      · exact .tail _ (ih h)
      · rcases List.mem_cons.1 h with h | h
        · exact h ▸ .head _
        · exact .tail _ (ih h)
  have put : ∀ {fs : List (Name × Value M)}, q ∈ withField f v fs → q ∈ fs ∨ q.2 = v := by
    intro fs
    induction fs with
    | nil => intro h; rw [show q = (f, v) from List.mem_singleton.1 h]; exact .inr rfl
    | cons g fs ih =>
      intro h
      unfold withField at h
      split at h
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; exact .inr rfl
        · exact .inl (.tail _ h)
      · rcases List.mem_cons.1 h with h | h
        · exact .inl (h ▸ .head _)
        · exact (ih h).imp (.tail _) id
  intro fs h
  unfold setIn at h
  split at h
  · exact .inl (dropped h)
  · exact put h

/-- A property is written where something is: what refers to it, and what it refers to, was known. -/
structure Quiet (σ : M.Store) (vs : List (Value M)) (τ : M.Store) : Prop where
  nothing : ∀ s, M.contents σ s = .none M.toSorts → M.contents τ s = .none M.toSorts
  refers : ∀ s t, RefersTo (M.contents τ s) t → Known σ vs t

theorem Quiet.refl (σ : M.Store) (vs : List (Value M)) : Quiet σ vs σ := ⟨fun _ h => h, fun _ _ h => .from_ h⟩

theorem Quiet.setProp {vs : List (Value M)} {τ : M.Store} (h : Quiet σ vs τ) {o : Ref} (ho : M.kind τ o ≠ none) (there : There σ o) {k : Key M.toSorts} {p : Property M.toSorts}
    (hk : ∀ t ∈ k.val.refs, Known σ vs t) (hp : ∀ t ∈ p.refs, Known σ vs t) : Quiet σ vs (M.setProp τ o k p) where
  nothing s hs := by rw [M.laws.setProp_eq τ o k p ho s, ite_eq_right (by rintro rfl; exact there hs)]; exact h.nothing s hs
  refers s t ht := by
    rw [M.laws.setProp_eq τ o k p ho s] at ht
    split at ht
    case isFalse => exact h.refers s t ht
    have from_ {t : Ref} (h' : RefersTo (M.contents τ o) t) := h.refers o t h'
    cases ht with
    | field hf hx => exact from_ (.field hf hx)
    | elem he hx => exact from_ (.elem he hx)
    | binding hb hx => exact from_ (.binding hb hx)
    | frame hf hx => exact from_ (.frame hf hx)
    | prop hq hx =>
      simp only at hq
      split at hq
      · obtain rfl := Option.some.inj hq; exact hp t hx
      · exact from_ (.prop hq hx)
    | key hq hx =>
      simp only at hq
      split at hq
      · exact from_ (.key hq hx)
      · rcases List.mem_append.1 hq with hq | hq
        · exact from_ (.key hq hx)
        · rw [List.mem_singleton.1 hq] at hx; exact hk t hx

theorem Quiet.keepKey {vs : List (Value M)} {ref : Ref} {k : Key M.toSorts} (there : M.kind σ ref ≠ none) (hk : ∀ t ∈ k.val.refs, Known σ vs t) (isNew : Bool) : Quiet σ vs (keepKey σ ref k isNew) := by
  cases isNew with
  | false => exact .refl σ vs
  | true =>
    have at_ (s : Ref) := M.laws.setField_eq σ ref n%"ReferencedName" k.val there s
    refine ⟨fun s hs => ?_, fun s t ht => ?_⟩
    · show M.contents (M.setField ..) s = _
      rw [at_ s, ite_eq_right (by rintro rfl; exact there_of_kind there hs)]; exact hs
    · replace ht : RefersTo (M.contents (M.setField σ ref n%"ReferencedName" k.val) s) t := ht
      rw [at_ s] at ht
      split at ht
      case isFalse => exact .from_ ht
      cases ht with
      | field hf hx =>
        rcases mem_setIn hf with hf | e
        · exact .from_ (.field hf hx)
        · obtain rfl := e; exact hk t hx
      | elem he hx => exact .from_ (.elem he hx)
      | binding hb hx => exact .from_ (.binding hb hx)
      | frame hf hx => exact .from_ (.frame hf hx)
      | prop hq hx => exact .from_ (.prop hq hx)
      | key hq hx => exact .from_ (.key hq hx)

/-- Two stores say the same of a call that wrote a property: the steps have what the function has, and more. -/
theorem written_same {vs : List (Value M)} {v : Value M} {τ σ'' : M.Store} (hv : v.refs = []) (quiet : Quiet σ vs τ) (alive : ∀ s, There σ s → There τ s) (h : Keeps τ σ'') : SaySame σ vs v τ v σ'' :=
  .same (fun s hs => by rw [hv] at hs; exact absurd hs List.not_mem_nil) alive (fun s hs => h s (alive s hs)) fun s t _ ht => quiet.refers s t ht

theorem there_setProp {o : Ref} (ho : M.kind σ o ≠ none) (k : Key M.toSorts) (p : Property M.toSorts) {s : Ref} (hs : There σ s) : There (M.setProp σ o k p) s := by
  by_cases e : s = o
  · subst e; exact there_of_kind (by rw [kind_setProp ho]; exact ho)
  · show M.contents _ s ≠ _; rw [M.laws.setProp_eq σ o k p ho s, ite_eq_right e]; exact hs

theorem Quiet.writeBoth {vs : List (Value M)} {τ : M.Store} (h : Quiet σ vs τ) {o : Ref} (ho : M.kind τ o ≠ none) (there : There σ o) {k : Key M.toSorts} {p : Property M.toSorts}
    (hk : ∀ t ∈ k.val.refs, Known σ vs t) (hp : ∀ t ∈ p.refs, Known σ vs t) {length : Option (Property M.toSorts)} (hl : ∀ l, length = some l → l.refs = []) :
    Quiet σ vs (writeBoth τ o k p length) ∧ ∀ s, There τ s → There (writeBoth τ o k p length) s := by
  cases length with
  | none => exact ⟨h.setProp ho there hk hp, fun s hs => there_setProp ho k p hs⟩
  | some l =>
    have ho' : M.kind (M.setProp τ o k p) o ≠ none := by rw [kind_setProp ho]; exact ho
    refine ⟨(h.setProp ho there hk hp).setProp ho' there (fun t ht => absurd ht List.not_mem_nil) fun t ht => ?_, fun s hs => there_setProp ho' _ _ (there_setProp ho k p hs)⟩
    rw [hl l rfl] at ht; exact absurd ht List.not_mem_nil

section
variable (has : HasProperties P)
include has

/-- spec 011 FR4, spec 002 FR3 (§10.1.9, §10.4.2.1): where the function for [[Set]] of an ordinary object has an answer, the steps return the same, and every place that was in the store is as
they leave it. -/
theorem sets_are_the_steps {P' : Machine.Program} (hP : P'.parser = P.parser) {vs : List (Value M)} {x : Value M} (ha : Shortcut.setProperty.answer P' cx ag vs σ = (some x, σ')) :
    StepsGive P H cx ag σ n%"ordinary object.[[Set]]" vs x σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  case h_2 => cases ha
  next o kv vv r =>
  split at ha
  case h_2 => cases ha
  next k v ho hk hv =>
  obtain rfl := Nat.eq_of_beq_eq_true ho
  split at ha
  case h_2 => cases ha
  next p length hp hl =>
  cases ha
  rw [lengthSet_parser hP] at hl
  obtain ⟨b, plain, sets_, _, free⟩ := propertySet_is hp
  obtain rfl : kv = k.val := by unfold Val.key? at hk; split at hk <;> first | (cases hk; rfl) | cases hk
  rw [← Val.language?_eq_some.1 hv]
  refine EndsIn.steps ((sets has plain sets_ hl _ o free).imp fun y σ₁ ⟨e, kept⟩ => ?_)
  subst e
  obtain ⟨quiet, alive⟩ := (Quiet.refl σ [.obj o, k.val, v.val, .obj o]).writeBoth plain.kind plain.there (k := k) (p := p) (length := length) (fun t ht => .argument (.tail _ (.head _)) ht)
    (fun t ht => .argument (.tail _ (.tail _ (.head _))) (sets_refs sets_ ▸ ht)) fun l e => length_refs (e ▸ hl)
  exact .normal (written_same rfl quiet alive kept)

/-- spec 011 FR4, spec 002 FR3 (§6.2.5.6, §10.1.9, §10.4.2.1): the same for PutValue of a reference to a property. -/
theorem properties_are_written {P' : Machine.Program} (hP : P'.parser = P.parser) {ref o : Ref} {k : Key M.toSorts} {isNew : Bool} {v : LanguageValue M.toSorts} {p : Property M.toSorts}
    {length : Option (Property M.toSorts)} (h : propertyPut P' σ ref v = some (o, k, isNew, p, length)) :
    StepsGive P H cx ag σ n%"PutValue" [.record ref, v.val] (.normal (.enum n%"unused")) (writeBoth (keepKey σ ref k isNew) o k p length) := by
  have h : propertyPut P σ ref v = some (o, k, isNew, p, length) := by unfold propertyPut at h ⊢; simp only [lengthSet_parser hP] at h; exact h
  obtain ⟨hr, hp, hl⟩ := propertyPut_is h
  obtain ⟨b, plain, sets_, _, _⟩ := propertySet_is hp
  have there : M.kind σ ref ≠ none := by rw [hr.kind]; exact nofun
  refine EndsIn.steps ((put_in_property has h).imp fun y σ₁ ⟨e, kept⟩ => ?_)
  subst e
  have known : ∀ t ∈ k.val.refs, Known σ [.record ref, v.val] t := by
    have := hr.name
    cases isNew with
    | true => obtain ⟨_, _, _, _, rfl⟩ := this; exact fun t ht => absurd ht List.not_mem_nil
    | false =>
      intro t ht
      have hf : (n%"ReferencedName", k.val) ∈ M.fields σ ref := by
        have : (find? n%"ReferencedName" (M.fields σ ref)).getD .absent = k.val := (M.laws.fields_eq σ ref _).symm.trans this
        cases hf : find? n%"ReferencedName" (M.fields σ ref) with
        | none => rw [hf] at this; exact absurd this.symm (key_there k)
        | some w => rw [hf] at this; obtain rfl : w = k.val := this; exact mem_of_find? hf
      exact .from_ (.field hf ht)
  have kept_ := Quiet.keepKey (vs := [.record ref, v.val]) there known isNew
  have kind : M.kind (keepKey σ ref k isNew) o ≠ none := by
    cases isNew with
    | true => show M.kind (M.setField ..) o ≠ none; rw [kind_setField there]; exact plain.kind
    | false => exact plain.kind
  have alive₁ : ∀ s, There σ s → There (keepKey σ ref k isNew) s := by
    cases isNew with
    | true => exact (alike_named there k.val).there
    | false => exact fun _ h => h
  obtain ⟨quiet, alive⟩ := kept_.writeBoth kind plain.there (k := k) (p := p) (length := length) known (fun t ht => .argument (.tail _ (.head _)) (sets_refs sets_ ▸ ht)) fun l e => length_refs (e ▸ hl)
  exact .normal (written_same rfl quiet (fun s hs => alive s (alive₁ s hs)) kept)

/-- spec 011 FR4, spec 002 FR3 (§6.2.5.6): where the function for PutValue has an answer, for a variable or a property, the steps return the same, and every place that was in the store is as they
leave it. -/
theorem writes_are_the_steps {P' : Machine.Program} (hP : P'.parser = P.parser) {vs : List (Value M)} {x : Value M} (ha : Shortcut.putValue.answer P' cx ag vs σ = (some x, σ')) :
    StepsGive P H cx ag σ n%"PutValue" vs x σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  case h_2 => cases ha
  split at ha
  · next hv hw => cases ha; rw [← Val.language?_eq_some.1 hw]; exact Variables.variables_are_written has.variables hv _
  · next hv hw =>
    split at ha
    · next hp => cases ha; rw [← Val.language?_eq_some.1 hw]; exact properties_are_written has hP hp
    · cases ha
  · cases ha
end

end EcmaEngine.ShortcutCorrect.Properties
