import EcmaEngine.Firm

/-!
# What every step primitive keeps of a store, for any such thing

A step primitive (`Ecma.Machine.Act`) changes a store by a few operations: it sets fields, elements, properties and bindings, and makes what is new. So whatever each of these keeps, every step keeps
(`act_written`). `Written R Ok props` has what is asked of a relation between stores for that: `Ok` says which values may be written to which fields, and `props` whether properties may be.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Notation EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {σ σ₁ σ₂ σ' : M.Store} {cx cx' : List Ref}

/-- The fields that a step primitive writes of its own accord, wherever it gets a place for them. -/
def ownFields : List Name := [n%"Index", n%"Position", n%"Seen", n%"depth", n%"discarded", n%"WeakRefTarget", n%"UnregisterToken", n%"Key", n%"Value"]

/-- What is asked of a relation between a store and a later one, for the operations that change a store. -/
structure Written (R : M.Store → M.Store → Prop) (Ok : Name → Value M → Prop) (props : Prop) : Prop where
  refl : ∀ σ, R σ σ
  trans : ∀ {σ σ₁ σ₂}, R σ σ₁ → R σ₁ σ₂ → R σ σ₂
  grows : ∀ {σ σ'}, Grows σ σ' → R σ σ'
  field : ∀ (σ : M.Store) (r : Ref) {f : Name} {v : Value M}, Ok f v → R σ (M.setField σ r f v)
  elems : ∀ (σ : M.Store) (r : Ref) (vs : List (Value M)), R σ (M.setElems σ r vs)
  elem : ∀ (σ : M.Store) (r : Ref) (i : Nat) (v : Value M), R σ (M.setElem σ r i v)
  push : ∀ (σ : M.Store) (r : Ref) (v : Value M), R σ (M.push σ r v)
  first : ∀ (σ : M.Store) (r : Ref), R σ (M.removeFirst σ r)
  prop : props → ∀ (σ : M.Store) (r : Ref) (k : Key M.toSorts) (p : Property M.toSorts), R σ (M.setProp σ r k p)
  noProp : props → ∀ (σ : M.Store) (r : Ref) (k : Key M.toSorts), R σ (M.removeProp σ r k)
  binding : ∀ (σ : M.Store) (r : Ref) (n : M.Str) (b : Binding M.toSorts), R σ (M.setBinding σ r n b)
  noBinding : ∀ (σ : M.Store) (r : Ref) (n : M.Str), R σ (M.removeBinding σ r n)
  own : ∀ f ∈ ownFields, ∀ v, Ok f v
  evaluation : ∀ n v, Ok (evaluationOf n) v

/-- What the tables of a program give to objects may be written. -/
structure TablesOk (Ok : Name → Value M → Prop) (P : Machine.Program) : Prop where
  names : ∀ i ∈ P.intrinsics, ∀ o, Ok i.id (.obj o)
  slots : ∀ i ∈ P.intrinsics, ∀ s ∈ i.slots, ∀ v, Ok s.1 v
  methods : ∀ kind ms, P.objects.find? kind = some ms → ∀ m ∈ ms, Ok m.1 (.alg m.2)
  prototype : ∀ v, Ok n%"Prototype" v

/-- The step primitives that change a property of an object, or what an object does when it is asked. -/
def isGuardedAction : Action → Bool
  | .createDataProperty | .createAccessorProperty | .replaceWithAccessor | .replaceWithData | .setAttributes | .removeOwnProperty | .setInternalMethod | .setMethodsOf | .createIntrinsics => true
  | _ => false

/-- What a step writes to a field that it is given by value. -/
def NamesOk (Ok : Name → Value M → Prop) : Action → List (Value M) → Prop
  | .setFieldNamed, [_, n, v] => ∀ f, Prim.fieldName n = some f → Ok f v
  | .removeField, [_, .enum f] => Ok f .absent
  | .setComponent, [_, .enum f, v] => Ok f v
  | .setInternalMethod, [_, .enum m, .alg a] => Ok m (.alg a)
  | _, _ => True

/-- The numbers that are names of an Evaluation that was replaced are none of the names of fields. -/
theorem evaluationOf_beq (n : ParseNode) {g : Name} (hg : g < 2 ^ 136) : Nat.beq (evaluationOf n) g = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
  intro e
  have : (n%"Evaluation" : Nat) * 2 ^ 64 ≤ g := e ▸ Nat.le_add_right _ _
  exact absurd (Nat.lt_of_le_of_lt this hg) (by decide)

section
variable {R : M.Store → M.Store → Prop} {Ok : Name → Value M → Prop} {props : Prop} (w : Written R Ok props)
include w

theorem Written.fields (r : Ref) : ∀ (fs : List (Name × Value M)) (σ : M.Store), (∀ p ∈ fs, Ok p.1 p.2) → R σ (M.setFields σ r fs) := by
  intro fs σ h
  rw [M.laws.setFields_eq]
  induction fs generalizing σ with
  | nil => exact w.refl σ
  | cons p ps ih => exact w.trans (w.field σ r (h p (.head _))) (ih _ fun q hq => h q (.tail _ hq))

theorem Written.store (r : Ref) : ∀ (i : Nat) (vs : List (Value M)) (σ : M.Store), R σ (Memory.storeElems r i vs σ)
  | _, [], σ => w.refl σ
  | i, v :: vs, σ => w.trans (w.elem σ r i v) (Written.store r (i + 1) vs _)

theorem Written.bytes (r writes : Ref) (e : Memory.Access) (seen : List Nat) : ∀ (n i : Nat) (σ σ' : M.Store), Memory.writeBytes r writes e seen n i σ = some σ' → R σ σ'
  | 0, _, σ, σ', h => by cases h; exact w.refl σ
  | n + 1, i, σ, σ', h => by
    unfold Memory.writeBytes at h
    split at h
    · exact w.trans (w.elem σ _ _ _) (Written.bytes r writes e seen n (i + 1) _ σ' h)
    · cases h

/-- A field that is the primitive's own. -/
theorem Written.put (σ : M.Store) (r : Ref) (f : Name) (v : Value M) (h : f ∈ ownFields := by decide) : R σ (M.setField σ r f v) := w.field σ r (w.own f h v)

theorem Written.event {record events e : Ref} (h : Memory.add record events e σ = .ok σ') : R σ σ' := by
  have first : R σ (M.push (M.setField (M.setField σ e n%"Index" (M.field σ record n%"Index")) e n%"Position" (Prim.nat (M.length (M.setField σ e n%"Index" (M.field σ record n%"Index")) events))) events (.record e)) :=
    w.trans (w.trans (w.put _ _ _ _) (w.put _ _ _ _)) (w.push _ _ _)
  have last (σ : M.Store) (seen : List Nat) : R σ (M.setField (M.setField σ e n%"Seen" (Memory.seenVal seen)) record n%"Seen" (Memory.seenVal seen)) := w.trans (w.put _ _ _ _) (w.put _ _ _ _)
  unfold Memory.add at h
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h
      · split at h
        · cases h; exact w.trans first (last _ _)
        · split at h
          · cases h; exact w.trans first (w.trans (w.trans (w.bytes _ _ _ _ _ _ _ _ (by assumption)) (w.store _ _ _ _)) (last _ _))
          · cases h; exact w.trans first (w.trans (w.bytes _ _ _ _ _ _ _ _ (by assumption)) (last _ _))
          · cases h
          · cases h
    · cases h
  · cases h; exact w.trans first (last _ _)

theorem Written.emptied {p : Ref} {f : Name} (h : f ∈ ownFields := by decide) : R σ (Garbage.emptyField p f σ) := by
  unfold Garbage.emptyField
  split <;> first | exact w.refl σ | exact w.put _ _ _ _ h

theorem Written.entries {isTaken : Value M → Bool} : ∀ (ps : List Ref) (σ : M.Store), R σ (Garbage.emptyEntries isTaken ps σ)
  | [], σ => w.refl σ
  | p :: ps, σ => by
    unfold Garbage.emptyEntries
    refine w.trans ?_ (Written.entries ps _)
    split
    · exact w.trans w.emptied w.emptied
    · exact w.refl σ

theorem Written.taken {isTaken : Value M → Bool} : ∀ (rs : List Ref) (σ : M.Store), R σ (Garbage.take isTaken rs σ)
  | [], σ => w.refl σ
  | r :: rs, σ => by
    have target : R σ (Garbage.emptyTarget isTaken r σ) := by
      unfold Garbage.emptyTarget; split <;> first | exact w.emptied | exact w.refl σ
    have set (σ : M.Store) : R σ (Garbage.emptySet isTaken r σ) := by
      unfold Garbage.emptySet; split
      · split <;> first | exact w.elems σ _ _ | exact w.refl σ
      · exact w.refl σ
    exact w.trans (w.trans (w.trans target (set _)) (w.entries _ _)) (Written.taken rs _)

end

/-! ## The intrinsic objects -/

/-- What a part of the creation of a realm gives. -/
def Gone {α : Type} (R : M.Store → M.Store → Prop) (σ : M.Store) : Res M α → Prop
  | .ok _ σ' | .fail _ σ' => R σ σ'

section
variable {R : M.Store → M.Store → Prop} {Ok : Name → Value M → Prop} (w : Written R Ok True)
include w

theorem Written.props (r : Ref) : ∀ (ps : List (Key M.toSorts × Property M.toSorts)) (σ : M.Store), R σ (M.setProps σ r ps) := by
  intro ps σ
  rw [M.laws.setProps_eq]
  induction ps generalizing σ with
  | nil => exact w.refl σ
  | cons p ps ih => exact w.trans (w.prop trivial σ r p.1 p.2) (ih _)

theorem Gone.bind {α β : Type} {k : α → M.Store → Res M β} {r : Res M α} (h : Gone R σ r) (hk : ∀ a σ', r = .ok a σ' → Gone R σ' (k a σ')) : Gone R σ (Realm.bind k r) := by
  cases r with
  | fail _ _ => exact h
  | ok a σ₁ =>
    have := hk a σ₁ rfl
    show Gone R σ (k a σ₁)
    revert this
    cases k a σ₁ with
    | fail _ _ | ok b σ₂ => intro h'; exact w.trans h h'

theorem Gone.of_adds {α : Type} {r : Res M α} (h : Adds σ r) : Gone R σ r := by
  cases r with
  | ok _ _ | fail _ _ => exact w.grows h

theorem newFunction_gone {E : Env M} {realm : Ref} {proto : Value M} {x : Bool} {f : FunctionObject} {y : Ref × M.Store} (h : Realm.newFunction E realm proto x f σ = y) : R σ y.2 := by
  unfold Realm.newFunction at h
  subst h
  split
  next o σ₁ hc => exact w.trans (w.grows (createObject_keeps hc).keeps) (w.props _ _ _)

theorem newIntrinsic_gone {E : Env M} {realm : Ref} {i : Intrinsic} {y : Ref × M.Store} (h : Realm.newIntrinsic E realm i σ = y) : R σ y.2 := by
  unfold Realm.newIntrinsic at h
  split at h
  · exact w.grows (createObject_keeps h).keeps
  · exact newFunction_gone w h
  · exact w.grows (createObject_keeps h).keeps

/-- The entries have the names of the table, and objects. -/
theorem createObjects_gone {E : Env M} {realm : Ref} : ∀ (is : List Intrinsic) (made : List (Name × Value M)) (σ : M.Store), (∀ p ∈ made, Ok p.1 p.2) → (∀ i ∈ is, ∀ o, Ok i.id (.obj o)) →
    R σ (Realm.createObjects E realm is made σ).2 ∧ ∀ p ∈ (Realm.createObjects E realm is made σ).1, Ok p.1 p.2
  | [], made, σ, hm, _ => ⟨w.refl σ, fun p hp => hm p (List.mem_reverse.1 hp)⟩
  | i :: is, made, σ, hm, hi => by
    unfold Realm.createObjects
    split
    next o σ₁ h =>
    obtain ⟨h₁, h₂⟩ := createObjects_gone is ((i.id, .obj o) :: made) σ₁ (List.forall_mem_cons.2 ⟨hi i (.head _) o, hm⟩) fun j hj => hi j (.tail _ hj)
    exact ⟨w.trans (newIntrinsic_gone w h) h₁, h₂⟩

section
variable {K : Realm.Making M}

theorem reference_gone {x : Name} : Gone R σ (Realm.reference K x σ) := by unfold Realm.reference; split <;> exact w.refl _

theorem readLiteral_gone {v : Except Fault (Value M)} : Gone R σ (readLiteral v σ) := by unfold readLiteral; split <;> exact w.refl _

theorem tableLiteral_gone {l : Lit} : Gone R σ (Realm.tableLiteral K l σ) := by
  unfold Realm.tableLiteral; split <;> first | exact reference_gone w | exact readLiteral_gone w

theorem tableValue_gone {v : PropValue} : Gone R σ (Realm.tableValue K v σ) := by
  unfold Realm.tableValue
  split
  · exact tableLiteral_gone w
  · split
    · split
      next h => exact newFunction_gone w h
    · exact w.refl _
  · exact w.refl _

theorem accessorValue_gone {v : Option PropValue} : Gone R σ (Realm.accessorValue K v σ) := by
  unfold Realm.accessorValue; split <;> first | exact tableValue_gone w | exact w.refl σ

theorem property_gone {k : PropKey} {p : Property M.toSorts} : Gone R σ (Realm.property K k p σ) := by
  unfold Realm.property; split <;> exact w.refl _

theorem language_gone {r : Res M (Value M)} (h : Gone R σ r) : Gone R σ (Realm.language r) := by
  refine h.bind w fun v σ' _ => ?_
  split <;> exact w.refl _

theorem tableProperty_gone (σ : M.Store) : ∀ p : PropertyDef, Gone R σ (Realm.tableProperty K σ p)
  | .data _ _ _ _ _ => (language_gone w (tableValue_gone w)).bind w fun _ _ _ => property_gone w
  | .accessor _ _ _ _ _ => (language_gone w (accessorValue_gone w)).bind w fun _ _ _ => (language_gone w (accessorValue_gone w)).bind w fun _ _ _ => property_gone w
  | .only .. => w.refl σ

theorem tableProperties_gone : ∀ (ps : List PropertyDef) (made : List (Key M.toSorts × Property M.toSorts)) (σ : M.Store), Gone R σ (Realm.tableProperties K ps made σ)
  | [], _, σ => w.refl σ
  | p :: ps, made, σ => by
    unfold Realm.tableProperties
    split
    · exact (tableProperty_gone w σ _).bind w fun _ _ _ => tableProperties_gone ps _ _
    · exact tableProperties_gone ps made σ

theorem makeRecord_gone {k : Name} {fs : List Name} {r : Res M (List (Value M))} (h : Gone R σ r) : Gone R σ (makeRecord k fs r) := by
  cases r with
  | fail _ _ => exact h
  | ok vs σ₁ =>
    have := makeRecord_adds (k := k) (fs := fs) (r := .ok vs σ₁) (Grows.refl σ₁)
    revert this
    cases makeRecord k fs (.ok vs σ₁) with
    | fail _ _ | ok _ _ => intro h'; exact w.trans h (w.grows h')

mutual
theorem slotValue_gone (ha : Answers M) : ∀ (v : SlotValue) (σ : M.Store), Gone R σ (Realm.slotValue K v σ)
  | .lit l, σ => by unfold Realm.slotValue; exact tableLiteral_gone w
  | .list vs, σ => by unfold Realm.slotValue; exact (slotValues_gone ha vs σ).bind w fun _ _ _ => .of_adds w newList_adds
  | .record fs vs, σ => by unfold Realm.slotValue; exact makeRecord_gone w (slotValues_gone ha vs σ)
  | .newSymbol d, σ => by unfold Realm.slotValue; exact .of_adds w (run_adds ha .newSymbol K.env [.str (M.strLit d)] : Adds σ (Prim.newSymbol K.env [.str (M.strLit d)] σ))
  | .implementation name, σ => by
    unfold Realm.slotValue
    split
    · next h => exact w.grows (ha _ _ _ _ _ h)
    · exact makeRecord_gone w (w.refl σ)
theorem slotValues_gone (ha : Answers M) : ∀ (vs : List SlotValue) (σ : M.Store), Gone R σ (Realm.slotValues K vs σ)
  | [], σ => by unfold Realm.slotValues; exact w.refl σ
  | v :: vs, σ => by
    unfold Realm.slotValues
    exact (slotValue_gone ha v σ).bind w fun _ σ' _ => (slotValues_gone ha vs σ').bind w fun _ σ'' _ => w.refl σ''
end

/-- The slots have the names of the table. -/
theorem tableSlots_gone (ha : Answers M) : ∀ (ss : List (Name × SlotValue)) (made : List (Name × Value M)) (σ : M.Store), (∀ p ∈ made, Ok p.1 p.2) → (∀ s ∈ ss, ∀ v, Ok s.1 v) →
    Gone R σ (Realm.tableSlots K ss made σ) ∧ ∀ slots σ', Realm.tableSlots K ss made σ = .ok slots σ' → ∀ p ∈ slots, Ok p.1 p.2
  | [], made, σ, hm, _ => ⟨w.refl σ, fun slots σ' h p hp => by cases h; exact hm p (List.mem_reverse.1 hp)⟩
  | (f, v) :: rest, made, σ, hm, hs => by
    unfold Realm.tableSlots
    have next (v : Value M) (σ' : M.Store) := tableSlots_gone ha rest ((f, v) :: made) σ' (List.forall_mem_cons.2 ⟨hs (f, _) (.head _) v, hm⟩) fun s h => hs s (.tail _ h)
    refine ⟨(slotValue_gone w ha v σ).bind w fun v σ' _ => (next v σ').1, fun slots σ' h => ?_⟩
    cases hv : Realm.slotValue K v σ with
    | fail _ _ => rw [hv] at h; cases h
    | ok v σ₁ => rw [hv] at h; exact (next v σ₁).2 slots σ' h

omit w in
theorem bind_ok {α β : Type} {k : α → M.Store → Res M β} {r : Res M α} {b : β} (h : Realm.bind k r = .ok b σ') : ∃ a σ₁, r = .ok a σ₁ ∧ k a σ₁ = .ok b σ' := by
  cases r with
  | fail _ _ => cases h
  | ok a σ₁ => exact ⟨a, σ₁, rfl, h⟩

/-- The slot for the prototype, where the table has one. -/
theorem prototypeSlot_gone (one : ∀ v, Ok n%"Prototype" v) {p : Option Name} : Gone R σ (Realm.prototypeSlot K p σ) ∧ ∀ slots σ', Realm.prototypeSlot K p σ = .ok slots σ' → ∀ q ∈ slots, Ok q.1 q.2 := by
  cases p with
  | none => exact ⟨w.refl σ, fun _ _ h q hq => by cases h; cases hq⟩
  | some x =>
    refine ⟨(reference_gone w).bind w fun _ σ' _ => w.refl σ', fun slots σ' h q hq => ?_⟩
    obtain ⟨v, σ₁, _, h⟩ := bind_ok (k := fun v => .ok [(n%"Prototype", v)]) (r := Realm.reference K x σ) h
    injection h with h _
    subst h
    rw [List.mem_singleton.1 hq]; exact one v

theorem fill_gone (ha : Answers M) (one : ∀ v, Ok n%"Prototype" v) {i : Intrinsic} {o : Ref} (hs : ∀ s ∈ i.slots, ∀ v, Ok s.1 v) : Gone R σ (Realm.fill K i o σ) := by
  have proto := prototypeSlot_gone w one (K := K) (σ := σ) (p := i.prototype)
  have slots : Gone R σ (Realm.bind (Realm.tableSlots K i.slots) (Realm.prototypeSlot K i.prototype σ)) ∧
      ∀ slots σ', Realm.bind (Realm.tableSlots K i.slots) (Realm.prototypeSlot K i.prototype σ) = .ok slots σ' → ∀ p ∈ slots, Ok p.1 p.2 := by
    refine ⟨proto.1.bind w fun made σ' h => (tableSlots_gone w ha _ made σ' (proto.2 made σ' h) hs).1, fun slots σ' h => ?_⟩
    obtain ⟨made, σ₁, hp, h⟩ := bind_ok h
    exact (tableSlots_gone w ha _ made σ₁ (proto.2 made σ₁ hp) hs).2 slots σ' h
  unfold Realm.fill
  exact slots.1.bind w fun ss σ' h => (tableProperties_gone w _ _ σ').bind w fun _ σ'' _ => w.trans (w.fields _ _ _ (slots.2 ss σ' h)) (w.props _ _ _)

theorem fillAll_gone (ha : Answers M) (one : ∀ v, Ok n%"Prototype" v) : ∀ (is : List Intrinsic) (σ : M.Store), (∀ i ∈ is, ∀ s ∈ i.slots, ∀ v, Ok s.1 v) → Gone R σ (Realm.fillAll K is σ)
  | [], σ, _ => w.refl σ
  | i :: is, σ, hs => by
    unfold Realm.fillAll
    split
    · exact (fill_gone w ha one (hs i (.head _))).bind w fun _ σ' _ => fillAll_gone ha one is σ' fun j hj => hs j (.tail _ hj)
    · exact w.refl _

end

theorem createIntrinsics_gone (ha : Answers M) {E : Env M} (ht : TablesOk Ok E.prog) {realm is : Ref} : Gone R σ (Realm.createIntrinsics E realm is σ) := by
  unfold Realm.createIntrinsics
  split
  next made σ₁ h =>
  have h₁ : R σ σ₁ ∧ ∀ p ∈ made, Ok p.1 p.2 := by have := createObjects_gone w (E := E) (realm := realm) E.prog.intrinsics [] σ nofun ht.names; rw [h] at this; exact this
  have h₂ := w.trans h₁.1 (w.fields is made σ₁ h₁.2)
  have := fillAll_gone w (K := ⟨E, realm, Notation.NameMap.ofEntries made, (Notation.NameMap.ofEntries made).find? n%"Function.prototype"⟩) ha ht.prototype E.prog.intrinsics (M.setFields σ₁ is made) ht.slots
  revert this
  cases Realm.fillAll _ E.prog.intrinsics (M.setFields σ₁ is made) with
  | fail _ _ | ok _ _ => intro h₃; exact w.trans h₂ h₃

end

/-! ## The step primitives -/

/-- What a step primitive leaves. -/
def LeavesIt (R : M.Store → M.Store → Prop) (σ : M.Store) : Acted M → Prop
  | .ok σ' _ | .fail _ σ' => R σ σ'

section
variable {R : M.Store → M.Store → Prop} {Ok : Name → Value M → Prop} {props : Prop} (w : Written R Ok props)
include w

theorem setMethods_gone (o : Ref) : ∀ (ms : List (Name × AlgId)) (σ : M.Store), (∀ m ∈ ms, Ok m.1 (.alg m.2)) → R σ (Act.setFields o ms σ)
  | [], σ, _ => w.refl σ
  | (m, a) :: ms, σ, h => w.trans (w.field σ o (h (m, a) (.head _))) (setMethods_gone o ms _ fun x hx => h x (.tail _ hx))

theorem forgetDepth_gone : R σ (Act.forgetDepth σ cx) := by
  unfold Act.forgetDepth; split <;> first | exact w.put _ _ _ _ | exact w.refl σ

/-- Every step primitive keeps what each operation of the store keeps, but for the one that gives an execution context a closure to start with. `guarded` is what is asked besides for those that change
properties and internal methods. -/
theorem act_written (ha : Answers M) {a : Action} {E : Env M} (guarded : isGuardedAction a = true → props ∧ TablesOk Ok E.prog) {vs : List (Value M)} (h : a ≠ .setResumption) (hn : NamesOk Ok a vs) : LeavesIt R σ (Act.run a E vs σ cx) := by
  cases a
  case setResumption => exact absurd rfl h
  case replace =>
    have at_ {v : Value M} {r : Ref} {more : List (Value M)} : ∀ {found : Option Nat} {σ₁ : M.Store},
        (match more with | [] => positionOf v r 0 σ | _ :: _ => (positionIn (isSameByValue v) 0 (M.elems σ r), σ)) = (found, σ₁) → σ₁ = σ := by
      intro found σ₁ h
      cases more with
      | nil => exact (congrArg Prod.snd h).symm
      | cons _ _ => exact (congrArg Prod.snd h).symm
    show LeavesIt R σ (Act.replace E vs σ cx)
    unfold Act.replace
    split
    · split
      · next h => rw [at_ h]; exact w.elem σ _ _ _
      · next h => rw [at_ h]; exact w.refl σ
    · exact w.refl _
  case takeGarbage =>
    show LeavesIt R σ (Act.takeGarbage E vs σ cx)
    unfold Act.takeGarbage
    split
    · split
      · next h =>
        unfold Garbage.collect at h
        cases ht : Garbage.together _ σ _ _ with
        | none => rw [ht] at h; cases h
        | some t => rw [ht] at h; cases h; exact w.trans (w.taken _ σ) (w.elems _ _ _)
      · exact w.refl _
    · exact w.refl _
  case addEvent =>
    show LeavesIt R σ (Act.addEvent E vs σ cx)
    unfold Act.addEvent
    split
    · split
      · next h => exact w.event h
      · exact w.refl _
    · exact w.refl _
  case createIntrinsics =>
    show LeavesIt R σ (Act.createIntrinsics E vs σ cx)
    unfold Act.createIntrinsics
    split
    · next realm =>
      split
      · next is _ =>
        have := createIntrinsics_gone (eq_true (guarded rfl).1 ▸ w) (σ := σ) ha (guarded rfl).2 (realm := realm) (is := is)
        revert this
        cases Realm.createIntrinsics E realm is σ with
        | ok _ _ | fail _ _ => exact id
      · exact w.refl _
    · exact w.refl _
  case setFieldNamed =>
    show LeavesIt R σ (Act.setFieldNamed E vs σ cx)
    unfold Act.setFieldNamed
    split
    · split
      · next hf => exact w.field _ _ (hn _ hf)
      · next hf => split <;> first | exact w.refl _ | exact w.field _ _ (hn _ hf)
      · exact w.refl _
    · exact w.refl _
  case removeField => show LeavesIt R σ (Act.removeField E vs σ cx); unfold Act.removeField; split <;> first | exact w.refl _ | exact w.field _ _ hn
  case setComponent => show LeavesIt R σ (Act.setComponent E vs σ cx); unfold Act.setComponent; split <;> first | exact w.refl _ | exact w.field _ _ hn
  case setInternalMethod => show LeavesIt R σ (Act.setInternalMethod E vs σ cx); unfold Act.setInternalMethod; split <;> first | exact w.refl _ | exact w.field _ _ hn
  case replaceEvaluation => show LeavesIt R σ (Act.replaceEvaluation E vs σ cx); unfold Act.replaceEvaluation; split <;> first | exact w.refl _ | exact w.field _ _ (w.evaluation _ _)
  case setMethodsOf =>
    show LeavesIt R σ (Act.setMethodsOf E vs σ cx)
    unfold Act.setMethodsOf
    split
    · split
      · next hk => exact setMethods_gone w _ _ σ fun m hm => (guarded rfl).2.methods _ _ hk m (List.mem_filter.1 hm).1
      · exact w.refl _
    · exact w.refl _
  all_goals
    (show LeavesIt R σ ((Act.run _) E vs σ cx)
     unfold Act.run
     simp only
     first
       | (unfold Act.append Act.badArgs; split <;> first | exact w.refl _ | exact w.push σ _ _)
       | (unfold Act.appendAll Act.badArgs; split <;> first | exact w.refl _ | exact w.elems σ _ _)
       | (unfold Act.prepend Act.badArgs; split <;> first | exact w.refl _ | exact w.elems σ _ _)
       | (unfold Act.remove Act.badArgs; split <;> first | exact w.refl _ | exact w.elems σ _ _)
       | (unfold Act.removeFirst Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.first σ _))
       | (unfold Act.removeLast Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.elems σ _ _))
       | (unfold Act.insertAt Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.elems σ _ _))
       | (unfold Act.sortByKey Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.elems σ _ _))
       | (unfold Act.setOrdinaryMethods Act.badArgs; split <;> exact w.refl _)
       | (unfold Act.createDataProperty Act.badArgs Act.notOfTheLanguage; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.prop (guarded rfl).1 σ _ _ _))
       | (unfold Act.createAccessorProperty Act.badArgs Act.notOfTheLanguage; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.prop (guarded rfl).1 σ _ _ _))
       | (unfold Act.replaceWithAccessor Act.badArgs Act.notOfTheLanguage; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.prop (guarded rfl).1 σ _ _ _))
       | (unfold Act.replaceWithData Act.badArgs Act.notOfTheLanguage; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.prop (guarded rfl).1 σ _ _ _))
       | (unfold Act.setAttributes Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.prop (guarded rfl).1 σ _ _ _))))
       | (unfold Act.removeOwnProperty Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.noProp (guarded rfl).1 σ _ _))
       | (unfold Act.createMutable Act.badArgs; split <;> first | exact w.refl _ | exact w.binding σ _ _ _)
       | (unfold Act.createImmutable Act.badArgs; split <;> first | exact w.refl _ | exact w.binding σ _ _ _)
       | (unfold Act.setBoundValue Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.binding σ _ _ _))
       | (unfold Act.recordInitialized Act.badArgs; split <;> first | exact w.refl _ | (split <;> exact w.refl _))
       | (unfold Act.removeBinding Act.badArgs; split <;> first | exact w.refl _ | exact w.noBinding σ _ _)
       | (unfold Act.createIndirect Act.badArgs; split <;> first | exact w.refl _ | exact w.binding σ _ _ _)
       | (unfold Act.pushContext Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.put _ _ _ _ | exact w.refl σ))
       | (unfold Act.restoreContext Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact forgetDepth_gone w))
       | (unfold Act.removeContext Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact forgetDepth_gone w))
       | (unfold Act.suspend Act.badArgs; split <;> exact w.refl _)
       | (unfold Act.initializeContext Act.badArgs; split <;> exact w.refl _)
       | (unfold Act.resumeTopContext; split <;> exact w.refl _)
       | (unfold Act.discardResources Act.badArgs; split <;> first | exact w.refl _ | exact w.trans (w.put _ _ _ _) (w.put _ _ _ _))
       | (unfold Act.zeroBytes Act.badArgs; split <;> first | exact w.refl _ | exact w.elems σ _ _)
       | (unfold Act.storeBytes Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.store _ _ _ σ))
       | (unfold Act.addSynchronization Act.badArgs; split <;> first | exact w.refl _ | (split <;> first | exact w.refl _ | exact w.trans (w.put _ _ _ _) (w.push _ _ _)))
       | exact w.refl _)

end

end EcmaEngine.Invariants
