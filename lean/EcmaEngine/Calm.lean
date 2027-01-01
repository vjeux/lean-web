import EcmaEngine.Actions

/-!
# Who changes the activations that wait (§9.4)

The code evaluation state of a suspended execution context is in the store. Only the three instructions that start, resume and suspend one write it: everything else leaves each state as it is.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Notation EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {σ σ₁ σ₂ σ' : M.Store} {cx cx' : List Ref}

/-- Every suspended execution context waits as it did, and everything is of the kind that it was. -/
structure Calm (σ σ' : M.Store) : Prop where
  waits : ∀ r, M.suspended σ' r = M.suspended σ r
  kinds : ∀ r, M.kind σ r ≠ none → M.kind σ' r = M.kind σ r

theorem Calm.refl (σ : M.Store) : Calm σ σ := ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem Calm.trans (h : Calm σ σ₁) (h' : Calm σ₁ σ₂) : Calm σ σ₂ :=
  ⟨fun r => (h'.waits r).trans (h.waits r), fun r hr => (h'.kinds r (by rw [h.kinds r hr]; exact hr)).trans (h.kinds r hr)⟩

theorem Calm.of_grows (h : Grows σ σ') : Calm σ σ' := ⟨h.calm, fun _ hr => Properties.kept_kind h.keeps (there_of_kind hr)⟩

theorem calm_of {r : Ref} {c : Contents M.toSorts} (h : M.kind σ r = none → M.Same σ σ') (h' : M.kind σ r ≠ none → M.Changed σ σ' r c) (hc : c.suspended = M.suspended σ r) (hk : c.kind = M.kind σ r) : Calm σ σ' := by
  by_cases hn : M.kind σ r = none
  · exact ⟨fun s => congrArg Contents.suspended (h hn s), fun s _ => congrArg Contents.kind (h hn s)⟩
  · refine ⟨fun s => ?_, fun s _ => ?_⟩
    · show (M.contents σ' s).suspended = _
      rw [h' hn s]; split
      · next e => rw [hc, e]
      · rfl
    · show (M.contents σ' s).kind = _
      rw [h' hn s]; split
      · next e => rw [hk, e]
      · rfl

section
variable (σ) (r : Ref)
theorem setField_calm (f : Name) (v : Value M) : Calm σ (M.setField σ r f v) := calm_of (fun h => (M.laws.written_nowhere σ r h).1 f v) (M.laws.setField_eq σ r f v) rfl rfl
theorem setElems_calm (vs : List (Value M)) : Calm σ (M.setElems σ r vs) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.1 vs) (M.laws.setElems_eq σ r vs) rfl rfl
theorem setElem_calm (i : Nat) (v : Value M) : Calm σ (M.setElem σ r i v) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.1 i v) (M.laws.setElem_eq σ r i v) rfl rfl
theorem push_calm (v : Value M) : Calm σ (M.push σ r v) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.1 v) (M.laws.push_eq σ r v) rfl rfl
theorem removeFirst_calm : Calm σ (M.removeFirst σ r) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.1) (M.laws.removeFirst_eq σ r) rfl rfl
theorem setProp_calm (k : Key M.toSorts) (p : Property M.toSorts) : Calm σ (M.setProp σ r k p) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.1 k p) (M.laws.setProp_eq σ r k p) rfl rfl
theorem removeProp_calm (k : Key M.toSorts) : Calm σ (M.removeProp σ r k) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.1 k) (M.laws.removeProp_eq σ r k) rfl rfl
theorem setBinding_calm (n : M.Str) (b : Binding M.toSorts) : Calm σ (M.setBinding σ r n b) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.1 n b) (M.laws.setBinding_eq σ r n b) rfl rfl
theorem removeBinding_calm (n : M.Str) : Calm σ (M.removeBinding σ r n) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.2.1 n) (M.laws.removeBinding_eq σ r n) rfl rfl
end

theorem setFields_calm (r : Ref) : ∀ (fs : List (Name × Value M)) (σ : M.Store), Calm σ (M.setFields σ r fs) := by
  intro fs σ
  rw [M.laws.setFields_eq]
  induction fs generalizing σ with
  | nil => exact .refl σ
  | cons p ps ih => exact (setField_calm σ r p.1 p.2).trans (ih _)

theorem setProps_calm (r : Ref) : ∀ (ps : List (Key M.toSorts × Property M.toSorts)) (σ : M.Store), Calm σ (M.setProps σ r ps) := by
  intro ps σ
  rw [M.laws.setProps_eq]
  induction ps generalizing σ with
  | nil => exact .refl σ
  | cons p ps ih => exact (setProp_calm σ r p.1 p.2).trans (ih _)

theorem setElemsFrom_calm (r : Ref) : ∀ (i : Nat) (vs : List (Value M)) (σ : M.Store), Calm σ (Memory.storeElems r i vs σ)
  | _, [], σ => .refl σ
  | i, v :: vs, σ => (setElem_calm σ r i v).trans (setElemsFrom_calm r (i + 1) vs _)

theorem writeBytes_calm (r writes : Ref) (e : Memory.Access) (seen : List Nat) : ∀ (n i : Nat) (σ σ' : M.Store), Memory.writeBytes r writes e seen n i σ = some σ' → Calm σ σ'
  | 0, _, σ, σ', h => by cases h; exact .refl σ
  | n + 1, i, σ, σ', h => by
    unfold Memory.writeBytes at h
    split at h
    · exact (setElem_calm σ _ _ _).trans (writeBytes_calm r writes e seen n (i + 1) _ σ' h)
    · cases h

theorem add_calm {record events e : Ref} (h : Memory.add record events e σ = .ok σ') : Calm σ σ' := by
  have first : Calm σ (M.push (M.setField (M.setField σ e n%"Index" (M.field σ record n%"Index")) e n%"Position" (Prim.nat (M.length (M.setField σ e n%"Index" (M.field σ record n%"Index")) events))) events (.record e)) :=
    ((setField_calm _ _ _ _).trans (setField_calm _ _ _ _)).trans (push_calm _ _ _)
  have last (σ : M.Store) (seen : List Nat) : Calm σ (M.setField (M.setField σ e n%"Seen" (Memory.seenVal seen)) record n%"Seen" (Memory.seenVal seen)) :=
    (setField_calm _ _ _ _).trans (setField_calm _ _ _ _)
  unfold Memory.add at h
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h
      · split at h
        · cases h; exact first.trans (last _ _)
        · split at h
          · cases h; exact first.trans (((writeBytes_calm _ _ _ _ _ _ _ _ (by assumption)).trans (setElemsFrom_calm _ _ _ _)).trans (last _ _))
          · cases h; exact first.trans ((writeBytes_calm _ _ _ _ _ _ _ _ (by assumption)).trans (last _ _))
          · cases h
          · cases h
    · cases h
  · cases h; exact first.trans (last _ _)

theorem emptyField_calm {p : Ref} {f : Name} : Calm σ (Garbage.emptyField p f σ) := by
  unfold Garbage.emptyField
  split <;> first | exact .refl σ | exact setField_calm _ _ _ _

theorem emptyEntries_calm {isTaken : Value M → Bool} : ∀ (ps : List Ref) (σ : M.Store), Calm σ (Garbage.emptyEntries isTaken ps σ)
  | [], σ => .refl σ
  | p :: ps, σ => by
    unfold Garbage.emptyEntries
    refine .trans ?_ (emptyEntries_calm ps _)
    split
    · exact emptyField_calm.trans emptyField_calm
    · exact .refl σ

theorem take_calm {isTaken : Value M → Bool} : ∀ (rs : List Ref) (σ : M.Store), Calm σ (Garbage.take isTaken rs σ)
  | [], σ => .refl σ
  | r :: rs, σ => by
    have target : Calm σ (Garbage.emptyTarget isTaken r σ) := by
      unfold Garbage.emptyTarget; split <;> first | exact emptyField_calm | exact .refl σ
    have set (σ : M.Store) : Calm σ (Garbage.emptySet isTaken r σ) := by
      unfold Garbage.emptySet; split
      · split <;> first | exact setElems_calm σ _ _ | exact .refl σ
      · exact .refl σ
    exact ((target.trans (set _)).trans (emptyEntries_calm _ _)).trans (take_calm rs _)

/-! ## The intrinsic objects -/

/-- What a part of the creation of a realm gives. -/
def Quiet {α : Type} (σ : M.Store) : Res M α → Prop
  | .ok _ σ' | .fail _ σ' => Calm σ σ'

theorem Quiet.bind {α β : Type} {k : α → M.Store → Res M β} {r : Res M α} (h : Quiet σ r) (hk : ∀ a σ', Quiet σ' (k a σ')) : Quiet σ (Realm.bind k r) := by
  cases r with
  | fail _ _ => exact h
  | ok a σ₁ =>
    have := hk a σ₁
    show Quiet σ (k a σ₁)
    revert this
    cases k a σ₁ with
    | fail _ _ | ok b σ₂ => intro h'; exact Calm.trans h h'

theorem Quiet.of_adds {α : Type} {r : Res M α} (h : Adds σ r) : Quiet σ r := by
  cases r with
  | ok _ _ | fail _ _ => exact .of_grows h

theorem newFunction_calm {E : Env M} {realm : Ref} {proto : Value M} {x : Bool} {f : FunctionObject} {y : Ref × M.Store} (h : Realm.newFunction E realm proto x f σ = y) : Calm σ y.2 := by
  unfold Realm.newFunction at h
  subst h
  split
  next o σ₁ hc => exact Calm.trans (.of_grows (createObject_keeps hc).keeps) (setProps_calm _ _ _)

theorem newIntrinsic_calm {E : Env M} {realm : Ref} {i : Intrinsic} {y : Ref × M.Store} (h : Realm.newIntrinsic E realm i σ = y) : Calm σ y.2 := by
  unfold Realm.newIntrinsic at h
  split at h
  · exact (.of_grows (createObject_keeps h).keeps)
  · exact newFunction_calm h
  · exact (.of_grows (createObject_keeps h).keeps)

theorem createObjects_calm {E : Env M} {realm : Ref} : ∀ (is : List Intrinsic) (made : List (Name × Value M)) (σ : M.Store), Calm σ (Realm.createObjects E realm is made σ).2
  | [], _, σ => .refl σ
  | i :: is, made, σ => by
    unfold Realm.createObjects
    split
    next o σ₁ h => exact (newIntrinsic_calm h).trans (createObjects_calm is _ _)

section
variable {K : Realm.Making M}

theorem reference_quiet {x : Name} : Quiet σ (Realm.reference K x σ) := by unfold Realm.reference; split <;> first | exact Calm.refl σ | exact Calm.refl _

theorem readLiteral_quiet {v : Except Fault (Value M)} : Quiet σ (readLiteral v σ) := by unfold readLiteral; split <;> first | exact Calm.refl σ | exact Calm.refl _

theorem tableLiteral_quiet {l : Lit} : Quiet σ (Realm.tableLiteral K l σ) := by
  unfold Realm.tableLiteral; split <;> first | exact reference_quiet | exact readLiteral_quiet

theorem tableValue_quiet {v : PropValue} : Quiet σ (Realm.tableValue K v σ) := by
  unfold Realm.tableValue
  split
  · exact tableLiteral_quiet
  · split
    · split
      next h => exact newFunction_calm h
    · exact Calm.refl _
  · exact Calm.refl _

theorem accessorValue_quiet {v : Option PropValue} : Quiet σ (Realm.accessorValue K v σ) := by
  unfold Realm.accessorValue; split <;> first | exact tableValue_quiet | exact Calm.refl σ

theorem property_quiet {k : PropKey} {p : Property M.toSorts} : Quiet σ (Realm.property K k p σ) := by
  unfold Realm.property; split <;> first | exact Calm.refl σ | exact Calm.refl _

theorem language_quiet {r : Res M (Value M)} (h : Quiet σ r) : Quiet σ (Realm.language r) := by
  refine h.bind fun v σ' => ?_
  split <;> first | exact Calm.refl σ' | exact Calm.refl _

theorem tableProperty_quiet (σ : M.Store) : ∀ p : PropertyDef, Quiet σ (Realm.tableProperty K σ p)
  | .data _ _ _ _ _ => (language_quiet tableValue_quiet).bind fun _ _ => property_quiet
  | .accessor _ _ _ _ _ => (language_quiet accessorValue_quiet).bind fun _ _ => (language_quiet accessorValue_quiet).bind fun _ _ => property_quiet
  | .only .. => Calm.refl σ

theorem tableProperties_quiet : ∀ (ps : List PropertyDef) (made : List (Key M.toSorts × Property M.toSorts)) (σ : M.Store), Quiet σ (Realm.tableProperties K ps made σ)
  | [], _, σ => Calm.refl σ
  | p :: ps, made, σ => by
    unfold Realm.tableProperties
    split
    · exact (tableProperty_quiet σ _).bind fun _ _ => tableProperties_quiet ps _ _
    · exact tableProperties_quiet ps made σ

theorem makeRecord_quiet {k : Name} {fs : List Name} {r : Res M (List (Value M))} (h : Quiet σ r) : Quiet σ (makeRecord k fs r) := by
  cases r with
  | fail _ _ => exact h
  | ok vs σ₁ =>
    have := makeRecord_adds (k := k) (fs := fs) (r := .ok vs σ₁) (Grows.refl σ₁)
    revert this
    cases makeRecord k fs (.ok vs σ₁) with
    | fail _ _ | ok _ _ => intro h'; exact Calm.trans h (.of_grows h')

mutual
theorem slotValue_quiet (ha : Answers M) : ∀ (v : SlotValue) (σ : M.Store), Quiet σ (Realm.slotValue K v σ)
  | .lit l, σ => by unfold Realm.slotValue; exact tableLiteral_quiet
  | .list vs, σ => by unfold Realm.slotValue; exact (slotValues_quiet ha vs σ).bind fun _ _ => .of_adds newList_adds
  | .record fs vs, σ => by unfold Realm.slotValue; exact makeRecord_quiet (slotValues_quiet ha vs σ)
  | .newSymbol d, σ => by unfold Realm.slotValue; exact .of_adds (run_adds ha .newSymbol K.env [.str (M.strLit d)] : Adds σ (Prim.newSymbol K.env [.str (M.strLit d)] σ))
  | .implementation name, σ => by
    unfold Realm.slotValue
    split
    · next h => exact .of_grows (ha _ _ _ _ _ h)
    · exact makeRecord_quiet (Calm.refl σ)
theorem slotValues_quiet (ha : Answers M) : ∀ (vs : List SlotValue) (σ : M.Store), Quiet σ (Realm.slotValues K vs σ)
  | [], σ => by unfold Realm.slotValues; exact Calm.refl σ
  | v :: vs, σ => by
    unfold Realm.slotValues
    exact (slotValue_quiet ha v σ).bind fun _ σ' => (slotValues_quiet ha vs σ').bind fun _ σ'' => Calm.refl σ''
end

theorem tableSlots_quiet (ha : Answers M) : ∀ (ss : List (Name × SlotValue)) (made : List (Name × Value M)) (σ : M.Store), Quiet σ (Realm.tableSlots K ss made σ)
  | [], _, σ => Calm.refl σ
  | (f, v) :: rest, made, σ => by unfold Realm.tableSlots; exact (slotValue_quiet ha v σ).bind fun _ σ' => tableSlots_quiet ha rest _ σ'

theorem fill_quiet (ha : Answers M) {i : Intrinsic} {o : Ref} : Quiet σ (Realm.fill K i o σ) := by
  unfold Realm.fill
  refine .bind (.bind ?_ fun _ σ' => tableSlots_quiet ha _ _ σ') fun _ σ' => (tableProperties_quiet _ _ σ').bind fun _ σ'' => (setFields_calm _ _ _).trans (setProps_calm _ _ _)
  unfold Realm.prototypeSlot
  split
  · exact Calm.refl σ
  · exact reference_quiet.bind fun _ σ' => Calm.refl σ'

theorem fillAll_quiet (ha : Answers M) : ∀ (is : List Intrinsic) (σ : M.Store), Quiet σ (Realm.fillAll K is σ)
  | [], σ => Calm.refl σ
  | i :: is, σ => by
    unfold Realm.fillAll
    split
    · exact (fill_quiet ha).bind fun _ σ' => fillAll_quiet ha is σ'
    · exact Calm.refl _
end

theorem createIntrinsics_quiet (ha : Answers M) {E : Env M} {realm is : Ref} : Quiet σ (Realm.createIntrinsics E realm is σ) := by
  unfold Realm.createIntrinsics
  split
  next made σ₁ h =>
  have h₁ : Calm σ σ₁ := by have := createObjects_calm (E := E) (realm := realm) E.prog.intrinsics [] σ; rw [h] at this; exact this
  have h₂ := h₁.trans (setFields_calm is made σ₁)
  have := fillAll_quiet (K := ⟨E, realm, Notation.NameMap.ofEntries made, (Notation.NameMap.ofEntries made).find? n%"Function.prototype"⟩) ha E.prog.intrinsics (M.setFields σ₁ is made)
  revert this
  cases Realm.fillAll _ E.prog.intrinsics (M.setFields σ₁ is made) with
  | fail _ _ | ok _ _ => intro h₃; exact h₂.trans h₃

/-! ## The step primitives -/

/-- What a step primitive leaves of the activations that wait. -/
def LeavesCalm (σ : M.Store) : Acted M → Prop
  | .ok σ' _ | .fail _ σ' => Calm σ σ'

theorem setMethods_calm (o : Ref) : ∀ (ms : List (Name × AlgId)) (σ : M.Store), Calm σ (Act.setFields o ms σ)
  | [], σ => .refl σ
  | (m, a) :: ms, σ => (setField_calm σ o m (.alg a)).trans (setMethods_calm o ms _)

theorem forgetDepth_calm : Calm σ (Act.forgetDepth σ cx) := by
  unfold Act.forgetDepth; split <;> first | exact setField_calm _ _ _ _ | exact .refl σ

/-- Only the one that gives an execution context a closure to start with changes what waits. -/
theorem act_calm (ha : Answers M) {a : Action} {E : Env M} {vs : List (Value M)} (h : a ≠ .setResumption) : LeavesCalm σ (Act.run a E vs σ cx) := by
  cases a
  case setResumption => exact absurd rfl h
  case replace =>
    have at_ {v : Value M} {r : Ref} {more : List (Value M)} : ∀ {found : Option Nat} {σ₁ : M.Store},
        (match more with | [] => positionOf v r 0 σ | _ :: _ => (positionIn (isSameByValue v) 0 (M.elems σ r), σ)) = (found, σ₁) → σ₁ = σ := by
      intro found σ₁ h
      cases more with
      | nil => exact (congrArg Prod.snd h).symm
      | cons _ _ => exact (congrArg Prod.snd h).symm
    show LeavesCalm σ (Act.replace E vs σ cx)
    unfold Act.replace
    split
    · split
      · next h => rw [at_ h]; exact setElem_calm σ _ _ _
      · next h => rw [at_ h]; exact .refl σ
    · exact Calm.refl _
  case takeGarbage =>
    show LeavesCalm σ (Act.takeGarbage E vs σ cx)
    unfold Act.takeGarbage
    split
    · split
      · next h =>
        unfold Garbage.collect at h
        cases ht : Garbage.together _ σ _ _ with
        | none => rw [ht] at h; cases h
        | some t => rw [ht] at h; cases h; exact (take_calm _ σ).trans (setElems_calm _ _ _)
      · exact Calm.refl _
    · exact Calm.refl _
  case addEvent =>
    show LeavesCalm σ (Act.addEvent E vs σ cx)
    unfold Act.addEvent
    split
    · split
      · next h => exact add_calm h
      · exact Calm.refl _
    · exact Calm.refl _
  case createIntrinsics =>
    show LeavesCalm σ (Act.createIntrinsics E vs σ cx)
    unfold Act.createIntrinsics
    split
    · next realm =>
      split
      · next is _ =>
        have := createIntrinsics_quiet (σ := σ) ha (E := E) (realm := realm) (is := is)
        revert this
        cases Realm.createIntrinsics E realm is σ with
        | ok _ _ | fail _ _ => exact id
      · exact Calm.refl _
    · exact Calm.refl _
  all_goals
    (show LeavesCalm σ ((Act.run _) E vs σ cx)
     unfold Act.run
     simp only
     first
       | (unfold Act.append Act.badArgs; split <;> first | exact Calm.refl _ | exact push_calm σ _ _)
       | (unfold Act.appendAll Act.badArgs; split <;> first | exact Calm.refl _ | exact setElems_calm σ _ _)
       | (unfold Act.prepend Act.badArgs; split <;> first | exact Calm.refl _ | exact setElems_calm σ _ _)
       | (unfold Act.remove Act.badArgs; split <;> first | exact Calm.refl _ | exact setElems_calm σ _ _)
       | (unfold Act.removeFirst Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact removeFirst_calm σ _))
       | (unfold Act.removeLast Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setElems_calm σ _ _))
       | (unfold Act.insertAt Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setElems_calm σ _ _))
       | (unfold Act.sortByKey Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setElems_calm σ _ _))
       | (unfold Act.setOrdinaryMethods Act.badArgs; split <;> first | exact Calm.refl _ | exact .refl σ)
       | (unfold Act.setMethodsOf Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setMethods_calm _ _ σ))
       | (unfold Act.setInternalMethod Act.badArgs; split <;> first | exact Calm.refl _ | exact setField_calm σ _ _ _)
       | (unfold Act.createDataProperty Act.badArgs Act.notOfTheLanguage; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setProp_calm σ _ _ _))
       | (unfold Act.createAccessorProperty Act.badArgs Act.notOfTheLanguage; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setProp_calm σ _ _ _))
       | (unfold Act.replaceWithAccessor Act.badArgs Act.notOfTheLanguage; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setProp_calm σ _ _ _))
       | (unfold Act.replaceWithData Act.badArgs Act.notOfTheLanguage; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setProp_calm σ _ _ _))
       | (unfold Act.setAttributes Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setProp_calm σ _ _ _))))
       | (unfold Act.removeOwnProperty Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact removeProp_calm σ _ _))
       | (unfold Act.setFieldNamed Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setField_calm σ _ _ _ | (split <;> first | exact Calm.refl _ | exact setField_calm σ _ _ _)))
       | (unfold Act.removeField Act.badArgs; split <;> first | exact Calm.refl _ | exact setField_calm σ _ _ _)
       | (unfold Act.setComponent Act.badArgs; split <;> first | exact Calm.refl _ | exact setField_calm σ _ _ _)
       | (unfold Act.replaceEvaluation Act.badArgs; split <;> first | exact Calm.refl _ | exact setField_calm σ _ _ _)
       | (unfold Act.createMutable Act.badArgs; split <;> first | exact Calm.refl _ | exact setBinding_calm σ _ _ _)
       | (unfold Act.createImmutable Act.badArgs; split <;> first | exact Calm.refl _ | exact setBinding_calm σ _ _ _)
       | (unfold Act.setBoundValue Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setBinding_calm σ _ _ _))
       | (unfold Act.recordInitialized Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact .refl σ))
       | (unfold Act.removeBinding Act.badArgs; split <;> first | exact Calm.refl _ | exact removeBinding_calm σ _ _)
       | (unfold Act.createIndirect Act.badArgs; split <;> first | exact Calm.refl _ | exact setBinding_calm σ _ _ _)
       | (unfold Act.pushContext Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact setField_calm _ _ _ _ | exact .refl σ))
       | (unfold Act.restoreContext Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact forgetDepth_calm))
       | (unfold Act.removeContext Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact forgetDepth_calm))
       | (unfold Act.suspend Act.badArgs; split <;> first | exact Calm.refl _ | exact .refl σ)
       | (unfold Act.initializeContext Act.badArgs; split <;> first | exact Calm.refl _ | exact .refl σ)
       | (unfold Act.resumeTopContext; split <;> first | exact Calm.refl _ | exact .refl σ)
       | (unfold Act.discardResources Act.badArgs; split <;> first | exact Calm.refl _ | exact .refl σ | exact (setField_calm _ _ _ _).trans (setField_calm _ _ _ _))
       | (unfold Act.zeroBytes Act.badArgs; split <;> first | exact Calm.refl _ | exact setElems_calm σ _ _)
       | (unfold Act.storeBytes Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact setElemsFrom_calm _ _ _ σ))
       | (unfold Act.addSynchronization Act.badArgs; split <;> first | exact Calm.refl _ | (split <;> first | exact Calm.refl _ | exact (setField_calm _ _ _ _).trans (push_calm _ _ _)))
       | exact Calm.refl _)

end EcmaEngine.Invariants
