import Ecma.Machine.Addresses.Tables
import EcmaEngine.Define

/-!
# What makes the intrinsic objects of a realm writes to nothing else (§9.3.2)

`Realm.createIntrinsics` stands for the steps that set the fields of a realm's [[Intrinsics]] and the properties of each intrinsic object. All of it goes to the Record and to objects that are new, so
nothing of an object changes that was there before, whatever else is made for a value.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest Notation

variable {M : Model} {H : HostOps M} {P : Machine.Program} {b σ σ₁ σ₂ σ' : M.Store} {E : Env M} {α β : Type}

/-- Whatever comes of it, the store is a later one than `b`. -/
def Ends (P : Machine.Program) (b : M.Store) : Res M α → Prop
  | .ok _ σ | .fail _ σ => Stays P b σ

theorem Ends.bind {k : α → M.Store → Res M β} {r : Res M α} (h : Ends P b r) (hk : ∀ a σ', Stays P b σ' → Ends P b (k a σ')) : Ends P b (Realm.bind k r) := by
  cases r with
  | fail _ _ => exact h
  | ok a σ₁ => exact hk a σ₁ h

theorem Ends.adds {r : Res M α} (hs : Stays P b σ) (h : Adds σ r) : Ends P b r := by
  cases r with
  | ok _ _ | fail _ _ => exact hs.trans (.of_grows h)

/-- An address where no object was when it began. -/
def IsNew (b : M.Store) (o : Ref) : Prop := M.kind b o ≠ some n%"Object"

theorem setFields_later {r : Ref} (hr : IsNew b r) : ∀ {fs : List (Name × Value M)} {σ : M.Store}, Stays P b σ → Stays P b (M.setFields σ r fs) := by
  intro fs σ h
  rw [M.laws.setFields_eq]
  induction fs generalizing σ with
  | nil => exact h
  | cons p ps ih => exact ih (setField_elsewhere h hr)

theorem setProps_later {r : Ref} (hr : IsNew b r) : ∀ {ps : List (Key M.toSorts × Property M.toSorts)} {σ : M.Store}, Stays P b σ → Stays P b (M.setProps σ r ps) := by
  intro ps σ h
  rw [M.laws.setProps_eq]
  induction ps generalizing σ with
  | nil => exact h
  | cons p ps ih => exact ih (setProp_elsewhere h hr)

/-- A new object is where none was. -/
theorem createObject_later {fs : List (Name × Value M)} {y : Ref × M.Store} (h : Prim.createObject fs σ = y) (hs : Stays P b σ) : Stays P b y.2 ∧ IsNew b y.1 := by
  have hn := createObject_keeps h
  exact ⟨hs.trans (.of_grows hn.keeps), not_object_of_new hs (congrArg Contents.kind hn.new)⟩

theorem newFunction_later {realm : Ref} {proto : Value M} {x : Bool} {f : FunctionObject} {y : Ref × M.Store} (h : Realm.newFunction E realm proto x f σ = y) (hs : Stays P b σ) : Stays P b y.2 ∧ IsNew b y.1 := by
  unfold Realm.newFunction at h
  subst h
  split
  next o σ₁ hc =>
  obtain ⟨h₁, h₂⟩ := createObject_later hc hs
  exact ⟨setProps_later h₂ h₁, h₂⟩

theorem newIntrinsic_later {realm : Ref} {i : Intrinsic} {y : Ref × M.Store} (h : Realm.newIntrinsic E realm i σ = y) (hs : Stays P b σ) : Stays P b y.2 ∧ IsNew b y.1 := by
  unfold Realm.newIntrinsic at h
  split at h
  · exact createObject_later h hs
  · exact newFunction_later h hs
  · exact createObject_later h hs

/-- What the entries are under their names: new objects. -/
def AreNew (b : M.Store) (made : List (Name × Value M)) : Prop := ∀ p ∈ made, ∀ o, p.2 = .obj o → IsNew b o

theorem createObjects_later {realm : Ref} : ∀ (is : List Intrinsic) (made : List (Name × Value M)) (σ : M.Store), AreNew b made → Stays P b σ →
    AreNew b (Realm.createObjects E realm is made σ).1 ∧ Stays P b (Realm.createObjects E realm is made σ).2
  | [], made, σ, hm, hs => ⟨fun p hp => hm p (List.mem_reverse.1 hp), hs⟩
  | i :: is, made, σ, hm, hs => by
    unfold Realm.createObjects
    split
    next o σ₁ h =>
    obtain ⟨h₁, h₂⟩ := newIntrinsic_later h hs
    refine createObjects_later is _ _ (fun p hp o' e => ?_) h₁
    rcases List.mem_cons.1 hp with rfl | hp
    · cases e; exact h₂
    · exact hm p hp o' e

section
variable {K : Realm.Making M}

theorem reference_ends {x : Name} (hs : Stays P b σ) : Ends P b (Realm.reference K x σ) := by unfold Realm.reference; split <;> exact hs

theorem readLiteral_ends {v : Except Fault (Value M)} (hs : Stays P b σ) : Ends P b (readLiteral v σ) := by unfold readLiteral; split <;> exact hs

theorem tableLiteral_ends {l : Lit} (hs : Stays P b σ) : Ends P b (Realm.tableLiteral K l σ) := by
  unfold Realm.tableLiteral; split <;> first | exact reference_ends hs | exact readLiteral_ends hs

theorem tableValue_ends {v : PropValue} (hs : Stays P b σ) : Ends P b (Realm.tableValue K v σ) := by
  unfold Realm.tableValue
  split
  · exact tableLiteral_ends hs
  · split
    · split
      next h => exact (newFunction_later h hs).1
    · exact hs
  · exact hs

theorem accessorValue_ends {v : Option PropValue} (hs : Stays P b σ) : Ends P b (Realm.accessorValue K v σ) := by
  unfold Realm.accessorValue; split
  · exact tableValue_ends hs
  · exact hs

theorem property_ends {k : PropKey} {p : Property M.toSorts} (hs : Stays P b σ) : Ends P b (Realm.property K k p σ) := by unfold Realm.property; split <;> exact hs

theorem language_ends {r : Res M (Value M)} (h : Ends P b r) : Ends P b (Realm.language r) := h.bind fun v σ' hs => by
  split <;> exact hs

theorem tableProperty_ends (hs : Stays P b σ) : ∀ p : PropertyDef, Ends P b (Realm.tableProperty K σ p)
  | .data _ _ _ _ _ => (language_ends (tableValue_ends hs)).bind fun _ _ h => property_ends h
  | .accessor _ _ _ _ _ => (language_ends (accessorValue_ends hs)).bind fun _ _ h => (language_ends (accessorValue_ends h)).bind fun _ _ h => property_ends h
  | .only .. => hs

theorem tableProperties_ends : ∀ (ps : List PropertyDef) (made : List (Key M.toSorts × Property M.toSorts)) (σ : M.Store), Stays P b σ → Ends P b (Realm.tableProperties K ps made σ)
  | [], made, σ, hs => hs
  | p :: ps, made, σ, hs => by
    unfold Realm.tableProperties
    split
    · exact (tableProperty_ends hs _).bind fun _ _ h => tableProperties_ends ps _ _ h
    · exact tableProperties_ends ps made σ hs

theorem makeRecord_ends {k : Name} {fs : List Name} {r : Res M (List (Value M))} (h : Ends P b r) : Ends P b (makeRecord k fs r) := by
  cases r with
  | fail _ _ => exact h
  | ok vs σ₁ => exact .adds (σ := σ₁) h (makeRecord_adds (k := k) (fs := fs) (r := .ok vs σ₁) (Grows.refl σ₁))

mutual
theorem slotValue_ends (ha : Answers M) : ∀ (v : SlotValue) (σ : M.Store), Stays P b σ → Ends P b (Realm.slotValue K v σ)
  | .lit l, σ, hs => by unfold Realm.slotValue; exact tableLiteral_ends hs
  | .list vs, σ, hs => by unfold Realm.slotValue; exact (slotValues_ends ha vs σ hs).bind fun _ _ h => .adds h newList_adds
  | .record fs vs, σ, hs => by unfold Realm.slotValue; exact makeRecord_ends (slotValues_ends ha vs σ hs)
  | .newSymbol d, σ, hs => by unfold Realm.slotValue; exact .adds hs (run_adds ha .newSymbol K.env [.str (M.strLit d)] : Adds σ (Prim.newSymbol K.env [.str (M.strLit d)] σ))
  | .implementation name, σ, hs => by
    unfold Realm.slotValue
    split
    · next h => exact hs.trans (.of_grows (ha _ _ _ _ _ h))
    · exact makeRecord_ends hs
theorem slotValues_ends (ha : Answers M) : ∀ (vs : List SlotValue) (σ : M.Store), Stays P b σ → Ends P b (Realm.slotValues K vs σ)
  | [], σ, hs => by unfold Realm.slotValues; exact hs
  | v :: vs, σ, hs => by
    unfold Realm.slotValues
    exact (slotValue_ends ha v σ hs).bind fun _ σ' h => (slotValues_ends ha vs σ' h).bind fun _ σ'' h => h
end

theorem tableSlots_ends (ha : Answers M) : ∀ (ss : List (Name × SlotValue)) (made : List (Name × Value M)) (σ : M.Store), Stays P b σ → Ends P b (Realm.tableSlots K ss made σ)
  | [], made, σ, hs => hs
  | (f, v) :: rest, made, σ, hs => by unfold Realm.tableSlots; exact (slotValue_ends ha v σ hs).bind fun _ σ' h => tableSlots_ends ha rest _ σ' h

theorem fill_ends (ha : Answers M) {i : Intrinsic} {o : Ref} (ho : IsNew b o) (hs : Stays P b σ) : Ends P b (Realm.fill K i o σ) := by
  unfold Realm.fill
  refine .bind (.bind ?_ fun _ σ' h => tableSlots_ends ha _ _ σ' h) fun _ σ' h => (tableProperties_ends _ _ σ' h).bind fun _ σ'' h => setProps_later ho (setFields_later ho h)
  unfold Realm.prototypeSlot
  split
  · exact hs
  · exact (reference_ends hs).bind fun _ σ' h => h

theorem fillAll_ends (ha : Answers M) (hk : ∀ x o, K.objects.find? x = some (.obj o) → IsNew b o) : ∀ (is : List Intrinsic) (σ : M.Store), Stays P b σ → Ends P b (Realm.fillAll K is σ)
  | [], σ, hs => hs
  | i :: is, σ, hs => by
    unfold Realm.fillAll
    split
    · next h => exact (fill_ends ha (hk _ _ h) hs).bind fun _ σ' h => fillAll_ends ha hk is σ' h
    · exact hs
end

/-- It changes nothing of an object that was there. -/
theorem createIntrinsics_ends (ha : Answers M) {realm is : Ref} (hi : IsNew b is) (hs : Stays P b σ) : Ends P b (Realm.createIntrinsics E realm is σ) := by
  unfold Realm.createIntrinsics
  split
  next made σ₁ h =>
  obtain ⟨h₁, h₂⟩ : AreNew b made ∧ Stays P b σ₁ := by
    have := createObjects_later (E := E) (realm := realm) E.prog.intrinsics [] σ (b := b) nofun hs
    rw [h] at this; exact this
  refine fillAll_ends ha (fun x o hf => ?_) E.prog.intrinsics _ (setFields_later hi h₂)
  have := Addresses.find_entries (Q := fun v : Value M => ∀ o, v = .obj o → IsNew b o) (es := made) h₁ hf
  exact this o rfl

section
variable {a : AlgId} {L₀ L : Locals M} {σ₀ : M.Store} {pc n : Nat}

/-- The step that makes the intrinsic objects. -/
theorem FineFor.creates {full : Prop} {p : StepPath} {args : List Exp} {v : Value M} (ha : Answers M) (hf : Machine.fetch P a pc = some ⟨p, .act .createIntrinsics args⟩)
    (hargs : ∀ E : Env M, evalArgs E L args σ = .ok [v] σ) (hi : Stays P b σ → ∀ realm is, v = .record realm → M.field σ realm n%"Intrinsics" = .record is → IsNew b is)
    (next : ∀ σ', Stays P b σ' → FineFor P H (specs P) a full L₀ σ₀ n b (pc + 1) L σ') : FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  have ends {E : Env M} {cx : List Ref} (hl : Stays P b σ) : (∀ σ' cx', Act.run .createIntrinsics E [v] σ cx = .ok σ' cx' → Stays P b σ') ∧
      ∀ w σ', Act.run .createIntrinsics E [v] σ cx = .fail (.limit w) σ' → Stays P b σ' := by
    show (∀ σ' cx', Act.createIntrinsics E [v] σ cx = .ok σ' cx' → Stays P b σ') ∧ ∀ w σ', Act.createIntrinsics E [v] σ cx = .fail (.limit w) σ' → Stays P b σ'
    unfold Act.createIntrinsics
    split
    · next realm heq =>
      injection heq with heq _
      split
      · next is hr =>
        have := createIntrinsics_ends (E := E) (realm := realm) ha (hi hl realm is heq hr) hl
        revert this
        cases Realm.createIntrinsics E realm is σ with
        | ok _ _ => intro h; exact ⟨fun _ _ e => by cases e; exact h, nofun⟩
        | fail _ _ => intro h; exact ⟨nofun, fun _ _ e => by cases e; exact h⟩
      · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩
  refine FineFor.less (fun h₀ hl p' i' hf' => ?_)
  rw [hf] at hf'; cases hf'
  refine ⟨⟨fun _ => ⟨nofun, ?_, ?_⟩, nofun, nofun⟩, ?_⟩
  · rintro args E r g vs q ws σ₁ σ₂ e; cases e
  · rintro args E vs σ₁ cx w σ' e hE he hr'
    cases e
    rw [hargs E] at he; cases he
    exact (ends hl).2 _ _ hr'
  · intro b' pc' L' σ' hafter
    cases hafter with
    | own ho =>
      obtain ⟨E, hE, vs, σ₁, cx, cx', he, hr', rfl, rfl⟩ := ho
      rw [hargs E] at he; cases he
      have := (ends hl).1 _ _ hr'
      exact ⟨fun _ => this, fun _ => next σ' this⟩
    | call hi' _ _ _ _ _ _ => cases hi'
    | part hi' _ _ _ _ _ => cases hi'
    | wait hi' _ => rcases hi' with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

end

section
variable (s : Setting M P H)
include s

/-- CreateIntrinsics (§9.3.2). -/
theorem createIntrinsics_sees : PassesOn P H (specs (M := M) P) n%"CreateIntrinsics" ∧ ReturnsWell P H (specs (M := M) P) n%"CreateIntrinsics" := by
  refine s.both (by decide) rfl (by decide) fun ws σ₀ hlen _ n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"CreateIntrinsics") (by decide)
  have done {n : Nat} {b σ : M.Store} {L : Locals M} : FineFor P H (specs P) n%"CreateIntrinsics" True (initialLocals [v] 2) σ₀ n b 3 L σ :=
    .gives (at_ 3) rfl fun _ _ _ _ _ _ => s.post (a := n%"CreateIntrinsics") (by decide) rfl rfl trivial
  refine .put s.answers (at_ 0) fun E w x σ₁ hE he hl₁ => ?_
  have hl₁ : Stays P σ₀ σ₁ := hl₁
  -- a new Record
  have hw : (v = .record x ∨ v = .obj x) ∧ ∃ is, w = .record is ∧ IsRecord σ₁ is := by
    rcases he with he | ⟨he, _⟩ <;>
      (obtain ⟨y, σ₂, ws, h₁, h₂, h₃⟩ := evalAll_cons_ok he
       obtain ⟨z, σ₃, ws', h₄, h₅, rfl⟩ := evalAll_cons_ok h₂
       obtain ⟨rfl, rfl⟩ := eval_var_ok h₁
       obtain ⟨rfl, rfl⟩ := evalAll_nil_ok h₅
       obtain ⟨vs, σ₄, h₆, h₇⟩ := eval_prim_ok h₄
       obtain ⟨ws'', h₈, rfl⟩ := evalArgs_lit_ok (v := .enum n%"Record") (fun _ => rfl) h₆
       obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok h₈
       injection h₃ with h₃ h₉
       injection h₉ with h₉ _
       subst h₉)
    · exact ⟨.inl h₃.symm, newRecord_gives (E := E) (by decide) h₇⟩
    · exact ⟨.inr h₃.symm, newRecord_gives (E := E) (by decide) h₇⟩
  obtain ⟨hv, is, rfl, hrec⟩ := hw
  have hs : Stays P σ₀ (M.setField σ₁ x n%"Intrinsics" (.record is)) := hl₁.trans (setField_stays (by decide))
  refine ⟨fun _ => hs, .creates s.answers (at_ 1) (v := v) (fun E => rfl) (fun _ realm is' e hr => ?_) fun σ₂ _ => ?_⟩
  · -- the field is the Record that was made for it
    obtain rfl : realm = x := by rcases hv with hv | hv <;> rw [hv] at e <;> cases e; rfl
    by_cases hk : M.kind σ₁ realm = none
    · have := field_nowhere (f := n%"Intrinsics") ((congrArg Contents.kind ((M.laws.written_nowhere σ₁ realm hk).1 n%"Intrinsics" (.record is) realm)).trans hk)
      rw [this] at hr; cases hr
    · rw [M.laws.fields_eq, show M.fields _ realm = _ from congrArg Contents.fields ((M.laws.setField_eq σ₁ realm _ (.record is) hk realm).trans (ite_eq_left rfl)), find?_setIn, ite_eq_left rfl] at hr
      cases hr
      exact fun ho => hrec.2 ((hl₁.kind is (by rw [ho]; exact nofun)).trans ho)
  · exact s.call (at_ 2) (fun g e => by cases e; rfl) fun _ _ _ _ => done

end

end EcmaEngine.Invariants
