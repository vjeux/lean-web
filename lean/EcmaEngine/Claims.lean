import EcmaEngine.Everywhere
import EcmaEngine.Moves
import EcmaEngine.Written

/-!
# Descriptions that one activation has alone (§6.2.6)

ArraySetLength (§10.4.2.4) makes a copy of the descriptor that it gets, and then asks its [[Value]] for a number, which can run a program. Afterwards it defines the property with the copy, and nobody
else has written to it. So it is with ToPropertyDescriptor and OrdinaryGetOwnProperty: each writes the fields of a Property Descriptor that it has made itself. And CompletePropertyDescriptor only adds
fields that are not there.

`Alone` says it of a configuration: each of these Records is in one activation only, whether that runs, waits or is in a suspended execution context. Every step keeps that, and leaves what the other
activations have alone as it is (`Alone.step`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Notation EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ₁ σ₂ σ' : M.Store}

/-! ## What stays of a description -/

/-- What the Record at `r` says stays so: what it has for [[Writable]], [[Enumerable]] and [[Configurable]] is the same, and a [[Get]] or [[Set]] that is there is still there. Internal methods are
called so, too, and get another algorithm. -/
structure Holds (r : Ref) (σ σ' : M.Store) : Prop where
  same : ∀ f ∈ [n%"Writable", n%"Enumerable", n%"Configurable"], M.field σ r f ≠ .absent → M.field σ' r f = M.field σ r f
  there : ∀ f ∈ [n%"Get", n%"Set"], M.field σ r f ≠ .absent → M.field σ' r f ≠ .absent

theorem Holds.refl (r : Ref) (σ : M.Store) : Holds r σ σ := ⟨fun _ _ _ => rfl, fun _ _ h => h⟩

theorem Holds.trans {r : Ref} (h : Holds r σ σ₁) (h' : Holds r σ₁ σ₂) : Holds r σ σ₂ where
  same f hf hn := (h'.same f hf (by rw [h.same f hf hn]; exact hn)).trans (h.same f hf hn)
  there f hf hn := h'.there f hf (h.there f hf hn)

theorem Holds.of_contents {r : Ref} (h : ∀ f, M.field σ' r f = M.field σ r f) : Holds r σ σ' := ⟨fun f _ _ => h f, fun f _ hn => by rw [h f]; exact hn⟩

theorem Holds.of_keeps {r : Ref} (h : Keeps σ σ') (ht : There σ r) : Holds r σ σ' := .of_contents fun f => Properties.kept_field h ht f

/-- Nothing that is there stops being there. -/
def Spares (σ σ' : M.Store) : Prop := (∀ r, There σ r → There σ' r) ∧ ∀ r, There σ r → Holds r σ σ'

/-- What may be written to a field so that this is so wherever it is: any value, but to a field of a descriptor. There, only an algorithm, to [[Get]] and [[Set]]. -/
def Spared (f : Name) (v : Value M) : Prop := isDescribing f = false ∨ (f = n%"Get" ∨ f = n%"Set") ∧ v ≠ .absent

theorem there_field {r s : Ref} {f : Name} {v : Value M} (h : There σ s) : There (M.setField σ r f v) s := by
  by_cases hk : M.kind σ r = none
  · intro hn; exact h (((M.laws.written_nowhere σ r hk).1 f v s).symm.trans hn)
  · intro hn
    rw [M.laws.setField_eq σ r f v hk s] at hn
    split at hn
    · have := congrArg Contents.kind hn
      exact hk this
    · exact h hn

/-- A field after a write. -/
theorem field_set {r s : Ref} {f g : Name} {v : Value M} : M.field (M.setField σ r f v) s g = if s = r ∧ g = f ∧ M.kind σ r ≠ none then v else M.field σ s g := by
  by_cases hk : M.kind σ r = none
  · rw [ite_eq_right fun h => h.2.2 hk, M.laws.fields_eq, M.laws.fields_eq]
    exact congrArg (fun c : Contents M.toSorts => (find? g c.fields).getD .absent) ((M.laws.written_nowhere σ r hk).1 f v s)
  · rw [M.laws.fields_eq, show M.fields _ s = _ from congrArg Contents.fields (M.laws.setField_eq σ r f v hk s)]
    by_cases e : s = r
    · subst e
      rw [ite_eq_left rfl]
      show (find? g (setIn f v (M.fields σ s))).getD .absent = _
      rw [find?_setIn]
      by_cases e : g = f
      · rw [ite_eq_left e, ite_eq_left ⟨rfl, e, hk⟩]
      · rw [ite_eq_right e, ite_eq_right fun h => e h.2.1]; exact (M.laws.fields_eq σ s g).symm
    · rw [ite_eq_right e, ite_eq_right fun h => e h.1]; exact (M.laws.fields_eq σ s g).symm

theorem spares_rest {r : Ref} {c : Contents M.toSorts} (h : M.kind σ r = none → M.Same σ σ') (h' : M.kind σ r ≠ none → M.Changed σ σ' r c) (hk : c.kind = M.kind σ r) (hf : c.fields = M.fields σ r) :
    Spares σ σ' := by
  have same (s : Ref) : (M.contents σ' s).kind = (M.contents σ s).kind ∧ (M.contents σ' s).fields = (M.contents σ s).fields := by
    by_cases hn : M.kind σ r = none
    · rw [h hn s]; exact ⟨rfl, rfl⟩
    · rw [h' hn s]; split
      · next e => subst e; exact ⟨hk, hf⟩
      · exact ⟨rfl, rfl⟩
  refine ⟨fun s hs hn => hs ?_, fun s _ => .of_contents fun f => ?_⟩
  · exact M.laws.contents_none σ s ((same s).1.symm.trans (congrArg Contents.kind hn))
  · rw [M.laws.fields_eq, M.laws.fields_eq, show M.fields σ' s = M.fields σ s from (same s).2]

theorem spares_written : Written (Spares (M := M)) Spared True where
  refl σ := ⟨fun _ h => h, fun r _ => .refl r σ⟩
  trans h h' := ⟨fun r hr => h'.1 r (h.1 r hr), fun r hr => (h.2 r hr).trans (h'.2 r (h.1 r hr))⟩
  grows h := ⟨fun r hr hn => hr ((h.keeps r hr).symm.trans hn), fun r hr => .of_keeps h.keeps hr⟩
  field σ r f v h := by
    refine ⟨fun s hs => there_field hs, fun s hs => ⟨fun g hg hn => ?_, fun g hg hn => ?_⟩⟩
    · rw [field_set]
      refine ite_eq_right fun ⟨_, e, _⟩ => ?_
      subst e
      rcases h with h | ⟨rfl | rfl, _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> cases h
      · exact absurd hg (by decide)
      · exact absurd hg (by decide)
    · rw [field_set]
      split
      · next e =>
        obtain ⟨_, rfl, _⟩ := e
        rcases h with h | ⟨_, h⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> cases h
        · exact h
      · exact hn
  elems σ r vs := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.1 vs) (M.laws.setElems_eq σ r vs) rfl rfl
  elem σ r i v := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.1 i v) (M.laws.setElem_eq σ r i v) rfl rfl
  push σ r v := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.1 v) (M.laws.push_eq σ r v) rfl rfl
  first σ r := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.1) (M.laws.removeFirst_eq σ r) rfl rfl
  prop _ σ r k p := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.1 k p) (M.laws.setProp_eq σ r k p) rfl rfl
  noProp _ σ r k := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.1 k) (M.laws.removeProp_eq σ r k) rfl rfl
  binding σ r n b := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.1 n b) (M.laws.setBinding_eq σ r n b) rfl rfl
  noBinding σ r n := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.2.1 n) (M.laws.removeBinding_eq σ r n) rfl rfl
  own f h _ := .inl ((show ∀ f ∈ ownFields, isDescribing f = false by decide) f h)
  evaluation n _ := .inl (by unfold isDescribing; repeat rw [evaluationOf_beq n (by decide)]
                             rfl)

theorem suspended_spares {r : Ref} {fs : List (Frame M.toSorts)} : Spares σ (M.setSuspended σ r fs) :=
  spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.2.2 fs) (M.laws.setSuspended_eq σ r fs) rfl rfl

/-! ## Whose a description is -/

theorem claimVar_zero (a : AlgId) : claimVar a 0 = none := by
  have at_ : ∀ {ps : List (AlgId × Nat × Nat)}, (ps.all fun p => Nat.blt 0 p.2.1) = true → (match find? a ps with | some (start, x) => if Nat.ble start 0 then some x else none | none => none) = none := by
    intro ps h
    split
    · next start x hx => have := List.all_eq_true.1 h _ (Lines.find?_mem hx); exact ite_eq_right fun e => absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt (Nat.le_of_ble_eq_true this))
    · rfl
  exact at_ (ps := claimants) (by decide)

/-- The Record in a value, or the object: a write goes to both. -/
def recordIn : Value M → Option Ref
  | .record r | .obj r => some r
  | _ => none

/-- The Record that an activation has alone. -/
def claimOf (a : AlgId) (pc : Nat) (L : Locals M) : Option Ref := match claimVar a pc with
  | some x => recordIn (local? L x)
  | none => none

/-- How often an activation has it: once or not at all. -/
def one (r : Ref) : Frame M.toSorts → Nat
  | .alg a pc L _ => if claimOf (M := M) a pc L = some r then 1 else 0
  | .resumed _ _ => 0

/-- How many activations have it. -/
def many (r : Ref) : List (Frame M.toSorts) → Nat
  | [] => 0
  | f :: fs => one r f + many r fs

theorem one_le (r : Ref) : ∀ f : Frame M.toSorts, one r f ≤ 1
  | .alg a pc L _ => by show (if claimOf a pc L = some r then 1 else 0) ≤ 1; split <;> omega
  | .resumed _ _ => Nat.zero_le _

theorem one_zero (r : Ref) {a : AlgId} {L : Locals M} {d : Nat} : one r (.alg a 0 L d : Frame M.toSorts) = 0 := by
  show (if claimOf a 0 L = some r then 1 else 0) = 0
  rw [show claimOf a 0 L = none from by unfold claimOf; rw [claimVar_zero]]; rfl

theorem many_append (r : Ref) : ∀ (fs gs : List (Frame M.toSorts)), many r (fs ++ gs) = many r fs + many r gs
  | [], _ => (Nat.zero_add _).symm
  | f :: fs, gs => by simp only [List.cons_append, many, many_append r fs gs]; omega

/-- CompletePropertyDescriptor is about to write a field of the descriptor. -/
def IsToWrite (P : Machine.Program) (a : AlgId) (pc : Nat) : Prop :=
  a = n%"CompletePropertyDescriptor" ∧ ∃ p r f e, Machine.fetch P a pc = some ⟨p, .setField r f e⟩ ∧ isDescribing f = true

/-- An activation that waits there for a value of the local `d`: that is none that has a description which is its own, and it is not about to write one. -/
def Takes (P : Machine.Program) (a : AlgId) (pc d : Nat) : Prop := claimVar a pc ≠ some d ∧ ¬IsToWrite P a pc

/-- So it is for the activation that a value comes to. -/
def takesWell (P : Machine.Program) : List (Frame M.toSorts) → (dst : Nat) → Prop
  | [], _ => True
  | .alg a pc _ _ :: _, d => Takes P a pc d
  | .resumed _ d :: fs, _ => takesWell P fs d

/-- And for every activation that waits. -/
def takeWell (P : Machine.Program) : List (Frame M.toSorts) → Prop
  | [] => True
  | .alg _ _ _ d :: fs => takesWell P fs d ∧ takeWell P fs
  | .resumed _ d :: fs => takesWell P fs d ∧ takeWell P fs

theorem claimOf_set {a : AlgId} {pc d : Nat} {L : Locals M} {v : Value M} (h : claimVar a pc ≠ some d) : claimOf (M := M) a pc (setLocal L d v) = claimOf a pc L := by
  unfold claimOf
  split
  · next x hx => rw [local?_apart v (by rintro rfl; exact h hx)]
  · rfl

theorem one_set {a : AlgId} {pc d dst : Nat} {L : Locals M} {v : Value M} {r : Ref} (h : claimVar a pc ≠ some d) : one r (.alg a pc (setLocal L d v) dst : Frame M.toSorts) = one r (.alg a pc L dst) := by
  show (if claimOf a pc (setLocal L d v) = some r then 1 else 0) = if claimOf a pc L = some r then 1 else 0
  rw [claimOf_set h]

/-- A value that comes to activations changes nothing of whose the descriptions are. -/
theorem deliver_many {r : Ref} {v : Value M} : ∀ {fs fs' : List (Frame M.toSorts)} {d : Nat}, takesWell P fs d → Machine.deliver fs d v = some fs' → many r fs' ≤ many r fs
  | [], _, _, _, h => by cases h
  | .alg a pc L dst :: fs, _, d, ht, h => by cases h; simp only [many]; rw [one_set ht.1]; exact Nat.le_refl _
  | .resumed _ _ :: fs, _, _, ht, h => by have := deliver_many (r := r) (fs := fs) ht h; simp only [many]; omega

theorem deliver_well {v : Value M} : ∀ {fs fs' : List (Frame M.toSorts)} {d : Nat}, takeWell P fs → Machine.deliver fs d v = some fs' → takeWell P fs'
  | [], _, _, _, h => by cases h
  | .alg a pc L dst :: fs, _, d, ht, h => by cases h; exact ht
  | .resumed _ _ :: fs, _, _, ht, h => deliver_well (fs := fs) ht.2 h

/-- The innermost activation that gets one is not about to write. -/
theorem deliver_rests {v : Value M} {a : AlgId} {pc dst : Nat} {L : Locals M} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)} {d : Nat}, takesWell P fs d →
    Machine.deliver fs d v = some (.alg a pc L dst :: gs) → ¬IsToWrite P a pc
  | [], _, _, h => by cases h
  | .alg _ _ _ _ :: fs, d, ht, h => by cases h; exact ht.2
  | .resumed _ d' :: fs, _, ht, h => deliver_rests (fs := fs) (d := d') ht h

theorem takesWell_append {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} (hg : takesWell P gs d) : ∀ {fs : List (Frame M.toSorts)} {d' : Nat}, takesWell P fs d' → takesWell P (fs ++ .resumed c d :: gs) d'
  | [], _, _ => hg
  | .alg .. :: _, _, h => h
  | .resumed .. :: fs, _, h => takesWell_append hg (fs := fs) h

theorem takeWell_append {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} (hg : takesWell P gs d) (hg' : takeWell P gs) : ∀ {fs : List (Frame M.toSorts)}, takeWell P fs → takeWell P (fs ++ .resumed c d :: gs)
  | [], _ => ⟨hg, hg'⟩
  | .alg .. :: fs, h => ⟨takesWell_append hg h.1, takeWell_append hg hg' (fs := fs) h.2⟩
  | .resumed .. :: fs, h => ⟨takesWell_append hg h.1, takeWell_append hg hg' (fs := fs) h.2⟩

/-- The activations above a mark, and those below it. -/
theorem split_parts {r : Ref} {d' : Nat} {below : List (Frame M.toSorts)} : ∀ {fs acc above : List (Frame M.toSorts)}, Machine.split fs acc = some (above, r, d', below) →
    ∃ own, above = acc.reverse ++ own ∧ fs = own ++ .resumed r d' :: below
  | [], _, _, h => by cases h
  | .alg a pc L d :: fs, acc, _, h => by
    obtain ⟨own, e₁, e₂⟩ := split_parts (fs := fs) h
    exact ⟨.alg a pc L d :: own, by rw [e₁, List.reverse_cons, List.append_assoc]; rfl, by rw [e₂]; rfl⟩
  | .resumed _ _ :: _, _, _, h => by cases h; exact ⟨[], by simp, rfl⟩

theorem takesWell_front {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)} {d' : Nat}, takesWell P (fs ++ .resumed c d :: gs) d' → takesWell P fs d'
  | [], _, _ => trivial
  | .alg .. :: _, _, h => h
  | .resumed .. :: fs, _, h => takesWell_front (fs := fs) h

theorem takeWell_parts {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)}, takeWell P (fs ++ .resumed c d :: gs) → takeWell P fs ∧ takesWell P gs d ∧ takeWell P gs
  | [], h => ⟨trivial, h⟩
  | .alg .. :: fs, h => ⟨⟨takesWell_front h.1, (takeWell_parts (fs := fs) h.2).1⟩, (takeWell_parts (fs := fs) h.2).2⟩
  | .resumed .. :: fs, h => ⟨⟨takesWell_front h.1, (takeWell_parts (fs := fs) h.2).1⟩, (takeWell_parts (fs := fs) h.2).2⟩

/-- An error at a limit goes to some of the activations that are there. -/
theorem thrower_well {r : Ref} {d : Nat} : ∀ {fs fs' : List (Frame M.toSorts)}, takeWell P fs → Machine.thrower P fs = some (fs', d) → many r fs' ≤ many r fs ∧ takesWell P fs' d ∧ takeWell P fs'
  | [], _, _, h => by cases h
  | .resumed _ _ :: _, _, _, h => by cases h
  | .alg _ _ _ _ :: fs, _, ht, h => by
    unfold Machine.thrower at h
    split at h
    · split at h
      · cases h; exact ⟨Nat.le_add_left _ _, ht.1, ht.2⟩
      · obtain ⟨h₁, h₂⟩ := thrower_well (r := r) ht.2 h; exact ⟨Nat.le_trans h₁ (Nat.le_add_left _ _), h₂⟩
      · cases h
    · cases h

/-! ## The check of the code -/

/-- A name that is none of a description's fields, or one of the two that internal methods have as well, and the intrinsic object %Set%. -/
def isSpared (f : Name) : Bool := !isDescribing f || Nat.beq f n%"Get" || Nat.beq f n%"Set"

/-- What is asked of the tables of a program: what they give to those is an algorithm or an object, and no slot of an intrinsic object has such a name. -/
def tablesSpare (P : Machine.Program) : Bool := (P.intrinsics.all fun i => isSpared i.id && i.slots.all fun s => !isDescribing s.1) && Everywhere.all (fun ms => ms.all fun m => isSpared m.1) P.objects

/-- A program as the check asks for it. -/
structure Minds (P : Machine.Program) : Prop where
  spares : ∀ {a pc p i}, Machine.fetch P a pc = some ⟨p, i⟩ → sparesAt a pc i = true
  claims : ∀ {a pc p i}, Machine.fetch P a pc = some ⟨p, i⟩ → claimsAt a pc i = true
  begins : ∀ a, ¬IsToWrite P a 0
  completes : ∀ {a pc p i}, Machine.fetch P a pc = some ⟨p, i⟩ → ∀ pc' ∈ nexts pc i, ∀ p' r f e, a = n%"CompletePropertyDescriptor" → Machine.fetch P a pc' = some ⟨p', .setField r f e⟩ → isDescribing f = true →
    ∃ x skip, r = .var x ∧ i = .branch (.not (.hasField (.var x) f)) (skip + 1) ∧ pc' = pc + 1
  tables : tablesSpare P = true

/-- That is what the kernel finds of each algorithm. -/
theorem Minds.of (ids : ∀ g q, P.def? g = some (.proc q) → q.id = g) (h : ∀ g q, P.def? g = some (.proc q) → minds q = true) (ht : tablesSpare P = true) : Minds P := by
  have proc {a : AlgId} {pc : Nat} {l : Line} (hf : Machine.fetch P a pc = some l) : ∃ q, P.def? a = some (.proc q) := by
    unfold Machine.fetch at hf
    split at hf
    · next q hq => exact ⟨q, hq⟩
    · cases hf
  have parts {a : AlgId} {q : Proc} (hq : P.def? a = some (.proc q)) : everyLine (sparesAt a) 0 q.code.toList = true ∧ (find? a claimants = none ∨ everyLine (claimsAt a) 0 q.code.toList = true) ∧
      (a = n%"CompletePropertyDescriptor" → beginsWell q = true ∧ everyLine (completesAt q.code.toList) 0 q.code.toList = true) := by
    have hm := h a q hq
    unfold minds at hm
    rw [ids a q hq, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hm
    refine ⟨hm.1.1, hm.1.2, fun e => ?_⟩
    have := hm.2.resolve_left (by rw [e]; decide)
    rw [Bool.and_eq_true] at this; exact this
  refine ⟨fun hf => ?_, fun {a pc p i} hf => ?_, fun a ⟨ha, p, r, f, e, hf, hd⟩ => ?_, fun {a pc p i} hf pc' hp p' r f e ha hw hd => ?_, ht⟩
  · obtain ⟨q, hq⟩ := proc hf
    have := everyLine_at (n := 0) (parts hq).1 (fetch_line hq hf)
    rwa [Nat.zero_add] at this
  · obtain ⟨q, hq⟩ := proc hf
    rcases (parts hq).2.1 with hn | hc
    · exact List.all_eq_true.2 fun pc' _ => by rw [show claimVar a pc' = none from by unfold claimVar; rw [hn]]
    · have := everyLine_at (n := 0) hc (fetch_line hq hf)
      rwa [Nat.zero_add] at this
  · obtain ⟨q, hq⟩ := proc hf
    have hb := ((parts hq).2.2 ha).1
    have hl := fetch_line hq hf
    unfold beginsWell at hb
    cases hc : q.code.toList with
    | nil => rw [hc] at hl; cases hl
    | cons l ls => rw [hc] at hl hb; cases hl; simp only [hd] at hb; cases hb
  · obtain ⟨q, hq⟩ := proc hf
    have hc := everyLine_at (n := 0) ((parts hq).2.2 ha).2 (fetch_line hq hf)
    rw [Nat.zero_add] at hc
    have := List.all_eq_true.1 hc pc' hp
    rw [fetch_line hq hw] at this
    simp only [hd, Bool.not_true, Bool.false_or] at this
    split at this
    · next x y g skip =>
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
      obtain rfl := Nat.eq_of_beq_eq_true h₁
      obtain rfl := Nat.eq_of_beq_eq_true h₂
      exact ⟨_, _, rfl, rfl, Nat.eq_of_beq_eq_true h₃⟩
    · cases this

theorem spared_of {f : Name} {v : Value M} (h : isSpared f = true) (hv : v ≠ .absent) : Spared f v := by
  unfold isSpared at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', or_assoc] at h
  exact h.imp id fun h => ⟨h.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true, hv⟩

theorem Minds.tables_ok (hm : Minds P) : True ∧ TablesOk (M := M) Spared P := by
  have h := hm.tables
  unfold tablesSpare at h
  rw [Bool.and_eq_true] at h
  have at_ {i : Intrinsic} (hi : i ∈ P.intrinsics) : isSpared i.id = true ∧ ∀ s ∈ i.slots, isDescribing s.1 = false := by
    have := List.all_eq_true.1 h.1 i hi
    rw [Bool.and_eq_true] at this
    exact ⟨this.1, fun s hs => by simpa using List.all_eq_true.1 this.2 s hs⟩
  exact ⟨trivial, fun i hi o => spared_of (at_ hi).1 nofun, fun i hi s hs v => .inl ((at_ hi).2 s hs),
    fun kind ms hk m hm => spared_of (List.all_eq_true.1 (Lines.find?_all (p := fun ms => ms.all fun m => isSpared m.1) h.2 hk) m hm) nofun, fun v => .inl rfl⟩

/-! ## What is so of a configuration -/

/-- Each description that is an activation's alone is there, and in no other activation, be it one that waits or one of a suspended execution context. No value comes to the local that has it, and
CompletePropertyDescriptor is at a write only where the field is not there. -/
structure Alone (P : Machine.Program) (σ : M.Store) (fs : List (Frame M.toSorts)) : Prop where
  here : ∀ r, 0 < many r fs → There σ r
  asleep : ∀ s r, 0 < many r (M.suspended σ s) → There σ r
  once : ∀ s r, many r fs + many r (M.suspended σ s) ≤ 1
  apart : ∀ s t r, s ≠ t → many r (M.suspended σ s) + many r (M.suspended σ t) ≤ 1
  well : takeWell P fs
  wells : ∀ s, takeWell P (M.suspended σ s)
  starts : ∀ s {a pc L d below}, M.suspended σ s = .alg a pc L d :: below → ¬IsToWrite P a pc
  writes : ∀ {a pc L dst below}, fs = .alg a pc L dst :: below → a = n%"CompletePropertyDescriptor" → ∀ p r f e, Machine.fetch P a pc = some ⟨p, .setField r f e⟩ → isDescribing f = true →
    ∃ x, r = .var x ∧ ∀ s, recordIn (local? L x) = some s → M.field σ s f = .absent

/-- What a step leaves: the same again, and what the other activations have alone stays as it is. -/
structure LeavesAlone (P : Machine.Program) (σ σ' : M.Store) (fs fs' : List (Frame M.toSorts)) : Prop where
  alone : Alone P σ' fs'
  there : ∀ r, There σ r → There σ' r
  /-- A description that the innermost activation has not alone, if it is there, stays what it is. -/
  holds : ∀ r, There σ r → (∀ f below, fs = f :: below → one r f = 0) → Holds r σ σ'

/-- A host changes no activation that waits, and no description that is there. -/
structure HostSpares (H : HostOps M) : Prop where
  value : ∀ {a args k σ h v σ' h'}, H.op a args k σ h = .value v σ' h' → Calm σ σ' ∧ Spares σ σ'
  call : ∀ {a args k σ h b bs σ' h'}, H.op a args k σ h = .call b bs σ' h' → Calm σ σ' ∧ Spares σ σ'
  choice : ∀ {a args k σ h answer x v σ' h'}, H.op a args k σ h = .choose answer → answer x = some (v, σ', h') → Calm σ σ' ∧ Spares σ σ'

theorem Spares.of_grows (h : Grows σ σ') : Spares σ σ' := spares_written.grows h

theorem Spares.trans (h : Spares σ σ₁) (h' : Spares σ₁ σ₂) : Spares σ σ₂ := spares_written.trans h h'

section
variable {a : AlgId} {pc pc' dst : Nat} {L L' : Locals M} {fs fs' : List (Frame M.toSorts)} {p : StepPath} {i : Instr}

/-- Nothing is new but a Record that the innermost activation has made, and an execution context that has not begun. -/
theorem Alone.of (hm : Minds P) (h : Alone P σ fs) (there : ∀ r, There σ r → There σ' r) (new : ∀ r, many r fs' ≤ many r fs ∨ ¬There σ r ∧ There σ' r ∧ many r fs' ≤ 1)
    (waits : ∀ s, M.suspended σ' s = M.suspended σ s ∨ ∃ b L, M.suspended σ' s = [.alg b 0 L 0]) (well : takeWell P fs')
    (writes : ∀ {a pc L dst below}, fs' = .alg a pc L dst :: below → a = n%"CompletePropertyDescriptor" → ∀ p r f e, Machine.fetch P a pc = some ⟨p, .setField r f e⟩ → isDescribing f = true →
      ∃ x, r = .var x ∧ ∀ s, recordIn (local? L x) = some s → M.field σ' s f = .absent) : Alone P σ' fs' := by
  have none_ {b : AlgId} {L : Locals M} {r : Ref} : many r [(.alg b 0 L 0 : Frame M.toSorts)] = 0 := by simp only [many, one_zero]
  have gone (s r : Ref) (hr : ¬There σ r) : many r (M.suspended σ s) = 0 := Nat.eq_zero_of_not_pos fun hp => hr (h.asleep s r hp)
  refine ⟨fun r hr => ?_, fun s r hr => ?_, fun s r => ?_, fun s t r hst => ?_, well, fun s => ?_, fun {s a pc L d below} e => ?_, writes⟩
  · rcases new r with hn | ⟨_, hn, _⟩
    · exact there r (h.here r (Nat.lt_of_lt_of_le hr hn))
    · exact hn
  · rcases waits s with e | ⟨b, L, e⟩
    · rw [e] at hr; exact there r (h.asleep s r hr)
    · rw [e, none_] at hr; cases hr
  · have h₁ := h.once s r
    rcases waits s with e | ⟨b, L, e⟩ <;> rw [e]
    · rcases new r with hn | ⟨hr, _, hn⟩
      · omega
      · rw [gone s r hr]; omega
    · rw [none_]
      rcases new r with hn | ⟨hr, _, hn⟩ <;> omega
  · have h₁ := h.apart s t r hst
    rcases waits s with e | ⟨b, L, e⟩ <;> rcases waits t with e' | ⟨b', L', e'⟩ <;> rw [e, e'] <;> first | exact h₁ | (simp only [none_]; omega)
  · rcases waits s with e | ⟨b, L, e⟩ <;> rw [e]
    · exact h.wells s
    · exact ⟨trivial, trivial⟩
  · rcases waits s with e' | ⟨b, L', e'⟩ <;> rw [e'] at e
    · exact h.starts s e
    · cases e; exact hm.begins _

/-- The activations of a context that goes on are in front of the others now, and no more in the context. -/
theorem Alone.moved {q : Ref} {σ : M.Store} {fs fs' : List (Frame M.toSorts)} (h : Alone P σ fs) (there : ∀ r, There σ r → There σ' r) (new : ∀ r, many r fs' ≤ many r (M.suspended σ q) + many r fs)
    (waits : ∀ s, M.suspended σ' s = M.suspended σ s ∧ s ≠ q ∨ M.suspended σ' s = []) (well : takeWell P fs')
    (writes : ∀ {a pc L dst below}, fs' = .alg a pc L dst :: below → a = n%"CompletePropertyDescriptor" → ∀ p r f e, Machine.fetch P a pc = some ⟨p, .setField r f e⟩ → isDescribing f = true →
      ∃ x, r = .var x ∧ ∀ s, recordIn (local? L x) = some s → M.field σ' s f = .absent) : Alone P σ' fs' := by
  refine ⟨fun r hr => ?_, fun s r hr => ?_, fun s r => ?_, fun s t r hst => ?_, well, fun s => ?_, fun {s a pc L d below} e => ?_, writes⟩
  · have hn := new r
    by_cases hf : 0 < many r fs
    · exact there r (h.here r hf)
    · exact there r (h.asleep q r (by omega))
  · rcases waits s with ⟨e, _⟩ | e <;> rw [e] at hr
    · exact there r (h.asleep s r hr)
    · cases hr
  · have hn := new r
    have h₁ := h.once q r
    rcases waits s with ⟨e, hs⟩ | e <;> rw [e]
    · have h₂ := h.once s r
      have h₃ := h.apart s q r hs
      omega
    · simp only [many]; omega
  · have h₁ := h.apart s t r hst
    rcases waits s with ⟨e, _⟩ | e <;> rcases waits t with ⟨e', _⟩ | e' <;> rw [e, e'] <;> first | omega | (simp only [many]; omega)
  · rcases waits s with ⟨e, _⟩ | e <;> rw [e]
    · exact h.wells s
    · trivial
  · rcases waits s with ⟨e', _⟩ | e' <;> rw [e'] at e
    · exact h.starts s e
    · cases e


/-- At the beginning there is one activation at its first instruction, and nothing waits. -/
theorem Alone.start (hm : Minds P) {d : Nat} (hw : ∀ r, M.suspended σ r = []) : Alone P σ [.alg a 0 L d] where
  here r h := by simp only [many, one_zero] at h; omega
  asleep s r h := by rw [hw] at h; exact absurd h (Nat.lt_irrefl _)
  once s r := by rw [hw]; simp only [many, one_zero]; omega
  apart s t r _ := by rw [hw, hw]; exact Nat.zero_le _
  well := ⟨trivial, trivial⟩
  wells s := by rw [hw]; trivial
  starts s _ _ _ _ _ e := by rw [hw] at e; cases e
  writes h ha p r f e hf hd := by injection h with h _; injection h with h₁ h₂; subst h₁ h₂; exact absurd ⟨ha, p, r, f, e, hf, hd⟩ (hm.begins _)

/-! ### Lines that come next -/

/-- At the next line the activation has the same description alone, or none, or it has just made one. -/
theorem claims_after (hm : Minds P) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hp : pc' ∈ nexts pc i) :
    claimVar a pc' = none ∨ (∃ x, claimVar a pc = some x ∧ claimVar a pc' = some x ∧ leavesAlone x .record i = true) ∨
      (claimVar a pc = none ∧ ∃ x e, claimVar a pc' = some x ∧ i = .eval x e ∧ ((∃ es, e = .prim .newRecord es) ∨ ∃ es, e = .prim .copy es)) := by
  have h := List.all_eq_true.1 (hm.claims hf) pc' hp
  cases hx : claimVar a pc' with
  | none => exact .inl rfl
  | some x =>
    simp only [hx] at h
    cases hy : claimVar a pc with
    | some y =>
      simp only [hy, Bool.and_eq_true] at h
      obtain rfl := Nat.eq_of_beq_eq_true h.1
      exact .inr (.inl ⟨x, rfl, rfl, h.2⟩)
    | none =>
      simp only [hy] at h
      split at h
      · rw [Nat.eq_of_beq_eq_true h]; exact .inr (.inr ⟨rfl, _, _, rfl, rfl, .inl ⟨_, rfl⟩⟩)
      · rw [Nat.eq_of_beq_eq_true h]; exact .inr (.inr ⟨rfl, _, _, rfl, rfl, .inr ⟨_, rfl⟩⟩)
      · cases h

theorem one_none {r : Ref} (h : claimVar a pc = none) : one r (.alg a pc L dst : Frame M.toSorts) = 0 := by
  show (if claimOf a pc L = some r then 1 else 0) = 0
  rw [show claimOf a pc L = none from by unfold claimOf; rw [h]]; rfl

theorem one_same {r : Ref} {x : Nat} (h : claimVar a pc = some x) (h' : claimVar a pc' = some x) (hl : local? L' x = local? L x) :
    one r (.alg a pc' L' dst : Frame M.toSorts) = one r (.alg a pc L dst) := by
  show (if claimOf a pc' L' = some r then 1 else 0) = if claimOf a pc L = some r then 1 else 0
  rw [show claimOf a pc' L' = claimOf a pc L from by unfold claimOf; simp only [h, h', hl]]

/-- An activation that waits behind a call, or for another context, has what it had. -/
theorem waits_one (hm : Minds P) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hp : pc + 1 ∈ nexts pc i) (he : ∀ x e, i ≠ .eval x e) (r : Ref) :
    one r (.alg a (pc + 1) L dst : Frame M.toSorts) ≤ one r (.alg a pc L dst) := by
  rcases claims_after hm hf hp with h | ⟨x, h₁, h₂, _⟩ | ⟨_, x, e, _, h, _⟩
  · rw [one_none h]; exact Nat.zero_le _
  · rw [one_same h₁ h₂ rfl]; exact Nat.le_refl _
  · exact absurd h (he _ _)

/-- A call, or a wait for another context, is followed by a line that a value can come to. -/
theorem takes_after {d : Nat} (hm : Minds P) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hp : pc + 1 ∈ nexts pc i) (hi : ∀ x, leavesAlone x .record i = true → d ≠ x)
    (he : ∀ x e, i ≠ .eval x e) (hb : ∀ t skip, i ≠ .branch t skip) : Takes P a (pc + 1) d := by
  refine ⟨fun h => ?_, fun ⟨ha, p', r, f, e, hw, hd⟩ => ?_⟩
  · rcases claims_after hm hf hp with h' | ⟨x, _, h', hl⟩ | ⟨_, x, e, _, h', _⟩
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h; exact hi _ hl rfl
    · exact he _ _ h'
  · obtain ⟨_, _, _, h', _⟩ := hm.completes hf _ hp p' r f e ha hw hd
    exact hb _ _ h'

theorem call_takes {d : Nat} {f : Callee} {args : List Exp} (hm : Minds P) (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩) : Takes P a (pc + 1) d :=
  takes_after hm hf (.head _) (fun x h => by
    have h : (!Nat.beq d x && !decide (Known.record = .new)) = true := h
    rw [Bool.and_eq_true] at h; exact ne_of_not_beq h.1) nofun nofun

/-! ### An instruction that stays in its activation -/

/-- That a Record lacks a field: what the condition before a write of CompletePropertyDescriptor says. -/
theorem without_field {E : Env M} {x : Nat} {f : Name} (h : test E L (.not (.hasField (.var x) f)) σ = .ok true σ') : σ' = σ ∧ ∀ s, recordIn (local? L x) = some s → M.field σ s f = .absent := by
  have h : negate (about (hasFieldOf f) (readLocal (local? L x) σ)) = .ok true σ' := h
  have has {r : Ref} (h : negate (Res.ofExcept σ (Prim.hasField σ r f)) = .ok true σ') : σ' = σ ∧ M.field σ r f = .absent := by
    unfold Prim.hasField at h
    split at h
    · next hn => split at h <;> cases h; exact ⟨rfl, hn⟩
    · cases h
  cases hx : local? L x with
  | record r => rw [hx] at h; exact ⟨(has h).1, fun s e => by cases e; exact (has h).2⟩
  | obj r => rw [hx] at h; exact ⟨(has h).1, fun s e => by cases e; exact (has h).2⟩
  | completion t v w =>
    rw [hx] at h
    refine ⟨?_, fun s e => by cases e⟩
    change (match Res.ok (Nat.beq f n%"Type" || Nat.beq f n%"Value" || Nat.beq f n%"Target") σ with | .ok b σ => Res.ok (!b) σ | .fail why σ => .fail why σ) = (.ok true σ' : Res M Bool) at h
    injection h with _ h; exact h.symm
  | _ => rw [hx] at h; cases h

/-- A write to another Record, or to a field that is not there, changes nothing that a description says. -/
theorem put_holds {r y : Ref} {f : Name} {v : Value M} (h : r ≠ y ∨ M.field σ r f = .absent) : Holds r σ (M.setField σ y f v) := by
  have at_ (g : Name) (hn : M.field σ r g ≠ .absent) : M.field (M.setField σ y f v) r g = M.field σ r g := by
    rw [field_set]
    refine ite_eq_right fun ⟨e, e', _⟩ => ?_
    subst e'
    exact h.elim (fun h => h e) fun h => hn h
  exact ⟨fun g _ hn => at_ g hn, fun g _ hn => by rw [at_ g hn]; exact hn⟩

/-- What the check says of the names that an action gets. -/
theorem component_named {args : List Exp} (h : sparesAt a pc (.act .setComponent args) = true) : ∃ r f e, args = [r, .lit (.enum f), e] ∧ isDescribing f = false := by
  unfold sparesAt at h
  split at h <;> first
    | (next h' => cases h'; done)
    | (next h' => cases h'; exact ⟨_, _, _, rfl, by simpa using h⟩)
    | (cases h; done)
    | (rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇; first | exact (h₁ _ rfl).elim | exact (h₂ _ rfl).elim | exact (h₃ _ rfl).elim | exact (h₄ _ rfl).elim | exact (h₅ _ rfl).elim | exact (h₆ _ rfl).elim | exact (h₇ _ rfl).elim)

theorem removed_named {args : List Exp} (h : sparesAt a pc (.act .removeField args) = true) : ∃ r f, args = [r, .lit (.enum f)] ∧ isDescribing f = false := by
  unfold sparesAt at h
  split at h <;> first
    | (next h' => cases h'; done)
    | (next h' => cases h'; exact ⟨_, _, rfl, by simpa using h⟩)
    | (cases h; done)
    | (rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇; first | exact (h₁ _ rfl).elim | exact (h₂ _ rfl).elim | exact (h₃ _ rfl).elim | exact (h₄ _ rfl).elim | exact (h₅ _ rfl).elim | exact (h₆ _ rfl).elim | exact (h₇ _ rfl).elim)

theorem method_named {args : List Exp} (h : sparesAt a pc (.act .setInternalMethod args) = true) : ∃ r m e, args = [r, .lit (.field m), e] ∧ (isDescribing m = false ∨ m = n%"Get" ∨ m = n%"Set") := by
  unfold sparesAt at h
  split at h <;> first
    | (next h' => cases h'; done)
    | (next h' =>
        cases h'
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', or_assoc] at h
        exact ⟨_, _, _, rfl, h.imp id fun h => h.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true⟩)
    | (cases h; done)
    | (rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇; first | exact (h₁ _ rfl).elim | exact (h₂ _ rfl).elim | exact (h₃ _ rfl).elim | exact (h₄ _ rfl).elim | exact (h₅ _ rfl).elim | exact (h₆ _ rfl).elim | exact (h₇ _ rfl).elim)

theorem names_spared {E : Env M} {x : Action} {args : List Exp} {vs : List (Value M)} (h : sparesAt a pc (.act x args) = true) (he : evalArgs E L args σ = .ok vs σ₁) : NamesOk Spared x vs := by
  cases x
  case setFieldNamed => unfold sparesAt at h; cases h
  case setComponent =>
    obtain ⟨r, f, e, rfl, hf⟩ := component_named h
    obtain ⟨v, σ₂, ws, _, h₁, rfl⟩ := evalArgs_cons_ok he
    obtain ⟨ws, _, rfl⟩ := evalArgs_lit_ok (v := .enum f) (fun _ => rfl) h₁
    rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> first | exact .inl hf | trivial
  case removeField =>
    obtain ⟨r, f, rfl, hf⟩ := removed_named h
    obtain ⟨v, σ₂, ws, _, h₁, rfl⟩ := evalArgs_cons_ok he
    obtain ⟨ws, _, rfl⟩ := evalArgs_lit_ok (v := .enum f) (fun _ => rfl) h₁
    rcases ws with _ | ⟨w, _⟩ <;> first | exact .inl hf | trivial
  case setInternalMethod =>
    obtain ⟨r, m, e, rfl, hf⟩ := method_named h
    obtain ⟨v, σ₂, ws, _, h₁, rfl⟩ := evalArgs_cons_ok he
    obtain ⟨ws, _, rfl⟩ := evalArgs_lit_ok (v := .enum m) (fun _ => rfl) h₁
    have ok (b : AlgId) : Spared (M := M) m (.alg b) := hf.imp id fun h => ⟨h, nofun⟩
    rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩
    · trivial
    · cases w <;> first | exact ok _ | trivial
    · cases w <;> trivial
  all_goals trivial

/-! ### Steps -/

/-- What an instruction does to the store that stays in its activation: a description that the activation has not alone stays what it is. -/
theorem own_spares (ha : Answers M) (hh : HostSpares H) (hm : Minds P) (h : Alone P σ (.alg a pc L dst :: fs)) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hr : ∀ args, i ≠ .act .setResumption args)
    (ho : Own P H i pc L σ pc' L' σ') : Calm σ σ' ∧ (∀ r, There σ r → There σ' r) ∧ ∀ r, There σ r → one r (.alg a pc L dst : Frame M.toSorts) = 0 → Holds r σ σ' := by
  have hs := hm.spares hf
  obtain ⟨E, hE, ho⟩ := ho
  have grown {σ' : M.Store} (hg : Grows σ σ') : Calm σ σ' ∧ (∀ r, There σ r → There σ' r) ∧ ∀ r, There σ r → one r (.alg a pc L dst : Frame M.toSorts) = 0 → Holds r σ σ' :=
    ⟨.of_grows hg, (Spares.of_grows hg).1, fun r hr _ => (Spares.of_grows hg).2 r hr⟩
  have more {σ₁ σ' : M.Store} (hg : Grows σ σ₁) (hc : Calm σ₁ σ') (hs : Spares σ₁ σ') : Calm σ σ' ∧ (∀ r, There σ r → There σ' r) ∧ ∀ r, There σ r → one r (.alg a pc L dst : Frame M.toSorts) = 0 → Holds r σ σ' :=
    ⟨(Calm.of_grows hg).trans hc, ((Spares.of_grows hg).trans hs).1, fun r hr _ => ((Spares.of_grows hg).trans hs).2 r hr⟩
  cases i with
  | eval d e => obtain ⟨v, he, _, _⟩ := ho; exact grown (grows_ok (eval_adds ha _ _ _ _) he)
  | setField r f e =>
    obtain ⟨v, σ₁, _, _, ho⟩ := ho
    obtain ⟨y, hy, he, rfl⟩ : ∃ y, (∃ w, recordIn w = some y ∧ evalAll E L [r, e] σ = .ok [w, v] σ₁) ∧ True ∧ σ' = M.setField σ₁ y f v := by
      rcases ho with ⟨y, he, e⟩ | ⟨y, he, _, e⟩
      · exact ⟨y, ⟨_, rfl, he⟩, trivial, e⟩
      · exact ⟨y, ⟨_, rfl, he⟩, trivial, e⟩
    obtain ⟨w, hw, he⟩ := hy
    have hg : Grows σ σ₁ := grows_ok (evalAll_adds ha _ _ _ _) he
    -- the Record is the one in a local
    have at_ {x : Nat} (e : r = .var x) : recordIn (local? L x) = some y := by
      subst e
      obtain ⟨u, σ₂, ws, h₀, _, h₂⟩ := evalAll_cons_ok he
      injection h₂ with h₂ _
      obtain ⟨e', _⟩ := eval_var_ok h₀
      rw [e', ← h₂]; exact hw
    unfold sparesAt at hs
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hs
    by_cases hd : isDescribing f = false
    · exact more hg (setField_calm _ _ _ _) (spares_written.field _ _ (.inl hd))
    refine ⟨(Calm.of_grows hg).trans (setField_calm _ _ _ _), fun s hs' => there_field ((Spares.of_grows hg).1 s hs'), fun s hs' hone => ((Spares.of_grows hg).2 s hs').trans (put_holds ?_)⟩
    rcases hs with (hs | hs) | hs
    · exact absurd hs hd
    · -- CompletePropertyDescriptor
      obtain ⟨x, rfl, hn⟩ := h.writes rfl (Nat.eq_of_beq_eq_true hs) p r f e hf (by simpa using hd)
      by_cases e : s = y
      · subst e
        right
        rw [show M.field σ₁ s f = M.field σ s f from Properties.kept_field hg.keeps hs' f]
        exact hn s (at_ rfl)
      · exact .inl e
    · -- the activation has it alone
      left
      rintro rfl
      split at hs
      · next x y hv =>
        obtain rfl := Nat.eq_of_beq_eq_true hs
        have : one s (.alg a pc L dst : Frame M.toSorts) = 1 := by
          show (if claimOf a pc L = some s then 1 else 0) = 1
          rw [ite_eq_left (by unfold claimOf; simp only [hv]; exact at_ rfl)]
        rw [this] at hone; cases hone
      · cases hs
  | setElem l j e =>
    obtain ⟨w, n, v, x, σ₁, he, rfl, _, _⟩ := ho
    exact more (grows_ok (evalAll_adds ha _ _ _ _) he) (setElem_calm _ _ _ _) (spares_written.elem _ _ _ _)
  | act x args =>
    obtain ⟨vs, σ₁, cx, cx', he, hact, _, _⟩ := ho
    have hx : x ≠ .setResumption := fun e => hr args (by rw [e])
    have h₁ := act_calm (σ := σ₁) (cx := cx) (E := E) (vs := vs) ha hx
    have h₂ := act_written spares_written (σ := σ₁) (cx := cx) (E := E) (vs := vs) ha (fun _ => hE ▸ hm.tables_ok) hx (names_spared hs he)
    rw [hact] at h₁ h₂
    exact more (grows_ok (evalArgs_adds ha _ _ _ _) he) h₁ h₂
  | call d f args =>
    obtain ⟨_, v, vs, σ₁, _, he, ho⟩ := ho
    have hg := grows_ok (evalArgs_adds ha _ _ _ _) he
    rcases ho with ⟨t, k, h, h', _, _, ho | ⟨answer, x, ho, hx⟩⟩ | ⟨w, e, _, _, hg'⟩
    · exact more hg (hh.value ho).1 (hh.value ho).2
    · exact more hg (hh.choice ho hx).1 (hh.choice ho hx).2
    · exact grown (hg.trans hg')
  | returnIfAbrupt d e | mustBeNormal d e => obtain ⟨v, w, he, _, _⟩ := ho; exact grown (grows_ok (eval_adds ha _ _ _ _) he)
  | jump _ | loop _ => obtain ⟨_, _, rfl⟩ := ho; exact grown (.refl _)
  | branch t skip => obtain ⟨_, ⟨ht, _⟩ | ⟨ht, _⟩⟩ := ho <;> exact grown (grows_ok (test_adds ha _ _ _ _) ht)
  | next x r skip => obtain ⟨rfl, _⟩ := ho; exact grown (.refl _)
  | nextSuch x r t skip => obtain ⟨_, o, he⟩ := ho; exact grown (grows_ok (seekNext_adds ha _ _ _ _ _ _ _) he)
  | first x r xs t skip => obtain ⟨_, o, he⟩ := ho; exact grown (grows_ok (lookForFirst_adds ha _ _ _ _ _ _ _) he)
  | search what d x xs t => obtain ⟨_, found, v, he, _⟩ := ho; exact grown (grows_ok (lookFor_adds ha _ _ _ _ _ _ _) he)
  | assert t => obtain ⟨ht, _, _⟩ := ho; exact grown (grows_ok (test_adds ha _ _ _ _) ht)
  | ret _ | resume _ _ _ | suspend _ _ _ _ | unsupported _ => exact ho.elim

/-- A copy of a Record, or a new one, is where nothing was. -/
theorem made_new (ha : Answers M) {E : Env M} {e : Exp} {v : Value M} {r : Ref} (he : (∃ es, e = .prim .newRecord es) ∨ ∃ es, e = .prim .copy es) (h : Machine.eval E L e σ = .ok v σ') (hv : recordIn v = some r) :
    ¬There σ r ∧ There σ' r := by
  have at_ {σ₁ : M.Store} {k : Name} {fs : List (Name × Value M)} {x : Ref × M.Store} (hg : Grows σ σ₁) (hx : M.alloc σ₁ k fs = x) : ¬There σ x.1 ∧ There x.2 x.1 := by
    have hn := Since.alloc hg hx
    exact ⟨fun h => h hn.new, there_of_kind hn.kind⟩
  rcases he with ⟨es, rfl⟩ | ⟨es, rfl⟩ <;> obtain ⟨vs, σ₁, h₁, h₂⟩ := eval_prim_ok h <;> have hg := grows_ok (evalArgs_adds ha _ _ _ _) h₁
  · change Machine.Prim.newRecord E vs σ₁ = .ok v σ' at h₂
    unfold Machine.Prim.newRecord at h₂
    split at h₂
    · split at h₂
      next hx => cases h₂; cases hv; exact at_ hg hx
    · cases h₂
  · change Machine.Prim.copy E vs σ₁ = .ok v σ' at h₂
    unfold Machine.Prim.copy at h₂
    split at h₂
    · unfold Prim.extended at h₂
      split at h₂
      next hx => cases h₂; cases hv
    · split at h₂
      · split at h₂
        next hx => cases h₂; cases hv; exact at_ hg hx
      · cases h₂
    · cases h₂

/-- An instruction that stays in its activation leaves all as it has to be. -/
theorem Alone.own (ha : Answers M) (hh : HostSpares H) (hm : Minds P) (h : Alone P σ (.alg a pc L dst :: fs)) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hr : ∀ args, i ≠ .act .setResumption args)
    (ho : Own P H i pc L σ pc' L' σ') : LeavesAlone P σ σ' (.alg a pc L dst :: fs) (.alg a pc' L' dst :: fs) := by
  obtain ⟨hc, ht, hk⟩ := own_spares ha hh hm h hf hr ho
  have hp := own_nexts ho
  refine ⟨h.of hm ht (fun r => ?_) (fun s => .inl (hc.waits s)) h.well ?_, ht, fun r hr hn => hk r hr (hn _ _ rfl)⟩
  · simp only [many]
    rcases claims_after hm hf hp with h' | ⟨x, h₁, h₂, hl⟩ | ⟨h₁, x, e, h₂, rfl, he⟩
    · left; rw [one_none h']; omega
    · left; rw [one_same h₁ h₂ (own_alone hl ho)]; exact Nat.le_refl _
    · -- a description that is new
      obtain ⟨E, _, v, hv, _, rfl⟩ := ho
      by_cases hone : one r (.alg a pc' (setLocal L x v) dst : Frame M.toSorts) = 0
      · left; rw [hone]; omega
      have hrec : recordIn (local? (setLocal L x v) x) = some r := by
        have hone : (if claimOf a pc' (setLocal L x v) = some r then 1 else 0) ≠ 0 := hone
        have hc : claimOf a pc' (setLocal L x v) = some r := Classical.byContradiction fun hn => hone (ite_eq_right hn)
        unfold claimOf at hc
        simpa only [h₂] using hc
      have hv' : recordIn v = some r := by
        rcases local_set_self (L := L) (i := x) (v := v) with e | e <;> rw [e] at hrec
        · exact hrec
        · cases hrec
      obtain ⟨hn, hn'⟩ := made_new ha he hv hv'
      right
      refine ⟨hn, hn', ?_⟩
      have : many r fs = 0 := Nat.eq_zero_of_not_pos fun hp => hn (h.here r (by simp only [many]; omega))
      have := one_le r (.alg a pc' (setLocal L x v) dst : Frame M.toSorts)
      omega
  · -- the lines from which CompletePropertyDescriptor comes to a write
    intro a₁ pc₁ L₁ dst₁ below e ha₁ p' r f e' hw hd
    injection e with e _
    injection e with e₁ e₂ e₃ _
    subst e₁ e₂ e₃
    obtain ⟨x, skip, rfl, rfl, rfl⟩ := hm.completes hf _ hp p' r f e' ha₁ hw hd
    obtain ⟨E, _, rfl, ⟨ht', _⟩ | ⟨_, e⟩⟩ := ho
    · obtain ⟨rfl, hn⟩ := without_field ht'; exact ⟨x, rfl, hn⟩
    · omega

/-- An execution context from which nothing waits any more. -/
theorem emptied {r : Ref} {σ : M.Store} (hg : Grows σ σ₁) (s : Ref) : M.suspended (M.setSuspended σ₁ r []) s = M.suspended σ s ∧ s ≠ r ∨ M.suspended (M.setSuspended σ₁ r []) s = [] := by
  by_cases e : s = r
  · subst e
    right
    by_cases hk : M.kind σ₁ s = none
    · exact congrArg Contents.suspended (((M.laws.written_nowhere σ₁ s hk).2.2.2.2.2.2.2.2.2.2 [] s).trans (M.laws.contents_none σ₁ s hk))
    · exact congrArg Contents.suspended ((M.laws.setSuspended_eq σ₁ s [] hk s).trans (ite_eq_left rfl))
  · rcases suspended_set (σ := σ₁) (r := r) (fs := ([] : List (Frame M.toSorts))) s with hk | ⟨e', _⟩
    · exact .inl ⟨hk.trans (hg.calm s), e⟩
    · exact absurd e' e

/-- Every step leaves all as it has to be: no other activation gets a description that one has alone, and nobody else changes it. -/
theorem Alone.step (ha : Answers M) (hp : HasNoShortcuts P) (hh : HostSpares H) (hm : Minds P) {c c' : Config M H} {x : Option H.Choice} (h : Alone P c.store c.frames) (s : Step P H c x c') :
    LeavesAlone P c.store c'.store c.frames c'.frames := by
  -- an instruction that stays in its activation
  have stays {a pc L dst fs pc' L'} (hf : c.frames = .alg a pc L dst :: fs) (hf' : c'.frames = .alg a pc' L' dst :: fs) (hn : ∀ p args, Machine.fetch P a pc ≠ some ⟨p, .act .setResumption args⟩) :
      LeavesAlone P c.store c'.store c.frames c'.frames := by
    obtain ⟨p, i, hi, ho⟩ := step_own ha hp s hf hf'
    rw [hf] at h ⊢
    rw [hf']
    exact h.own ha hh hm hi (fun args e => hn p args (e ▸ hi)) ho
  -- one with which control comes to other activations, when evaluations or the host have made something
  have passes {a pc L dst fs} (hf : c.frames = .alg a pc L dst :: fs) (hc : Calm c.store c'.store) (hs : Spares c.store c'.store) (hmany : ∀ r, many r c'.frames ≤ many r c.frames) (well : takeWell P c'.frames)
      (rests : ∀ {a pc L dst below}, c'.frames = .alg a pc L dst :: below → ¬IsToWrite P a pc) : LeavesAlone P c.store c'.store c.frames c'.frames :=
    ⟨h.of hm hs.1 (fun r => .inl (hmany r)) (fun s => .inl (hc.waits s)) well fun e ha p r f e' hw hd => absurd ⟨ha, p, r, f, e', hw, hd⟩ (rests e), hs.1, fun r hr _ => hs.2 r hr⟩
  -- a call puts one on top
  have calls {a pc L dst fs b L₁ d p f args} (hf : c.frames = .alg a pc L dst :: fs) (hi : Machine.fetch P a pc = some ⟨p, .call d f args⟩) (hf' : c'.frames = .alg b 0 L₁ d :: .alg a (pc + 1) L dst :: fs)
      (hc : Calm c.store c'.store) (hs : Spares c.store c'.store) : LeavesAlone P c.store c'.store c.frames c'.frames := by
    have hw := h.well
    rw [hf] at hw
    refine passes hf hc hs (fun r => ?_) ?_ fun {a₁ pc₁ L₁ dst₁ below} e => ?_
    · rw [hf, hf']; simp only [many, one_zero]
      have := waits_one (L := L) (dst := dst) hm hi (.head _) nofun r
      omega
    · rw [hf']; exact ⟨call_takes hm hi, hw.1, hw.2⟩
    · rw [hf'] at e; injection e with e _; injection e with e₁ e₂; subst e₁ e₂; exact hm.begins _
  -- a value that comes to one below
  have comes {a pc L dst fs d v} {gs : List (Frame M.toSorts)} (hf : c.frames = .alg a pc L dst :: fs) (hc : Calm c.store c'.store) (hs : Spares c.store c'.store) (ht : takesWell P gs d) (hw : takeWell P gs)
      (hg : ∀ r, many r gs ≤ many r c.frames) (hd : Machine.deliver gs d v = some c'.frames) : LeavesAlone P c.store c'.store c.frames c'.frames :=
    passes hf hc hs (fun r => Nat.le_trans (deliver_many ht hd) (hg r)) (deliver_well hw hd) fun e => deliver_rests ht (e ▸ hd)
  cases s with
  | eval i | setFieldRecord i | setFieldObject i | setElem i | callTooMuch i | host i | hostChoice i | unwrap i | mustBeNormal i | jump i | loop i | branchYes i | branchNo i | nextElement i | noElement i | nextSuch i
  | noneSuch i | noneYet i | first i | notFirst i | search i | assert i | known i => exact stays i.frames rfl fun p args e => by rw [i.fetch] at e; cases e
  | @act alg pc L dst fs p a args vs σ₁ σ₂ cx i he hact =>
    by_cases e : a = .setResumption
    · subst e
      have hg := grows_ok (evalArgs_adds ha _ _ _ _) he
      have hact : Act.setResumption (env P c fs) vs σ₁ c.context = .ok σ₂ cx := hact
      unfold Act.setResumption at hact
      split at hact
      · next r b captured _ =>
        split at hact
        · next q _ _ =>
          have hba := bindArgs_adds (lenient := false) q.params captured σ₁
          cases hb : bindArgs false q.params captured σ₁ with
          | fail _ _ => rw [hb] at hact; cases hact
          | ok ws σ₃ =>
            rw [hb] at hact hba
            cases hact
            have hg := hg.trans hba
            have hs : Spares c.store (M.setSuspended σ₃ r [.alg q.id 0 (initialLocals ws q.size) 0]) := (Spares.of_grows hg).trans suspended_spares
            have hw := h.well
            rw [i.frames] at hw
            have hnext := claims_after hm i.fetch (.head _)
            refine ⟨h.of hm hs.1 (fun r => .inl ?_) (fun s => ?_) hw fun {a₁ pc₁ L₁ dst₁ below} e ha₁ p' r f e' hw hd => ?_, hs.1, fun r hr _ => hs.2 r hr⟩
            · rw [i.frames]; simp only [many]
              have := waits_one (L := L) (dst := dst) hm i.fetch (.head _) nofun r
              omega
            · rcases suspended_set (σ := σ₃) (r := r) (fs := [.alg q.id 0 (initialLocals ws q.size) 0]) s with hk | ⟨_, hk⟩
              · exact .inl (hk.trans (hg.calm s))
              · exact .inr ⟨_, _, hk⟩
            · injection e with e _
              injection e with e₁ e₂
              subst e₁ e₂
              obtain ⟨_, _, _, h', _⟩ := hm.completes i.fetch _ (.head _) p' r f e' ha₁ hw hd
              cases h'
        · cases hact
      · cases hact
    · exact stays i.frames rfl fun p args e' => by rw [i.fetch] at e'; cases e'; exact e rfl
  | call i he _ _ hd hb hk =>
    have hk : (none, _) = _ := (known_plain (hp _ _ hd) ..).symm.trans hk
    cases hk
    have hg := (grows_ok (evalArgs_adds ha _ _ _ _) he).trans (grows_ok (bindArgs_adds _ _ _) hb)
    exact calls i.frames i.fetch rfl (.of_grows hg) (.of_grows hg)
  | hostCall i he _ _ _ ho _ hb =>
    have h₁ := grows_ok (evalArgs_adds ha _ _ _ _) he
    have h₂ := grows_ok (bindArgs_adds _ _ _) hb
    exact calls i.frames i.fetch rfl (((Calm.of_grows h₁).trans (hh.call ho).1).trans (.of_grows h₂)) (((Spares.of_grows h₁).trans (hh.call ho).2).trans (.of_grows h₂))
  | ret i he hd =>
    have hg := grows_ok (eval_adds ha _ _ _ _) he
    have hw := h.well
    rw [i.frames] at hw
    exact comes i.frames (.of_grows hg) (.of_grows hg) hw.1 hw.2 (fun r => by rw [i.frames]; exact Nat.le_add_left _ _) hd
  | propagate i he _ hd =>
    have hg := grows_ok (eval_adds ha _ _ _ _) he
    have hw := h.well
    rw [i.frames] at hw
    exact comes i.frames (.of_grows hg) (.of_grows hg) hw.1 hw.2 (fun r => by rw [i.frames]; exact Nat.le_add_left _ _) hd
  | @limit alg pc L dst fs p instr which c₁ e σ₁ fs₁ d fs' i hx hl hd =>
    obtain ⟨hat, hfr⟩ := exec_limit ha hx
    unfold limitError at hl
    rw [hfr] at hl
    simp only at hl
    split at hl
    · next hth =>
      split at hl
      · next hn =>
        cases hl
        have hg := errorWith_grows hn
        have hs : Spares c.store c₁.store := by
          rcases hat with h' | ⟨args, vs, σ₂, w, rfl, he, hr⟩
          · exact .of_grows h'
          · have h₂ := act_written spares_written (σ := σ₂) (cx := c.context) (E := env P c fs) (vs := vs) ha (fun _ => hm.tables_ok) (a := .createIntrinsics) nofun (by
              unfold NamesOk; split <;> first | trivial | (next h => cases h))
            rw [hr] at h₂
            exact (Spares.of_grows (grows_ok (evalArgs_adds ha _ _ _ _) he)).trans h₂
        have hw := h.well
        rw [i.frames] at hw
        have ht := fun r => thrower_well (r := r) hw hth
        exact comes i.frames ((hat.calm ha).trans (.of_grows hg)) (hs.trans (.of_grows hg)) (ht 0).2.1 (ht 0).2.2 (fun r => by rw [i.frames]; exact (ht r).1) hd
      · cases hl
    · cases hl
  | @resume alg pc L dst fs p d e₁ e₂ r v σ₁ m d' above above' i he hsu hd =>
    have hg := grows_ok (evalAll_adds ha _ _ _ _) he
    have hs : Spares c.store (M.setSuspended σ₁ r []) := (Spares.of_grows hg).trans suspended_spares
    have hsu : M.suspended c.store r = .resumed m d' :: above := (hg.calm r).symm.trans hsu
    have hw := h.well
    rw [i.frames] at hw
    have hwr := h.wells r
    rw [hsu] at hwr
    have htake : Takes P alg (pc + 1) d := takes_after hm i.fetch (.head _) (fun x h => by cases h) nofun nofun
    have hmany : ∀ q, many q (above' ++ .resumed r d :: .alg alg (pc + 1) L dst :: fs) ≤ many q (M.suspended c.store r) + many q c.frames := fun q => by
      rw [many_append, hsu, i.frames]
      have h₁ := deliver_many (r := q) hwr.1 hd
      have h₂ := waits_one (L := L) (dst := dst) hm i.fetch (.head _) nofun q
      have h₃ : one q (.resumed r d : Frame M.toSorts) = 0 := rfl
      have h₄ : one q (.resumed m d' : Frame M.toSorts) = 0 := rfl
      simp only [many, h₃, h₄]
      omega
    refine ⟨h.moved hs.1 hmany (emptied hg) ?_ ?_, hs.1, fun q hq _ => hs.2 q hq⟩
    · exact takeWell_append (gs := .alg alg (pc + 1) L dst :: fs) htake ⟨hw.1, hw.2⟩ (deliver_well hwr.2 hd)
    · intro a₁ pc₁ L₁ dst₁ below e ha₁ p' q f e' hwr' hdesc
      rcases above' with _ | ⟨f₁, rest⟩
      · exact absurd rfl (deliver_ne hd)
      · injection e with e _
        subst e
        exact absurd ⟨ha₁, p', q, f, e', hwr', hdesc⟩ (deliver_rests hwr.1 hd)
  | @resumeStart alg pc L dst fs p d e₁ e₂ r v σ₁ a pc' L' d' above i he hsu =>
    have hg := grows_ok (evalAll_adds ha _ _ _ _) he
    have hs : Spares c.store (M.setSuspended σ₁ r []) := (Spares.of_grows hg).trans suspended_spares
    have hsu : M.suspended c.store r = .alg a pc' L' d' :: above := (hg.calm r).symm.trans hsu
    have hw := h.well
    rw [i.frames] at hw
    have hwr := h.wells r
    rw [hsu] at hwr
    have htake : Takes P alg (pc + 1) d := takes_after hm i.fetch (.head _) (fun x h => by cases h) nofun nofun
    have hmany : ∀ q, many q ((.alg a pc' L' d' :: above) ++ .resumed r d :: .alg alg (pc + 1) L dst :: fs) ≤ many q (M.suspended c.store r) + many q c.frames := fun q => by
      rw [many_append, hsu, i.frames]
      have h₂ := waits_one (L := L) (dst := dst) hm i.fetch (.head _) nofun q
      have h₃ : one q (.resumed r d : Frame M.toSorts) = 0 := rfl
      simp only [many, h₃]
      omega
    refine ⟨h.moved hs.1 hmany (emptied hg) ?_ ?_, hs.1, fun q hq _ => hs.2 q hq⟩
    · exact takeWell_append (gs := .alg alg (pc + 1) L dst :: fs) (fs := .alg a pc' L' d' :: above) htake ⟨hw.1, hw.2⟩ hwr
    · intro a₁ pc₁ L₁ dst₁ below e ha₁ p' q f e' hwr' hdesc
      injection e with e _
      injection e with e₁ e₂
      subst e₁ e₂
      exact absurd ⟨ha₁, p', q, f, e', hwr', hdesc⟩ (h.starts r hsu)
  | @suspend alg pc L dst fs p d e₁ e₂ e₃ caller r v σ₁ above d' below fs' i he hco hsp hd =>
    have hg := grows_ok (evalAll_adds ha _ _ _ _) he
    have hs : Spares c.store (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) := (Spares.of_grows hg).trans suspended_spares
    have hw := h.well
    rw [i.frames] at hw
    obtain ⟨own, e, hfs⟩ := split_parts hsp
    obtain rfl : above = own := by simpa using e
    subst hfs
    obtain ⟨hw₁, hw₂, hw₃⟩ := takeWell_parts hw.2
    have htake : Takes P alg (pc + 1) d := takes_after hm i.fetch (.head _) (fun x h => by cases h) nofun nofun
    -- what goes into the context, and what stays
    have hmany : ∀ q, many q (.resumed r d :: .alg alg (pc + 1) L dst :: above : List (Frame M.toSorts)) + many q fs' ≤ many q c.frames := fun q => by
      rw [i.frames]
      have h₁ := deliver_many (r := q) hw₂ hd
      have h₂ := waits_one (L := L) (dst := dst) hm i.fetch (.head _) nofun q
      have h₃ : one q (.resumed r d : Frame M.toSorts) = 0 := rfl
      have h₄ : one q (.resumed r d' : Frame M.toSorts) = 0 := rfl
      simp only [many, many_append, h₃, h₄]
      omega
    have waits (s : Ref) : M.suspended (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) s = M.suspended c.store s ∨
        s = r ∧ M.suspended (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) s = .resumed r d :: .alg alg (pc + 1) L dst :: above :=
      (suspended_set s).imp (fun hk => hk.trans (hg.calm s)) id
    refine ⟨⟨fun q hq => ?_, fun s q hq => ?_, fun s q => ?_, fun s t q hst => ?_, deliver_well hw₃ hd, fun s => ?_, fun {s a₁ pc₁ L₁ d₁ below₁} e => ?_, fun {a₁ pc₁ L₁ dst₁ below₁} e ha₁ p' q f e' hwr' hdesc => ?_⟩, hs.1,
      fun q hq _ => hs.2 q hq⟩
    · have hq : 0 < many q fs' := hq
      exact hs.1 q (h.here q (by have := hmany q; omega))
    · rcases waits s with e | ⟨_, e⟩ <;> rw [e] at hq
      · exact hs.1 q (h.asleep s q hq)
      · exact hs.1 q (h.here q (by have := hmany q; omega))
    · have h₁ := hmany q
      have h₂ := h.once s q
      show many q fs' + _ ≤ 1
      rcases waits s with e | ⟨_, e⟩ <;> rw [e] <;> omega
    · have h₁ := hmany q
      have h₂ := h.once s q
      have h₃ := h.once t q
      have h₄ := h.apart s t q hst
      rcases waits s with e | ⟨es, e⟩ <;> rcases waits t with e' | ⟨et, e'⟩ <;> rw [e, e'] <;> first | omega | exact absurd (es.trans et.symm) hst
    · rcases waits s with e | ⟨_, e⟩ <;> rw [e]
      · exact h.wells s
      · exact ⟨htake, takesWell_front hw.1, hw₁⟩
    · rcases waits s with e' | ⟨_, e'⟩ <;> rw [e'] at e
      · exact h.starts s e
      · cases e
    · have e : fs' = .alg a₁ pc₁ L₁ dst₁ :: below₁ := e
      exact absurd ⟨ha₁, p', q, f, e', hwr', hdesc⟩ (deliver_rests hw₂ (e ▸ hd))

end

end EcmaEngine.Invariants
