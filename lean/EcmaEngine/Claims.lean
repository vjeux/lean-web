import EcmaEngine.Everywhere
import EcmaEngine.Moves
import EcmaEngine.Written

/-!
# Descriptions and objects that one activation has alone (§6.2.6, §23.2.5.1)

ArraySetLength (§10.4.2.4) makes a copy of the descriptor that it gets, and then asks its [[Value]] for a number, which can run a program. Afterwards it defines the property with the copy, and nobody
else has written to it. So it is with ToPropertyDescriptor and OrdinaryGetOwnProperty: each writes the fields of a Property Descriptor that it has made itself. And CompletePropertyDescriptor only adds
fields that are not there.

A new TypedArray goes through several algorithms until it has its buffer: one makes it, and hands it on to the next. Until then no program has seen it, so nobody else gives it a buffer.

`Alone` says it of a configuration: each of these Records and objects is in one activation only, whether that runs, waits or is in a suspended execution context. Every step keeps that, and leaves what
the other activations have alone as it is (`Alone.step`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Notation EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ₁ σ₂ σ' : M.Store}

/-! ## What stays of a description -/

/-- The object has no buffer: it is one that gets it later, or none that has one. -/
def Seatless (σ : M.Store) (r : Ref) : Prop := ∀ o, M.field σ r n%"ViewedArrayBuffer" ≠ .obj o

/-- What the Record at `r` says stays so: what it has for [[Writable]], [[Enumerable]] and [[Configurable]] is the same, and a [[Get]] or [[Set]] that is there is still there. Internal methods are
called so, too, and get another algorithm. What an object has for [[ViewedArrayBuffer]] is the same. -/
structure Holds (r : Ref) (σ σ' : M.Store) : Prop where
  same : ∀ f ∈ [n%"Writable", n%"Enumerable", n%"Configurable"], M.field σ r f ≠ .absent → M.field σ' r f = M.field σ r f
  there : ∀ f ∈ [n%"Get", n%"Set"], M.field σ r f ≠ .absent → M.field σ' r f ≠ .absent
  seat : M.field σ' r n%"ViewedArrayBuffer" = M.field σ r n%"ViewedArrayBuffer"

theorem Holds.refl (r : Ref) (σ : M.Store) : Holds r σ σ := ⟨fun _ _ _ => rfl, fun _ _ h => h, rfl⟩

theorem Holds.trans {r : Ref} (h : Holds r σ σ₁) (h' : Holds r σ₁ σ₂) : Holds r σ σ₂ where
  same f hf hn := (h'.same f hf (by rw [h.same f hf hn]; exact hn)).trans (h.same f hf hn)
  there f hf hn := h'.there f hf (h.there f hf hn)
  seat := h'.seat.trans h.seat

theorem Holds.seatless {r : Ref} (h : Holds r σ σ') (hs : Seatless σ r) : Seatless σ' r := fun o => by rw [h.seat]; exact hs o

theorem Holds.of_contents {r : Ref} (h : ∀ f, M.field σ' r f = M.field σ r f) : Holds r σ σ' := ⟨fun f _ _ => h f, fun f _ hn => by rw [h f]; exact hn, h _⟩

theorem Holds.of_keeps {r : Ref} (h : Keeps σ σ') (ht : There σ r) : Holds r σ σ' := .of_contents fun f => Properties.kept_field h ht f

/-- Nothing that is there stops being there. -/
def Spares (σ σ' : M.Store) : Prop := (∀ r, There σ r → There σ' r) ∧ ∀ r, There σ r → Holds r σ σ'

/-- What may be written to a field so that this is so wherever it is: any value, but to a field of a descriptor, or a buffer. There, only an algorithm, to [[Get]] and [[Set]]. -/
def Spared (f : Name) (v : Value M) : Prop := isProtected f = false ∨ (f = n%"Get" ∨ f = n%"Set") ∧ v ≠ .absent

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
    refine ⟨fun s hs => there_field hs, fun s hs => ⟨fun g hg hn => ?_, fun g hg hn => ?_, ?_⟩⟩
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
    · rw [field_set]
      refine ite_eq_right fun ⟨_, e, _⟩ => ?_
      subst e
      rcases h with h | ⟨h | h, _⟩ <;> first | cases h | exact absurd h (by decide)
  elems σ r vs := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.1 vs) (M.laws.setElems_eq σ r vs) rfl rfl
  elem σ r i v := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.1 i v) (M.laws.setElem_eq σ r i v) rfl rfl
  push σ r v := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.1 v) (M.laws.push_eq σ r v) rfl rfl
  first σ r := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.1) (M.laws.removeFirst_eq σ r) rfl rfl
  prop _ σ r k p := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.1 k p) (M.laws.setProp_eq σ r k p) rfl rfl
  noProp _ σ r k := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.1 k) (M.laws.removeProp_eq σ r k) rfl rfl
  binding σ r n b := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.1 n b) (M.laws.setBinding_eq σ r n b) rfl rfl
  noBinding σ r n := spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.2.1 n) (M.laws.removeBinding_eq σ r n) rfl rfl
  own f h _ := .inl ((show ∀ f ∈ ownFields, isProtected f = false by decide) f h)
  evaluation n _ := .inl (by unfold isProtected isDescribing isSeat; repeat rw [evaluationOf_beq n (by decide)]
                             rfl)

theorem suspended_spares {r : Ref} {fs : List (Frame M.toSorts)} : Spares σ (M.setSuspended σ r fs) :=
  spares_rest (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.2.2 fs) (M.laws.setSuspended_eq σ r fs) rfl rfl

/-! ## Whose a description is -/

theorem claimVar_zero (a : AlgId) : claimVar a 0 = none ∨ claimVar a 0 = some 0 := by
  unfold claimVar
  cases h : claimants.find? fun c => Nat.beq c.alg a && Nat.ble c.first 0 && Nat.ble 0 c.last with
  | none => exact .inl rfl
  | some c =>
    right
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    have : (claimants.all fun c => !Nat.ble c.first 0 || Nat.beq c.var 0) = true := by decide
    have := List.all_eq_true.1 this c hm
    simp only [Bool.and_eq_true] at hp
    rw [hp.1.2, Bool.not_true, Bool.false_or] at this
    exact congrArg some (Nat.eq_of_beq_eq_true this)

/-- The Record in a value, or the object: a write goes to both. -/
def recordIn : Value M → Option Ref
  | .record r | .obj r => some r
  | _ => none

/-- The same, also in a normal completion: what "? _x_" takes out of it. -/
def ownIn : Value M → Option Ref
  | .record r | .obj r => some r
  | .completion t v _ => match Nat.beq t n%"normal" with
    | true => ownIn v
    | false => none
  | _ => none

theorem ownIn_record {v : Value M} {r : Ref} (h : recordIn v = some r) : ownIn v = some r := by
  cases v <;> first | exact h | cases h

/-- From the line 15 on AllocateTypedArray has nothing any more when it got a length. -/
def hasHandedOn (a : AlgId) (pc : Nat) (L : Locals M) : Bool := splits a && Nat.ble 15 pc && isPresent (local? L 3)

/-- The Record or the object that an activation has alone. -/
def claimOf (a : AlgId) (pc : Nat) (L : Locals M) : Option Ref := match claimVar a pc, hasHandedOn a pc L with
  | some x, false => ownIn (local? L x)
  | _, _ => none

theorem claimOf_none {a : AlgId} {pc : Nat} {L : Locals M} (h : claimVar a pc = none) : claimOf a pc L = none := by unfold claimOf; rw [h]

theorem claimOf_some {a : AlgId} {pc : Nat} {L : Locals M} {r : Ref} (h : claimOf a pc L = some r) : ∃ x, claimVar a pc = some x ∧ hasHandedOn a pc L = false ∧ ownIn (local? L x) = some r := by
  unfold claimOf at h
  split at h
  · next x h₁ h₂ => exact ⟨x, h₁, h₂, h⟩
  · cases h

/-- How often an activation has it: once or not at all. -/
def one (r : Ref) : Frame M.toSorts → Nat
  | .alg a pc L _ => if claimOf (M := M) a pc L = some r then 1 else 0
  | .resumed _ _ => 0

/-- How many activations have it that wait, the innermost for a value of the local `d`: what that has already counts nothing. -/
def rest (r : Ref) : (d : Nat) → List (Frame M.toSorts) → Nat
  | _, [] => 0
  | d, .alg a pc L dst :: fs => one r (.alg a pc (setLocal L d .absent) dst) + rest r dst fs
  | _, .resumed _ d :: fs => rest r d fs

/-- How many activations have it. -/
def many (r : Ref) : List (Frame M.toSorts) → Nat
  | [] => 0
  | .alg a pc L dst :: fs => one r (.alg a pc L dst) + rest r dst fs
  | .resumed _ d :: fs => rest r d fs

theorem many_alg {r : Ref} {a : AlgId} {pc dst : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} : many r (.alg a pc L dst :: fs) = one r (.alg a pc L dst) + rest r dst fs := rfl
theorem many_resumed {r c : Ref} {d : Nat} {fs : List (Frame M.toSorts)} : many r (.resumed c d :: fs) = rest r d fs := rfl
theorem many_nil (r : Ref) : many r ([] : List (Frame M.toSorts)) = 0 := rfl

theorem one_le (r : Ref) : ∀ f : Frame M.toSorts, one r f ≤ 1
  | .alg a pc L _ => by show (if claimOf a pc L = some r then 1 else 0) ≤ 1; split <;> omega
  | .resumed _ _ => Nat.zero_le _

theorem one_of {r : Ref} {a : AlgId} {pc dst : Nat} {L : Locals M} (h : claimOf a pc L = some r) : one r (.alg a pc L dst : Frame M.toSorts) = 1 := ite_eq_left h

theorem of_one {r : Ref} {a : AlgId} {pc dst : Nat} {L : Locals M} (h : one r (.alg a pc L dst : Frame M.toSorts) ≠ 0) : claimOf a pc L = some r :=
  Classical.byContradiction fun hn => h (ite_eq_right hn)

theorem one_none {r : Ref} {a : AlgId} {pc dst : Nat} {L : Locals M} (h : claimOf a pc L = none) : one r (.alg a pc L dst : Frame M.toSorts) = 0 := ite_eq_right fun e => by rw [h] at e; cases e

/-- An activation has no more after it than before, when what it has was its own. -/
theorem one_mono {r : Ref} {a : AlgId} {pc pc' dst dst' : Nat} {L L' : Locals M} (h : claimOf a pc' L' = some r → claimOf a pc L = some r) :
    one r (.alg a pc' L' dst' : Frame M.toSorts) ≤ one r (.alg a pc L dst) := by
  by_cases hn : one r (.alg a pc' L' dst' : Frame M.toSorts) = 0
  · omega
  · rw [one_of (h (of_one hn))]; exact one_le _ _

theorem local_set_le {L : Locals M} {d x : Nat} {r : Ref} (h : ownIn (local? (setLocal L d .absent) x) = some r) : local? (setLocal L d .absent) x = local? L x ∧ d ≠ x := by
  by_cases e : d = x
  · subst e
    rcases local_set_self (L := L) (i := d) (v := .absent) with e | e <;> (rw [e] at h; cases h)
  · exact ⟨local?_apart _ e, e⟩

/-- A claim behind a value that comes is the one there was, or one on that value. -/
theorem claim_set {a : AlgId} {pc d : Nat} {L : Locals M} {v : Value M} {r : Ref} (h : claimOf a pc (setLocal L d v) = some r) (h3 : splits a = true → d ≠ 3) :
    claimOf a pc (setLocal L d .absent) = some r ∨ claimVar a pc = some d ∧ ownIn v = some r := by
  obtain ⟨x, hx, hh, ho⟩ := claimOf_some h
  have hand (w : Value M) : hasHandedOn a pc (setLocal L d w) = hasHandedOn a pc L := by
    unfold hasHandedOn
    cases hs : splits a with
    | false => rfl
    | true => rw [local?_apart w (h3 hs)]
  by_cases e : d = x
  · subst e
    rcases local_set_self (L := L) (i := d) (v := v) with e | e <;> rw [e] at ho
    · exact .inr ⟨hx, ho⟩
    · cases ho
  · left
    unfold claimOf
    rw [hx, hand, ← hand v, hh]
    show ownIn (local? (setLocal L d .absent) x) = some r
    rw [local?_apart _ e, ← local?_apart v e]; exact ho

/-- A line that is reached by a condition alone: before it CompletePropertyDescriptor writes a field of the descriptor that is not there, and AllocateTypedArray hands on a TypedArray when it got a
length. -/
def IsAfterTest (P : Machine.Program) (a : AlgId) (pc : Nat) : Prop :=
  (a = n%"CompletePropertyDescriptor" ∧ ∃ p r f e, Machine.fetch P a pc = some ⟨p, .setField r f e⟩ ∧ isDescribing f = true) ∨ splits a = true ∧ pc = 14

/-- An activation that returns what it has alone, if its algorithm is one that does so, and the caller relies on it. -/
def GivesOwn : Frame M.toSorts → Prop
  | .alg a _ L _ => givesItsOwn a = true ∧ (splits a = true → isPresent (local? L 3) = false)
  | .resumed _ _ => False

/-- The frame `f` has been called by an activation that waits there for a value of the local `d`. That is no line behind a condition; and if the local has what is the activation's own, the value is
`f`'s own. -/
def Takes (P : Machine.Program) (f : Frame M.toSorts) (a : AlgId) (pc d : Nat) : Prop := ¬IsAfterTest P a pc ∧ (splits a = true → d ≠ 3) ∧ (claimVar a pc = some d → GivesOwn f)

/-- So it is for the activation that a value comes to. -/
def takesWell (P : Machine.Program) : Frame M.toSorts → List (Frame M.toSorts) → (dst : Nat) → Prop
  | _, [], _ => True
  | f, .alg a pc _ _ :: _, d => Takes P f a pc d
  | _, .resumed c d :: fs, _ => takesWell P (.resumed c d) fs d

/-- And for every activation that waits. -/
def takeWell (P : Machine.Program) : List (Frame M.toSorts) → Prop
  | [] => True
  | .alg a pc L d :: fs => takesWell P (.alg a pc L d) fs d ∧ takeWell P fs
  | .resumed c d :: fs => takesWell P (.resumed c d) fs d ∧ takeWell P fs

/-- What an activation is, as far as the one below it asks: the algorithm, and what it got. -/
def Likes (f g : Frame M.toSorts) : Prop := GivesOwn f → GivesOwn g

theorem takesWell_like {f g : Frame M.toSorts} (h : Likes f g) : ∀ {fs : List (Frame M.toSorts)} {d : Nat}, takesWell P f fs d → takesWell P g fs d
  | [], _, _ => trivial
  | .alg .. :: _, _, ht => ⟨ht.1, ht.2.1, fun e => h (ht.2.2 e)⟩
  | .resumed .. :: _, _, ht => ht

/-- Another line of the same activation is the same for the one below. -/
theorem takesWell_line {a : AlgId} {pc dst d : Nat} (pc' : Nat) {L : Locals M} {fs : List (Frame M.toSorts)} (h : takesWell P (.alg a pc L dst) fs d) : takesWell P (.alg a pc' L dst) fs d :=
  takesWell_like (f := .alg a pc L dst) (g := .alg a pc' L dst) (fun h => h) h

/-- A value that comes to activations brings at most its own. -/
theorem deliver_many {f : Frame M.toSorts} {r : Ref} {v : Value M} : ∀ {fs fs' : List (Frame M.toSorts)} {d : Nat}, takesWell P f fs d → Machine.deliver fs d v = some fs' →
    many r fs' ≤ rest r d fs ∨ GivesOwn f ∧ ownIn v = some r ∧ many r fs' ≤ rest r d fs + 1
  | [], _, _, _, h => by cases h
  | .alg a pc L dst :: fs, _, d, ht, h => by
    cases h
    simp only [many, rest]
    by_cases hone : one r (.alg a pc (setLocal L d v) dst : Frame M.toSorts) = 0
    · left; omega
    have h₁ := one_le r (.alg a pc (setLocal L d v) dst : Frame M.toSorts)
    rcases claim_set (of_one hone) ht.2.1 with h | ⟨h, ho⟩
    · left; rw [one_of h]; omega
    · exact .inr ⟨ht.2.2 h, ho, by omega⟩
  | .resumed c d' :: fs, _, _, ht, h => by
    rcases deliver_many (r := r) (fs := fs) ht h with h | ⟨h, _⟩
    · exact .inl h
    · exact h.elim

/-- One that has nothing in it brings nothing. -/
theorem deliver_less {f : Frame M.toSorts} {r : Ref} {v : Value M} {fs fs' : List (Frame M.toSorts)} {d : Nat} (ht : takesWell P f fs d) (h : Machine.deliver fs d v = some fs') (hv : ¬GivesOwn f ∨ ownIn v = none) :
    many r fs' ≤ rest r d fs := by
  rcases deliver_many (r := r) ht h with h | ⟨hg, ho, _⟩
  · exact h
  · rcases hv with hv | hv
    · exact absurd hg hv
    · rw [hv] at ho; cases ho

theorem deliver_well {v : Value M} : ∀ {fs fs' : List (Frame M.toSorts)} {f : Frame M.toSorts} {d : Nat}, takesWell P f fs d → takeWell P fs → Machine.deliver fs d v = some fs' → takeWell P fs'
  | [], _, _, _, _, _, h => by cases h
  | .alg a pc L dst :: fs, _, _, d, hf, ht, h => by
    cases h
    have like : Likes (.alg a pc L dst : Frame M.toSorts) (.alg a pc (setLocal L d v) dst) := fun hg => by
      obtain ⟨h₁, h₂⟩ : givesItsOwn a = true ∧ (splits a = true → isPresent (local? L 3) = false) := hg
      exact ⟨h₁, fun hs => by rw [local?_apart v (hf.2.1 hs)]; exact h₂ hs⟩
    exact ⟨takesWell_like like ht.1, ht.2⟩
  | .resumed _ _ :: fs, _, _, _, hf, ht, h => deliver_well (fs := fs) hf ht.2 h

/-- The innermost activation that gets one is behind no condition. -/
theorem deliver_rests {v : Value M} {a : AlgId} {pc dst : Nat} {L : Locals M} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)} {f : Frame M.toSorts} {d : Nat}, takesWell P f fs d →
    Machine.deliver fs d v = some (.alg a pc L dst :: gs) → ¬IsAfterTest P a pc
  | [], _, _, _, h => by cases h
  | .alg _ _ _ _ :: fs, _, d, ht, h => by cases h; exact ht.1
  | .resumed _ d' :: fs, _, _, ht, h => deliver_rests (fs := fs) (d := d') ht h

theorem rest_append {r c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)} {d' : Nat}, rest r d' (fs ++ .resumed c d :: gs) = rest r d' fs + rest r d gs
  | [], _ => (Nat.zero_add _).symm
  | .alg .. :: fs, _ => by simp only [List.cons_append, rest]; rw [rest_append (fs := fs)]; omega
  | .resumed .. :: fs, _ => by simp only [List.cons_append, rest]; rw [rest_append (fs := fs)]

theorem many_append {r c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)}, many r (fs ++ .resumed c d :: gs) = many r fs + rest r d gs
  | [] => (Nat.zero_add _).symm
  | .alg .. :: fs => by simp only [List.cons_append, many]; rw [rest_append]; omega
  | .resumed .. :: fs => by simp only [List.cons_append, many]; rw [rest_append]

theorem takesWell_append {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} (hg : takesWell P (.resumed c d) gs d) : ∀ {fs : List (Frame M.toSorts)} {f : Frame M.toSorts} {d' : Nat}, takesWell P f fs d' →
    takesWell P f (fs ++ .resumed c d :: gs) d'
  | [], _, _, _ => hg
  | .alg .. :: _, _, _, h => h
  | .resumed .. :: fs, _, _, h => takesWell_append hg (fs := fs) h

theorem takeWell_append {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} (hg : takesWell P (.resumed c d) gs d) (hg' : takeWell P gs) : ∀ {fs : List (Frame M.toSorts)}, takeWell P fs →
    takeWell P (fs ++ .resumed c d :: gs)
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

theorem takesWell_front {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)} {f : Frame M.toSorts} {d' : Nat}, takesWell P f (fs ++ .resumed c d :: gs) d' → takesWell P f fs d'
  | [], _, _, _ => trivial
  | .alg .. :: _, _, _, h => h
  | .resumed .. :: fs, _, _, h => takesWell_front (fs := fs) h

theorem takeWell_parts {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)}, takeWell P (fs ++ .resumed c d :: gs) → takeWell P fs ∧ takesWell P (.resumed c d) gs d ∧ takeWell P gs
  | [], h => ⟨trivial, h⟩
  | .alg .. :: fs, h => ⟨⟨takesWell_front h.1, (takeWell_parts (fs := fs) h.2).1⟩, (takeWell_parts (fs := fs) h.2).2⟩
  | .resumed .. :: fs, h => ⟨⟨takesWell_front h.1, (takeWell_parts (fs := fs) h.2).1⟩, (takeWell_parts (fs := fs) h.2).2⟩

/-- An error at a limit goes to some of the activations that are there. -/
theorem thrower_well {d : Nat} : ∀ {fs fs' : List (Frame M.toSorts)}, takeWell P fs → Machine.thrower P fs = some (fs', d) →
    (∀ r, rest r d fs' ≤ many r fs ∧ ∀ dst, rest r d fs' ≤ rest r dst fs) ∧ (∃ f, takesWell P f fs' d) ∧ takeWell P fs'
  | [], _, _, h => by cases h
  | .resumed _ _ :: _, _, _, h => by cases h
  | .alg _ _ _ dst :: fs, _, ht, h => by
    unfold Machine.thrower at h
    split at h
    · split at h
      · cases h; exact ⟨fun r => ⟨Nat.le_add_left _ _, fun _ => Nat.le_add_left _ _⟩, ⟨_, ht.1⟩, ht.2⟩
      · obtain ⟨h₁, h₂⟩ := thrower_well ht.2 h
        exact ⟨fun r => ⟨Nat.le_trans ((h₁ r).2 dst) (Nat.le_add_left _ _), fun _ => Nat.le_trans ((h₁ r).2 dst) (Nat.le_add_left _ _)⟩, h₂⟩
      · cases h
    · cases h


/-! ## The check of the code -/

/-- A name that is none of these fields, or one of the two that internal methods have as well, and the intrinsic object %Set%. -/
def isSpared (f : Name) : Bool := !isProtected f || Nat.beq f n%"Get" || Nat.beq f n%"Set"

/-- What is asked of the tables of a program: what they give to those is an algorithm or an object, and no slot of an intrinsic object has such a name. -/
def tablesSpare (P : Machine.Program) : Bool := (P.intrinsics.all fun i => isSpared i.id && i.slots.all fun s => !isProtected s.1) && Everywhere.all (fun ms => ms.all fun m => isSpared m.1) P.objects

/-- What a program's rules are: none of them is an algorithm that is only named, or found only as the internal method of an object. -/
def NamesItsRules (P : Machine.Program) : Prop := ∀ op table n r n', P.sdos.find? op = some table → findRule table n = some (r, n') → isOnlyNamed r.proc = false ∧ isOfItsObject r.proc = false

/-- The algorithms that return what they have alone. -/
def givers : List AlgId := [n%"MakeBasicObject", n%"OrdinaryObjectCreate", n%"OrdinaryCreateFromConstructor", n%"TypedArrayCreate", n%"AllocateTypedArray"]

/-- A program as the check asks for it. -/
structure Minds (P : Machine.Program) : Prop where
  ids : ∀ g q, P.def? g = some (.proc q) → q.id = g
  spares : ∀ {a pc p i}, Machine.fetch P a pc = some ⟨p, i⟩ → sparesAt a pc i = true
  claims : ∀ {a pc p i}, Machine.fetch P a pc = some ⟨p, i⟩ → claimsAt a pc i = true
  owns : ∀ g q, P.def? g = some (.proc q) → takesOwn q = true
  begins : ∀ a, ¬IsAfterTest P a 0
  completes : ∀ {a pc p i}, Machine.fetch P a pc = some ⟨p, i⟩ → ∀ pc' ∈ nexts pc i, ∀ p' r f e, a = n%"CompletePropertyDescriptor" → Machine.fetch P a pc' = some ⟨p', .setField r f e⟩ → isDescribing f = true →
    ∃ x skip, r = .var x ∧ i = .branch (.not (.hasField (.var x) f)) (skip + 1) ∧ pc' = pc + 1
  tables : tablesSpare P = true
  rules : NamesItsRules P
  /-- Those that return what is their own have steps. -/
  gives : ∀ g ∈ givers, ∃ q, P.def? g = some (.proc q)

theorem splits_eq {a : AlgId} (h : splits a = true) : a = n%"AllocateTypedArray" := Nat.eq_of_beq_eq_true h

/-- That is what the kernel finds of each algorithm. -/
theorem Minds.of (ids : ∀ g q, P.def? g = some (.proc q) → q.id = g) (h : ∀ g q, P.def? g = some (.proc q) → minds q = true) (ht : tablesSpare P = true) (rules : NamesItsRules P)
    (gives : ∀ g ∈ givers, ∃ q, P.def? g = some (.proc q)) : Minds P := by
  have proc {a : AlgId} {pc : Nat} {l : Line} (hf : Machine.fetch P a pc = some l) : ∃ q, P.def? a = some (.proc q) := by
    unfold Machine.fetch at hf
    split at hf
    · next q hq => exact ⟨q, hq⟩
    · cases hf
  have parts {a : AlgId} {q : Proc} (hq : P.def? a = some (.proc q)) : everyLine (sparesAt a) 0 q.code.toList = true ∧ everyLine (claimsAt a) 0 q.code.toList = true ∧ takesOwn q = true ∧
      (a = n%"CompletePropertyDescriptor" → beginsWell q = true ∧ everyLine (completesAt q.code.toList) 0 q.code.toList = true) := by
    have hm := h a q hq
    unfold minds at hm
    rw [ids a q hq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
    refine ⟨hm.1.1.1, hm.1.1.2, hm.1.2, fun e => ?_⟩
    have := hm.2.resolve_left (by rw [e]; decide)
    rw [Bool.and_eq_true] at this; exact this
  refine ⟨ids, fun hf => ?_, fun {a pc p i} hf => ?_, fun g q hq => (parts hq).2.2.1, ?_, fun {a pc p i} hf pc' hp p' r f e ha hw hd => ?_, ht, rules, gives⟩
  · obtain ⟨q, hq⟩ := proc hf
    have := everyLine_at (n := 0) (parts hq).1 (fetch_line hq hf)
    rwa [Nat.zero_add] at this
  · obtain ⟨q, hq⟩ := proc hf
    have := everyLine_at (n := 0) (parts hq).2.1 (fetch_line hq hf)
    rwa [Nat.zero_add] at this
  · rintro a (⟨ha, p, r, f, e, hf, hd⟩ | ⟨_, h⟩)
    · obtain ⟨q, hq⟩ := proc hf
      have hb := ((parts hq).2.2.2 ha).1
      have hl := fetch_line hq hf
      unfold beginsWell at hb
      cases hc : q.code.toList with
      | nil => rw [hc] at hl; cases hl
      | cons l ls => rw [hc] at hl hb; cases hl; simp only [hd] at hb; cases hb
    · cases h
  · obtain ⟨q, hq⟩ := proc hf
    have hc := everyLine_at (n := 0) ((parts hq).2.2.2 ha).2 (fetch_line hq hf)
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
  have at_ {i : Intrinsic} (hi : i ∈ P.intrinsics) : isSpared i.id = true ∧ ∀ s ∈ i.slots, isProtected s.1 = false := by
    have := List.all_eq_true.1 h.1 i hi
    rw [Bool.and_eq_true] at this
    exact ⟨this.1, fun s hs => by simpa using List.all_eq_true.1 this.2 s hs⟩
  exact ⟨trivial, fun i hi o => spared_of (at_ hi).1 nofun, fun i hi s hs v => .inl ((at_ hi).2 s hs),
    fun kind ms hk m hm => spared_of (List.all_eq_true.1 (Lines.find?_all (p := fun ms => ms.all fun m => isSpared m.1) h.2 hk) m hm) nofun, fun v => .inl rfl⟩

/-! ## What is so of a configuration -/

/-- The object that an activation has alone has no buffer. -/
def Seats (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) : Prop := describes a = false → ∀ r, claimOf a pc L = some r → Seatless σ r

def Sits (σ : M.Store) : Frame M.toSorts → Prop
  | .alg a pc L _ => Seats σ a pc L
  | .resumed _ _ => True

/-- The same of activations that wait, the innermost for a value of the local `d`. -/
def sitAll (σ : M.Store) : (d : Nat) → List (Frame M.toSorts) → Prop
  | _, [] => True
  | d, .alg a pc L dst :: fs => Sits σ (.alg a pc (setLocal L d .absent) dst) ∧ sitAll σ dst fs
  | _, .resumed _ d :: fs => sitAll σ d fs

/-- And of activations of which the innermost runs. -/
def sitWell (σ : M.Store) : List (Frame M.toSorts) → Prop
  | [] => True
  | .alg a pc L dst :: fs => Sits σ (.alg a pc L dst) ∧ sitAll σ dst fs
  | .resumed _ d :: fs => sitAll σ d fs

/-- An object that somebody has alone stays without a buffer where the value is the same. -/
theorem Sits.holds {f : Frame M.toSorts} (h : Sits σ f) (hh : ∀ r, 0 < one r f → Holds r σ σ') : Sits σ' f := by
  cases f with
  | resumed => trivial
  | alg a pc L dst => exact fun hd r hr => (hh r (by rw [one_of hr]; exact Nat.one_pos)).seatless (h hd r hr)

theorem sitAll_holds : ∀ {fs : List (Frame M.toSorts)} {d : Nat}, sitAll σ d fs → (∀ r, 0 < rest r d fs → Holds r σ σ') → sitAll σ' d fs
  | [], _, _, _ => trivial
  | .alg .. :: fs, _, h, hh => ⟨h.1.holds fun r hr => hh r (by simp only [rest]; omega), sitAll_holds h.2 fun r hr => hh r (by simp only [rest]; omega)⟩
  | .resumed .. :: fs, _, h, hh => sitAll_holds (fs := fs) h hh

theorem sitWell_holds {fs : List (Frame M.toSorts)} (h : sitWell σ fs) (hh : ∀ r, 0 < many r fs → Holds r σ σ') : sitWell σ' fs := by
  cases fs with
  | nil => trivial
  | cons f fs => cases f with
    | alg => exact ⟨h.1.holds fun r hr => hh r (by simp only [many]; omega), sitAll_holds h.2 fun r hr => hh r (by simp only [many]; omega)⟩
    | resumed => exact sitAll_holds h hh

theorem sitAll_append {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} (hg : sitAll σ d gs) : ∀ {fs : List (Frame M.toSorts)} {d' : Nat}, sitAll σ d' fs → sitAll σ d' (fs ++ .resumed c d :: gs)
  | [], _, _ => hg
  | .alg .. :: fs, _, h => ⟨h.1, sitAll_append hg (fs := fs) h.2⟩
  | .resumed .. :: fs, _, h => sitAll_append hg (fs := fs) h

theorem sitWell_append {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} (hg : sitAll σ d gs) {fs : List (Frame M.toSorts)} (h : sitWell σ fs) : sitWell σ (fs ++ .resumed c d :: gs) := by
  cases fs with
  | nil => exact hg
  | cons f fs => cases f with
    | alg => exact ⟨h.1, sitAll_append hg h.2⟩
    | resumed => exact sitAll_append hg h

theorem sitAll_parts {c : Ref} {d : Nat} {gs : List (Frame M.toSorts)} : ∀ {fs : List (Frame M.toSorts)} {d' : Nat}, sitAll σ d' (fs ++ .resumed c d :: gs) → sitAll σ d' fs ∧ sitAll σ d gs
  | [], _, h => ⟨trivial, h⟩
  | .alg .. :: fs, _, h => ⟨⟨h.1, (sitAll_parts (fs := fs) h.2).1⟩, (sitAll_parts (fs := fs) h.2).2⟩
  | .resumed .. :: fs, _, h => sitAll_parts (fs := fs) h

theorem sitWell_front {c : Ref} {d : Nat} {gs fs : List (Frame M.toSorts)} (h : sitWell σ (fs ++ .resumed c d :: gs)) : sitWell σ fs := by
  cases fs with
  | nil => trivial
  | cons f fs => cases f with
    | alg => exact ⟨h.1, (sitAll_parts h.2).1⟩
    | resumed => exact (sitAll_parts h).1

/-- A value that comes to activations brings an object without a buffer, if it brings one. -/
theorem deliver_sits {f : Frame M.toSorts} {v : Value M} (hv : GivesOwn f → ∀ r, ownIn v = some r → Seatless σ r) : ∀ {fs fs' : List (Frame M.toSorts)} {d : Nat}, takesWell P f fs d → sitAll σ d fs →
    Machine.deliver fs d v = some fs' → sitWell σ fs'
  | [], _, _, _, _, h => by cases h
  | .alg a pc L dst :: fs, _, d, ht, hs, h => by
    cases h
    refine ⟨fun hd r hr => ?_, hs.2⟩
    rcases claim_set hr ht.2.1 with h | ⟨h, ho⟩
    · exact hs.1 hd r h
    · exact hv (ht.2.2 h) r ho
  | .resumed c d' :: fs, _, _, ht, hs, h => deliver_sits (f := .resumed c d') (fun h => h.elim) (fs := fs) ht hs h

theorem thrower_sits {d : Nat} : ∀ {fs fs' : List (Frame M.toSorts)} {dst : Nat}, sitAll σ dst fs → Machine.thrower P fs = some (fs', d) → sitAll σ d fs'
  | [], _, _, _, h => by cases h
  | .resumed _ _ :: _, _, _, _, h => by cases h
  | .alg _ _ _ dst :: fs, _, _, hs, h => by
    unfold Machine.thrower at h
    split at h
    · split at h
      · cases h; exact hs.2
      · exact thrower_sits hs.2 h
      · cases h
    · cases h

/-- What a condition has shown, where a line is reached by it alone. -/
def Tested (P : Machine.Program) (σ : M.Store) (fs : List (Frame M.toSorts)) : Prop := ∀ {a pc L dst below}, fs = .alg a pc L dst :: below →
  (a = n%"CompletePropertyDescriptor" → ∀ p r f e, Machine.fetch P a pc = some ⟨p, .setField r f e⟩ → isDescribing f = true → ∃ x, r = .var x ∧ ∀ s, recordIn (local? L x) = some s → M.field σ s f = .absent) ∧
    (splits a = true → pc = 14 → isPresent (local? L 3) = true)

theorem Tested.of_rests {σ : M.Store} {fs : List (Frame M.toSorts)} (h : ∀ {a pc L dst below}, fs = .alg a pc L dst :: below → ¬IsAfterTest P a pc) : Tested P σ fs := fun e =>
  ⟨fun ha p r f e' hf hd => absurd (.inl ⟨ha, p, r, f, e', hf, hd⟩) (h e), fun hs hp => absurd (.inr ⟨hs, hp⟩) (h e)⟩

/-- What is an activation's alone is there, and in no other activation, be it one that waits or one of a suspended execution context. A local that has it gets a value only from an activation that
returns its own, an object that somebody has alone has no buffer, and a line behind a condition is reached only when that holds. -/
structure Alone (P : Machine.Program) (σ : M.Store) (fs : List (Frame M.toSorts)) : Prop where
  here : ∀ r, 0 < many r fs → There σ r
  asleep : ∀ s r, 0 < many r (M.suspended σ s) → There σ r
  once : ∀ s r, many r fs + many r (M.suspended σ s) ≤ 1
  apart : ∀ s t r, s ≠ t → many r (M.suspended σ s) + many r (M.suspended σ t) ≤ 1
  well : takeWell P fs
  wells : ∀ s, takeWell P (M.suspended σ s)
  sits : sitWell σ fs
  sitting : ∀ s, sitWell σ (M.suspended σ s)
  starts : ∀ s {a pc L d below}, M.suspended σ s = .alg a pc L d :: below → ¬IsAfterTest P a pc
  tested : Tested P σ fs

/-- What a step leaves: the same again, and what the other activations have alone stays as it is. -/
structure LeavesAlone (P : Machine.Program) (σ σ' : M.Store) (fs fs' : List (Frame M.toSorts)) : Prop where
  alone : Alone P σ' fs'
  there : ∀ r, There σ r → There σ' r
  /-- What the innermost activation has not alone, if it is there, stays what it is. -/
  holds : ∀ r, There σ r → (∀ f below, fs = f :: below → one r f = 0) → Holds r σ σ'

/-- A host changes no activation that waits, and nothing that is there. It goes on as no algorithm that is only named, or found only as the internal method of an object. -/
structure HostSpares (H : HostOps M) : Prop where
  value : ∀ {a args k σ h v σ' h'}, H.op a args k σ h = .value v σ' h' → Calm σ σ' ∧ Spares σ σ'
  call : ∀ {a args k σ h b bs σ' h'}, H.op a args k σ h = .call b bs σ' h' → (Calm σ σ' ∧ Spares σ σ') ∧ isOnlyNamed b = false ∧ isOfItsObject b = false
  choice : ∀ {a args k σ h answer x v σ' h'}, H.op a args k σ h = .choose answer → answer x = some (v, σ', h') → Calm σ σ' ∧ Spares σ σ'

theorem Spares.of_grows (h : Grows σ σ') : Spares σ σ' := spares_written.grows h

theorem Spares.trans (h : Spares σ σ₁) (h' : Spares σ₁ σ₂) : Spares σ σ₂ := spares_written.trans h h'

section
variable {a : AlgId} {pc pc' dst : Nat} {L L' : Locals M} {fs fs' : List (Frame M.toSorts)} {p : StepPath} {i : Instr}

/-- An activation at its first line has nothing alone, or its first argument. -/
theorem begins_claim {a : AlgId} {L : Locals M} {r : Ref} (h : claimOf a 0 L = some r) : claimVar a 0 = some 0 ∧ ownIn (local? L 0) = some r := by
  obtain ⟨x, hx, _, ho⟩ := claimOf_some h
  rcases claimVar_zero a with h | h <;> rw [h] at hx <;> cases hx
  exact ⟨h, ho⟩

/-- Only those that are only named have something from the beginning. -/
theorem begins_named {a : AlgId} (h : claimVar a 0 ≠ none) : isOnlyNamed a = true ∧ describes a = false := by
  unfold claimVar at h
  cases hc : claimants.find? fun c => Nat.beq c.alg a && Nat.ble c.first 0 && Nat.ble 0 c.last with
  | none => rw [hc] at h; exact absurd rfl h
  | some c =>
    have hm := List.mem_of_find?_eq_some hc
    have hp := List.find?_some hc
    simp only [Bool.and_eq_true] at hp
    have e := Nat.eq_of_beq_eq_true hp.1.1
    have : (claimants.all fun c => !Nat.ble c.first 0 || isOnlyNamed c.alg && !describes c.alg) = true := by decide
    have := List.all_eq_true.1 this c hm
    rw [hp.1.2, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', e] at this
    exact this

/-- So nothing that is found otherwise has anything when it begins. -/
theorem begins_free {a : AlgId} {L : Locals M} {d : Nat} {r : Ref} (h : isOnlyNamed a = false) : one r (.alg a 0 L d : Frame M.toSorts) = 0 := by
  refine Classical.byContradiction fun hn => ?_
  have := (begins_named (by rw [(begins_claim (of_one hn)).1]; exact nofun)).1
  rw [h] at this; cases this

theorem begins_sits {a : AlgId} {L : Locals M} (h : isOnlyNamed a = false) : Seats σ a 0 L := fun _ r hr => by
  have := (begins_named (by rw [(begins_claim hr).1]; exact nofun)).1
  rw [h] at this; cases this
end

section
variable {a : AlgId} {pc pc' dst : Nat} {L L' : Locals M} {fs fs' : List (Frame M.toSorts)} {p : StepPath} {i : Instr}

/-- Nothing is new but what the innermost activation has made, and an execution context that has not begun. -/
theorem Alone.of (hm : Minds P) (h : Alone P σ fs) (there : ∀ r, There σ r → There σ' r) (new : ∀ r, many r fs' ≤ many r fs ∨ ¬There σ r ∧ There σ' r ∧ many r fs' ≤ 1)
    (waits : ∀ s, M.suspended σ' s = M.suspended σ s ∨ ∃ b L, M.suspended σ' s = [.alg b 0 L 0] ∧ isOnlyNamed b = false) (well : takeWell P fs') (sits : sitWell σ' fs')
    (holds : ∀ s r, 0 < many r (M.suspended σ s) → Holds r σ σ') (tested : Tested P σ' fs') : Alone P σ' fs' := by
  have none_ {b : AlgId} {L : Locals M} {r : Ref} (hb : isOnlyNamed b = false) : many r [(.alg b 0 L 0 : Frame M.toSorts)] = 0 := by simp only [many, rest, begins_free hb]
  have gone (s r : Ref) (hr : ¬There σ r) : many r (M.suspended σ s) = 0 := Nat.eq_zero_of_not_pos fun hp => hr (h.asleep s r hp)
  refine ⟨fun r hr => ?_, fun s r hr => ?_, fun s r => ?_, fun s t r hst => ?_, well, fun s => ?_, sits, fun s => ?_, fun {s a pc L d below} e => ?_, tested⟩
  · rcases new r with hn | ⟨_, hn, _⟩
    · exact there r (h.here r (Nat.lt_of_lt_of_le hr hn))
    · exact hn
  · rcases waits s with e | ⟨b, L, e, hb⟩
    · rw [e] at hr; exact there r (h.asleep s r hr)
    · rw [e, none_ hb] at hr; cases hr
  · have h₁ := h.once s r
    rcases waits s with e | ⟨b, L, e, hb⟩ <;> rw [e]
    · rcases new r with hn | ⟨hr, _, hn⟩
      · omega
      · rw [gone s r hr]; omega
    · rw [none_ hb]
      rcases new r with hn | ⟨hr, _, hn⟩ <;> omega
  · have h₁ := h.apart s t r hst
    rcases waits s with e | ⟨b, L, e, hb⟩ <;> rcases waits t with e' | ⟨b', L', e', hb'⟩ <;> rw [e, e']
    · exact h₁
    · rw [none_ hb']; omega
    · rw [none_ hb]; omega
    · rw [none_ hb, none_ hb']; omega
  · rcases waits s with e | ⟨b, L, e, _⟩ <;> rw [e]
    · exact h.wells s
    · exact ⟨trivial, trivial⟩
  · rcases waits s with e | ⟨b, L, e, hb⟩ <;> rw [e]
    · exact sitWell_holds (h.sitting s) fun r hr => holds s r hr
    · exact ⟨begins_sits hb, trivial⟩
  · rcases waits s with e' | ⟨b, L', e', _⟩ <;> rw [e'] at e
    · exact h.starts s e
    · cases e; exact hm.begins _

/-- The activations of a context that goes on are in front of the others now, and no more in the context. -/
theorem Alone.moved {q : Ref} {σ : M.Store} {fs fs' : List (Frame M.toSorts)} (h : Alone P σ fs) (spares : Spares σ σ') (new : ∀ r, many r fs' ≤ many r (M.suspended σ q) + many r fs)
    (waits : ∀ s, M.suspended σ' s = M.suspended σ s ∧ s ≠ q ∨ M.suspended σ' s = []) (well : takeWell P fs') (sits : sitWell σ' fs') (tested : Tested P σ' fs') : Alone P σ' fs' := by
  refine ⟨fun r hr => ?_, fun s r hr => ?_, fun s r => ?_, fun s t r hst => ?_, well, fun s => ?_, sits, fun s => ?_, fun {s a pc L d below} e => ?_, tested⟩
  · have hn := new r
    by_cases hf : 0 < many r fs
    · exact spares.1 r (h.here r hf)
    · exact spares.1 r (h.asleep q r (by omega))
  · rcases waits s with ⟨e, _⟩ | e <;> rw [e] at hr
    · exact spares.1 r (h.asleep s r hr)
    · cases hr
  · have hn := new r
    have h₁ := h.once q r
    rcases waits s with ⟨e, hs⟩ | e <;> rw [e]
    · have h₂ := h.once s r
      have h₃ := h.apart s q r hs
      omega
    · rw [many_nil]; omega
  · have h₁ := h.apart s t r hst
    rcases waits s with ⟨e, _⟩ | e <;> rcases waits t with ⟨e', _⟩ | e' <;> rw [e, e'] <;> first | omega | (simp only [many_nil]; omega)
  · rcases waits s with ⟨e, _⟩ | e <;> rw [e]
    · exact h.wells s
    · trivial
  · rcases waits s with ⟨e, _⟩ | e <;> rw [e]
    · exact sitWell_holds (h.sitting s) fun r hr => spares.2 r (h.asleep s r hr)
    · trivial
  · rcases waits s with ⟨e', _⟩ | e' <;> rw [e'] at e
    · exact h.starts s e
    · cases e

/-- At the beginning there is one activation at its first instruction, and nothing waits. -/
theorem Alone.start (hm : Minds P) {d : Nat} (hn : isOnlyNamed a = false) (hw : ∀ r, M.suspended σ r = []) : Alone P σ [.alg a 0 L d] where
  here r h := by simp only [many, rest, begins_free hn] at h; omega
  asleep s r h := by rw [hw] at h; exact absurd h (Nat.lt_irrefl _)
  once s r := by rw [hw]; simp only [many, rest, begins_free hn]; omega
  apart s t r _ := by rw [hw, hw]; exact Nat.zero_le _
  well := ⟨trivial, trivial⟩
  wells s := by rw [hw]; trivial
  sits := ⟨begins_sits hn, trivial⟩
  sitting s := by rw [hw]; trivial
  starts s _ _ _ _ _ e := by rw [hw] at e; cases e
  tested := Tested.of_rests fun h => by injection h with h _; injection h with h₁ h₂; subst h₁ h₂; exact hm.begins _

/-! ### Lines that come next -/

/-- What the check says of an instruction and the line behind it. -/
structure Next1 (a : AlgId) (pc : Nat) (i : Instr) (pc' : Nat) : Prop where
  hands : handsOn a pc i = true
  returns : givesItsOwn a = true → returnsItsOwn a pc i = true
  splits : splits a = true → leavesAlone 3 .record i = true ∧ (15 ≤ pc → 15 ≤ pc') ∧ (pc' = 14 → ∃ skip, i = .branch (.not (.isPresent (.var 3))) skip ∧ pc' = pc + 1 + skip ∧ skip ≠ 0)
  /-- There the activation has nothing alone; or what it had; or what has just been made; or what its callee has returned, which was alone there; or what was in a normal completion that it had. -/
  next : claimVar a pc' = none ∨ (∃ x, claimVar a pc = some x ∧ claimVar a pc' = some x ∧ leavesAlone x .record i = true) ∨
    ∃ x, claimVar a pc' = some x ∧ ((∃ es, i = .eval x (.prim .newRecord es) ∨ i = .eval x (.prim .newObject es) ∨ describes a = true ∧ i = .eval x (.prim .copy es)) ∨
      (∃ g args, i = .call x (.alg g) args ∧ givesItsOwn g = true ∧ (Invariants.splits g = true → args.length = 3)) ∨ ∃ y, i = .returnIfAbrupt x (.var y) ∧ claimVar a pc = some y)

theorem line_claims (hm : Minds P) (hf : Machine.fetch P a pc = some ⟨p, i⟩) : handsOn a pc i = true ∧ (givesItsOwn a = true → returnsItsOwn a pc i = true) := by
  have h := hm.claims hf
  unfold claimsAt at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, fun hg => h.1.1.2.resolve_left (by rw [hg]; exact nofun)⟩

theorem next_line (hm : Minds P) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hp : pc' ∈ nexts pc i) : Next1 a pc i pc' := by
  obtain ⟨hands, returns⟩ := line_claims hm hf
  have h := hm.claims hf
  unfold claimsAt at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨hands, returns, fun hs => ?_, ?_⟩
  · have hsp := h.1.2.resolve_left (by rw [hs]; exact nofun)
    unfold splitsAt at hsp
    rw [Bool.and_eq_true] at hsp
    have hn := List.all_eq_true.1 hsp.2 pc' hp
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hn
    refine ⟨hsp.1, fun hle => hn.1.elim (fun h => by rw [Nat.ble_eq_true_of_le hle] at h; cases h) Nat.le_of_ble_eq_true, fun e => ?_⟩
    have := hn.2.resolve_left (by rw [e]; exact nofun)
    split at this
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
      obtain rfl := Nat.eq_of_beq_eq_true h₁
      exact ⟨_, rfl, Nat.eq_of_beq_eq_true h₃, fun e => by rw [e] at h₂; cases h₂⟩
    · cases this
  · have hn := List.all_eq_true.1 h.2 pc' hp
    cases hx : claimVar a pc' with
    | none => exact .inl rfl
    | some x =>
      right
      simp only [hx, Bool.or_eq_true] at hn
      rcases hn with hn | hn
      · left
        split at hn
        · next y hy =>
          rw [Bool.and_eq_true] at hn
          obtain rfl := Nat.eq_of_beq_eq_true hn.1
          exact ⟨x, hy, rfl, hn.2⟩
        · cases hn
      · refine .inr ⟨x, rfl, ?_⟩
        split at hn
        · rw [Nat.eq_of_beq_eq_true hn]; exact .inl ⟨_, .inl rfl⟩
        · rw [Nat.eq_of_beq_eq_true hn]; exact .inl ⟨_, .inr (.inl rfl)⟩
        · rw [Bool.and_eq_true] at hn; rw [Nat.eq_of_beq_eq_true hn.1]; exact .inl ⟨_, .inr (.inr ⟨hn.2, rfl⟩)⟩
        · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hn
          obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hn
          rw [Nat.eq_of_beq_eq_true h₁]
          exact .inr (.inl ⟨_, _, rfl, h₂, fun hs => Nat.eq_of_beq_eq_true (h₃.resolve_left (by rw [hs]; exact nofun))⟩)
        · rw [Bool.and_eq_true] at hn
          obtain ⟨h₁, h₂⟩ := hn
          split at h₂
          · next z hz => rw [Nat.eq_of_beq_eq_true h₁, Nat.eq_of_beq_eq_true h₂]; exact .inr (.inr ⟨z, rfl, hz⟩)
          · cases h₂
        · cases hn

/-- AllocateTypedArray has handed on no more before a line than behind it. -/
theorem handed_back (hn : Next1 a pc i pc') (hl : splits a = true → local? L' 3 = local? L 3) (h : hasHandedOn a pc' L' = false) : hasHandedOn a pc L = false := by
  unfold hasHandedOn at h ⊢
  cases hs : splits a with
  | false => rfl
  | true =>
    simp only [hs, Bool.true_and, hl hs] at h ⊢
    cases hp : Nat.ble 15 pc with
    | false => rfl
    | true => rw [Nat.ble_eq_true_of_le ((hn.splits hs).2.1 (Nat.le_of_ble_eq_true hp)), Bool.true_and] at h; rw [h]; rfl

/-- At the next line an activation that gets no value has what it had, or nothing. -/
theorem claim_back {r : Ref} (hn : Next1 a pc i pc') (hl : ∀ x, leavesAlone x .record i = true → local? L' x = local? L x) (hi : ∀ d e, i ≠ .eval d e ∧ i ≠ .returnIfAbrupt d e) (hc : ∀ d g args, i ≠ .call d (.alg g) args ∨ local? L' d = .absent)
    (h : claimOf a pc' L' = some r) : claimOf a pc L = some r := by
  obtain ⟨x, hx, hh, ho⟩ := claimOf_some h
  rcases hn.next with h' | ⟨y, h₁, h₂, h₃⟩ | ⟨y, h₁, ⟨_, h₂ | h₂ | ⟨_, h₂⟩⟩ | ⟨g, args, h₂, _⟩ | ⟨_, h₂, _⟩⟩
  · rw [h'] at hx; cases hx
  · rw [h₂] at hx; cases hx
    unfold claimOf
    rw [h₁, handed_back hn (fun hs => hl 3 (hn.splits hs).1) hh]
    show ownIn (local? L x) = some r
    rw [← hl x h₃]; exact ho
  · exact absurd h₂ (hi _ _).1
  · exact absurd h₂ (hi _ _).1
  · exact absurd h₂ (hi _ _).1
  · rw [h₁] at hx; cases hx
    rcases hc x g args with h' | h'
    · exact absurd h₂ h'
    · rw [h'] at ho; cases ho
  · exact absurd h₂ (hi _ _).2

/-- An activation that waits behind a call, or for another context, has what it had. -/
theorem waits_one {d : Nat} {r : Ref} (hm : Minds P) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hp : pc + 1 ∈ nexts pc i) (hi : ∀ d e, i ≠ .eval d e ∧ i ≠ .returnIfAbrupt d e) (hd : ∀ x, leavesAlone x .record i = true → d ≠ x)
    (hc : ∀ d' f args, i = .call d' f args → d' = d) : one r (.alg a (pc + 1) (setLocal L d .absent) dst : Frame M.toSorts) ≤ one r (.alg a pc L dst) := by
  refine one_mono fun h => claim_back (next_line hm hf hp) (fun x hx => local?_apart _ (hd x hx)) hi (fun d' g args => ?_) h
  by_cases e : i = .call d' (.alg g) args
  · right
    rw [hc _ _ _ e]
    rcases local_set_self (L := L) (i := d) (v := .absent) with e | e <;> rw [e]
  · exact .inl e

/-- A call, or a wait for another context, is followed by a line that a value can come to: `f` is what has been called. -/
theorem takes_after {d : Nat} {f : Frame M.toSorts} (hm : Minds P) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hp : pc + 1 ∈ nexts pc i) (hi : ∀ x, leavesAlone x .record i = true → d ≠ x)
    (he : ∀ d e, i ≠ .eval d e ∧ i ≠ .returnIfAbrupt d e) (hb : ∀ t skip, i ≠ .branch t skip) (hg : ∀ g args, i = .call d (.alg g) args → givesItsOwn g = true → (splits g = true → args.length = 3) → GivesOwn f) : Takes P f a (pc + 1) d := by
  have hn := next_line hm hf hp
  refine ⟨?_, fun hs => hi 3 (hn.splits hs).1, fun h => ?_⟩
  · rintro (⟨ha, p', r, f, e, hw, hd⟩ | ⟨hs, h⟩)
    · obtain ⟨_, _, _, h', _⟩ := hm.completes hf _ hp p' r f e ha hw hd
      exact hb _ _ h'
    · obtain ⟨_, h', _⟩ := (hn.splits hs).2.2 h
      exact hb _ _ h'
  · rcases hn.next with h' | ⟨y, _, h₂, h₃⟩ | ⟨y, h₁, ⟨es, h₂ | h₂ | ⟨_, h₂⟩⟩ | ⟨g, args, h₂, h₃, h₄⟩ | ⟨z, h₂, _⟩⟩
    · rw [h'] at h; cases h
    · rw [h₂] at h; cases h; exact absurd rfl (hi _ h₃)
    · exact absurd h₂ (he _ _).1
    · exact absurd h₂ (he _ _).1
    · exact absurd h₂ (he _ _).1
    · rw [h₁] at h; cases h; exact hg g args h₂ h₃ h₄
    · exact absurd h₂ (he _ _).2

theorem call_alone {d x : Nat} {f : Callee} {args : List Exp} (h : leavesAlone x .record (.call d f args) = true) : d ≠ x := by
  have h : (!Nat.beq d x && !decide (Known.record = .new) && !decide (Known.record = .seatless)) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact ne_of_not_beq h.1.1

end

/-! ### An instruction that stays in its activation -/

section
variable {a : AlgId} {pc pc' dst : Nat} {L L' : Locals M} {fs fs' : List (Frame M.toSorts)} {p : StepPath} {i : Instr}

/-- That a record has no such field, which the condition before a write of CompletePropertyDescriptor asks: a test of it changes nothing, and where it holds the field is absent. -/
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

/-- "is present". -/
theorem test_present {E : Env M} {x : Nat} : test E L (.not (.isPresent (.var x))) σ = .ok (!isPresent (local? L x)) σ := rfl

/-- A write to another Record, or to a field of a description that is not there, changes nothing that somebody relies on. -/
theorem put_holds {r y : Ref} {f : Name} {v : Value M} (h : r ≠ y ∨ f ≠ n%"ViewedArrayBuffer" ∧ M.field σ r f = .absent) : Holds r σ (M.setField σ y f v) := by
  have at_ (g : Name) (hn : M.field σ r g ≠ .absent) : M.field (M.setField σ y f v) r g = M.field σ r g := by
    rw [field_set]
    refine ite_eq_right fun ⟨e, e', _⟩ => ?_
    subst e'
    exact h.elim (fun h => h e) fun h => hn h.2
  refine ⟨fun g _ hn => at_ g hn, fun g _ hn => by rw [at_ g hn]; exact hn, ?_⟩
  rw [field_set]
  exact ite_eq_right fun ⟨e, e', _⟩ => h.elim (fun h => h e) fun h => h.1 e'.symm

/-- What the check says of the names that an action gets. -/
theorem component_named {args : List Exp} (h : sparesAt a pc (.act .setComponent args) = true) : ∃ r f e, args = [r, .lit (.enum f), e] ∧ isProtected f = false := by
  unfold sparesAt at h
  split at h <;> first
    | (next h' => cases h'; done)
    | (next h' => cases h'; exact ⟨_, _, _, rfl, by simpa using h⟩)
    | (cases h; done)
    | (rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇; first | exact (h₁ _ rfl).elim | exact (h₂ _ rfl).elim | exact (h₃ _ rfl).elim | exact (h₄ _ rfl).elim | exact (h₅ _ rfl).elim | exact (h₆ _ rfl).elim | exact (h₇ _ rfl).elim)

theorem removed_named {args : List Exp} (h : sparesAt a pc (.act .removeField args) = true) : ∃ r f, args = [r, .lit (.enum f)] ∧ isProtected f = false := by
  unfold sparesAt at h
  split at h <;> first
    | (next h' => cases h'; done)
    | (next h' => cases h'; exact ⟨_, _, rfl, by simpa using h⟩)
    | (cases h; done)
    | (rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇; first | exact (h₁ _ rfl).elim | exact (h₂ _ rfl).elim | exact (h₃ _ rfl).elim | exact (h₄ _ rfl).elim | exact (h₅ _ rfl).elim | exact (h₆ _ rfl).elim | exact (h₇ _ rfl).elim)

theorem method_named {args : List Exp} (h : sparesAt a pc (.act .setInternalMethod args) = true) : ∃ r m e, args = [r, .lit (.field m), e] ∧ (isProtected m = false ∨ m = n%"Get" ∨ m = n%"Set") := by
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

/-- What an instruction leaves that stays in its activation. -/
structure Left (a : AlgId) (pc : Nat) (L : Locals M) (pc' : Nat) (σ σ' : M.Store) : Prop where
  calm : Calm σ σ'
  there : ∀ r, There σ r → There σ' r
  holds : ∀ r, There σ r → claimOf a pc L ≠ some r → Holds r σ σ'
  /-- Who still has an object alone has given it no buffer. -/
  seat : claimVar a pc' ≠ none → ∀ r, There σ r → M.field σ' r n%"ViewedArrayBuffer" = M.field σ r n%"ViewedArrayBuffer"

/-- What an instruction does to the store that stays in its activation: what the activation has not alone stays what it is. -/
theorem own_spares (ha : Answers M) (hh : HostSpares H) (hm : Minds P) (ht : Tested P σ (.alg a pc L dst :: fs)) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hr : ∀ args, i ≠ .act .setResumption args)
    (ho : Own P H i pc L σ pc' L' σ') : Left a pc L pc' σ σ' := by
  have hs := hm.spares hf
  obtain ⟨E, hE, ho⟩ := ho
  have more {σ₁ σ' : M.Store} (hg : Grows σ σ₁) (hc : Calm σ₁ σ') (hs : Spares σ₁ σ') : Left a pc L pc' σ σ' :=
    have hs := (Spares.of_grows hg).trans hs
    ⟨(Calm.of_grows hg).trans hc, hs.1, fun r hr _ => hs.2 r hr, fun _ r hr => (hs.2 r hr).seat⟩
  have grown {σ' : M.Store} (hg : Grows σ σ') : Left a pc L pc' σ σ' := more hg (.refl _) (spares_written.refl _)
  cases i with
  | eval d e => obtain ⟨v, he, _, _⟩ := ho; exact grown (grows_ok (eval_adds ha _ _ _ _) he)
  | setField r f e =>
    obtain ⟨v, σ₁, hpc, _, ho⟩ := ho
    obtain ⟨y, hy, he, rfl⟩ : ∃ y, (∃ w, recordIn w = some y ∧ evalAll E L [r, e] σ = .ok [w, v] σ₁) ∧ True ∧ σ' = M.setField σ₁ y f v := by
      rcases ho with ⟨y, he, e⟩ | ⟨y, he, _, e⟩
      · exact ⟨y, ⟨_, rfl, he⟩, trivial, e⟩
      · exact ⟨y, ⟨_, rfl, he⟩, trivial, e⟩
    obtain ⟨w, hw, he⟩ := hy
    have hg : Grows σ σ₁ := grows_ok (evalAll_adds ha _ _ _ _) he
    have hsp := Spares.of_grows hg
    -- the Record is the one in a local
    have at_ {x : Nat} (e : r = .var x) : recordIn (local? L x) = some y := by
      subst e
      obtain ⟨u, σ₂, ws, h₀, _, h₂⟩ := evalAll_cons_ok he
      injection h₂ with h₂ _
      obtain ⟨e', _⟩ := eval_var_ok h₀
      rw [e', ← h₂]; exact hw
    unfold sparesAt at hs
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hs
    by_cases hd : isProtected f = false
    · exact more hg (setField_calm _ _ _ _) (spares_written.field _ _ (.inl hd))
    -- a write to another field than that of the buffer
    have elsewhere (hn : f ≠ n%"ViewedArrayBuffer") (s : Ref) (hs' : There σ s) : M.field (M.setField σ₁ y f v) s n%"ViewedArrayBuffer" = M.field σ s n%"ViewedArrayBuffer" := by
      rw [field_set, ite_eq_right fun ⟨_, e, _⟩ => hn e.symm]; exact (hsp.2 s hs').seat
    have left_ (hold : ∀ s, There σ s → claimOf a pc L ≠ some s → s ≠ y ∨ f ≠ n%"ViewedArrayBuffer" ∧ M.field σ₁ s f = .absent) (hseat : claimVar a pc' ≠ none → f ≠ n%"ViewedArrayBuffer") :
        Left a pc L pc' σ (M.setField σ₁ y f v) :=
      ⟨(Calm.of_grows hg).trans (setField_calm _ _ _ _), fun s hs' => there_field (hsp.1 s hs'), fun s hs' hone => (hsp.2 s hs').trans (put_holds (hold s hs' hone)), fun hn s hs' => elsewhere (hseat hn) s hs'⟩
    rcases hs with (hs | hs) | ⟨hsplit, hs⟩
    · exact absurd hs hd
    · -- CompletePropertyDescriptor
      have hn : f ≠ n%"ViewedArrayBuffer" := by rintro rfl; cases hs.1
      obtain ⟨x, rfl, habsent⟩ := (ht rfl).1 (Nat.eq_of_beq_eq_true hs.2) p r f e hf hs.1
      refine left_ (fun s hs' _ => ?_) fun _ => hn
      by_cases e : s = y
      · subst e
        exact .inr ⟨hn, by rw [show M.field σ₁ s f = M.field σ s f from Properties.kept_field hg.keeps hs' f]; exact habsent s (at_ rfl)⟩
      · exact .inl e
    · -- the activation has it alone
      split at hs
      · next x z hv =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
        obtain rfl := Nat.eq_of_beq_eq_true hs.1
        refine left_ (fun s _ hone => .inl ?_) fun hn e => ?_
        · rintro rfl
          refine hone ?_
          unfold claimOf hasHandedOn
          rw [hv, hsplit]; exact ownIn_record (at_ rfl)
        · subst e hpc
          exact hn (Option.isNone_iff_eq_none.1 (hs.2.resolve_left nofun))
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

/-- An abrupt completion has nothing in it that is somebody's own. -/
theorem ownIn_abrupt {t : Name} {v w : Value M} (h : t ≠ n%"normal") : ownIn (.completion t v w) = none := by
  unfold ownIn
  rw [show Nat.beq t n%"normal" = false from by rw [← Bool.not_eq_true]; exact fun e => h (Nat.eq_of_beq_eq_true e)]

/-! ### What is made -/

theorem present_sub {q : Name × Value M} : ∀ {ps : List (Name × Value M)}, q ∈ present ps → q ∈ ps
  | [], h => by cases h
  | (f, v) :: ps, h => by
    unfold present at h
    split at h
    · exact .tail _ (present_sub h)
    · rcases List.mem_cons.1 h with e | h
      · rw [e]; exact .head _
      · exact .tail _ (present_sub h)

/-- A new thing is where nothing was, and it has no buffer when it is given none. -/
theorem alloc_raw {k : Name} {ps : List (Name × Value M)} {x : Ref × M.Store} (hg : Grows σ σ₁) (h : M.alloc σ₁ k ps = x) : (¬There σ x.1 ∧ There x.2 x.1) ∧ ((∀ q ∈ ps, ∀ o, q.2 ≠ .obj o) → Seatless x.2 x.1) := by
  have hn := Since.alloc hg h
  refine ⟨⟨fun h => h hn.new, there_of_kind hn.kind⟩, fun hp o hf => ?_⟩
  subst h
  have hc := congrArg Contents.fields (M.laws.alloc_contents σ₁ k ps (M.alloc σ₁ k ps).1)
  rw [ite_eq_left rfl] at hc
  rw [M.laws.fields_eq, show M.fields _ _ = present ps from hc] at hf
  cases hx : find? n%"ViewedArrayBuffer" (present ps) with
  | none => rw [hx] at hf; cases hf
  | some v => rw [hx] at hf; exact hp _ (present_sub (Lines.find?_mem hx)) o hf

theorem slots_undefined : ∀ {vs : List (Value M)} {ps : List (Name × Value M)}, Prim.slots vs = some ps → ∀ q ∈ ps, q.2 = .undefined
  | [], _, h => by cases h; exact nofun
  | v :: vs, _, h => by
    unfold Prim.slots at h
    split at h
    · next heq => cases heq
    · next heq =>
      cases heq
      split at h
      · next hs => cases h; intro q hq; rcases List.mem_cons.1 hq with e | hq
                   · rw [e]
                   · exact slots_undefined hs q hq
      · cases h
    · cases h

/-- A new Record, or a copy of one, and a new object, is where nothing was. Only a copy can have got a buffer with it. -/
theorem made_new (ha : Answers M) {E : Env M} {e : Exp} {v : Value M} {r : Ref} {es : List Exp} {copies : Prop} (he : e = .prim .newRecord es ∨ e = .prim .newObject es ∨ copies ∧ e = .prim .copy es) (h : Machine.eval E L e σ = .ok v σ')
    (hv : ownIn v = some r) : ¬There σ r ∧ There σ' r ∧ (¬copies → Seatless σ' r) := by
  have at_ {σ₁ : M.Store} {k : Name} {ps : List (Name × Value M)} {x : Ref × M.Store} (hg : Grows σ σ₁) (hx : M.alloc σ₁ k ps = x) (hp : ¬copies → ∀ q ∈ ps, ∀ o, q.2 ≠ .obj o) :
      ¬There σ x.1 ∧ There x.2 x.1 ∧ (¬copies → Seatless x.2 x.1) := ⟨(alloc_raw hg hx).1.1, (alloc_raw hg hx).1.2, fun hc => (alloc_raw hg hx).2 (hp hc)⟩
  rcases he with rfl | rfl | ⟨hc, rfl⟩ <;> obtain ⟨vs, σ₁, h₁, h₂⟩ := eval_prim_ok h <;> have hg := grows_ok (evalArgs_adds ha _ _ _ _) h₁
  · change Machine.Prim.newRecord E vs σ₁ = .ok v σ' at h₂
    unfold Machine.Prim.newRecord at h₂
    split at h₂
    · split at h₂
      next hx => cases h₂; cases hv; exact at_ hg hx fun _ => nofun
    · cases h₂
  · change Machine.Prim.newObject E vs σ₁ = .ok v σ' at h₂
    unfold Machine.Prim.newObject at h₂
    split at h₂
    · split at h₂
      · next hs => split at h₂
                   next hx => cases h₂; cases hv; exact at_ hg hx fun _ q hq o => by rw [slots_undefined hs q hq]; exact nofun
      · cases h₂
    · cases h₂
  · change Machine.Prim.copy E vs σ₁ = .ok v σ' at h₂
    unfold Machine.Prim.copy at h₂
    split at h₂
    · unfold Prim.extended at h₂
      split at h₂
      next hx => cases h₂; cases hv
    · split at h₂
      · split at h₂
        next hx => cases h₂; cases hv; exact at_ hg hx fun hn => absurd hc hn
      · cases h₂
    · cases h₂

/-! ### Steps -/

theorem giver_mem {a : AlgId} (h : givesItsOwn a = true) : a ∈ givers := by
  unfold givesItsOwn splits at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h <;> rw [Nat.eq_of_beq_eq_true h] <;> decide

theorem giver_makes {a : AlgId} (h : givesItsOwn a = true) : describes a = false := (show ∀ a ∈ givers, describes a = false by decide) a (giver_mem h)

/-- What an activation has alone behind an instruction it had before, or that has just been made. -/
theorem claim_next {r : Ref} (ha : Answers M) (hm : Minds P) (hn : Next1 a pc i pc') (ho : Own P H i pc L σ pc' L' σ') (h : claimOf a pc' L' = some r) :
    claimOf a pc L = some r ∨ ¬There σ r ∧ There σ' r ∧ (describes a = false → Seatless σ' r) := by
  obtain ⟨x, hx, hh, hown⟩ := claimOf_some h
  have hand := handed_back hn (fun hs => own_alone (hn.splits hs).1 ho) hh
  rcases hn.next with h' | ⟨y, h₁, h₂, h₃⟩ | ⟨y, h₁, ⟨es, h₂⟩ | ⟨g, args, rfl, hg, _⟩ | ⟨z, rfl, hz⟩⟩
  · rw [h'] at hx; cases hx
  · obtain rfl : x = y := Option.some.inj (hx.symm.trans h₂)
    left
    unfold claimOf
    rw [h₁, hand]
    show ownIn (local? L x) = some r
    rw [← own_alone h₃ ho]; exact hown
  · obtain rfl : x = y := Option.some.inj (hx.symm.trans h₁)
    right
    obtain ⟨e, rfl, he⟩ : ∃ e, i = .eval x e ∧ (e = .prim .newRecord es ∨ e = .prim .newObject es ∨ describes a = true ∧ e = .prim .copy es) := by
      rcases h₂ with rfl | rfl | ⟨hd, rfl⟩
      · exact ⟨_, rfl, .inl rfl⟩
      · exact ⟨_, rfl, .inr (.inl rfl)⟩
      · exact ⟨_, rfl, .inr (.inr ⟨hd, rfl⟩)⟩
    obtain ⟨E, _, v, hv, _, rfl⟩ := ho
    have hv' : ownIn v = some r := by
      rcases local_set_self (L := L) (i := x) (v := v) with e | e <;> rw [e] at hown
      · exact hown
      · cases hown
    obtain ⟨h₁, h₂, h₃⟩ := made_new ha he hv hv'
    exact ⟨h₁, h₂, fun hd => h₃ (by rw [hd]; exact nofun)⟩
  · -- an algorithm with steps is no operation of the host
    obtain ⟨E, _, _, v, vs, σ₁, _, _, ⟨t, _, _, _, ht, hd, _⟩ | ⟨w, _, hw, _⟩⟩ := ho
    · cases ht
      obtain ⟨q, hq⟩ := hm.gives g (giver_mem hg)
      rw [hq] at hd; cases hd
    · cases hw
  · obtain rfl : x = y := Option.some.inj (hx.symm.trans h₁)
    left
    obtain ⟨E, _, v, w, he, _, rfl⟩ := ho
    obtain ⟨hl, _⟩ := eval_var_ok he
    unfold claimOf
    rw [hz, hand]
    show ownIn (local? L z) = some r
    rw [hl]
    rcases local_set_self (L := L) (i := x) (v := v) with e | e <;> rw [e] at hown
    · exact hown
    · cases hown

/-- Where nobody else has it, it is not the innermost activation's. -/
theorem Alone.others {r : Ref} {f : Frame M.toSorts} (h : Alone P σ (f :: fs)) : (∀ d, (∀ s, many s (f :: fs) = one s f + rest s d fs) → 0 < rest r d fs → There σ r ∧ one r f = 0) ∧
    ∀ s, 0 < many r (M.suspended σ s) → There σ r ∧ one r f = 0 := by
  have le : one r f ≤ many r (f :: fs) := by cases f <;> simp only [many, one] <;> omega
  refine ⟨fun d hd hr => ?_, fun s hr => ⟨h.asleep s r hr, ?_⟩⟩
  · have h₁ := h.once 0 r
    rw [hd r] at h₁
    exact ⟨h.here r (by rw [hd r]; omega), by omega⟩
  · have h₁ := h.once s r
    omega

/-- An instruction that stays in its activation leaves all as it has to be. -/
theorem Alone.own (ha : Answers M) (hh : HostSpares H) (hm : Minds P) (h : Alone P σ (.alg a pc L dst :: fs)) (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hr : ∀ args, i ≠ .act .setResumption args)
    (ho : Own P H i pc L σ pc' L' σ') : LeavesAlone P σ σ' (.alg a pc L dst :: fs) (.alg a pc' L' dst :: fs) := by
  have hl := own_spares ha hh hm h.tested hf hr ho
  have hn := next_line hm hf (own_nexts ho)
  have not_mine {r : Ref} (h : one r (.alg a pc L dst : Frame M.toSorts) = 0) : claimOf a pc L ≠ some r := fun e => by rw [one_of e] at h; cases h
  have below {r : Ref} (hr : 0 < rest r dst fs) := h.others.1 dst (fun _ => rfl) hr
  refine ⟨h.of hm hl.there (fun r => ?_) (fun s => .inl (hl.calm.waits s)) ⟨takesWell_like (fun hg => ?_) h.well.1, h.well.2⟩ ⟨fun hd r hr => ?_, ?_⟩ (fun s r hr => ?_) fun e => ?_, hl.there, fun r hr hone => hl.holds r hr (not_mine (hone _ _ rfl))⟩
  · simp only [many]
    by_cases hone : one r (.alg a pc' L' dst : Frame M.toSorts) = 0
    · left; rw [hone]; omega
    have h₁ := one_le r (.alg a pc' L' dst : Frame M.toSorts)
    rcases claim_next ha hm hn ho (of_one hone) with e | ⟨h₂, h₃, _⟩
    · left; rw [one_of e]; omega
    · have : rest r dst fs = 0 := Nat.eq_zero_of_not_pos fun hp => h₂ (below hp).1
      exact .inr ⟨h₂, h₃, by omega⟩
  · obtain ⟨h₁, h₂⟩ : givesItsOwn a = true ∧ (splits a = true → isPresent (local? L 3) = false) := hg
    exact ⟨h₁, fun hs => by rw [own_alone (hn.splits hs).1 ho]; exact h₂ hs⟩
  · rcases claim_next ha hm hn ho hr with e | ⟨_, _, h₃⟩
    · have hv : claimVar a pc' ≠ none := by obtain ⟨x, hx, _⟩ := claimOf_some hr; rw [hx]; exact nofun
      have hthere := h.here r (by simp only [many]; rw [one_of e]; omega)
      intro o; rw [hl.seat hv r hthere]; exact h.sits.1 hd r e o
    · exact h₃ hd
  · exact sitAll_holds h.sits.2 fun r hr => hl.holds r (below hr).1 (not_mine (below hr).2)
  · exact hl.holds r (h.others.2 s hr).1 (not_mine (h.others.2 s hr).2)
  · -- the lines that only a condition leads to
    injection e with e _
    injection e with e₁ e₂ e₃ _
    subst e₁ e₂ e₃
    refine ⟨fun ha₁ p' r f e' hw hd => ?_, fun hs h14 => ?_⟩
    · obtain ⟨x, skip, rfl, rfl, rfl⟩ := hm.completes hf _ (own_nexts ho) p' r f e' ha₁ hw hd
      obtain ⟨E, _, rfl, ⟨ht', _⟩ | ⟨_, e⟩⟩ := ho
      · obtain ⟨rfl, hn⟩ := without_field ht'; exact ⟨x, rfl, hn⟩
      · omega
    · obtain ⟨skip, rfl, e, hskip⟩ := (hn.splits hs).2.2 h14
      obtain ⟨E, _, rfl, ⟨_, e'⟩ | ⟨ht', _⟩⟩ := ho
      · omega
      · rw [test_present] at ht'
        injection ht' with ht' _
        simpa using ht'

/-- What an activation returns that returns its own is that, or it throws. -/
theorem returns_own (hm : Minds P) {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .ret e⟩) (hg : GivesOwn (.alg a pc L dst : Frame M.toSorts)) {E : Env M} {v : Value M} (he : Machine.eval E L e σ = .ok v σ') {r : Ref}
    (hv : ownIn v = some r) : claimOf a pc L = some r ∧ describes a = false := by
  obtain ⟨hg, hs⟩ : givesItsOwn a = true ∧ (splits a = true → isPresent (local? L 3) = false) := hg
  have hr := (line_claims hm hf).2 hg
  have hand : hasHandedOn a pc L = false := by
    unfold hasHandedOn
    cases h : splits a with
    | false => rfl
    | true => rw [hs h, Bool.and_false]
  have own {x : Nat} (hx : (match claimVar a pc with | some y => Nat.beq x y | none => false) = true) (ho : ownIn (local? L x) = some r) : claimOf a pc L = some r := by
    split at hx
    · next y hy =>
      obtain rfl := Nat.eq_of_beq_eq_true hx
      unfold claimOf; rw [hy, hand]; exact ho
    · cases hx
  refine ⟨?_, giver_makes hg⟩
  unfold returnsItsOwn at hr
  split at hr
  · next x h => cases h; obtain ⟨h, _⟩ := eval_var_ok he; exact own hr (by rw [h]; exact hv)
  · next x h =>
    cases h
    refine own hr ?_
    have he : toCompletion (readLocal (local? L x) σ) = .ok v σ' := he
    cases hl : local? L x <;> rw [hl] at he <;> first | (cases he; exact hv) | cases he
  · next h =>
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hr
    rw [Nat.eq_of_beq_eq_true h₂] at he
    obtain ⟨_, _, rfl⟩ := completion_record_ok h₁ he
    unfold ownIn at hv
    rw [h₃] at hv; cases hv
  · cases hr
  · next h => exact absurd rfl (h _)

/-- What a call hands on is what the caller has had alone, and has no more. And what is returned to a local that gets what is the callee's own is that. -/
theorem call_hands (hh : HostSpares H) (hm : Minds P) (ht : Tested P σ (.alg a pc L dst :: fs)) {d : Nat} {f : Callee} {args : List Exp} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩) {E : Env M} (hE : E.prog = P)
    {vs : List (Value M)} (he : evalArgs E L args σ = .ok vs σ₁) {q : Proc} {L₁ : Locals M} (hb : CanBegin P H E σ₁ f vs q L₁ σ₂) :
    (∀ r, claimOf q.id 0 L₁ = some r → claimOf a pc L = some r ∧ describes a = false ∧ claimOf a (pc + 1) (setLocal L d .absent) = none) ∧
      ∀ g args', Instr.call d f args = .call d (.alg g) args' → givesItsOwn g = true → (splits g = true → args'.length = 3) → GivesOwn (.alg q.id 0 L₁ d : Frame M.toSorts) := by
  obtain ⟨t, ws, hres, rfl, hb⟩ := hb
  refine ⟨fun r h => ?_, fun g args' e hg hl => ?_⟩
  · obtain ⟨h₀, hown⟩ := begins_claim h
    have hnamed := (begins_named (by rw [h₀]; exact nofun)).1
    rcases hb with ⟨hd, hbi⟩ | ⟨_, k, s, s', c, as, σ₃, hop, hd, _⟩
    case inr => rw [hm.ids _ _ hd, (hh.call hop).2.1] at hnamed; cases hnamed
    have hid := hm.ids _ _ hd
    have hfa := resolve_named hres (fun op table n r n' h₁ h₂ => (hm.rules op table n r n' (hE ▸ h₁) h₂).1) (by rw [← hid]; exact hnamed)
    obtain ⟨g, us, lenient⟩ := t
    subst hfa
    cases hres
    have hid : q.id = g := hid
    have hands := (line_claims hm hf).1
    unfold handsOn at hands
    rw [← hid] at hands
    simp only [h₀, Nat.beq_refl, Bool.true_and] at hands
    split at hands
    · next x rest_ z hz =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hands
      obtain ⟨⟨hx, hdesc⟩, hsplit⟩ := hands
      obtain rfl := Nat.eq_of_beq_eq_true hx
      -- the first argument is the callee's first local
      have hfirst : local? (initialLocals ws q.size) 0 = local? L x := by
        have hp := hm.owns _ _ hd
        unfold takesOwn at hp
        rw [Bool.and_eq_true, Bool.or_eq_true, h₀] at hp
        have hp := hp.1.resolve_left nofun
        obtain ⟨us, _, rfl⟩ := evalArgs_var_ok he
        split at hp
        · next hps => rw [hps] at hbi; exact bind_first hbi
        · cases hp
      rw [hfirst] at hown
      refine ⟨?_, hdesc, ?_⟩
      · unfold claimOf
        have : hasHandedOn a pc L = false := by
          unfold hasHandedOn
          rcases hsplit with ⟨h, _⟩ | ⟨_, h⟩
          · rw [h]; rfl
          · rw [Nat.eq_of_beq_eq_true h]; cases splits a <;> rfl
        rw [hz, this]; exact hown
      · rcases hsplit with ⟨_, h⟩ | ⟨hs, h⟩
        · exact claimOf_none (Option.isNone_iff_eq_none.1 h)
        · have h14 := Nat.eq_of_beq_eq_true h
          have h3 : d ≠ 3 := call_alone ((next_line hm hf (List.mem_singleton.2 rfl)).splits hs).1
          have hp := (ht rfl).2 hs h14
          unfold claimOf hasHandedOn
          rw [hs, h14, local?_apart _ h3, hp]; split <;> first | rfl | (next h => cases h)
    · cases hands
  · cases e
    obtain ⟨q', hq'⟩ := hm.gives g (giver_mem hg)
    cases hres
    rcases hb with ⟨hd, hbi⟩ | ⟨hd, _⟩
    · have hid : q.id = g := hm.ids _ _ hd
      refine ⟨by rw [hid]; exact hg, fun hs => ?_⟩
      have hp := hm.owns _ _ hd
      unfold takesOwn at hp
      rw [Bool.and_eq_true, Bool.or_eq_true (!splits q.id), hs] at hp
      have hp := hp.2.resolve_left nofun
      have hlen := (evalArgs_length he).trans (hl (by rw [← hid]; exact hs))
      split at hp
      · next hps =>
        rw [hps] at hbi
        rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨_, _⟩⟩⟩⟩ <;> first | (cases hlen; done) | skip
        cases hbi; rfl
      · cases hp
    · rw [hq'] at hd; cases hd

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
end

section
variable {a : AlgId} {pc pc' dst : Nat} {L L' : Locals M} {fs fs' : List (Frame M.toSorts)} {p : StepPath} {i : Instr}

/-- Every step leaves all as it has to be: no other activation gets what one has alone, and nobody else changes it. -/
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
  have passes (hc : Calm c.store c'.store) (hs : Spares c.store c'.store) (hmany : ∀ r, many r c'.frames ≤ many r c.frames) (well : takeWell P c'.frames) (sits : sitWell c'.store c'.frames)
      (rests : ∀ {a pc L dst below}, c'.frames = .alg a pc L dst :: below → ¬IsAfterTest P a pc) : LeavesAlone P c.store c'.store c.frames c'.frames :=
    ⟨h.of hm hs.1 (fun r => .inl (hmany r)) (fun s => .inl (hc.waits s)) well sits (fun s r hr => hs.2 r (h.asleep s r hr)) (Tested.of_rests rests), hs.1, fun r hr _ => hs.2 r hr⟩
  have here (r : Ref) (hr : 0 < many r c.frames) : There c.store r := h.here r hr
  -- a call puts one on top
  have calls {a pc L dst fs d p f args} {vs : List (Value M)} {σ₁ : M.Store} {q : Proc} {L₁ : Locals M} (hf : c.frames = .alg a pc L dst :: fs) (hi : Machine.fetch P a pc = some ⟨p, .call d f args⟩)
      (he : evalArgs (env P c fs) L args c.store = .ok vs σ₁) (hb : CanBegin P H (env P c fs) σ₁ f vs q L₁ c'.store) (hf' : c'.frames = .alg q.id 0 L₁ d :: .alg a (pc + 1) L dst :: fs)
      (hc : Calm c.store c'.store) (hs : Spares c.store c'.store) : LeavesAlone P c.store c'.store c.frames c'.frames := by
    have hw := h.well
    have hsi := h.sits
    have hte : Tested P c.store c.frames := h.tested
    rw [hf] at hw hsi hte
    obtain ⟨hands, gives⟩ := call_hands hh hm hte hi rfl he hb
    have one_ (r : Ref) := waits_one (L := L) (dst := dst) (d := d) (r := r) hm hi (.head _) (fun _ _ => ⟨nofun, nofun⟩) (fun _ => call_alone) fun _ _ _ e => by cases e; rfl
    have thereof {r : Ref} (hr : claimOf a pc L = some r) : There c.store r := here r (by rw [hf]; simp only [many]; rw [one_of hr]; omega)
    refine passes hc hs (fun r => ?_) ?_ ?_ fun {a₁ pc₁ L₁' dst₁ below} e => ?_
    · rw [hf, hf']; simp only [many, rest]
      by_cases hz : one r (.alg q.id 0 L₁ d : Frame M.toSorts) = 0
      · have := one_ r; omega
      · obtain ⟨h₁, _, h₂⟩ := hands r (of_one hz)
        have := one_le r (.alg q.id 0 L₁ d : Frame M.toSorts)
        rw [one_none h₂, one_of h₁]; omega
    · rw [hf']
      exact ⟨takes_after hm hi (.head _) (fun _ => call_alone) (fun _ _ => ⟨nofun, nofun⟩) nofun gives, takesWell_line _ hw.1, hw.2⟩
    · rw [hf']
      refine ⟨fun hd r hr => ?_, fun hd r hr => ?_, ?_⟩
      · obtain ⟨h₁, h₂, _⟩ := hands r hr
        exact (hs.2 r (thereof h₁)).seatless (hsi.1 h₂ r h₁)
      · have h₁ := of_one (r := r) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by rw [one_of hr]; exact Nat.one_pos) (one_ r)))
        exact (hs.2 r (thereof h₁)).seatless (hsi.1 hd r h₁)
      · exact sitAll_holds hsi.2 fun r hr => hs.2 r (here r (by rw [hf]; simp only [many]; omega))
    · rw [hf'] at e; injection e with e _; injection e with e₁ e₂; subst e₁ e₂; exact hm.begins _
  -- a value that comes to one below, from the frame `f`
  have comes {d : Nat} {v : Value M} {f : Frame M.toSorts} {gs : List (Frame M.toSorts)} (hc : Calm c.store c'.store) (hs : Spares c.store c'.store) (ht : takesWell P f gs d) (hw : takeWell P gs) (hsi : sitAll c.store d gs)
      (hg : ∀ r, rest r d gs + (if ownIn v = some r then 1 else 0) ≤ many r c.frames ∨ rest r d gs ≤ many r c.frames ∧ ¬GivesOwn f) (hv : GivesOwn f → ∀ r, ownIn v = some r → Seatless c'.store r)
      (hd : Machine.deliver gs d v = some c'.frames) : LeavesAlone P c.store c'.store c.frames c'.frames := by
    refine passes hc hs (fun r => ?_) (deliver_well ht hw hd) (deliver_sits hv ht (sitAll_holds hsi fun r hr => hs.2 r (here r ?_)) hd) fun e => deliver_rests ht (e ▸ hd)
    · rcases deliver_many (r := r) ht hd with h | ⟨hgf, ho, h⟩ <;> rcases hg r with h' | ⟨h', hn⟩
      · omega
      · omega
      · rw [ite_eq_left ho] at h'; omega
      · exact absurd hgf hn
    · rcases hg r with h' | ⟨h', _⟩ <;> omega
  -- an activation that waits for a value behind its instruction, whoever gives it
  have waits_for {a pc L dst fs p i d} {f : Frame M.toSorts} (i₁ : Runs1 P c a pc L dst fs p i) {σ' : M.Store} (hs : Spares c.store σ') (hi : ∀ x, leavesAlone x .record i = true → d ≠ x) (hev : ∀ d e, i ≠ .eval d e ∧ i ≠ .returnIfAbrupt d e)
      (hbr : ∀ t skip, i ≠ .branch t skip) (hca : ∀ d f args, i ≠ .call d f args) (hp : pc + 1 ∈ nexts pc i := by exact .head _) : Takes P f a (pc + 1) d ∧
        (∀ r, one r (.alg a (pc + 1) (setLocal L d .absent) dst : Frame M.toSorts) ≤ one r (.alg a pc L dst)) ∧ sitAll σ' d (.alg a (pc + 1) L dst :: fs) := by
    have one_ (r : Ref) := waits_one (L := L) (dst := dst) (d := d) (r := r) hm i₁.fetch hp hev hi fun _ _ _ e => absurd e (hca _ _ _)
    have hsi := h.sits
    rw [i₁.frames] at hsi
    refine ⟨takes_after hm i₁.fetch hp hi hev hbr fun _ _ e => absurd e (hca _ _ _), one_, fun hd r hr => ?_, ?_⟩
    · have h₁ := of_one (r := r) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by rw [one_of hr]; exact Nat.one_pos) (one_ r)))
      exact (hs.2 r (here r (by rw [i₁.frames]; simp only [many]; rw [one_of h₁]; omega))).seatless (hsi.1 hd r h₁)
    · exact sitAll_holds hsi.2 fun r hr => hs.2 r (here r (by rw [i₁.frames]; simp only [many]; omega))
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
        · next q hnamed hdef =>
          have hba := bindArgs_adds (lenient := false) q.params captured σ₁
          cases hb : bindArgs false q.params captured σ₁ with
          | fail _ _ => rw [hb] at hact; cases hact
          | ok ws σ₃ =>
            rw [hb] at hact hba
            cases hact
            rw [Bool.or_eq_false_iff] at hnamed
            have hq : isOnlyNamed q.id = false := by rw [hm.ids _ _ hdef]; exact hnamed.1
            have hg := hg.trans hba
            have hs : Spares c.store (M.setSuspended σ₃ r [.alg q.id 0 (initialLocals ws q.size) 0]) := (Spares.of_grows hg).trans suspended_spares
            have hw := h.well
            have hsi := h.sits
            rw [i.frames] at hw hsi
            have hn := next_line hm i.fetch (.head _)
            have back {r : Ref} (e : claimOf alg (pc + 1) L = some r) : claimOf alg pc L = some r := claim_back hn (fun _ _ => rfl) (fun _ _ => ⟨nofun, nofun⟩) (fun _ _ _ => .inl nofun) e
            have thereof {r : Ref} (hr : claimOf alg pc L = some r) : There c.store r := here r (by rw [i.frames]; simp only [many]; rw [one_of hr]; omega)
            refine ⟨h.of hm hs.1 (fun r => .inl ?_) (fun s => ?_) ⟨takesWell_line _ hw.1, hw.2⟩ ⟨fun hd r hr => (hs.2 r (thereof (back hr))).seatless (hsi.1 hd r (back hr)), ?_⟩ (fun s r hr => hs.2 r (h.asleep s r hr)) ?_, hs.1, fun r hr _ => hs.2 r hr⟩
            · rw [i.frames]; simp only [many]
              have := one_mono (dst := dst) (dst' := dst) (back (r := r))
              omega
            · rcases suspended_set (σ := σ₃) (r := r) (fs := [.alg q.id 0 (initialLocals ws q.size) 0]) s with hk | ⟨_, hk⟩
              · exact .inl (hk.trans (hg.calm s))
              · exact .inr ⟨_, _, hk, hq⟩
            · exact sitAll_holds hsi.2 fun r hr => hs.2 r (here r (by rw [i.frames]; simp only [many]; omega))
            · refine Tested.of_rests fun e => ?_
              injection e with e _
              injection e with e₁ e₂
              subst e₁ e₂
              rintro (⟨ha₁, p', r, f, e', hw, hd⟩ | ⟨hs, h14⟩)
              · obtain ⟨_, _, _, h', _⟩ := hm.completes i.fetch _ (.head _) p' r f e' ha₁ hw hd
                cases h'
              · obtain ⟨_, h', _⟩ := (hn.splits hs).2.2 h14
                cases h'
        · cases hact
      · cases hact
    · exact stays i.frames rfl fun p args e' => by rw [i.fetch] at e'; cases e'; exact e rfl
  | call i he _ ht hd hb hk =>
    have hk : (none, _) = _ := (known_plain (hp _ _ hd) ..).symm.trans hk
    cases hk
    have hg := (grows_ok (evalArgs_adds ha _ _ _ _) he).trans (grows_ok (bindArgs_adds _ _ _) hb)
    exact calls i.frames i.fetch he ⟨_, _, ht, rfl, .inl ⟨hd, hb⟩⟩ rfl (.of_grows hg) (.of_grows hg)
  | hostCall i he _ ht hd ho hq hb =>
    have h₁ := grows_ok (evalArgs_adds ha _ _ _ _) he
    have h₂ := grows_ok (bindArgs_adds _ _ _) hb
    exact calls i.frames i.fetch he ⟨_, _, ht, rfl, .inr ⟨hd, _, _, _, _, _, _, ho, hq, hb⟩⟩ rfl (((Calm.of_grows h₁).trans (hh.call ho).1.1).trans (.of_grows h₂)) (((Spares.of_grows h₁).trans (hh.call ho).1.2).trans (.of_grows h₂))
  | @ret alg pc L dst fs p e v σ₁ fs' i he hd =>
    have hg := grows_ok (eval_adds ha _ _ _ _) he
    have hw := h.well
    have hsi := h.sits
    rw [i.frames] at hw hsi
    have own (hgf : GivesOwn (.alg alg pc L dst : Frame M.toSorts)) {r : Ref} (hv : ownIn v = some r) := returns_own hm i.fetch hgf he hv
    refine comes (.of_grows hg) (.of_grows hg) hw.1 hw.2 hsi.2 (fun r => ?_) (fun hgf r hr => ?_) hd
    · rw [i.frames]; simp only [many]
      by_cases hgf : GivesOwn (.alg alg pc L dst : Frame M.toSorts)
      · left
        split
        · next hv => rw [one_of (own hgf hv).1]; omega
        · omega
      · exact .inr ⟨by omega, hgf⟩
    · obtain ⟨h₁, h₂⟩ := own hgf hr
      exact ((Spares.of_grows hg).2 r (here r (by rw [i.frames]; simp only [many]; rw [one_of h₁]; omega))).seatless (hsi.1 h₂ r h₁)
  | propagate i he ht hd =>
    have hg := grows_ok (eval_adds ha _ _ _ _) he
    have hw := h.well
    have hsi := h.sits
    rw [i.frames] at hw hsi
    refine comes (.of_grows hg) (.of_grows hg) hw.1 hw.2 hsi.2 (fun r => .inl ?_) (fun _ r hr => by rw [ownIn_abrupt ht] at hr; cases hr) hd
    rw [i.frames, ownIn_abrupt ht, many_alg, ite_eq_right nofun]; omega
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
        have hsi := h.sits
        rw [i.frames] at hw hsi
        obtain ⟨hcount, ⟨f, hf⟩, hwell⟩ := thrower_well hw hth
        have hsits : sitAll c.store d fs₁ := by
          unfold Machine.thrower at hth
          split at hth
          · split at hth
            · cases hth; exact hsi.2
            · exact thrower_sits hsi.2 hth
            · cases hth
          · cases hth
        refine comes ((hat.calm ha).trans (.of_grows hg)) (hs.trans (.of_grows hg)) hf hwell hsits (fun r => .inl ?_) (fun _ r hr => by cases hr) hd
        rw [i.frames]
        have := (hcount r).1
        show _ + (if ownIn (thrownAt _ _ : Value M) = some r then 1 else 0) ≤ _
        rw [ite_eq_right nofun]; omega
      · cases hl
    · cases hl
  | @resume alg pc L dst fs p d e₁ e₂ r v σ₁ m d' above above' i he hsu hd =>
    have hg := grows_ok (evalAll_adds ha _ _ _ _) he
    have hs : Spares c.store (M.setSuspended σ₁ r []) := (Spares.of_grows hg).trans suspended_spares
    have hsu : M.suspended c.store r = .resumed m d' :: above := (hg.calm r).symm.trans hsu
    have hw := h.well
    have hsi := h.sits
    rw [i.frames] at hw hsi
    have hwr := h.wells r
    have hsr := h.sitting r
    rw [hsu] at hwr hsr
    obtain ⟨htake, hone, hsits⟩ := waits_for i hs (fun _ h => by cases h) (fun _ _ => ⟨nofun, nofun⟩) nofun nofun (d := d) (f := .resumed r d)
    have less (q : Ref) := deliver_less (r := q) (f := .resumed m d') hwr.1 hd (.inl id)
    have hmany : ∀ q, many q (above' ++ .resumed r d :: .alg alg (pc + 1) L dst :: fs) ≤ many q (M.suspended c.store r) + many q c.frames := fun q => by
      rw [many_append, hsu, i.frames]
      have h₁ := less q
      have h₂ := hone q
      rw [many_resumed, many_alg]
      simp only [rest]
      omega
    refine ⟨h.moved hs hmany (emptied hg) ?_ ?_ ?_, hs.1, fun q hq _ => hs.2 q hq⟩
    · exact takeWell_append (gs := .alg alg (pc + 1) L dst :: fs) htake ⟨takesWell_line _ hw.1, hw.2⟩ (deliver_well hwr.1 hwr.2 hd)
    · refine sitWell_append (gs := .alg alg (pc + 1) L dst :: fs) hsits (deliver_sits (f := .resumed m d') (fun h => h.elim) hwr.1 (sitAll_holds hsr fun q hq => hs.2 q (h.asleep r q ?_)) hd)
      rw [hsu]; exact hq
    · refine Tested.of_rests fun e => ?_
      rcases above' with _ | ⟨f₁, tl⟩
      · exact absurd rfl (deliver_ne hd)
      · injection e with e _
        subst e
        exact deliver_rests hwr.1 hd
  | @resumeStart alg pc L dst fs p d e₁ e₂ r v σ₁ a pc' L' d' above i he hsu =>
    have hg := grows_ok (evalAll_adds ha _ _ _ _) he
    have hs : Spares c.store (M.setSuspended σ₁ r []) := (Spares.of_grows hg).trans suspended_spares
    have hsu : M.suspended c.store r = .alg a pc' L' d' :: above := (hg.calm r).symm.trans hsu
    have hw := h.well
    rw [i.frames] at hw
    have hwr := h.wells r
    have hsr := h.sitting r
    rw [hsu] at hwr hsr
    obtain ⟨htake, hone, hsits⟩ := waits_for i hs (fun _ h => by cases h) (fun _ _ => ⟨nofun, nofun⟩) nofun nofun (d := d) (f := .resumed r d)
    have hmany : ∀ q, many q ((.alg a pc' L' d' :: above) ++ .resumed r d :: .alg alg (pc + 1) L dst :: fs) ≤ many q (M.suspended c.store r) + many q c.frames := fun q => by
      rw [many_append, hsu, i.frames]
      have h₂ := hone q
      simp only [many, rest]
      omega
    refine ⟨h.moved hs hmany (emptied hg) ?_ ?_ ?_, hs.1, fun q hq _ => hs.2 q hq⟩
    · exact takeWell_append (gs := .alg alg (pc + 1) L dst :: fs) (fs := .alg a pc' L' d' :: above) htake ⟨takesWell_line _ hw.1, hw.2⟩ hwr
    · exact sitWell_append (gs := .alg alg (pc + 1) L dst :: fs) (fs := .alg a pc' L' d' :: above) hsits (sitWell_holds hsr fun q hq => hs.2 q (h.asleep r q (by rw [hsu]; exact hq)))
    · refine Tested.of_rests fun e => ?_
      injection e with e _
      injection e with e₁ e₂
      subst e₁ e₂
      exact h.starts r hsu
  | @suspend alg pc L dst fs p d e₁ e₂ e₃ caller r v σ₁ above d' below fs' i he hco hsp hd =>
    have hg := grows_ok (evalAll_adds ha _ _ _ _) he
    have hs : Spares c.store (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) := (Spares.of_grows hg).trans suspended_spares
    obtain ⟨htake, hone, hsits⟩ := waits_for i hs (fun _ h => by cases h) (fun _ _ => ⟨nofun, nofun⟩) nofun nofun (d := d) (f := .resumed r d)
    have hw := h.well
    rw [i.frames] at hw
    obtain ⟨own, e, hfs⟩ := split_parts hsp
    obtain rfl : above = own := by simpa using e
    subst hfs
    obtain ⟨hw₁, hw₂, hw₃⟩ := takeWell_parts hw.2
    obtain ⟨hsit₁, hsit₂⟩ := sitAll_parts hsits.2
    -- what goes into the context, and what stays
    have hmany : ∀ q, many q (.resumed r d :: .alg alg (pc + 1) L dst :: above : List (Frame M.toSorts)) + many q fs' ≤ many q c.frames := fun q => by
      rw [i.frames]
      have h₁ := deliver_less (r := q) (f := .resumed r d') hw₂ hd (.inl id)
      have h₂ := hone q
      rw [many_resumed, many_alg, rest_append]
      simp only [rest]
      omega
    have waits (s : Ref) : M.suspended (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) s = M.suspended c.store s ∨
        s = r ∧ M.suspended (M.setSuspended σ₁ r (.resumed r d :: .alg alg (pc + 1) L dst :: above)) s = .resumed r d :: .alg alg (pc + 1) L dst :: above :=
      (suspended_set s).imp (fun hk => hk.trans (hg.calm s)) id
    refine ⟨⟨fun q hq => ?_, fun s q hq => ?_, fun s q => ?_, fun s t q hst => ?_, deliver_well hw₂ hw₃ hd, fun s => ?_, deliver_sits (f := .resumed r d') (fun h => h.elim) hw₂ hsit₂ hd, fun s => ?_, fun {s a₁ pc₁ L₁ d₁ below₁} e => ?_,
      Tested.of_rests fun e => deliver_rests hw₂ (by rw [hd]; exact congrArg some e)⟩, hs.1, fun q hq _ => hs.2 q hq⟩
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
      · exact ⟨htake, takesWell_line _ (takesWell_front hw.1), hw₁⟩
    · rcases waits s with e | ⟨_, e⟩ <;> rw [e]
      · exact sitWell_holds (h.sitting s) fun q hq => hs.2 q (h.asleep s q hq)
      · exact ⟨hsits.1, hsit₁⟩
    · rcases waits s with e' | ⟨_, e'⟩ <;> rw [e'] at e
      · exact h.starts s e
      · cases e

end

end EcmaEngine.Invariants
