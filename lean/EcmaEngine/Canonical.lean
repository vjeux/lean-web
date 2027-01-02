import EcmaEngine.Canon
import EcmaEngine.PropertyCorrect

/-!
# The same text, the same Number

Two runs of steps that only read and calculate (`Steady`) come to the same value when they begin with the same: the same values, the same nodes of trees of the same text, and Lists of the same values. So
CanonicalNumericIndexString gives one value for a text, whatever the store and the environment are (`canonical_one`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect

variable {M : Model} {P : Machine.Program} {σ τ σ' τ' : M.Store}

/-- A value without an address, and no BigInt: the limits of these depend on who asks. -/
def isFlat : Value M → Bool
  | .undefined | .null | .bool _ | .str _ | .num _ | .math _ | .enum _ | .alg _ | .text _ | .real _ | .absent => true
  | _ => false

/-- Two values in two stores that no such step tells apart. -/
inductive Alike (σ τ : M.Store) : Value M → Value M → Prop where
  | flat {v} (h : isFlat v = true) : Alike σ τ v v
  | node {t u n s} (ht : There σ t) (hu : There τ u) (h : M.field σ t n%"Text" = .text s) (h' : M.field τ u n%"Text" = .text s) : Alike σ τ (.node t n) (.node u n)
  | list {r r'} (hr : There σ r) (hr' : There τ r') (h : M.elems σ r = M.elems τ r') (hf : (M.elems σ r).all isFlat = true) : Alike σ τ (.list r) (.list r')

/-- The same of values in order. -/
abbrev AlikeAll (σ τ : M.Store) : List (Value M) → List (Value M) → Prop := ShortcutCorrect.Pairs (Alike σ τ)

theorem Alike.keeps {v w : Value M} (h : Alike σ τ v w) (hs : Keeps σ σ') (ht : Keeps τ τ') : Alike σ' τ' v w := by
  cases h with
  | flat h => exact .flat h
  | node h₁ h₂ h₃ h₄ => exact .node (by unfold There; rw [hs _ h₁]; exact h₁) (by unfold There; rw [ht _ h₂]; exact h₂) ((Properties.kept_field hs h₁ _).trans h₃) ((Properties.kept_field ht h₂ _).trans h₄)
  | @list r r' h₁ h₂ h₃ hf =>
    have e₁ : M.elems σ' r = M.elems σ r := congrArg Contents.elems (hs _ h₁)
    have e₂ : M.elems τ' r' = M.elems τ r' := congrArg Contents.elems (ht _ h₂)
    exact .list (by unfold There; rw [hs _ h₁]; exact h₁) (by unfold There; rw [ht _ h₂]; exact h₂) ((e₁.trans h₃).trans e₂.symm) (by rw [e₁]; exact hf)

/-- A value without an address is the same in both. -/
theorem Alike.flat_eq {v w : Value M} (h : Alike σ τ v w) (hv : isFlat v = true) : w = v := by cases h <;> first | rfl | cases hv

theorem AlikeAll.keeps {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) (hs : Keeps σ σ') (ht : Keeps τ τ') : AlikeAll σ' τ' vs ws := h.mono fun _ _ h => h.keeps hs ht

theorem AlikeAll.flat : ∀ {vs ws : List (Value M)}, AlikeAll σ τ vs ws → vs.all isFlat = true → vs = ws
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, hf => by
    rw [List.all_cons, Bool.and_eq_true] at hf
    rw [AlikeAll.flat t hf.2]
    cases h <;> first | rfl | exact absurd hf.1 nofun

/-- A value that is no BigInt. -/
def notBig : Value M → Bool
  | .big _ => false
  | _ => true

theorem AlikeAll.notBig : ∀ {vs ws : List (Value M)}, AlikeAll σ τ vs ws → vs.all Invariants.notBig = true
  | _, _, .nil => rfl
  | _, _, .cons h t => by
    rw [List.all_cons, AlikeAll.notBig t, Bool.and_true]
    cases h with
    | flat hv => rename_i v _ _; cases v <;> first | rfl | cases hv
    | node => rfl
    | list => rfl

/-- The same of the locals of two activations. -/
structure AlikeIn (σ τ : M.Store) (L L' : Locals M) : Prop where
  size : L.size = L'.size
  at_ : ∀ i, Alike σ τ (local? L i) (local? L' i)

theorem AlikeIn.keeps {L L' : Locals M} (h : AlikeIn σ τ L L') (hs : Keeps σ σ') (ht : Keeps τ τ') : AlikeIn σ' τ' L L' := ⟨h.size, fun i => (h.at_ i).keeps hs ht⟩

theorem AlikeIn.set {L L' : Locals M} (h : AlikeIn σ τ L L') {v w : Value M} (hv : Alike σ τ v w) (d : Nat) : AlikeIn σ τ (setLocal L d v) (setLocal L' d w) := by
  refine ⟨by rw [size_setLocal, size_setLocal]; exact h.size, fun i => ?_⟩
  by_cases hd : d < L.size
  · rw [local?_setLocal L d i v hd, local?_setLocal L' d i w (h.size ▸ hd)]
    split
    · exact hv
    · exact h.at_ i
  · have beyond {L : Locals M} {v : Value M} (h : ¬ d < L.size) : setLocal L d v = L := by
      unfold setLocal
      rw [setNth_eq, List.set_eq_of_length_le (by simpa using Nat.le_of_not_lt h)]
    rw [beyond hd, beyond (h.size ▸ hd)]; exact h.at_ i

/-! ## What the primitives make of them -/

/-- Two evaluations that came to something came to alike values, and only added to their stores. -/
def Agrees (σ τ : M.Store) (r s : Res M (Value M)) : Prop := ∀ v σ' w τ', r = .ok v σ' → s = .ok w τ' → Alike σ' τ' v w ∧ Keeps σ σ' ∧ Keeps τ τ'

/-- The same of several values. -/
def AgreeAll (σ τ : M.Store) (r s : Res M (List (Value M))) : Prop := ∀ vs σ' ws τ', r = .ok vs σ' → s = .ok ws τ' → AlikeAll σ' τ' vs ws ∧ Keeps σ σ' ∧ Keeps τ τ'

/-- The same of a condition: it holds in both, or in none. -/
def AgreeOn (σ τ : M.Store) (r s : Res M Bool) : Prop := ∀ b σ' c τ', r = .ok b σ' → s = .ok c τ' → b = c ∧ Keeps σ σ' ∧ Keeps τ τ'

/-- Two results of a calculation with the same values: the same value without an address, and both stores as they were; or both came to nothing. -/
def Out (vs : List (Value M)) (σ τ : M.Store) : Res M (Value M) → Res M (Value M) → Prop
  | .ok v σ', .ok w τ' => vs.all isFlat = true ∧ isFlat v = true ∧ v = w ∧ σ' = σ ∧ τ' = τ
  | .fail _ _, .fail _ _ => True
  | _, _ => False

/-- A primitive that calculates: of values that are no BigInts it takes and gives those without addresses only, and it reads neither the store nor who has called. -/
def Calculates (f : Env M → List (Value M) → M.Store → Res M (Value M)) : Prop := ∀ E E' vs σ τ, vs.all notBig = true → Out vs σ τ (f E vs σ) (f E' vs τ)

theorem Calculates.agrees {f : Env M → List (Value M) → M.Store → Res M (Value M)} (h : Calculates f) {E E' : Env M} {vs ws : List (Value M)} (ha : AlikeAll σ τ vs ws) : Agrees σ τ (f E vs σ) (f E' ws τ) := by
  intro v σ' w τ' h₁ h₂
  have hs := h E E' vs σ τ ha.notBig
  rw [h₁] at hs
  cases hr : f E' vs τ with
  | fail _ _ => rw [hr] at hs; exact hs.elim
  | ok u τ₁ =>
    rw [hr] at hs
    obtain ⟨hf, hv, rfl, rfl, rfl⟩ := hs
    rw [← ha.flat hf, hr] at h₂
    cases h₂
    exact ⟨.flat hv, .refl _, .refl _⟩

section
variable {vs : List (Value M)}

theorem out_defined {x : Option Math} (hf : vs.all isFlat = true) : Out vs σ τ (Prim.defined x σ) (Prim.defined x τ) := by
  cases x with
  | some y => exact ⟨hf, rfl, rfl, rfl, rfl⟩
  | none => exact trivial

theorem scaledTen_flat (q : Rat) (e : Int) : isFlat (Prim.scaledTen q e : Value M) = true := by unfold Prim.scaledTen; split <;> rfl

theorem out_scaled {q : Rat} {e : Int} (hf : vs.all isFlat = true) : Out vs σ τ (Prim.pure (Prim.scaledTen q e) σ) (Prim.pure (Prim.scaledTen q e) τ) := ⟨hf, scaledTen_flat q e, rfl, rfl, rfl⟩

theorem out_decimal {p q : Rat} {e : Int} (hf : vs.all isFlat = true) : Out vs σ τ (Prim.addDecimal p q e σ) (Prim.addDecimal p q e τ) := by
  unfold Prim.addDecimal
  generalize Nat.ble e.natAbs M.limits.stringLength = b
  cases b <;> cases e <;> first | exact trivial | exact ⟨hf, rfl, rfl, rfl, rfl⟩ | exact out_scaled hf

theorem real?_flat {v : Value M} {x : RealTerm} (h : Prim.real? v = some x) : isFlat v = true := by cases v <;> first | rfl | cases h

theorem out_real {g : RealTerm → RealTerm → RealTerm} : Out vs σ τ (Prim.realArith g vs σ) (Prim.realArith g vs τ) := by
  unfold Prim.realArith
  split
  · next a b =>
    cases ha : Prim.real? a <;> cases hb : Prim.real? b <;> simp only [] <;> first | exact trivial | skip
    exact ⟨by simp only [List.all_cons, real?_flat ha, real?_flat hb]; rfl, rfl, rfl, rfl, rfl⟩
  · exact trivial

theorem out_nearest {x : RealTerm} (hf : vs.all isFlat = true) : Out vs σ τ (Prim.nearestToReal x σ) (Prim.nearestToReal x τ) := by
  unfold Prim.nearestToReal
  split
  · exact ⟨hf, rfl, rfl, rfl, rfl⟩
  · next f q =>
    generalize Nat.beq f n%"square root" = b; generalize decide (0 ≤ q) = c
    cases b <;> cases c <;> first | exact trivial | exact ⟨hf, rfl, rfl, rfl, rfl⟩
  · exact trivial

theorem out_rounded {up : Nat} {q : Rat} {e : Int} (hf : vs.all isFlat = true) : Out vs σ τ (Prim.roundDecimal up q e σ) (Prim.roundDecimal up q e τ) := by
  unfold Prim.roundDecimal
  cases ((Math.ofRat q).round20 up).bind Math.rat? with
  | some r => exact out_scaled hf
  | none => exact trivial

/-- Goes through the cases of what a primitive takes: the same on both sides. -/
local macro "outs" : tactic => `(tactic| (
  all_goals first
    | exact trivial
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact out_defined rfl
    | exact out_scaled rfl
    | exact out_real
    | exact out_nearest rfl
    | exact out_rounded rfl
    | (rename_i h; cases h; done)
    | skip))

theorem neg_calculates : Calculates (M := M) Prim.neg := by
  intro E E' vs σ τ hb
  unfold Prim.neg
  split
  outs

theorem abs_calculates : Calculates (M := M) Prim.abs := by
  intro E E' vs σ τ hb
  unfold Prim.abs
  split
  outs

theorem toNumber_calculates : Calculates (M := M) Prim.toNumber := by
  intro E E' vs σ τ hb
  unfold Prim.toNumber
  split
  outs

theorem add_calculates : Calculates (M := M) Prim.add := by
  intro E E' vs σ τ hb
  unfold Prim.add
  split
  outs
  · next a q e => show Out _ σ τ (match a.rat? with | some p => _ | none => _) (match a.rat? with | some p => _ | none => _); cases a.rat? <;> first | exact trivial | exact out_decimal rfl
  · next q e a => show Out _ σ τ (match a.rat? with | some p => _ | none => _) (match a.rat? with | some p => _ | none => _); cases a.rat? <;> first | exact trivial | exact out_decimal rfl

theorem sub_calculates : Calculates (M := M) Prim.sub := by
  intro E E' vs σ τ hb
  unfold Prim.sub
  split
  outs
  · next n a m b => show Out _ σ τ (match Nat.beq n m with | true => _ | false => _) (match Nat.beq n m with | true => _ | false => _); cases Nat.beq n m <;> first | exact trivial | exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mul_calculates : Calculates (M := M) Prim.mul := by
  intro E E' vs σ τ hb
  unfold Prim.mul
  split
  outs
  · next a q e => show Out _ σ τ (match a.rat? with | some p => _ | none => _) (match a.rat? with | some p => _ | none => _); cases a.rat? <;> first | exact trivial | exact out_scaled rfl
  · next q e a => show Out _ σ τ (match a.rat? with | some p => _ | none => _) (match a.rat? with | some p => _ | none => _); cases a.rat? <;> first | exact trivial | exact out_scaled rfl

theorem pow_calculates : Calculates (M := M) Prim.pow := by
  intro E E' vs σ τ hb
  unfold Prim.pow
  split
  outs
  · next a e =>
    show Out _ σ τ (match Math.same a (.int 10) && Nat.blt Prim.writtenTens e.natAbs with | true => _ | false => _) (match Math.same a (.int 10) && Nat.blt Prim.writtenTens e.natAbs with | true => _ | false => _)
    generalize (Math.same a (.int 10) && Nat.blt Prim.writtenTens e.natAbs) = b
    cases b with
    | true => exact out_scaled rfl
    | false =>
      show Out _ σ τ (match Nat.ble (Prim.powerBits a e) (2 * M.limits.bigIntBits) with | true => _ | false => _) (match Nat.ble (Prim.powerBits a e) (2 * M.limits.bigIntBits) with | true => _ | false => _)
      cases Nat.ble (Prim.powerBits a e) (2 * M.limits.bigIntBits) with
      | true => exact out_defined rfl
      | false =>
        show Out _ σ τ (Prim.largePower a e σ) (Prim.largePower a e τ)
        unfold Prim.largePower
        split <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact trivial

theorem roundDown_calculates : Calculates (M := M) Prim.roundDownDigits := by
  intro E E' vs σ τ hb
  unfold Prim.roundDownDigits
  split
  outs

theorem roundUp_calculates : Calculates (M := M) Prim.roundUpDigits := by
  intro E E' vs σ τ hb
  unfold Prim.roundUpDigits
  split
  outs
end

/-! ### Those that read a List or the text of a node, or make a List -/

theorem Agrees.pure {v w : Value M} (h : Alike σ τ v w) : Agrees σ τ (Prim.pure v σ) (Prim.pure w τ) := by
  intro v' σ' w' τ' h₁ h₂; cases h₁; cases h₂; exact ⟨h, .refl _, .refl _⟩

theorem Agrees.bad {why : Fault} {r : Res M (Value M)} : Agrees σ τ (.fail why σ) r := fun _ _ _ _ h _ => by cases h

/-- A new List of values without addresses. -/
theorem Agrees.newList {vs : List (Value M)} (h : vs.all isFlat = true) : Agrees σ τ (Prim.newList vs σ) (Prim.newList vs τ) := by
  intro v σ' w τ' h₁ h₂
  obtain ⟨r, σ₁, e₁, l₁⟩ := newList_makes σ vs
  obtain ⟨r', τ₁, e₂, l₂⟩ := newList_makes τ vs
  rw [e₁] at h₁; rw [e₂] at h₂
  cases h₁; cases h₂
  have i₁ := IsList.of l₁; have i₂ := IsList.of l₂
  exact ⟨.list i₁.1 i₂.1 (i₁.2.trans i₂.2.symm) (by rw [i₁.2]; exact h), .list l₁, .list l₂⟩

theorem textOf_alike {t u : Ref} {n m : ParseNode} (h : Alike σ τ (.node t n) (.node u m)) : n = m ∧ Prim.textOf σ t n = Prim.textOf τ u n := by
  cases h with
  | flat h => cases h
  | node _ _ h₁ h₂ => exact ⟨rfl, by unfold Prim.textOf; rw [h₁, h₂]⟩

theorem codePointsVal_alike {v w : Value M} (h : Alike σ τ v w) : Prim.codePointsVal σ v = Prim.codePointsVal τ w := by
  cases h with
  | flat h => cases v <;> first | rfl | cases h
  | node h₁ h₂ h₃ h₄ => simp only [Prim.codePointsVal, (textOf_alike (.node h₁ h₂ h₃ h₄)).2]
  | list h₁ h₂ h₃ hf => simp only [Prim.codePointsVal, h₃]

theorem nats_flat (ns : List Nat) : (ns.map (Prim.nat (M := M))).all isFlat = true := by
  rw [List.all_eq_true]; intro v hv; obtain ⟨n, _, rfl⟩ := List.mem_map.1 hv; rfl

theorem codePointCount_agrees {E E' : Env M} {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) : Agrees σ τ (Prim.codePointCount E vs σ) (Prim.codePointCount E' ws τ) := by
  cases h with
  | nil => exact .bad
  | cons h t => cases t with
    | nil =>
      unfold Prim.codePointCount
      simp only [codePointsVal_alike h]
      cases Prim.codePointsVal τ _ <;> first | exact .bad | exact .pure (.flat rfl)
    | cons _ _ => exact .bad

theorem countExcluding_agrees {E E' : Env M} {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) : Agrees σ τ (Prim.codePointCountExcluding E vs σ) (Prim.codePointCountExcluding E' ws τ) := by
  unfold Prim.codePointCountExcluding
  split
  · next t n nt =>
    cases h with
    | cons h t => cases t with
      | cons h' t => cases t with
        | nil =>
          obtain rfl := h'.flat_eq rfl
          cases h with
          | flat h => cases h
          | node h₁ h₂ h₃ h₄ =>
            simp only [codePointsVal_alike (.node h₁ h₂ h₃ h₄)]
            cases Prim.codePointsVal τ _ <;> first | exact .bad | exact .pure (.flat rfl)
  · exact .bad

theorem finite?_alike {v w : Value M} (h : Alike σ τ v w) : Prim.finite? v = Prim.finite? w := by cases h <;> rfl

theorem implementationChoice_agrees {E E' : Env M} {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) : Agrees σ τ (Prim.implementationChoice E vs σ) (Prim.implementationChoice E' ws τ) := by
  unfold Prim.implementationChoice
  split
  · next a b n =>
    cases h with
    | cons ha t => cases t with
      | cons hb t => cases t with
        | cons hn t => cases t with
          | nil =>
            simp only [finite?_alike ha, finite?_alike hn]
            cases Prim.finite? _ with
            | none => exact .bad
            | some x => cases Prim.finite? _ with
              | none => exact .bad
              | some y => show Agrees σ τ (match M.numIs x y with | true => _ | false => _) (match M.numIs x y with | true => _ | false => _); cases M.numIs x y <;> first | exact .pure ha | exact .pure hb
  · exact .bad

theorem parts_alike : ∀ {vs ws : List (Value M)}, AlikeAll σ τ vs ws → Prim.partsLength σ vs = Prim.partsLength τ ws ∧ Prim.strsOfParts σ vs = Prim.strsOfParts τ ws
  | _, _, .nil => ⟨rfl, rfl⟩
  | _, _, .cons (a := v) (b := w) h t => by
    have ih := parts_alike t
    have h₁ : Prim.partLength σ v = Prim.partLength τ w := by
      cases h with
      | flat h => cases v <;> first | rfl | cases h
      | node => rfl
      | list _ _ h _ => simp only [Prim.partLength, M.laws.length_eq, h]
    have h₂ : Prim.strOfPart σ v = Prim.strOfPart τ w := by
      cases h with
      | flat h => unfold Prim.strOfPart; split <;> first | rfl | cases h
      | node => rfl
      | list _ _ h _ => simp only [Prim.strOfPart, h]
    exact ⟨by unfold Prim.partsLength; rw [h₁, ih.1], by unfold Prim.strsOfParts; rw [h₂, ih.2]⟩

theorem stringConcat_agrees {E E' : Env M} {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) : Agrees σ τ (Prim.stringConcat E vs σ) (Prim.stringConcat E' ws τ) := by
  unfold Prim.stringConcat
  simp only [(parts_alike h).1, (parts_alike h).2]
  cases Prim.tooLong M (Prim.partsLength τ ws) with
  | some _ => exact .bad
  | none => cases Prim.strsOfParts τ ws <;> first | exact .bad | exact .pure (.flat rfl)

theorem shortestDigits_agrees {E E' : Env M} {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) : Agrees σ τ (Prim.shortestDigits E vs σ) (Prim.shortestDigits E' ws τ) := by
  unfold Prim.shortestDigits
  split
  · obtain rfl := h.flat rfl
    exact .newList rfl
  · exact .bad

theorem digits_agrees {E E' : Env M} {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) : Agrees σ τ (Prim.digits E vs σ) (Prim.digits E' ws τ) := by
  unfold Prim.digits
  split
  · obtain rfl := h.flat rfl
    exact .newList (nats_flat _)
  · exact .bad

theorem replicate_agrees {E E' : Env M} {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) (hf : ∀ v vs', vs = v :: vs' → isFlat v = true) : Agrees σ τ (Prim.replicate E vs σ) (Prim.replicate E' ws τ) := by
  unfold Prim.replicate
  split
  · next v n =>
    have hv := hf _ _ rfl
    obtain rfl := h.flat (by simp only [List.all_cons, hv]; rfl)
    show Agrees σ τ (match Nat.ble n intervalLimit with | true => _ | false => _) (match Nat.ble n intervalLimit with | true => _ | false => _)
    cases Nat.ble n intervalLimit with
    | true => exact .newList (List.all_eq_true.2 fun w hw => by rw [List.eq_of_mem_replicate hw]; exact hv)
    | false => exact .bad
  · exact .bad

/-- A new List of a part of a List: the values that `f` takes of it. -/
def partOf (f : Nat → List (Value M) → List (Value M)) (vs : List (Value M)) (σ : M.Store) : Res M (Value M) := match vs with
  | [.list r, .math (.int (.ofNat n))] => Prim.newList (f n (M.elems σ r)) σ
  | _ => Prim.badArgs σ

theorem part_agrees {vs ws : List (Value M)} (f : Nat → List (Value M) → List (Value M)) (sub : ∀ n xs, ∀ v ∈ f n xs, v ∈ xs) (h : AlikeAll σ τ vs ws) : Agrees σ τ (partOf f vs σ) (partOf f ws τ) := by
  unfold partOf
  split
  · next r n =>
    cases h with
    | cons h t => cases t with
      | cons h' t => cases t with
        | nil =>
          obtain rfl := h'.flat_eq rfl
          cases h with
          | flat h => cases h
          | list h₁ h₂ h₃ hf =>
            show Agrees σ τ (Prim.newList (f n (M.elems σ r)) σ) (Prim.newList (f n (M.elems τ _)) τ)
            rw [← h₃]
            exact .newList (List.all_eq_true.2 fun v hv => List.all_eq_true.1 hf v (sub n _ v hv))
  · exact .bad

/-- Each of them gives alike values for alike ones. -/
theorem run_agrees {p : Notation.Prim} {E E' : Env M} {vs ws : List (Value M)} (hp : isMildPrim p = true) (h : AlikeAll σ τ vs ws) (hf : p = .replicate → ∀ v vs', vs = v :: vs' → isFlat v = true) :
    Agrees σ τ (Prim.run p E vs σ) (Prim.run p E' ws τ) := by
  cases p
  case take => exact part_agrees (fun n xs => xs.take n) (fun _ _ _ => List.mem_of_mem_take) h
  case drop => exact part_agrees (fun n xs => xs.drop n) (fun _ _ _ => List.mem_of_mem_drop) h
  case neg => exact neg_calculates.agrees (E := E) (E' := E') h
  case abs => exact abs_calculates.agrees (E := E) (E' := E') h
  case toNumber => exact toNumber_calculates.agrees (E := E) (E' := E') h
  case mul => exact mul_calculates.agrees (E := E) (E' := E') h
  case add => exact add_calculates.agrees (E := E) (E' := E') h
  case sub => exact sub_calculates.agrees (E := E) (E' := E') h
  case pow => exact pow_calculates.agrees (E := E) (E' := E') h
  case roundDownDigits => exact roundDown_calculates.agrees (E := E) (E' := E') h
  case roundUpDigits => exact roundUp_calculates.agrees (E := E) (E' := E') h
  case codePointCount => exact codePointCount_agrees (E := E) (E' := E') h
  case codePointCountExcluding => exact countExcluding_agrees (E := E) (E' := E') h
  case implementationChoice => exact implementationChoice_agrees (E := E) (E' := E') h
  case stringConcat => exact stringConcat_agrees (E := E) (E' := E') h
  case shortestDigits => exact shortestDigits_agrees (E := E) (E' := E') h
  case digits => exact digits_agrees (E := E) (E' := E') h
  case replicate => exact replicate_agrees (E := E) (E' := E') h (hf rfl)
  all_goals cases hp

/-! ## Evaluation -/

/-- An environment of this program, whatever has called. -/
theorem literal_flat {E E' : Env M} {l : Notation.Lit} (h : isFlatLit l = true) : ∃ v, isFlat v = true ∧ Prim.literal E σ l = .ok v ∧ Prim.literal E' τ l = .ok v := by
  cases l <;> first
    | (cases h; done)
    | exact ⟨_, rfl, rfl, rfl⟩
    | (rename_i n; cases n <;> first | exact ⟨_, rfl, rfl, rfl⟩ | (rename_i b; cases b <;> exact ⟨_, rfl, rfl, rfl⟩))
    | (rename_i b; cases b <;> exact ⟨_, rfl, rfl, rfl⟩)

theorem Agrees.ok {v w : Value M} (h : Alike σ τ v w) : Agrees σ τ (.ok v σ) (.ok w τ) := .pure h

theorem AgreeAll.nil : AgreeAll (M := M) σ τ (.ok [] σ) (.ok [] τ) := by
  intro vs σ' ws τ' h₁ h₂; cases h₁; cases h₂; exact ⟨.nil, .refl _, .refl _⟩

theorem AgreeAll.prepend {v w : Value M} {r s : Res M (List (Value M))} (hv : Alike σ τ v w) (h : AgreeAll σ τ r s) : AgreeAll σ τ (prependTo v r) (prependTo w s) := by
  intro vs σ' ws τ' h₁ h₂
  cases r with
  | fail _ _ => cases h₁
  | ok vs₀ _ => cases s with
    | fail _ _ => cases h₂
    | ok ws₀ _ =>
      cases h₁; cases h₂
      obtain ⟨ha, hs, ht⟩ := h _ _ _ _ rfl rfl
      exact ⟨.cons (hv.keeps hs ht) ha, hs, ht⟩

theorem AgreeAll.andThen {r s : Res M (Value M)} {f g : M.Store → Res M (List (Value M))} (h : Agrees σ τ r s) (hf : ∀ σ' τ', Keeps σ σ' → Keeps τ τ' → AgreeAll σ' τ' (f σ') (g τ')) :
    AgreeAll σ τ (Machine.andThen f r) (Machine.andThen g s) := by
  intro vs σ' ws τ' h₁ h₂
  cases r with
  | fail _ _ => cases h₁
  | ok v σ₁ => cases s with
    | fail _ _ => cases h₂
    | ok w τ₁ =>
      obtain ⟨ha, hs, ht⟩ := h _ _ _ _ rfl rfl
      obtain ⟨hr, hs', ht'⟩ := (AgreeAll.prepend ha (hf σ₁ τ₁ hs ht)) vs σ' ws τ' h₁ h₂
      exact ⟨hr, hs.trans hs', ht.trans ht'⟩

section
variable {E E' : Env M} {L L' : Locals M}

theorem readLocal_agrees {v w : Value M} (h : Alike σ τ v w) : Agrees σ τ (readLocal v σ) (readLocal w τ) := by
  intro v' σ' w' τ' h₁ h₂
  unfold readLocal at h₁ h₂
  split at h₁
  · cases h₁
  · split at h₂
    · cases h₂
    · cases h₁; cases h₂; exact ⟨h, .refl _, .refl _⟩

theorem getElement_agrees {r s : Res M (Value M)} {i j : M.Store → Res M (Value M)} (h : Agrees σ τ r s) (hi : ∀ σ' τ', Keeps σ σ' → Keeps τ τ' → Agrees σ' τ' (i σ') (j τ')) :
    Agrees σ τ (getElement i r) (getElement j s) := by
  intro v σ' w τ' h₁ h₂
  cases r with
  | fail _ _ => cases h₁
  | ok a σ₁ => cases s with
    | fail _ _ => cases h₂
    | ok b τ₁ =>
      obtain ⟨ha, hs, ht⟩ := h _ _ _ _ rfl rfl
      cases ha with
      | flat hf => cases a <;> first | (cases hf; done) | cases h₁
      | node => cases h₁
      | @list r r' e₁ e₂ e₃ hf =>
        replace h₁ : elementAt r (i σ₁) = .ok v σ' := h₁
        replace h₂ : elementAt r' (j τ₁) = .ok w τ' := h₂
        unfold elementAt at h₁ h₂
        split at h₁
        · next n σ₂ hi₁ =>
          split at h₂
          · next m τ₂ hi₂ =>
            obtain ⟨hm, hs', ht'⟩ := hi σ₁ τ₁ hs ht _ _ _ _ hi₁ hi₂
            cases hm.flat_eq rfl
            have e₁' : M.elems σ₂ r = M.elems σ₁ r := congrArg Contents.elems (hs' _ e₁)
            have e₂' : M.elems τ₂ r' = M.elems τ₁ r' := congrArg Contents.elems (ht' _ e₂)
            rw [M.laws.elem_eq, e₁'] at h₁
            rw [M.laws.elem_eq, e₂', ← e₃] at h₂
            cases hx : (M.elems σ₁ r)[n]? with
            | none => rw [hx] at h₁; cases h₁
            | some x =>
              rw [hx] at h₁ h₂; cases h₁; cases h₂
              exact ⟨.flat (List.all_eq_true.1 hf _ (List.mem_of_getElem? hx)), hs.trans hs', ht.trans ht'⟩
          · cases h₂
          · cases h₂
        · cases h₁
        · cases h₁

theorem lit_agrees {l : Notation.Lit} (h : isFlatLit l = true) : Agrees σ τ (eval E L (.lit l) σ) (eval E' L' (.lit l) τ) := by
  obtain ⟨v, hv, h₁, h₂⟩ := literal_flat (M := M) (σ := σ) (τ := τ) (E := E) (E' := E') h
  show Agrees σ τ (readLiteral (Prim.literal E σ l) σ) (readLiteral (Prim.literal E' τ l) τ)
  rw [h₁, h₂]
  exact .ok (.flat hv)

theorem first_lit {e : Exp} {es : List Exp} (he : isLit e = true) {vs : List (Value M)} (h : evalArgs E L (e :: es) σ = .ok vs σ') : ∀ v vs', vs = v :: vs' → isFlat v = true := by
  cases e with
  | lit l =>
    obtain ⟨v, hv, h₁, _⟩ := literal_flat (M := M) (σ := σ) (τ := σ) (E := E) (E' := E) he
    unfold evalArgs at h
    have : eval E L (.lit l) σ = .ok v σ := by show readLiteral (Prim.literal E σ l) σ = _; rw [h₁]; rfl
    rw [this] at h
    change prependTo v (evalArgs E L es σ) = _ at h
    cases hr : evalArgs E L es σ with
    | fail _ _ => rw [hr] at h; cases h
    | ok us _ => rw [hr] at h; cases h; rintro _ _ ⟨⟩; exact hv
  | _ => cases he

mutual
/-- An expression that only calculates gives alike values where the locals are alike. -/
theorem eval_agrees : ∀ (e : Exp) {σ τ : M.Store}, isMild e = true → repeatsLits e = true → AlikeIn σ τ L L' → Agrees σ τ (eval E L e σ) (eval E' L' e τ)
  | .var i, σ, τ, _, _, hL => readLocal_agrees (hL.at_ i)
  | .lit l, σ, τ, h, _, _ => lit_agrees (by unfold isMild at h; exact h)
  | .index a b, σ, τ, h, hr, hL => by
    unfold isMild at h; unfold repeatsLits at hr
    rw [Bool.and_eq_true] at h hr
    unfold eval
    exact getElement_agrees (eval_agrees a h.1 hr.1 hL) fun σ' τ' hs ht => eval_agrees b h.2 hr.2 (hL.keeps hs ht)
  | .prim p es, σ, τ, h, hr, hL => by
    unfold isMild at h; unfold repeatsLits at hr
    rw [Bool.and_eq_true] at h hr
    unfold eval
    intro v σ' w τ' h₁ h₂
    cases hx : evalArgs E L es σ with
    | fail _ _ => rw [hx] at h₁; cases h₁
    | ok vs σ₁ => cases hy : evalArgs E' L' es τ with
      | fail _ _ => rw [hy] at h₂; cases h₂
      | ok ws τ₁ =>
        rw [hx] at h₁; rw [hy] at h₂
        obtain ⟨ha, hs, ht⟩ := evalArgs_agree es h.2 hr.2 hL _ _ _ _ hx hy
        have hf : p = .replicate → ∀ v vs', vs = v :: vs' → isFlat v = true := by
          rintro rfl
          cases es with
          | nil => cases hr.1
          | cons e es => exact first_lit hr.1 hx
        obtain ⟨hv, hs', ht'⟩ := run_agrees h.1 ha hf _ _ _ _ h₁ h₂
        exact ⟨hv, hs.trans hs', ht.trans ht'⟩
  | .list _, _, _, h, _, _ | .record _ _ _, _, _, h, _, _ | .field _ _, _, _, h, _, _ | .closure _ _, _, _, h, _, _ | .elements _, _, _, h, _, _ | .childNodes _, _, _, h, _, _
  | .asCompletion _, _, _, h, _, _ | .parse _ _, _, _, h, _, _ | .earlyErrors _, _, _, h, _, _ | .byValue _ _, _, _, h, _, _ | .same _ _ _, _, _, h, _, _ => by unfold isMild at h; cases h
theorem evalAll_agree : ∀ (es : List Exp) {σ τ : M.Store}, allMild es = true → allRepeatLits es = true → AlikeIn σ τ L L' → AgreeAll σ τ (evalAll E L es σ) (evalAll E' L' es τ)
  | [], _, _, _, _, _ => by unfold evalAll; exact .nil
  | e :: es, σ, τ, h, hr, hL => by
    unfold allMild at h; unfold allRepeatLits at hr
    rw [Bool.and_eq_true] at h hr
    unfold evalAll
    exact .andThen (eval_agrees e h.1 hr.1 hL) fun σ' τ' hs ht => evalAll_agree es h.2 hr.2 (hL.keeps hs ht)
theorem evalArgs_agree : ∀ (es : List Exp) {σ τ : M.Store}, allMild es = true → allRepeatLits es = true → AlikeIn σ τ L L' → AgreeAll σ τ (evalArgs E L es σ) (evalArgs E' L' es τ)
  | [], _, _, _, _, _ => by unfold evalArgs; exact .nil
  | e :: es, σ, τ, h, hr, hL => by
    unfold allMild at h; unfold allRepeatLits at hr
    rw [Bool.and_eq_true] at h hr
    have rest (σ' τ' : M.Store) (hs : Keeps σ σ') (ht : Keeps τ τ') := evalArgs_agree es h.2 hr.2 (hL.keeps hs ht)
    cases e with
    | var i => unfold evalArgs; exact .prepend (hL.at_ i) (rest _ _ (.refl _) (.refl _))
    | _ => unfold evalArgs; exact .andThen (eval_agrees _ h.1 hr.1 hL) rest
end
/-! ## Conditions -/

theorem AgreeOn.of {b : Bool} : AgreeOn (M := M) σ τ (.ok b σ) (.ok b τ) := by intro _ _ _ _ h₁ h₂; cases h₁; cases h₂; exact ⟨rfl, .refl _, .refl _⟩

/-- What is said of some values, when it is the same of alike ones. -/
theorem aboutAll_agrees {r s : Res M (List (Value M))} {f g : List (Value M) → M.Store → Except Fault Bool} (h : AgreeAll σ τ r s)
    (hf : ∀ vs ws σ' τ' b c, AlikeAll σ' τ' vs ws → r = .ok vs σ' → f vs σ' = .ok b → g ws τ' = .ok c → b = c) : AgreeOn σ τ (aboutAll f r) (aboutAll g s) := by
  intro b σ' c τ' h₁ h₂
  cases r with
  | fail _ _ => cases h₁
  | ok vs σ₁ => cases s with
    | fail _ _ => cases h₂
    | ok ws τ₁ =>
      obtain ⟨ha, hs, ht⟩ := h _ _ _ _ rfl rfl
      replace h₁ : Res.ofExcept σ₁ (f vs σ₁) = .ok b σ' := h₁
      replace h₂ : Res.ofExcept τ₁ (g ws τ₁) = .ok c τ' := h₂
      cases hx : f vs σ₁ with
      | error _ => rw [hx] at h₁; cases h₁
      | ok b' => cases hy : g ws τ₁ with
        | error _ => rw [hy] at h₂; cases h₂
        | ok c' =>
          rw [hx] at h₁; rw [hy] at h₂
          cases h₁; cases h₂
          exact ⟨hf _ _ _ _ _ _ ha rfl hx hy, hs, ht⟩

/-- A value without an address is the same as another one in both, or in none. -/
theorem isSame_alike {v w a : Value M} (h : Alike σ τ v w) (ha : isFlat a = true) : isSame v a = isSame w a := by
  cases h with
  | flat => rfl
  | node => cases a <;> first | rfl | cases ha
  | list => cases a <;> first | rfl | cases ha

theorem isAmong_alike {v w : Value M} (h : Alike σ τ v w) : ∀ {as : List (Value M)}, as.all isFlat = true → isAmong v as = isAmong w as
  | [], _ => rfl
  | a :: as, ha => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    unfold isAmong
    rw [isSame_alike h ha.1, isAmong_alike h ha.2]

theorem isPresent_alike {v w : Value M} (h : Alike σ τ v w) : isPresent v = isPresent w := by cases h <;> rfl

theorem compareValues_flat {op : Notation.Compare} {v w : Value M} {b : Bool} (h : compareValues op v w = .ok b) (hv : notBig v = true) : isFlat v = true ∧ isFlat w = true := by
  unfold compareValues at h
  split at h <;> first | exact ⟨rfl, rfl⟩ | (cases hv; done) | cases h

theorem atMostDigits_flat {vs : List (Value M)} {b : Bool} (h : predicate E σ .hasAtMostDigits vs = .ok b) : vs.all isFlat = true ∧ ∀ (E' : Env M) (τ : M.Store), predicate E' τ .hasAtMostDigits vs = .ok b := by
  by_cases hv : (∃ x n, vs = [.math x, .math (.int (.ofNat n))]) ∨ ∃ q e n, vs = [.real (.decimal q e), .math (.int (.ofNat n))]
  · rcases hv with ⟨x, n, rfl⟩ | ⟨q, e, n, rfl⟩ <;> exact ⟨rfl, fun _ _ => h⟩
  · have : predicate E σ .hasAtMostDigits vs = badTest := by
      unfold predicate
      split <;> first | rfl | (rename_i e; cases e; done) | (exact absurd (.inl ⟨_, _, rfl⟩) hv) | (exact absurd (.inr ⟨_, _, _, rfl⟩) hv)
    rw [this] at h; cases h

/-- Literals are values without addresses. -/
theorem evalAll_lits : ∀ {es : List Exp} {σ : M.Store} {vs : List (Value M)}, es.all isLit = true → evalAll E L es σ = .ok vs σ' → vs.all isFlat = true
  | [], _, _, _, h => by unfold evalAll at h; cases h; rfl
  | e :: es, σ, vs, he, h => by
    rw [List.all_cons, Bool.and_eq_true] at he
    unfold evalAll at h
    cases e with
    | lit l =>
      obtain ⟨v, hv, h₁, _⟩ := literal_flat (M := M) (σ := σ) (τ := σ) (E := E) (E' := E) he.1
      have : eval E L (.lit l) σ = .ok v σ := by show readLiteral (Prim.literal E σ l) σ = _; rw [h₁]; rfl
      rw [this] at h
      change prependTo v (evalAll E L es σ) = _ at h
      cases hr : evalAll E L es σ with
      | fail _ _ => rw [hr] at h; cases h
      | ok us _ =>
        rw [hr] at h; cases h
        rw [List.all_cons, hv, evalAll_lits he.2 hr]; rfl
    | _ => cases he.1

theorem evalAll_rest {e : Exp} {es : List Exp} {v : Value M} {vs : List (Value M)} (h : evalAll E L (e :: es) σ = .ok (v :: vs) σ') : ∃ σ₁, evalAll E L es σ₁ = .ok vs σ' := by
  unfold evalAll at h
  cases he : eval E L e σ with
  | fail _ _ => rw [he] at h; cases h
  | ok u σ₁ =>
    rw [he] at h
    change prependTo u (evalAll E L es σ₁) = _ at h
    cases hr : evalAll E L es σ₁ with
    | fail _ _ => rw [hr] at h; cases h
    | ok us _ => rw [hr] at h; cases h; exact ⟨_, hr⟩

theorem AgreeOn.trans {σ₁ τ₁ : M.Store} {r s : Res M Bool} (hs : Keeps σ σ₁) (ht : Keeps τ τ₁) (h : AgreeOn σ₁ τ₁ r s) : AgreeOn σ τ r s := fun b σ' c τ' h₁ h₂ =>
  have ⟨e, hs', ht'⟩ := h b σ' c τ' h₁ h₂
  ⟨e, hs.trans hs', ht.trans ht'⟩

theorem ifTrue_agrees {r s : Res M Bool} {f g : M.Store → Res M Bool} (h : AgreeOn σ τ r s) (hf : ∀ σ' τ', Keeps σ σ' → Keeps τ τ' → AgreeOn σ' τ' (f σ') (g τ')) : AgreeOn σ τ (ifTrue f r) (ifTrue g s) := by
  intro b σ' c τ' h₁ h₂
  cases r with
  | fail _ _ => cases h₁
  | ok b₁ σ₁ => cases s with
    | fail _ _ => cases h₂
    | ok c₁ τ₁ =>
      obtain ⟨rfl, hs, ht⟩ := h _ _ _ _ rfl rfl
      cases b₁ with
      | true => exact (hf σ₁ τ₁ hs ht).trans hs ht b σ' c τ' h₁ h₂
      | false => cases h₁; cases h₂; exact ⟨rfl, hs, ht⟩

theorem ifFalse_agrees {r s : Res M Bool} {f g : M.Store → Res M Bool} (h : AgreeOn σ τ r s) (hf : ∀ σ' τ', Keeps σ σ' → Keeps τ τ' → AgreeOn σ' τ' (f σ') (g τ')) : AgreeOn σ τ (ifFalse f r) (ifFalse g s) := by
  intro b σ' c τ' h₁ h₂
  cases r with
  | fail _ _ => cases h₁
  | ok b₁ σ₁ => cases s with
    | fail _ _ => cases h₂
    | ok c₁ τ₁ =>
      obtain ⟨rfl, hs, ht⟩ := h _ _ _ _ rfl rfl
      cases b₁ with
      | false => exact (hf σ₁ τ₁ hs ht).trans hs ht b σ' c τ' h₁ h₂
      | true => cases h₁; cases h₂; exact ⟨rfl, hs, ht⟩

theorem lits_mild : ∀ {es : List Exp}, es.all isLit = true → allMild es = true ∧ allRepeatLits es = true
  | [], _ => ⟨by unfold allMild; rfl, by unfold allRepeatLits; rfl⟩
  | e :: es, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := lits_mild h.2
    cases e with
    | lit l => exact ⟨by unfold allMild isMild; rw [ih.1]; exact (Bool.and_true _).trans h.1, by unfold allRepeatLits repeatsLits; rw [ih.2]; rfl⟩
    | _ => cases h.1

mutual
/-- A condition of them holds in both, or in none. -/
theorem test_agrees : ∀ (c : Test) {σ τ : M.Store}, isMildTest c = true → againstLits c = true → AlikeIn σ τ L L' → AgreeOn σ τ (test E L c σ) (test E' L' c τ)
  | .is a b, σ, τ, h, hr, hL => by
    unfold isMildTest at h; unfold againstLits at hr
    rw [Bool.and_eq_true] at h hr
    have hb : [b].all isLit = true := by rw [List.all_cons, hr.1]; rfl
    have hm := lits_mild hb
    unfold test
    refine aboutAll_agrees (evalAll_agree [a, b] (by unfold allMild; rw [h.1, hm.1]; rfl) (by unfold allRepeatLits; rw [hr.2, hm.2]; rfl) hL) fun vs ws σ' τ' b' c' ha he h₁ h₂ => ?_
    cases ha with
    | nil => cases h₁
    | cons hv t => cases t with
      | nil => cases h₁
      | cons hw t => cases t with
        | nil =>
          obtain ⟨_, hl⟩ := evalAll_rest he
          have := evalAll_lits hb hl
          rw [List.all_cons, Bool.and_eq_true] at this
          cases h₁; cases h₂
          rw [hw.flat_eq this.1]; exact isSame_alike hv this.1
        | cons _ _ => cases h₁
  | .isOneOf a bs, σ, τ, h, hr, hL => by
    unfold isMildTest at h; unfold againstLits at hr
    rw [Bool.and_eq_true] at h hr
    have hm := lits_mild hr.1
    unfold test
    refine aboutAll_agrees (evalAll_agree (a :: bs) (by unfold allMild; rw [h.1, hm.1]; rfl) (by unfold allRepeatLits; rw [hr.2, hm.2]; rfl) hL) fun vs ws σ' τ' b' c' ha he h₁ h₂ => ?_
    cases ha with
    | nil => cases h₁
    | cons hv t =>
      obtain ⟨_, hl⟩ := evalAll_rest he
      have hf := evalAll_lits hr.1 hl
      cases h₁; cases h₂
      rw [← AlikeAll.flat t hf]; exact isAmong_alike hv hf
  | .compare op a b, σ, τ, h, hr, hL => by
    unfold isMildTest at h; unfold againstLits at hr
    rw [Bool.and_eq_true] at h hr
    unfold test
    refine aboutAll_agrees (evalAll_agree [a, b] (by unfold allMild allMild allMild; rw [h.1, h.2]; rfl) (by unfold allRepeatLits allRepeatLits allRepeatLits; rw [hr.1, hr.2]; rfl) hL) fun vs ws σ' τ' b' c' ha _ h₁ h₂ => ?_
    have hn := ha.notBig
    cases ha with
    | nil => cases h₁
    | cons hv t => cases t with
      | nil => cases h₁
      | cons hw t => cases t with
        | nil =>
          rw [List.all_cons, Bool.and_eq_true] at hn
          replace h₁ : compareValues op _ _ = .ok b' := h₁
          replace h₂ : compareValues op _ _ = .ok c' := h₂
          obtain ⟨f₁, f₂⟩ := compareValues_flat h₁ hn.1
          rw [hv.flat_eq f₁, hw.flat_eq f₂, h₁] at h₂
          cases h₂; rfl
        | cons _ _ => cases h₁
  | .isPresent a, σ, τ, h, hr, hL => by
    unfold isMildTest at h; unfold againstLits at hr
    unfold test
    refine aboutAll_agrees (evalArgs_agree [a] (by unfold allMild allMild; rw [h]; rfl) (by unfold allRepeatLits allRepeatLits; rw [hr]; rfl) hL) fun vs ws σ' τ' b' c' ha _ h₁ h₂ => ?_
    cases ha with
    | nil => cases h₁
    | cons hv t => cases t with
      | nil => cases h₁; cases h₂; exact isPresent_alike hv
      | cons _ _ => cases h₁
  | .pred p es, σ, τ, h, hr, hL => by
    unfold isMildTest at h; unfold againstLits at hr
    rw [Bool.and_eq_true] at h
    cases p <;> first | (cases h.1; done) | skip
    unfold test
    refine aboutAll_agrees (evalAll_agree es h.2 hr hL) fun vs ws σ' τ' b' c' ha _ h₁ h₂ => ?_
    obtain ⟨hf, same⟩ := atMostDigits_flat h₁
    rw [← ha.flat hf] at h₂
    have : Except.ok b' = Except.ok c' := (same E' τ').symm.trans h₂
    cases this; rfl
  | .not c, σ, τ, h, hr, hL => by
    unfold isMildTest at h; unfold againstLits at hr
    unfold test
    intro b σ' d τ' h₁ h₂
    have ih := test_agrees (σ := σ) (τ := τ) c h hr hL
    cases hx : test E L c σ with
    | fail _ _ => rw [hx] at h₁; cases h₁
    | ok x _ => cases hy : test E' L' c τ with
      | fail _ _ => rw [hy] at h₂; cases h₂
      | ok y _ =>
        rw [hx] at h₁; rw [hy] at h₂
        obtain ⟨rfl, hs, ht⟩ := ih _ _ _ _ hx hy
        cases h₁; cases h₂; exact ⟨rfl, hs, ht⟩
  | .and cs, σ, τ, h, hr, hL => by unfold isMildTest at h; unfold againstLits at hr; unfold test; exact testAll_agrees cs h hr hL
  | .or cs, σ, τ, h, hr, hL => by unfold isMildTest at h; unfold againstLits at hr; unfold test; exact testAny_agrees cs h hr hL
  | .isA _ _, _, _, h, _, _ | .implies _ _, _, _, h, _, _ | .hasField _ _, _, _, h, _, _ | .hasSlot _ _, _, _, h, _, _ | .hasInternalMethod _ _, _, _, h, _, _ | .contains _ _, _, _, h, _, _
  | .isInstanceOf _ _, _, _, h, _, _ | .isByValue _ _, _, _, h, _, _ | .isAByValue _ _, _, _, h, _, _ | .compareByValue _ _ _, _, _, h, _, _ | .containsByValue _ _, _, _, h, _, _ => by unfold isMildTest at h; cases h
theorem testAll_agrees : ∀ (cs : List Test) {σ τ : M.Store}, allMildTests cs = true → allAgainstLits cs = true → AlikeIn σ τ L L' → AgreeOn σ τ (testAll E L cs σ) (testAll E' L' cs τ)
  | [], _, _, _, _, _ => by unfold testAll; exact .of
  | c :: cs, σ, τ, h, hr, hL => by
    unfold allMildTests at h; unfold allAgainstLits at hr
    rw [Bool.and_eq_true] at h hr
    unfold testAll
    exact ifTrue_agrees (test_agrees c h.1 hr.1 hL) fun σ' τ' hs ht => testAll_agrees cs h.2 hr.2 (hL.keeps hs ht)
theorem testAny_agrees : ∀ (cs : List Test) {σ τ : M.Store}, allMildTests cs = true → allAgainstLits cs = true → AlikeIn σ τ L L' → AgreeOn σ τ (testAny E L cs σ) (testAny E' L' cs τ)
  | [], _, _, _, _, _ => by unfold testAny; exact .of
  | c :: cs, σ, τ, h, hr, hL => by
    unfold allMildTests at h; unfold allAgainstLits at hr
    rw [Bool.and_eq_true] at h hr
    unfold testAny
    exact ifFalse_agrees (test_agrees c h.1 hr.1 hL) fun σ' τ' hs ht => testAny_agrees cs h.2 hr.2 (hL.keeps hs ht)
end
end

/-! ## Runs -/

theorem bindArgs_alike {lenient : Bool} : ∀ {ps : List Notation.ParamMode} {vs ws us us' : List (Value M)}, ps.all (· != .rest) = true → AlikeAll σ τ vs ws → bindArgs lenient ps vs σ = .ok us σ' → bindArgs lenient ps ws τ = .ok us' τ' →
    AlikeAll σ τ us us' ∧ σ' = σ ∧ τ' = τ
  | [], _, _, _, _, _, .nil, h₁, h₂ => by cases h₁; cases h₂; exact ⟨.nil, rfl, rfl⟩
  | [], _, _, _, _, _, .cons _ _, h₁, h₂ => by cases lenient <;> cases h₁ <;> cases h₂; exact ⟨.nil, rfl, rfl⟩
  | p :: ps, vs, ws, us, us', hp, ha, h₁, h₂ => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    -- one value more in front
    have front {v w : Value M} {vs ws : List (Value M)} (hv : Alike σ τ v w) (ha : AlikeAll σ τ vs ws) (h₁ : prependTo v (bindArgs lenient ps vs σ) = .ok us σ') (h₂ : prependTo w (bindArgs lenient ps ws τ) = .ok us' τ') :
        AlikeAll σ τ us us' ∧ σ' = σ ∧ τ' = τ := by
      cases hx : bindArgs lenient ps vs σ with
      | fail _ _ => rw [hx] at h₁; cases h₁
      | ok xs _ => cases hy : bindArgs lenient ps ws τ with
        | fail _ _ => rw [hy] at h₂; cases h₂
        | ok ys _ =>
          rw [hx] at h₁; rw [hy] at h₂
          cases h₁; cases h₂
          obtain ⟨hr, rfl, rfl⟩ := bindArgs_alike hp.2 ha hx hy
          exact ⟨.cons hv hr, rfl, rfl⟩
    cases ha with
    | nil =>
      cases p with
      | rest => cases hp.1
      | required => unfold bindArgs at h₁ h₂; cases lenient <;> simp only at h₁ h₂ <;> first | (cases h₁; done) | exact front (.flat rfl) .nil h₁ h₂
      | optional => unfold bindArgs at h₁ h₂; exact front (.flat rfl) .nil h₁ h₂
    | cons hv ha =>
      cases p with
      | rest => cases hp.1
      | required => unfold bindArgs at h₁ h₂; exact front hv ha h₁ h₂
      | optional => unfold bindArgs at h₁ h₂; exact front hv ha h₁ h₂

theorem alikeAll_nth : ∀ {vs ws : List (Value M)}, AlikeAll σ τ vs ws → ∀ i, Alike σ τ (nth .absent vs i) (nth .absent ws i)
  | _, _, .nil, _ => .flat rfl
  | _, _, .cons h _, 0 => h
  | _, _, .cons _ t, i + 1 => alikeAll_nth t i

theorem initialLocals_alike {vs ws : List (Value M)} {n : Nat} (h : AlikeAll σ τ vs ws) : AlikeIn σ τ (initialLocals vs n) (initialLocals ws n) := by
  have pad : ∀ {vs ws : List (Value M)} {n : Nat}, AlikeAll σ τ vs ws → AlikeAll σ τ (initialLocals.pad vs n) (initialLocals.pad ws n) := by
    intro vs ws n h
    induction h generalizing n with
    | nil => exact .refl fun _ hv => by rw [List.eq_of_mem_replicate hv]; exact .flat rfl
    | cons h _ ih => exact .cons h ih
  have size {vs ws : List (Value M)} (h : AlikeAll σ τ vs ws) : vs.length = ws.length := by induction h with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  exact ⟨size (pad h), fun i => alikeAll_nth (pad h) i⟩

/-- The arguments of a rule: the node, and the children that it refers to. -/
theorem kidArgs_alike {t u : Ref} {s : M.Str} (ht : There σ t) (hu : There τ u) (h : M.field σ t n%"Text" = .text s) (h' : M.field τ u n%"Text" = .text s) {ks : List ParseNode} :
    ∀ is : List Nat, AlikeAll σ τ (kidArgs t ks is ++ []) (kidArgs u ks is ++ [])
  | [] => .nil
  | i :: is => by
    unfold kidArgs
    refine .cons ?_ (kidArgs_alike ht hu h h' is)
    cases nth .absent ks i <;> first | exact .flat rfl | exact .node ht hu h h'

variable {S : AlgId → Prop}

/-- Two runs of such an algorithm that begin with alike locals return alike values. -/
theorem Ran.same (hS : Closed P S) {a : AlgId} {pc : Nat} {L : Locals M} {v : Value M} (h : Ran P σ a pc L v σ') : ∀ {τ : M.Store} {L' : Locals M} {w : Value M} {τ' : M.Store}, S a → AlikeIn σ τ L L' → Ran P τ a pc L' w τ' →
    Alike σ' τ' v w ∧ Keeps σ σ' ∧ Keeps τ τ' := by
  induction h with
  | @own σ a pc L v σ' p i pc₁ L₁ σ₁ hf h next ih =>
    intro τ L' w τ' ha hL h'
    obtain ⟨hi, _⟩ := hS.steps _ _ _ _ ha hf
    obtain ⟨E, _, h⟩ := h
    cases h' with
    | @own _ _ _ _ _ _ _ i' pc₂ L₂ τ₁ hf' h' next' =>
      rw [hf] at hf'; cases hf'
      obtain ⟨E', _, h'⟩ := h'
      -- both go to the same instruction, with alike locals
      have go (he : pc₁ = pc₂) (hL' : AlikeIn σ₁ τ₁ L₁ L₂) (hs : Keeps σ σ₁) (ht : Keeps τ τ₁) : Alike σ' τ' v w ∧ Keeps σ σ' ∧ Keeps τ τ' := by
        subst he
        obtain ⟨hv, hs', ht'⟩ := ih ha hL' next'
        exact ⟨hv, hs.trans hs', ht.trans ht'⟩
      unfold isComparable at hi
      cases i with
      | eval d e =>
        rw [Bool.and_eq_true] at hi
        obtain ⟨x, hx, rfl, rfl⟩ := h
        obtain ⟨y, hy, rfl, rfl⟩ := h'
        obtain ⟨hv, hs, ht⟩ := eval_agrees e hi.1 hi.2 hL _ _ _ _ hx hy
        exact go rfl ((hL.keeps hs ht).set hv d) hs ht
      | branch t skip =>
        rw [Bool.and_eq_true] at hi
        obtain ⟨rfl, h⟩ := h
        obtain ⟨rfl, h'⟩ := h'
        have agree := test_agrees (E := E) (E' := E') t hi.1 hi.2 hL
        rcases h with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases h' with ⟨hy, rfl⟩ | ⟨hy, rfl⟩ <;> obtain ⟨he, hs, ht⟩ := agree _ _ _ _ hx hy <;> first | (cases he; done) | exact go rfl (hL.keeps hs ht) hs ht
      | assert t =>
        rw [Bool.and_eq_true] at hi
        obtain ⟨hx, rfl, rfl⟩ := h
        obtain ⟨hy, rfl, rfl⟩ := h'
        obtain ⟨_, hs, ht⟩ := test_agrees t hi.1 hi.2 hL _ _ _ _ hx hy
        exact go rfl (hL.keeps hs ht) hs ht
      | jump skip =>
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨rfl, rfl, rfl⟩ := h'
        exact go rfl hL (.refl _) (.refl _)
      | _ => exact h.elim
    | ret hf' _ _ => rw [hf] at hf'; cases hf'; obtain ⟨_, _, ⟨⟩⟩ := h
    | call hf' _ _ _ _ _ _ _ => rw [hf] at hf'; cases hf'; obtain ⟨_, _, ⟨⟩⟩ := h
  | @ret σ a pc L v σ' p e E hf _ h =>
    intro τ L' w τ' ha hL h'
    obtain ⟨hi, _⟩ := hS.steps _ _ _ _ ha hf
    unfold isComparable at hi
    rw [Bool.and_eq_true] at hi
    cases h' with
    | own hf' h' _ => rw [hf] at hf'; cases hf'; obtain ⟨_, _, h'⟩ := h'; exact h'.elim
    | ret hf' _ h' => rw [hf] at hf'; cases hf'; exact eval_agrees e hi.1 hi.2 hL _ _ _ _ h h'
    | call hf' _ _ _ _ _ _ _ => rw [hf] at hf'; cases hf'
  | @call σ a pc L v σ' p d f args vs σ₁ g ws q us σ₂ x σ₃ E hf hE he hr hd hb _ _ ih₁ ih₂ =>
    intro τ L' w τ' ha hL h'
    obtain ⟨hi, hc⟩ := hS.steps _ _ _ _ ha hf
    cases h' with
    | own hf' h' _ => rw [hf] at hf'; cases hf'; obtain ⟨_, _, h'⟩ := h'; exact h'.elim
    | ret hf' _ _ => rw [hf] at hf'; cases hf'
    | @call _ _ _ _ _ _ _ _ _ _ vs' τ₁ g' ws' q' us' τ₂ x' τ₃ E' hf' hE' he' hr' hd' hb' inner' next' =>
      rw [hf] at hf'; cases hf'
      -- what both calls come to
      have go (hm : allMild args = true ∧ allRepeatLits args = true) (same : ∀ {σ₁ τ₁ : M.Store} {vs vs' : List (Value M)}, AlikeAll σ₁ τ₁ vs vs' → resolve E σ₁ f vs = .ok ⟨g, ws, false⟩ → resolve E' τ₁ f vs' = .ok ⟨g', ws', false⟩ →
          g = g' ∧ S g ∧ AlikeAll σ₁ τ₁ ws ws') : Alike σ' τ' v w ∧ Keeps σ σ' ∧ Keeps τ τ' := by
        obtain ⟨hvs, hs, ht⟩ := evalArgs_agree args hm.1 hm.2 hL _ _ _ _ he he'
        obtain ⟨rfl, hg, hws⟩ := same hvs hr hr'
        rw [hd] at hd'; cases hd'
        obtain ⟨hid, hp⟩ := hS.ids _ _ hg hd
        obtain ⟨hus, rfl, rfl⟩ := bindArgs_alike hp hws hb hb'
        obtain ⟨hx, hs', ht'⟩ := ih₁ (by rw [hid]; exact hg) (initialLocals_alike hus) inner'
        have hs := hs.trans hs'; have ht := ht.trans ht'
        obtain ⟨hv, hs'', ht''⟩ := ih₂ ha ((hL.keeps hs ht).set hx d) next'
        exact ⟨hv, hs.trans hs'', ht.trans ht''⟩
      cases f with
      | alg b =>
        unfold isComparable at hi
        rw [Bool.and_eq_true] at hi
        refine go hi fun hvs h₁ h₂ => ?_
        cases h₁; cases h₂; exact ⟨rfl, hc, hvs⟩
      | sdo op =>
        unfold isComparable at hi
        rw [Bool.and_eq_true, Bool.and_eq_true] at hi
        refine go hi.1 fun {σ₁ τ₁ vs vs'} hvs h₁ h₂ => ?_
        -- the rule for the same node
        cases hvs with
        | nil => cases h₁
        | @cons a b as bs hn rest =>
          cases hn with
          | flat hn => cases a <;> first | (cases hn; done) | cases h₁
          | list => cases h₁
          | @node t u n s ht hu hs₁ hs₂ =>
            change (match E.prog.sdos.find? op with | some table => (match findRule table n with | some (r, n) => Except.ok (ruleTarget σ₁ op t as r n) | none => _) | none => _) = _ at h₁
            change (match E'.prog.sdos.find? op with | some table => (match findRule table n with | some (r, n) => Except.ok (ruleTarget τ₁ op u bs r n) | none => _) | none => _) = _ at h₂
            rw [hE] at h₁; rw [hE'] at h₂
            cases htab : P.sdos.find? op with
            | none => rw [htab] at h₁; cases h₁
            | some table =>
              rw [htab] at h₁ h₂
              simp only at h₁ h₂
              cases hru : findRule table n with
              | none => rw [hru] at h₁; cases h₁
              | some rn =>
                obtain ⟨r, n'⟩ := rn
                rw [hru] at h₁ h₂
                simp only [ruleTarget, hc.1] at h₁ h₂
                cases h₁; cases h₂
                refine ⟨rfl, hc.2 table n r n' htab hru, .cons (.node ht hu hs₁ hs₂) ?_⟩
                have := (kidArgs_alike ht hu hs₁ hs₂ (ks := n'.kids) r.kids)
                rw [List.append_nil, List.append_nil] at this
                exact this.append rest
      | _ => unfold isComparable at hi; cases hi

theorem bindArgs_length {lenient : Bool} : ∀ {ps : List Notation.ParamMode} {vs us : List (Value M)} {σ σ' : M.Store}, bindArgs lenient ps vs σ = .ok us σ' → us.length = ps.length := by
  intro ps
  induction ps with
  | nil => intro vs us _ _ h; cases vs <;> cases lenient <;> cases h <;> rfl
  | cons p ps ih =>
    have front {v : Value M} {vs us : List (Value M)} {σ σ' : M.Store} (h : prependTo v (bindArgs lenient ps vs σ) = .ok us σ') : us.length = (p :: ps).length := by
      cases hx : bindArgs lenient ps vs σ with
      | fail _ _ => rw [hx] at h; cases h
      | ok xs _ => rw [hx] at h; cases h; exact congrArg Nat.succ (ih hx)
    intro vs us _ _ h
    cases p with
    | rest =>
      unfold bindArgs at h
      split at h
      · exact front h
      · cases h
    | required => cases vs with
      | nil => cases lenient <;> first | (cases h; done) | exact front h
      | cons _ _ => exact front h
    | optional => cases vs <;> exact front h

/-- Behind the parameters there is nothing when an activation begins. -/
theorem initialLocals_beyond {vs : List (Value M)} {n d : Nat} (h : vs.length ≤ d) : local? (initialLocals vs n) d = .absent := by
  have pad : ∀ {vs : List (Value M)} {n d : Nat}, vs.length ≤ d → nth .absent (initialLocals.pad vs n) d = .absent := by
    intro vs
    induction vs with
    | nil =>
      intro n d _
      have : ∀ n d : Nat, nth .absent (List.replicate n (.absent : Value M)) d = .absent := by
        intro n
        induction n with
        | zero => intro d; rfl
        | succ n ih => intro d; cases d <;> first | rfl | exact ih _
      exact this n d
    | cons v vs ih =>
      intro n d h
      cases d with
      | zero => cases h
      | succ d => exact ih (Nat.le_of_succ_le_succ h)
  exact pad h

/-! ## One value for a text -/

/-- Whether an algorithm is a rule of StringNumericValue, or RoundMVResult: what gives a Number. -/
def callsForNumber : Callee → Bool
  | .alg g => Nat.beq g n%"RoundMVResult"
  | .sdo op => Nat.beq op n%"StringNumericValue"
  | _ => false

/-- Whether an instruction writes only Numbers to the local `d`, as far as that is known of what it calls. -/
def writesNumber (d : Nat) : Instr → Bool
  | .eval d' _ => !Nat.beq d' d
  | .call d' f _ => !Nat.beq d' d || callsForNumber f
  | _ => true

/-- Whether an algorithm with this code and `n` parameters returns only Numbers: what the primitive `toNumber` gives, a literal, and what has come from one of those, with another sign or not. -/
def returnsNumber (n : Nat) (code : List Line) : Bool :=
  let isNumber (d : Nat) : Bool := Nat.ble n d && code.all fun l => writesNumber d l.instr
  code.all fun l => match l.instr with
    | .ret (.prim .toNumber _) | .ret (.lit (.number _)) => true
    | .ret (.var d) | .ret (.prim .neg [.var d]) => isNumber d
    | .ret _ => false
    | _ => true

/-- Whether code returns only Strings. -/
def returnsText (code : List Line) : Bool := code.all fun l => match l.instr with
  | .ret (.prim .stringConcat _) | .ret (.lit (.string _)) => true
  | .ret _ => false
  | _ => true

/-- The algorithms that CanonicalNumericIndexString rests on are such a set. The rules of StringNumericValue and RoundMVResult return Numbers, and Number::toString a String. -/
structure IsSettled (P : Machine.Program) : Prop where
  closed : ∃ S : AlgId → Prop, Closed P S ∧ S n%"Number::toString" ∧ ∀ table n r n', P.sdos.find? n%"StringNumericValue" = some table → findRule table n = some (r, n') → S r.proc
  numbers : ∀ g q, P.def? g = some (.proc q) → (g = n%"RoundMVResult" ∨ ∃ table n r n', P.sdos.find? n%"StringNumericValue" = some table ∧ findRule table n = some (r, n') ∧ r.proc = g) →
    q.id = g ∧ returnsNumber q.params.length q.code.toList = true
  texts : ∀ q, P.def? n%"Number::toString" = some (.proc q) → q.id = n%"Number::toString" ∧ returnsText q.code.toList = true

section
variable (settled : IsSettled P)
include settled

theorem readAs_one {s : M.Str} {root : ParseNode} {v w : Value M} (h : ReadAs P s root v) (h' : ReadAs P s root w) (hv : isFlat v = true) : v = w := by
  obtain ⟨S, hS, _, hr⟩ := settled.closed
  obtain ⟨σ, t, table, r, n, q, us, σ₁, τ, ht, hs, htab, hru, hd, hb, hran⟩ := h
  obtain ⟨σ', t', table', r', n', q', us', σ₁', τ', ht', hs', htab', hru', hd', hb', hran'⟩ := h'
  rw [htab] at htab'; cases htab'
  rw [hru] at hru'; cases hru'
  rw [hd] at hd'; cases hd'
  have hg := hr _ _ _ _ htab hru
  obtain ⟨hid, hp⟩ := hS.ids _ _ hg hd
  obtain ⟨hus, rfl, rfl⟩ := bindArgs_alike hp (.cons (.node ht ht' hs hs') (kidArgs_alike ht ht' hs hs' r.kids)) hb hb'
  exact ((hran.same hS (by rw [hid]; exact hg) (initialLocals_alike hus) hran').1.flat_eq hv).symm

theorem reads_one {t : M.Str} {v w : Value M} (h : Reads P t v) (h' : Reads P t w) (hv : isFlat v = true) : v = w := by
  unfold Reads at h h'
  split at h
  · next hp => rw [hp] at h'; exact readAs_one settled h h' hv
  · next hp => rw [hp] at h'; exact h.trans h'.symm
  · exact h.elim

theorem writes_one {x v w : Value M} (hx : isFlat x = true) (h : Writes P x v) (h' : Writes P x w) (hv : isFlat v = true) : v = w := by
  obtain ⟨S, hS, hn, _⟩ := settled.closed
  obtain ⟨σ, q, τ, hd, hran⟩ := h
  obtain ⟨σ', q', τ', hd', hran'⟩ := h'
  rw [hd] at hd'; cases hd'
  obtain ⟨hid, _⟩ := hS.ids _ _ hn hd
  exact ((hran.same hS (by rw [hid]; exact hn) (initialLocals_alike (.cons (.flat hx) (.cons (.flat rfl) .nil))) hran').1.flat_eq hv).symm

omit settled in
theorem line_of {g : AlgId} {q : Proc} {pc : Nat} {l : Line} (hd : P.def? g = some (.proc q)) (h : Machine.fetch P g pc = some l) : l ∈ q.code.toList := by
  unfold Machine.fetch at h
  rw [hd] at h
  exact nth?_mem (show nth? q.code.toList pc = _ from h)

/-- A local that only gets Numbers has one, or nothing yet. -/
def IsNumber (v : Value M) : Prop := v = .absent ∨ ∃ x, v = .num x

omit settled in
theorem isNumber_set {L : Locals M} {d e : Nat} {v : Value M} (hL : IsNumber (local? L d)) (hv : e = d → IsNumber v) : IsNumber (local? (setLocal L e v) d) := by
  by_cases he : e < L.size
  · rw [local?_setLocal L e d v he]
    split
    · next h => exact hv h
    · exact hL
  · have : setLocal L e v = L := by
      unfold setLocal
      rw [setNth_eq, List.set_eq_of_length_le (by simpa using Nat.le_of_not_lt he)]
    rw [this]; exact hL

/-- What comes back from such an algorithm is a Number. -/
theorem ran_number {a : AlgId} {pc : Nat} {L : Locals M} {v : Value M} (h : Ran P σ a pc L v σ') : ∀ q, P.def? a = some (.proc q) →
    (a = n%"RoundMVResult" ∨ ∃ table n r n', P.sdos.find? n%"StringNumericValue" = some table ∧ findRule table n = some (r, n') ∧ r.proc = a) →
    (∀ d, (Nat.ble q.params.length d && q.code.toList.all fun l => writesNumber d l.instr) = true → IsNumber (local? L d)) → ∃ x, v = .num x := by
  induction h with
  | @own σ a pc L v σ' p i pc' L' σ₁ hf h _ ih =>
    intro q hd ha hL
    refine ih q hd ha fun d hn => ?_
    have hn' := hn
    rw [Bool.and_eq_true, List.all_eq_true] at hn'
    have hw := hn'.2 _ (line_of hd hf)
    obtain ⟨E, _, h⟩ := h
    cases i with
    | eval e x =>
      obtain ⟨y, _, _, rfl⟩ := h
      refine isNumber_set (hL d hn) fun e => ?_
      subst e
      simp only [writesNumber, Nat.beq_refl] at hw; cases hw
    | branch => obtain ⟨rfl, _⟩ := h; exact hL d hn
    | assert => obtain ⟨_, _, rfl⟩ := h; exact hL d hn
    | jump => obtain ⟨_, rfl, _⟩ := h; exact hL d hn
    | _ => exact h.elim
  | @ret σ a pc L v σ' p e E hf _ h =>
    intro q hd ha hL
    have hr := (settled.numbers a q hd ha).2
    unfold returnsNumber at hr
    have hr := List.all_eq_true.1 hr _ (line_of hd hf)
    simp only at hr
    split at hr
    · next heq => cases heq; unfold eval at h
                  cases hx : evalArgs E L _ σ with
                  | fail _ _ => rw [hx] at h; cases h
                  | ok vs σ₁ =>
                    rw [hx] at h
                    replace h : Prim.toNumber E vs σ₁ = .ok v σ' := h
                    unfold Prim.toNumber at h
                    split at h
                    · cases h; exact ⟨_, rfl⟩
                    · unfold Prim.nearestToReal at h
                      split at h
                      · cases h; exact ⟨_, rfl⟩
                      · split at h <;> cases h; exact ⟨_, rfl⟩
                      · cases h
                    · cases h
    · next l heq =>
      cases heq
      replace h : readLiteral (Prim.literal E σ (.number l)) σ = .ok v σ' := h
      cases l with
      | infinity b => cases b <;> (cases h; exact ⟨_, rfl⟩)
      | _ => cases h; exact ⟨_, rfl⟩
    · next d heq =>
      cases heq
      obtain ⟨rfl, _⟩ := eval_var_ok h
      rcases hL d hr with e | h'
      · exfalso
        replace h : readLocal (local? L d) σ = .ok _ σ' := h
        rw [e] at h; cases h
      · exact h'
    · next d heq =>
      cases heq
      replace h : Prim.neg E [local? L d] σ = .ok v σ' := h
      rcases hL d hr with e | ⟨x, e⟩
      · rw [e] at h; cases h
      · rw [e] at h; cases h; exact ⟨_, rfl⟩
    · cases hr
    · next hn => exact absurd rfl (hn _)
  | @call σ a pc L v σ' p d f args vs σ₁ g ws q' us σ₂ x σ₃ E hf hE he hr hdef hb _ _ ih₁ ih₂ =>
    intro q hd ha hL
    refine ih₂ q hd ha fun d' hn => ?_
    refine isNumber_set (hL d' hn) fun e => .inr ?_
    subst e
    rw [Bool.and_eq_true, List.all_eq_true] at hn
    have hw := hn.2 _ (line_of hd hf)
    unfold writesNumber at hw
    simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at hw
    -- what it calls gives a Number, too
    have inner (hg : g = n%"RoundMVResult" ∨ ∃ table n r n', P.sdos.find? n%"StringNumericValue" = some table ∧ findRule table n = some (r, n') ∧ r.proc = g) : ∃ y, x = .num y := by
      obtain ⟨hid, _⟩ := settled.numbers g q' hdef hg
      refine ih₁ q' (by rw [hid]; exact hdef) (by rw [hid]; exact hg) fun d'' hn' => ?_
      rw [Bool.and_eq_true] at hn'
      have hlen := bindArgs_length hb
      refine .inl ?_
      exact initialLocals_beyond (hlen ▸ Nat.le_of_ble_eq_true hn'.1)
    cases f with
    | alg b => cases hr; exact inner (.inl (Nat.eq_of_beq_eq_true hw))
    | sdo op =>
      obtain rfl := Nat.eq_of_beq_eq_true hw
      unfold resolve at hr
      split at hr <;> first | (rename_i h; cases h; done) | skip
      · next heq =>
        cases heq
        rw [hE] at hr
        split at hr
        · next table ht =>
          split at hr
          · next r n' hru =>
            cases hr
            exact inner (.inr ⟨table, _, r, n', ht, hru, rfl⟩)
          · cases hr
        · cases hr
      · cases hr
    | _ => cases hw

theorem reads_number {t : M.Str} {v : Value M} (h : Reads P t v) : ∃ x, v = .num x := by
  unfold Reads at h
  split at h
  · obtain ⟨σ, t, table, r, n, q, us, σ₁, τ, _, _, htab, hru, hd, hb, hran⟩ := h
    have ha : r.proc = n%"RoundMVResult" ∨ ∃ table n r' n', P.sdos.find? n%"StringNumericValue" = some table ∧ findRule table n = some (r', n') ∧ r'.proc = r.proc := .inr ⟨table, _, r, n, htab, hru, rfl⟩
    obtain ⟨hid, _⟩ := settled.numbers _ q hd ha
    refine ran_number settled hran q (by rw [hid]; exact hd) (by rw [hid]; exact ha) fun d hn => .inl ?_
    rw [Bool.and_eq_true] at hn
    exact initialLocals_beyond (bindArgs_length hb ▸ Nat.le_of_ble_eq_true hn.1)
  · exact ⟨_, h⟩
  · exact h.elim

theorem writes_text {x v : Value M} (h : Writes P x v) : ∃ s, v = .str s := by
  obtain ⟨σ, q, τ, hd, hran⟩ := h
  obtain ⟨hid, ht⟩ := settled.texts q hd
  generalize initialLocals [x, Prim.int 10] q.size = L at hran
  generalize (0 : Nat) = pc at hran
  rw [hid] at hran
  generalize ha : n%"Number::toString" = a at hran
  induction hran with
  | own _ _ _ ih => exact ih ha
  | call _ _ _ _ _ _ _ _ _ ih => exact ih ha
  | @ret σ a pc L v τ p e E hf _ h =>
    subst ha
    have hr := List.all_eq_true.1 ht _ (line_of hd hf)
    simp only at hr
    split at hr
    · next heq =>
      cases heq
      unfold eval at h
      cases hx : evalArgs E L _ σ with
      | fail _ _ => rw [hx] at h; cases h
      | ok vs σ₁ =>
        rw [hx] at h
        replace h : Prim.stringConcat E vs σ₁ = .ok v τ := h
        unfold Prim.stringConcat at h
        split at h
        · split at h <;> cases h; exact ⟨_, rfl⟩
        · cases h
    · next heq => cases heq; cases h; exact ⟨_, rfl⟩
    · cases hr
    · next hn => exact absurd rfl (hn _)

/-- spec 010 FR12 (§7.1.21): whatever the store and the environment are, the steps of CanonicalNumericIndexString come to one value for a text, when what they read and write has no address. -/
theorem canonical_one {t : M.Str} {v w : Value M} (h : Canonical P t v) (h' : Canonical P t w) : v = w := by
  unfold Canonical at h h'
  split at h
  · next hm => rw [hm] at h'; exact h.trans h'.symm
  · next hm =>
    rw [hm] at h'
    obtain ⟨x, s, hx, hs, rfl⟩ := h
    obtain ⟨x', s', hx', hs', rfl⟩ := h'
    have fx : isFlat x = true := by obtain ⟨y, rfl⟩ := reads_number settled hx; rfl
    have fs : isFlat s = true := by obtain ⟨y, rfl⟩ := writes_text settled hs; rfl
    obtain rfl := reads_one settled hx hx' fx
    rw [writes_one settled fx hs hs' fs]
end

end EcmaEngine.Invariants
