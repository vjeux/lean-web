import Pdf.Interactive.Document

/-!
# Interpreting a page within its limits (ISO 32000-2, 7.8, 8.7, 8.10 and 9.6.4)

A form, a glyph of a font of type 3, the cell of a pattern and a soft mask are content streams of their own. Each of those is read with one
less of `depth`, and with none left the reading ends with a limit by name. All content streams of a page also share one operator budget
(`Limits.operators`): each operator takes one from it, and when none is left the next operator ends the page with a limit by name. The loop
over one stream is given one more of fuel than the stream has bytes, so that many operators of it run at most.
-/

namespace Pdf

open Raster (Transform)

/-- The stop of a nesting of content streams that has used all of `depth`. -/
def nestLimit : Stop := .limit "content streams in each other"

/-- The stop of a page that has used all of its operator budget. -/
def operatorLimit : Stop := .limit "operators on a page"

/-- A callback for reference XObjects that never increases the remaining operator budget. -/
def Context.ElsewhereBounded (context : Context) : Prop :=
  ∀ form matrix clip budget marks left, context.elsewhere form matrix clip budget = .ok (marks, left) → left ≤ budget

/-- If a bind succeeds, its first action succeeds. -/
private theorem except_bind_ok {α β : Type} {x : Except Stop α} {f : α → Except Stop β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error stop => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- If `Except.bind` succeeds, its first action succeeds. -/
private theorem except_bind_ok' {α β : Type} {x : Except Stop α} {f : α → Except Stop β} {b : β}
    (h : Except.bind x f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error stop => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- If a monadic fold threads a budget that no step increases, the final budget does not exceed the starting budget. -/
private theorem list_foldlM_budget_le {α σ : Type} {f : σ × Nat → α → Except Stop (σ × Nat)}
    (hf : ∀ s b a s' l, f (s, b) a = .ok (s', l) → l ≤ b) :
    ∀ (xs : List α) (s : σ) (b : Nat) (s' : σ) (l : Nat),
      xs.foldlM f (s, b) = .ok (s', l) → l ≤ b := by
  intro xs
  induction xs with
  | nil =>
    intro s b s' l h
    cases h
    exact Nat.le_refl b
  | cons x xs ih =>
    intro s b s' l h
    rw [List.foldlM_cons] at h
    obtain ⟨⟨s1, b1⟩, h1, h2⟩ := except_bind_ok h
    exact Nat.le_trans (ih s1 b1 s' l h2) (hf s b x s1 b1 h1)

namespace Machine

/-- spec 070 FR12, FR22: with no fuel left, the loop over a content stream ends. -/
theorem run_of_no_fuel (context : Context) (bytes : ByteArray)
    (step : Machine → Nat → String → List Object → Except Stop (Machine × Nat))
    (pos budget : Nat) (machine : Machine) :
    run context bytes step 0 pos budget machine = .error (.wrong ⟨pos, .object⟩) :=
  rfl

/-- spec 070 FR15, FR22: with no operator budget left, the next operator in a content stream stops the loop with the operator limit. -/
theorem run_of_no_budget (context : Context) (bytes : ByteArray)
    (step : Machine → Nat → String → List Object → Except Stop (Machine × Nat))
    (fuel pos : Nat) (machine : Machine) (operands : List Object) (operator : String) (next : Nat)
    (h : objectsAt bytes pos false context.limits.depth = .ok ((operands, .word operator), next)) :
    run context bytes step (fuel + 1) pos 0 machine = .error operatorLimit := by
  unfold run
  rw [h]
  by_cases hbi : operator = "BI"
  · subst hbi; rfl
  · simp [operatorLimit, Bind.bind, Except.bind]

/-- Helper for the `BI` inline image branch of `run`. -/
private theorem run_inline_ok_budget_le (context : Context) (bytes : ByteArray)
    (step : Machine → Nat → String → List Object → Except Stop (Machine × Nat))
    (fuel pos budget next : Nat) (machine : Machine) (marks : List Mark) (left : Nat)
    (ih : ∀ p b m, run context bytes step fuel p b m = .ok (marks, left) → left ≤ b)
    (h : (do

      let ((objects, ending), next) ← objectsAt bytes next false context.limits.depth
      let some own := inlineDictionary objects | throw (Stop.wrong ⟨next, .image⟩)
      if ending != Ending.word "ID" then throw (Stop.wrong ⟨next, .misplaced "BI"⟩)
      let entries := Image.inlineEntries own context.spaces
      let (data, next) ← inlineData bytes next entries (plainSize context.place entries)
      if (← Filter.named context.place entries).any fun (name, _) => !Image.isForInline name then
        throw (Stop.wrong ⟨pos, .image⟩)
      run context bytes step fuel next budget (← paintImage context machine entries data)) = .ok (marks, left)) :
    left ≤ budget + 1 := by
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, liftM, monadLift,
    MonadLift.monadLift] at h
  repeat (first
    | exact Nat.le_trans (ih _ budget _ h) (Nat.le_succ budget)
    | cases h
    | split at h)

theorem tried_ok_budget_le (context : Context) (step : Machine → Nat → String → List Object → Except Stop (Machine × Nat))
    (hstep : ∀ m b op ops m' left, step m b op ops = .ok (m', left) → left ≤ b) (next : Machine) (budget : Nat) (operator : String) (own : Option (List Object))
    (after : Machine) (left : Nat) (isOut : Bool) (h : tried context step next budget operator own = .ok (after, left, isOut)) : left ≤ budget := by
  unfold tried at h
  split at h
  · cases h; exact Nat.le_refl _
  · split at h
    · split at h
      · cases h; exact Nat.le_refl _
      · cases h
    · cases h
    · rename_i hs
      cases h; exact hstep _ _ _ _ _ _ hs

/-- spec 070 FR4, FR15, FR22: an operator that a viewer takes in its own way leaves no more of the operator budget than one that is taken as it stands. -/
theorem taken_ok_budget_le (context : Context) (step : Machine → Nat → String → List Object → Except Stop (Machine × Nat))
    (hstep : ∀ m b op ops m' left, step m b op ops = .ok (m', left) → left ≤ b) (machine : Machine) (budget : Nat) (operator : String) (operands : List Object)
    (machine' : Machine) (left : Nat) (h : taken context step machine budget operator operands = .ok (machine', left)) : left ≤ budget := by
  unfold taken at h
  simp only at h
  split at h
  · cases h; exact Nat.le_refl _
  obtain ⟨⟨after, left', isOut⟩, hs, h⟩ := except_bind_ok h
  have own := tried_ok_budget_le context step hstep _ _ _ _ _ _ _ hs
  simp only at h
  split at h
  · cases h; exact own
  · obtain ⟨⟨_, _, isOutThere⟩, _, h⟩ := except_bind_ok h
    simp only at h
    split at h
    · cases h; exact own
    · cases h

/-- spec 070 FR15, FR22: if `step` never increases the operator budget, then `run` never increases it either, so the number of operators
executed (`budget - left`) is at most `budget`. -/
theorem run_ok_budget_le (context : Context) (bytes : ByteArray)
    (step : Machine → Nat → String → List Object → Except Stop (Machine × Nat))
    (hstep : ∀ m b op ops m' left, step m b op ops = .ok (m', left) → left ≤ b) :
    ∀ (fuel pos budget : Nat) (machine : Machine) (marks : List Mark) (left : Nat),
      run context bytes step fuel pos budget machine = .ok (marks, left) → left ≤ budget := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos budget machine marks left h
    cases h
  | succ fuel ih =>
    intro pos budget machine marks left h
    unfold run at h
    obtain ⟨⟨⟨operands, ending⟩, next⟩, _, hrest⟩ := except_bind_ok h
    cases ending with
    | dataEnd =>
      cases hrest
      exact Nat.le_refl budget
    | word operator =>
      by_cases hbi : operator = "BI"
      · subst hbi
        cases budget with
        | zero => cases hrest
        | succ budget =>
          exact run_inline_ok_budget_le context bytes step fuel pos budget next machine marks left
            (fun p b m hc => ih p b m marks left hc) hrest
      · cases budget with
        | zero => simp at hrest
        | succ budget =>
          simp only [Bind.bind, Except.bind] at hrest
          by_cases h1 : (!isOperator operator) = true
          · simp only [h1, ↓reduceIte] at hrest
            exact Nat.le_trans (ih next budget _ marks left hrest) (Nat.le_succ budget)
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrest
            split at hrest
            · split at hrest
              · cases hrest
              · cases hrest; exact Nat.le_succ _
            · obtain ⟨⟨m', b'⟩, hs, hcall⟩ := except_bind_ok' hrest
              exact Nat.le_trans (ih next b' m' marks left hcall)
                (Nat.le_trans (taken_ok_budget_le context step hstep machine budget operator operands m' b' hs) (Nat.le_succ budget))

/-- spec 070 FR15, FR22: every operator token (`BI` or any word operator) strictly consumes at least one unit of the operator budget. -/
theorem run_ok_budget_lt_of_word (context : Context) (bytes : ByteArray)
    (step : Machine → Nat → String → List Object → Except Stop (Machine × Nat))
    (hstep : ∀ m b op ops m' left, step m b op ops = .ok (m', left) → left ≤ b)
    (fuel pos budget : Nat) (machine : Machine) (operands : List Object) (operator : String) (next : Nat)
    (marks : List Mark) (left : Nat)
    (hobj : objectsAt bytes pos false context.limits.depth = .ok ((operands, .word operator), next))
    (hrun : run context bytes step (fuel + 1) pos budget machine = .ok (marks, left)) :
    left < budget := by
  cases budget with
  | zero =>
    rw [run_of_no_budget context bytes step fuel pos machine operands operator next hobj] at hrun
    cases hrun
  | succ budget =>
    unfold run at hrun
    rw [hobj] at hrun
    simp only [Bind.bind, Except.bind] at hrun
    by_cases hbi : operator = "BI"
    · subst hbi
      obtain ⟨⟨⟨objects, ending⟩, next1⟩, _, hrun⟩ := except_bind_ok' hrun
      cases hd : inlineDictionary objects with
      | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at hrun
      | some own =>
        simp only [hd] at hrun
        by_cases h2 : (ending != .word "ID") = true
        · simp [h2, throw, throwThe, MonadExceptOf.throw] at hrun
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨⟨data, next2⟩, _, hrun⟩ := except_bind_ok' hrun
          obtain ⟨filters, _, hrun⟩ := except_bind_ok' hrun
          by_cases h3 : (filters.any fun (name, _) => !Image.isForInline name) = true
          · simp [h3, throw, throwThe, MonadExceptOf.throw] at hrun
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨m', _, hcall⟩ := except_bind_ok' hrun
            exact Nat.lt_succ_of_le (run_ok_budget_le context bytes step hstep fuel next2 budget m' marks left hcall)
    · by_cases h1 : (!isOperator operator) = true
      · simp only [h1, ↓reduceIte] at hrun
        exact Nat.lt_succ_of_le (run_ok_budget_le context bytes step hstep fuel next budget _ marks left hrun)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun
        split at hrun
        · split at hrun
          · cases hrun
          · cases hrun; exact Nat.lt_succ_self _
        · obtain ⟨⟨m', b'⟩, hs, hcall⟩ := except_bind_ok' hrun
          exact Nat.lt_succ_of_le (Nat.le_trans
            (run_ok_budget_le context bytes step hstep fuel next b' m' marks left hcall)
            (taken_ok_budget_le context step hstep machine budget operator operands m' b' hs))

/-- spec 070 FR12, FR22: with no depth left, a content stream is not read. -/
theorem runStream_of_no_depth (context : Context) (budget : Nat) (state : GraphicsState) (isUncolored : Bool) (bytes : ByteArray) :
    runStream context 0 budget state isUncolored bytes = .error nestLimit := by
  simp [runStream, nestLimit]

/-- spec 070 FR12, FR22: with a depth left, a content stream is the loop over its operators, with one less depth for what it nests, the
remaining operator budget, and fuel one more than it has bytes. -/
theorem runStream_succ (context : Context) (depth budget : Nat) (state : GraphicsState) (isUncolored : Bool) (bytes : ByteArray) :
    runStream context (depth + 1) budget state isUncolored bytes =
      run context bytes (fun machine budget operator operands => step context depth budget machine operator operands)
        (bytes.size + 1) 0 budget { state, isUncolored } := by
  rw [runStream]

/-- spec 070 FR12, FR22: a content stream of `n` bytes is read with fuel `n + 1`. With no fuel left the loop stops, so at most `n + 1`
operators of that stream run. -/
theorem runStream_steps_le_size_succ (context : Context) (depth budget : Nat) (state : GraphicsState) (isUncolored : Bool)
    (bytes : ByteArray) :
    runStream context (depth + 1) budget state isUncolored bytes =
        run context bytes (fun machine budget operator operands => step context depth budget machine operator operands)
          (bytes.size + 1) 0 budget { state, isUncolored } ∧
      ∀ pos left machine,
        run context bytes (fun machine budget operator operands => step context depth budget machine operator operands)
          0 pos left machine = .error (.wrong ⟨pos, .object⟩) :=
  ⟨runStream_succ context depth budget state isUncolored bytes, fun pos left machine => run_of_no_fuel context bytes _ pos left machine⟩

/-- spec 070 FR12, FR22: with no depth left, a form is not painted. -/
theorem paintForm_of_no_depth (context : Context) (budget : Nat) (machine : Machine) (entries : Dictionary) (data : ByteArray) :
    paintForm context 0 budget machine entries data = .error nestLimit := by
  simp [paintForm, nestLimit]

/-- spec 070 FR12, FR22: with no depth left, an XObject is not painted. -/
theorem paintObject_of_no_depth (context : Context) (budget : Nat) (machine : Machine) (object : Object) :
    paintObject context 0 budget machine object = .error nestLimit := by
  simp [paintObject, nestLimit]

/-- spec 070 FR12, FR22: with no depth left, glyphs of a font of type 3 are not painted. -/
theorem paintGlyphs_of_no_depth (context : Context) (budget : Nat) (machine : Machine) (font : Font) (glyphs : List ShownGlyph) :
    paintGlyphs context 0 budget machine font glyphs = .error nestLimit := by
  simp [paintGlyphs, nestLimit]

/-- spec 070 FR12, FR22: with no depth left, an operator is not done. -/
theorem step_of_no_depth (context : Context) (budget : Nat) (machine : Machine) (operator : String) (operands : List Object) :
    step context 0 budget machine operator operands = .error nestLimit := by
  simp [step, nestLimit]

/-- spec 070 FR15, FR22: none of `paintForm`, `paintObject`, `paintGlyphs`, `step`, or `runStream` ever increases the remaining operator
budget. -/
theorem budget_le_all (depth : Nat) :
    (∀ context, context.ElsewhereBounded → ∀ budget machine entries data out left,
      paintForm context depth budget machine entries data = .ok (out, left) → left ≤ budget) ∧
    (∀ context, context.ElsewhereBounded → ∀ budget machine object out left,
      paintObject context depth budget machine object = .ok (out, left) → left ≤ budget) ∧
    (∀ context, context.ElsewhereBounded → ∀ budget machine font glyphs out left,
      paintGlyphs context depth budget machine font glyphs = .ok (out, left) → left ≤ budget) ∧
    (∀ context, context.ElsewhereBounded → ∀ budget machine operator operands out left,
      step context depth budget machine operator operands = .ok (out, left) → left ≤ budget) ∧
    (∀ context, context.ElsewhereBounded → ∀ budget state isUncolored bytes marks left,
      runStream context depth budget state isUncolored bytes = .ok (marks, left) → left ≤ budget) := by
  induction depth with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro context _ budget machine entries data out left h; rw [paintForm_of_no_depth] at h; cases h
    · intro context _ budget machine object out left h; rw [paintObject_of_no_depth] at h; cases h
    · intro context _ budget machine font glyphs out left h; rw [paintGlyphs_of_no_depth] at h; cases h
    · intro context _ budget machine operator operands out left h; rw [step_of_no_depth] at h; cases h
    · intro context _ budget state isUncolored bytes marks left h; rw [runStream_of_no_depth] at h; cases h
  | succ depth ih =>
    obtain ⟨ihForm, ihObj, ihGlyphs, ihStep, ihStream⟩ := ih
    have hShows : ∀ (context : Context), context.ElsewhereBounded → ∀ budget (machine : Machine) object string out left,
        (match context.font object with
          | Except.error err => Except.error err
          | Except.ok v =>
            match v.1.glyphsOf v.2 context.unicode string with
            | Except.error err => Except.error err
            | Except.ok shown =>
              match paintGlyphs context depth budget { (machine.glyphsAt v.1 v.2 shown).2.snd with marks := [] } v.1
                (machine.glyphsAt v.1 v.2 shown).fst with
              | Except.error err => Except.error err
              | Except.ok v_2 =>
                Except.ok ({ v_2.fst with
                  marks := Mark.part (Part.text object v.1.isVertical (machine.glyphsAt v.1 v.2 shown).2.fst) true v_2.fst.marks.reverse ::
                    (machine.glyphsAt v.1 v.2 shown).2.snd.marks }, v_2.snd))
          = Except.ok (out, left) → left ≤ budget := by
      intro context helse budget machine object string out left h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact ihGlyphs context helse budget _ _ _ _ _ ‹_›
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- paintForm
      intro context helse budget machine entries data out left h
      rw [paintForm] at h
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      cases hbox : (Gen.FormXObject.get context.place entries Gen.FormXObject.BBox).bind context.place.rectangle? with
      | none => simp [hbox] at h
      | some box =>
        simp only [hbox] at h
        cases hmat : (Gen.FormXObject.get context.place entries Gen.FormXObject.Matrix).bind context.place.matrix? with
        | none => simp [hmat] at h
        | some matrix =>
          simp only [hmat] at h
          cases hgrp : groupOf context
              ((Option.map Object.entries (Gen.FormXObject.get context.place entries Gen.FormXObject.Resources)).getD context.resources)
              (Gen.FormXObject.get context.place entries Gen.FormXObject.Group) with
          | error e => simp [hgrp] at h
          | ok group =>
            simp only [hgrp] at h
            let state := (machine.state.concatenated matrix).clipped Raster.FillRule.nonzero
              (box.path (machine.state.concatenated matrix).matrix)
            let inner := if group.isSome then state.forGroup else state
            cases hres : context.elsewhere entries inner.matrix inner.clip budget with
            | error e => simp only [state, inner] at hres; simp [hres] at h
            | ok pair =>
              obtain ⟨res, b1⟩ := pair
              have hb1 : b1 ≤ budget := helse entries inner.matrix inner.clip budget res b1 hres
              simp only [state, inner] at hres
              simp only [hres] at h
              cases res with
              | some marks =>
                cases group <;> simp at h <;> exact h.2 ▸ hb1
              | none =>
                simp only at h
                cases hdec : decoded context.place entries data context.limits with
                | error e => simp [hdec] at h
                | ok bytes =>
                  simp only [hdec] at h
                  cases hrun : runStream
                      { context with
                        resources := ((Option.map Object.entries
                          (Gen.FormXObject.get context.place entries Gen.FormXObject.Resources)).getD context.resources)
                        first := inner }
                      depth b1 inner machine.isUncolored bytes with
                  | error e => simp only [state, inner] at hrun; simp [hrun] at h
                  | ok rpair =>
                    have hle : rpair.2 ≤ b1 := ihStream
                      { context with
                        resources := ((Option.map Object.entries
                          (Gen.FormXObject.get context.place entries Gen.FormXObject.Resources)).getD context.resources)
                        first := inner }
                      helse b1 inner machine.isUncolored bytes rpair.1 rpair.2 hrun
                    simp only [state, inner] at hrun
                    simp only [hrun] at h
                    cases group <;> simp at h <;> exact h.2 ▸ Nat.le_trans hle hb1
    · -- paintObject
      intro context helse budget machine object out left h
      rw [paintObject] at h
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
        Functor.map, Except.map] at h
      cases hobj : context.place.follow object with
      | stream entries data =>
        simp only [hobj] at h
        cases hvis : isVisible context (context.place.find? entries "OC") with
        | error e => simp [hvis] at h
        | ok isSeen =>
          simp only [hvis] at h
          cases hsub : (context.place.find? entries "Subtype").map context.place.follow with
          | none => simp [hsub] at h
          | some sub =>
            cases sub with
            | name s =>
              simp only [hsub] at h
              by_cases himg : s = "Image"
              · subst himg
                simp only [] at h
                cases isSeen with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  omega
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases halt : alternate? context entries with
                  | error e => simp [halt] at h
                  | ok alt =>
                    simp only [halt] at h
                    cases alt with
                    | none =>
                      cases hpi : paintImage context { machine with marks := [] } entries data with
                      | error e => simp [hpi] at h
                      | ok m =>
                        simp only [hpi, Except.ok.injEq, Prod.mk.injEq] at h
                        omega
                    | some other =>
                      cases hfo : context.place.follow other with
                      | stream e' d' =>
                        simp only [hfo] at h
                        cases hpi : paintImage context { machine with marks := [] } e' d' with
                        | error e => simp [hpi] at h
                        | ok m =>
                          simp only [hpi, Except.ok.injEq, Prod.mk.injEq] at h
                          omega
                      | _ => simp [hfo] at h
              · by_cases hfrm : s = "Form"
                · subst hfrm
                  simp only [] at h
                  cases hpf : paintForm context depth budget { machine with marks := [] } entries data with
                  | error e => simp [hpf] at h
                  | ok pair =>
                    simp only [hpf, Except.ok.injEq, Prod.mk.injEq] at h
                    have hle := ihForm context helse budget _ _ _ pair.1 pair.2 hpf
                    omega
                · simp [himg, hfrm] at h
            | _ => simp [hsub] at h
      | _ => simp [hobj] at h
    · -- paintGlyphs
      intro context helse budget machine font glyphs out left h
      rw [paintGlyphs.eq_def] at h
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      by_cases hz : machine.state.text.size = 0
      · simp only [hz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        omega
      · simp only [hz, ↓reduceIte] at h
        cases hfill : context.paintOf machine.state.nonstroking with
        | error e => simp [hfill] at h
        | ok fill =>
          simp only [hfill] at h
          cases hstroke : context.paintOf machine.state.stroking with
          | error e => simp [hstroke] at h
          | ok stroke =>
            simp only [hstroke] at h
            exact list_foldlM_budget_le (fun m b glyph m' l hg => by
              cases glyph with
              | outline path =>
                dsimp only at hg
                simp only [Except.ok.injEq, Prod.mk.injEq] at hg; omega
              | unread stop =>
                dsimp only at hg
                split at hg
                · simp only [Except.ok.injEq, Prod.mk.injEq] at hg; omega
                · cases hg
              | content stream matrix =>
                dsimp only at hg
                cases hrunOf : glyphRun? context m font stream matrix with
                | error e => simp [hrunOf] at hg
                | ok found =>
                  cases found with
                  | none => simp only [hrunOf, Except.ok.injEq, Prod.mk.injEq] at hg; omega
                  | some own =>
                    simp only [hrunOf] at hg
                    split at hg
                    · cases hg
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at hg
                      rename_i pair hrun
                      have hle := ihStream _ (by exact helse) b _ own.isUncolored own.data pair.1 pair.2 hrun
                      omega) glyphs machine budget out left h
    · -- step
      intro context helse budget machine operator operands out left h
      rw [step.eq_def] at h
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
        Functor.map, Except.map] at h
      generalize machine.levelAfter operator = level at h
      · have hshow_wrap : ∀ (m : Machine) (b : Nat) (string : ByteArray),
            (match m.state.text.font with
              | none => Except.error (Stop.wrong ⟨0, .misplaced operator⟩)
              | some object =>
                match context.font object with
                | Except.error err => Except.error err
                | Except.ok v =>
                  match v.1.glyphsOf v.2 context.unicode string with
                  | Except.error err => Except.error err
                  | Except.ok shown =>
                    match paintGlyphs context depth b { (m.glyphsAt v.1 v.2 shown).2.snd with marks := [] } v.1
                      (m.glyphsAt v.1 v.2 shown).fst with
                    | Except.error err => Except.error err
                    | Except.ok v_2 =>
                      Except.ok ({ v_2.fst with
                        marks := Mark.part (Part.text object v.1.isVertical (m.glyphsAt v.1 v.2 shown).2.fst) true v_2.fst.marks.reverse ::
                          (m.glyphsAt v.1 v.2 shown).2.snd.marks }, v_2.snd))
              = Except.ok (out, left) → left ≤ b := by
          intro m b string hs
          split at hs
          · cases hs
          · exact hShows context helse b m _ string out left hs
        have hwrap : ∀ (x : Except Stop Machine),
            (match x with | Except.error err => Except.error err | Except.ok v => Except.ok (v, budget)) = Except.ok (out, left) →
            left ≤ budget := by
          intro x hx
          cases x with
          | error _ => cases hx
          | ok _ => simp only [Except.ok.injEq, Prod.mk.injEq] at hx; omega
        repeat (any_goals (first
          | exact hshow_wrap _ budget _ h
          | (exact list_foldlM_budget_le (fun m b item m' l hi => by
              cases item with
              | string s =>
                dsimp only [Object.number?] at hi
                cases hf : m.state.text.font with
                | none => simp [hf] at hi
                | some object =>
                  simp only [hf] at hi
                  split at hi
                  · cases hi
                  · split at hi
                    · cases hi
                    · split at hi
                      · cases hi
                      · simp only [Except.ok.injEq, Prod.mk.injEq] at hi
                        have hle := ihGlyphs _ helse b _ _ _ _ _ ‹_›
                        omega
              | integer n =>
                dsimp only [Object.number?] at hi
                simp only [Except.ok.injEq, Prod.mk.injEq] at hi; omega
              | real r =>
                dsimp only [Object.number?] at hi
                simp only [Except.ok.injEq, Prod.mk.injEq] at hi; omega
              | _ =>
                simp [Object.number?] at hi) _ _ _ _ _ h)
          | exact hwrap _ h
          | (apply ihObj context helse budget _ _ _ _; assumption)
          | (have hle := ihGlyphs context helse budget _ _ _ _ _ ‹_›; simp only [Except.ok.injEq, Prod.mk.injEq] at h; omega)
          | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; dsimp only at *; omega)
          | (cases h; done)
          | split at h))
    · -- runStream
      intro context helse budget state isUncolored bytes marks left h
      rw [runStream_succ] at h
      exact run_ok_budget_le context bytes
        (fun machine b operator operands => step context depth b machine operator operands)
        (fun m b op ops m' l => ihStep context helse b m op ops m' l)
        (bytes.size + 1) 0 budget { state, isUncolored } marks left h

/-- spec 070 FR15, FR22: a successful `runStream` never leaves more operators than it started with, so at most `budget` operators ran. -/
theorem runStream_ok_budget_le (context : Context) (helse : context.ElsewhereBounded)
    (depth budget : Nat) (state : GraphicsState) (isUncolored : Bool)
    (bytes : ByteArray) (marks : List Mark) (left : Nat)
    (h : runStream context depth budget state isUncolored bytes = .ok (marks, left)) :
    left ≤ budget :=
  (budget_le_all depth).2.2.2.2 context helse budget state isUncolored bytes marks left h

/-- spec 070 FR15, FR22: a successful `paintForm` never leaves more operators than it started with. -/
theorem paintForm_ok_budget_le (context : Context) (helse : context.ElsewhereBounded)
    (depth budget : Nat) (machine : Machine) (entries : Dictionary)
    (data : ByteArray) (out : Machine) (left : Nat)
    (h : paintForm context depth budget machine entries data = .ok (out, left)) :
    left ≤ budget :=
  (budget_le_all depth).1 context helse budget machine entries data out left h

/-- spec 070 FR15, FR22: a successful `step` never leaves more operators than it started with. -/
theorem step_ok_budget_le (context : Context) (helse : context.ElsewhereBounded)
    (depth budget : Nat) (machine : Machine) (operator : String)
    (operands : List Object) (out : Machine) (left : Nat)
    (h : step context depth budget machine operator operands = .ok (out, left)) :
    left ≤ budget :=
  (budget_le_all depth).2.2.2.1 context helse budget machine operator operands out left h

end Machine

namespace Layer

/-- spec 070 FR12, FR22: the cell of a pattern is a content stream, read with the depth and operator budget that are given. -/
theorem cellMarks_eq_runStream (context : Context) (depth budget : Nat) (cell : TilingPattern) (first : GraphicsState)
    (color : Option (ColorSpace × List Rat)) :
    cellMarks context depth budget cell first color =
      let matrix := cellMatrix cell first
      let state := { first.forGroup with matrix, clip := [(.nonzero, cell.box.path matrix)] }
      let state := match color with
        | some (space, values) => { state with stroking := { space, values }, nonstroking := { space, values } }
        | none => state
      Machine.runStream { context with resources := cell.resources, first := state } depth budget state color.isSome cell.content :=
  rfl

/-- spec 070 FR12, FR22: with no depth left, the cell of a pattern is not read. -/
theorem cellMarks_of_no_depth (context : Context) (budget : Nat) (cell : TilingPattern) (first : GraphicsState)
    (color : Option (ColorSpace × List Rat)) : cellMarks context 0 budget cell first color = .error nestLimit := by
  rw [cellMarks_eq_runStream, Machine.runStream_of_no_depth]

/-- spec 070 FR15, FR22: reading a pattern cell never increases the remaining operator budget. -/
theorem cellMarks_ok_budget_le (context : Context) (helse : context.ElsewhereBounded)
    (depth budget : Nat) (cell : TilingPattern) (first : GraphicsState)
    (color : Option (ColorSpace × List Rat)) (marks : List Mark) (left : Nat)
    (h : cellMarks context depth budget cell first color = .ok (marks, left)) :
    left ≤ budget :=
  Machine.runStream_ok_budget_le { context with resources := cell.resources, first := _ } helse depth budget _ _ cell.content marks left h

/-- spec 070 FR15, FR22: reading a soft mask group never increases the remaining operator budget. -/
theorem maskGroup_ok_budget_le (context : Context) (helse : context.ElsewhereBounded)
    (depth budget : Nat) (mask : SoftMask)
    (out : Bool × Bool × Option ColorSpace × List Mark) (left : Nat)
    (h : maskGroup context depth budget mask = .ok (out, left)) :
    left ≤ budget := by
  unfold maskGroup at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  cases hown : Gen.SoftMask.get context.place mask.entries Gen.SoftMask.G with
  | none => simp [hown, throw, throwThe, MonadExceptOf.throw] at h
  | some own =>
    simp only [hown] at h
    cases hst : context.place.follow own with
    | stream entries data =>
      simp only [hst] at h
      obtain ⟨⟨m, l⟩, hf, hret⟩ := except_bind_ok' h
      cases hm : m.marks with
      | nil => simp [hm, throw, throwThe, MonadExceptOf.throw] at hret
      | cons hd tl =>
        cases hd with
        | group isIsolated isKnockout space marks _ =>
          cases tl with
          | nil =>
            simp only [hm] at hret
            cases hret
            exact Machine.paintForm_ok_budget_le context helse depth budget _ _ _ m left hf
          | cons _ _ => simp [hm, throw, throwThe, MonadExceptOf.throw] at hret
        | _ => simp [hm, throw, throwThe, MonadExceptOf.throw] at hret
    | _ => simp [hst, throw, throwThe, MonadExceptOf.throw] at h

/-- spec 070 FR12, FR22: with no depth left, the cell of a pattern is not read. -/
theorem sourceOf_of_no_depth (context : Context) (budget : Nat) (cell : TilingPattern) (first : GraphicsState)
    (color : Option (ColorSpace × List Rat)) : sourceOf context 0 budget (.tiling cell first color) = .error nestLimit := by
  rw [sourceOf]; rfl

/-- spec 070 FR12, FR22: with no depth left, a soft mask is not read, and a look without one needs none. -/
theorem maskOf_of_no_depth (context : Context) (budget : Nat) (look : Look) :
    maskOf context 0 budget look = if look.softMask.isSome then .error nestLimit else .ok (none, budget) := by
  rw [maskOf]; rfl

/-- What needs no other content stream: colors, shadings and images, however many there are, but no pattern and no soft mask. -/
def isPlain : Mark → Bool
  | .object _ (.tiling ..) _ => false
  | .object _ _ look => look.softMask.isNone
  | .group _ _ _ marks look => look.softMask.isNone && marks.all isPlain
  | .part _ _ marks => marks.all isPlain

/-- spec 070 FR12, FR22: marks that need no other content stream are read with any depth, and leave the budget as it is: nothing but
streams in each other uses `depth` up. -/
theorem onto_of_plain (context : Context) (depth budget : Nat) (before : List Layer) (marks : List Mark) (h : marks.all isPlain) :
    ∃ layers, onto context depth budget before marks = .ok (layers, budget) := by
  match marks with
  | [] => exact ⟨before, by rw [onto]⟩
  | .part part isVisible inner :: rest =>
    simp only [List.all_cons, isPlain, Bool.and_eq_true] at h
    rw [onto]
    cases isVisible with
    | false => exact onto_of_plain context depth budget before rest h.2
    | true =>
      obtain ⟨own, hown⟩ := onto_of_plain context depth budget before inner h.1
      obtain ⟨all, hall⟩ := onto_of_plain context depth budget own rest h.2
      exact ⟨all, by simp only [ite_true, hown]; exact hall⟩
  | .object shape paint look :: rest =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have source : ∃ source, sourceOf context depth budget paint = .ok (source, budget) := by
      cases paint with
      | tiling _ _ _ => simp [isPlain] at h
      | color space values => exact ⟨.color space values, by rw [sourceOf]⟩
      | own => exact ⟨.own, by rw [sourceOf]⟩
      | shading shading matrix intent blackPoint => exact ⟨.shading shading matrix intent blackPoint, by rw [sourceOf]⟩
    have none' : look.softMask = none := by
      have := h.1
      cases paint <;> simp_all [isPlain]
    have mask : maskOf context depth budget look = .ok (none, budget) := by
      cases depth <;> rw [maskOf] <;> simp [none'] <;> rfl
    obtain ⟨source, hsource⟩ := source
    rw [onto, hsource]
    simp only [Bind.bind, Except.bind, mask]
    exact onto_of_plain context depth budget _ rest h.2
  | .group isIsolated isKnockout space inner look :: rest =>
    simp only [List.all_cons, isPlain, Bool.and_eq_true] at h
    have none' : look.softMask = none := by simpa using h.1.1
    have mask : maskOf context depth budget look = .ok (none, budget) := by
      cases depth <;> rw [maskOf] <;> simp [none'] <;> rfl
    obtain ⟨own, hown⟩ := onto_of_plain context depth budget [] inner h.1.2
    rw [onto, hown]
    simp only [Bind.bind, Except.bind, mask]
    exact onto_of_plain context depth budget _ rest h.2
termination_by sizeOf marks

/-- spec 070 FR15, FR12, FR22: a page of marks that need no other content stream has all of its layers, however many marks these are. -/
theorem ofMarks_of_plain (context : Context) (depth budget : Nat) (marks : List Mark) (h : marks.all isPlain) :
    ∃ layers, ofMarks context depth budget marks = .ok (layers, budget) := by
  obtain ⟨layers, hown⟩ := onto_of_plain context depth budget [] marks h
  exact ⟨layers.reverse, by simp [ofMarks, hown, Except.map]⟩

mutual

/-- spec 070 FR15, FR22: reading marks into layers never increases the remaining operator budget. -/
theorem onto_ok_budget_le (context : Context) (helse : context.ElsewhereBounded) (depth budget : Nat) (before : List Layer)
    (marks : List Mark) (layers : List Layer) (left : Nat) (h : onto context depth budget before marks = .ok (layers, left)) :
    left ≤ budget := by
  match marks with
  | [] =>
    rw [onto] at h
    cases h
    exact Nat.le_refl _
  | .part part isVisible inner :: rest =>
    rw [onto] at h
    cases isVisible with
    | false => exact onto_ok_budget_le context helse depth budget before rest layers left h
    | true =>
      obtain ⟨⟨own, b1⟩, hown, hrest⟩ := except_bind_ok h
      exact Nat.le_trans (onto_ok_budget_le context helse depth b1 own rest layers left hrest)
        (onto_ok_budget_le context helse depth budget before inner own b1 hown)
  | .object shape paint look :: rest =>
    rw [onto] at h
    obtain ⟨⟨source, b1⟩, hsource, h⟩ := except_bind_ok h
    obtain ⟨⟨mask, b2⟩, hmask, h⟩ := except_bind_ok h
    exact Nat.le_trans (onto_ok_budget_le context helse depth b2 _ rest layers left h)
      (Nat.le_trans (maskOf_ok_budget_le context helse depth b1 look mask b2 hmask)
        (sourceOf_ok_budget_le context helse depth budget paint source b1 hsource))
  | .group isIsolated isKnockout space inner look :: rest =>
    rw [onto] at h
    obtain ⟨⟨own, b1⟩, hown, h⟩ := except_bind_ok h
    obtain ⟨⟨mask, b2⟩, hmask, h⟩ := except_bind_ok h
    exact Nat.le_trans (onto_ok_budget_le context helse depth b2 _ rest layers left h)
      (Nat.le_trans (maskOf_ok_budget_le context helse depth b1 look mask b2 hmask)
        (onto_ok_budget_le context helse depth budget [] inner own b1 hown))
termination_by (depth, sizeOf marks)

/-- spec 070 FR15, FR22: neither does reading the cell of a pattern. -/
theorem sourceOf_ok_budget_le (context : Context) (helse : context.ElsewhereBounded) (depth budget : Nat) (paint : Paint) (source : Source)
    (left : Nat) (h : sourceOf context depth budget paint = .ok (source, left)) : left ≤ budget := by
  match depth, paint with
  | _, .color .. => rw [sourceOf] at h; cases h; exact Nat.le_refl _
  | _, .own => rw [sourceOf] at h; cases h; exact Nat.le_refl _
  | _, .shading .. => rw [sourceOf] at h; cases h; exact Nat.le_refl _
  | 0, .tiling cell first color => rw [sourceOf_of_no_depth] at h; cases h
  | depth + 1, .tiling cell first color =>
    rw [sourceOf] at h
    obtain ⟨⟨marks, b1⟩, hcell, h⟩ := except_bind_ok h
    obtain ⟨⟨layers, b2⟩, hown, h⟩ := except_bind_ok h
    cases h
    exact Nat.le_trans (onto_ok_budget_le context helse depth b1 [] marks layers left hown)
      (cellMarks_ok_budget_le context helse context.limits.depth budget cell first color marks b1 hcell)
termination_by (depth, 0)

/-- spec 070 FR15, FR22: nor reading a soft mask. -/
theorem maskOf_ok_budget_le (context : Context) (helse : context.ElsewhereBounded) (depth budget : Nat) (look : Look)
    (mask : Option Masking) (left : Nat) (h : maskOf context depth budget look = .ok (mask, left)) : left ≤ budget := by
  match depth with
  | 0 =>
    rw [maskOf_of_no_depth] at h
    split at h <;> cases h
    exact Nat.le_refl _
  | depth + 1 =>
    rw [maskOf] at h
    cases hsm : look.softMask with
    | none => simp only [hsm] at h; cases h; exact Nat.le_refl _
    | some own =>
      simp only [hsm] at h
      obtain ⟨⟨⟨isIsolated, isKnockout, space, marks⟩, b1⟩, hgroup, h⟩ := except_bind_ok h
      obtain ⟨⟨kind, transfer⟩, _, h⟩ := except_bind_ok h
      obtain ⟨⟨layers, b2⟩, hown, h⟩ := except_bind_ok h
      cases h
      exact Nat.le_trans (onto_ok_budget_le context helse depth b1 [] marks layers _ hown)
        (maskGroup_ok_budget_le context helse context.limits.depth budget own _ b1 hgroup)
termination_by (depth, 0)

end

/-- spec 070 FR15, FR22: reading marks into layers never increases the remaining operator budget. -/
theorem ofMarks_ok_budget_le (context : Context) (helse : context.ElsewhereBounded)
    (depth budget : Nat) (marks : List Mark) (layers : List Layer) (left : Nat)
    (h : ofMarks context depth budget marks = .ok (layers, left)) :
    left ≤ budget := by
  unfold ofMarks at h
  cases hown : onto context depth budget [] marks with
  | error stop => simp [hown, Except.map] at h
  | ok pair =>
    simp only [hown, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ onto_ok_budget_le context helse depth budget [] marks pair.1 pair.2 hown

end Layer

namespace Page

/-- If an `if` on a `Bool` succeeds, either the condition is true and its first branch succeeds, or false and its second does. -/
private theorem except_ite_ok {α : Type} {c : Bool} {t e : Except Stop α} {v : α}
    (h : (if c then t else e) = .ok v) : t = .ok v ∨ e = .ok v := by
  cases c with
  | true => exact .inl (by simpa using h)
  | false => exact .inr (by simpa using h)

/-- spec 070 FR15, FR22: checking whether marks are transparent never increases the remaining operator budget. -/
theorem isTransparent_ok_budget_le (context : Context) (helse : context.ElsewhereBounded) (depth : Nat) :
    ∀ (budget : Nat) (marks : List Mark) (answer : Bool) (left : Nat),
      isTransparent context depth budget marks = .ok (answer, left) → left ≤ budget := by
  induction depth using Nat.strongRecOn with
  | _ depth below =>
    -- By the size of the marks: those in a mark and those behind it are smaller.
    suffices all : ∀ (n budget : Nat) (marks : List Mark), sizeOf marks < n → ∀ (answer : Bool) (left : Nat),
        isTransparent context depth budget marks = .ok (answer, left) → left ≤ budget from
      fun budget marks => all (sizeOf marks + 1) budget marks (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro budget marks small answer left h
      cases marks with
      | nil =>
        rw [isTransparent] at h
        cases h
        exact Nat.le_refl _
      | cons mark rest =>
        simp only [List.cons.sizeOf_spec] at small
        rw [isTransparent.eq_def] at h
        -- What is known of the first mark, for the budget that this leaves, is enough for the rest.
        have goes (own : Bool) (b1 : Nat) (h1 : b1 ≤ budget)
            (h : (if own then Except.ok (true, b1) else isTransparent context depth b1 rest) = .ok (answer, left)) : left ≤ budget := by
          cases own with
          | true => simp only [ite_true, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2 ▸ h1
          | false =>
            simp only [Bool.false_eq_true, ite_false] at h
            exact Nat.le_trans (ih b1 rest (by omega) answer left h) h1
        have inner (marks : List Mark) (isIn : sizeOf marks < sizeOf mark) (own : Bool × Nat)
            (ht : isTransparent context depth budget marks = .ok own)
            (h : (if own.1 then Except.ok (true, own.2) else isTransparent context depth own.2 rest) = .ok (answer, left)) :
            left ≤ budget := goes own.1 own.2 (ih budget marks (by omega) own.1 own.2 ht) h
        simp only [Bind.bind, Except.bind, pure, Except.pure] at h
        cases mark with
        | object shape paint look =>
          simp only at h
          rcases except_ite_ok h with ht | hf
          · exact goes true budget (Nat.le_refl _) ht
          · cases paint with
            | tiling cell first color =>
              cases depth with
              | zero => simp at hf
              | succ depth =>
                simp only at hf
                cases hc : Layer.cellMarks context context.limits.depth budget cell first color with
                | error stop => simp [hc] at hf
                | ok cp =>
                  simp only [hc] at hf
                  cases ht : isTransparent context depth cp.2 cp.1 with
                  | error stop => simp [ht] at hf
                  | ok own =>
                    simp only [ht] at hf
                    exact goes own.1 own.2 (Nat.le_trans (below depth (Nat.lt_succ_self _) cp.2 cp.1 own.1 own.2 ht)
                      (Layer.cellMarks_ok_budget_le context helse context.limits.depth budget cell first color cp.1 cp.2 hc)) hf
            | _ => exact goes false budget (Nat.le_refl _) (by simpa using hf)
        | group isIsolated isKnockout space marks look =>
          simp only at h
          rcases except_ite_ok h with ht | hf
          · exact goes true budget (Nat.le_refl _) ht
          · split at hf
            · cases hf
            · exact inner marks (by simp; omega) _ ‹_› hf
        | part part isVisible marks =>
          cases isVisible with
          | false => exact goes false budget (Nat.le_refl _) (by simpa using h)
          | true =>
          cases part with
          | xobject identifier entries =>
            simp only at h
            cases hfilt : Filter.named context.place entries with
            | error stop => simp [hfilt, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
            | ok filters =>
              simp only [hfilt, liftM, monadLift, MonadLift.monadLift, Except.mapError] at h
              rcases except_ite_ok h with ht | hf
              · exact goes true budget (Nat.le_refl _) ht
              · split at hf
                · cases hf
                · exact inner marks (by simp) _ ‹_› hf
          | _ =>
            simp only at h
            split at h
            · cases h
            · exact inner marks (by simp) _ ‹_› h

/-- spec 070 FR12, FR22: a page has a box that is shown exactly when it has the pair of boxes that is shown. -/
theorem shownBox?_eq_none_iff (page : Page) (file : File) (occasion : OptionalContent.Occasion := .view) :
    page.shownBox? file occasion = none ↔ page.shownBoxes? file occasion = none := by
  unfold shownBox?
  constructor
  · intro h
    cases hb : page.shownBoxes? file occasion with
    | none => rfl
    | some boxes =>
      simp [hb] at h
  · intro h
    simp [h]

/-- spec 070 FR12, FR15, FR22: the marks of a page are those of its content stream, read with the depth and operator budget of its limits. -/
theorem marks_eq_runStream (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle)
    (clip : Option Clip := none) :
    page.marks file reading matrix box clip =
      match page.content file reading.limits with
      | .error stop => .error stop
      | .ok bytes =>
        match Machine.runStream (page.context file reading matrix box clip) reading.limits.depth reading.limits.operators
            (page.context file reading matrix box clip).first false bytes with
        | .error stop => .error stop
        | .ok (marks, left) =>
          .ok ({ state := (page.context file reading matrix box clip).first },
            page.context file reading matrix box clip, marks, left) := by
  unfold marks
  cases hc : page.content file reading.limits with
  | error stop =>
    simp [Bind.bind, Except.bind]
  | ok bytes =>
    cases hr : Machine.runStream (page.context file reading matrix box clip) reading.limits.depth reading.limits.operators
        (page.context file reading matrix box clip).first false bytes with
    | error stop =>
      simp [hr, Bind.bind, Except.bind]
    | ok pair =>
      simp [hr, Bind.bind, Except.bind]
      rfl

/-- spec 070 FR15, FR22: a page never runs more operators than `reading.limits.operators`. -/
theorem marks_ok_budget_le (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle)
    (clip : Option Clip := none)
    (helse : (page.context file reading matrix box clip).ElsewhereBounded)
    (machine : Machine) (context : Context) (marks : List Mark) (left : Nat)
    (h : page.marks file reading matrix box clip = .ok (machine, context, marks, left)) :
    left ≤ reading.limits.operators := by
  rw [marks_eq_runStream page file reading matrix box clip] at h
  cases hc : page.content file reading.limits with
  | error stop =>
    simp [hc] at h
  | ok bytes =>
    simp only [hc] at h
    cases hr : Machine.runStream (page.context file reading matrix box clip) reading.limits.depth reading.limits.operators
        (page.context file reading matrix box clip).first false bytes with
    | error stop =>
      simp [hr] at h
    | ok pair =>
      simp [hr] at h
      obtain ⟨_, _, _, rfl⟩ := h
      exact Machine.runStream_ok_budget_le _ helse reading.limits.depth reading.limits.operators _ _ bytes pair.1 pair.2 hr

/-- spec 070 FR15, FR22: with no operator budget left and nonzero depth, a page whose content starts with an operator stops with the
operator limit. -/
theorem marks_of_no_budget (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle)
    (clip : Option Clip := none) (bytes : ByteArray) (operands : List Object) (operator : String) (next : Nat)
    (hcontent : page.content file reading.limits = .ok bytes)
    (hdepth : reading.limits.depth ≠ 0)
    (hbudget : reading.limits.operators = 0)
    (hobj : objectsAt bytes 0 false (page.context file reading matrix box clip).limits.depth = .ok ((operands, .word operator), next)) :
    page.marks file reading matrix box clip = .error operatorLimit := by
  rw [marks_eq_runStream page file reading matrix box clip, hcontent, hbudget]
  cases hd : reading.limits.depth with
  | zero => exact (hdepth hd).elim
  | succ depth =>
    simp [Machine.runStream_succ, Machine.run_of_no_budget _ bytes _ bytes.size 0 _ operands operator next hobj]

/-- spec 070 FR12, FR22: with no depth left, the marks of a page are the stop of its content, or the limit of streams in each other. -/
theorem marks_of_no_depth (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle)
    (clip : Option Clip := none) (h : reading.limits.depth = 0) :
    match page.content file reading.limits with
    | .error stop => page.marks file reading matrix box clip = .error stop
    | .ok _ => page.marks file reading matrix box clip = .error nestLimit := by
  unfold marks
  cases hc : page.content file reading.limits with
  | error stop =>
    simp [Bind.bind, Except.bind]
  | ok bytes =>
    simp [h, Machine.runStream_of_no_depth, Bind.bind, Except.bind]

/-- spec 070 FR12, FR22: a page without the boxes that are shown ends as a node that is wrong. -/
theorem sheet_of_no_box (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat)
    (asPixels : Bool := false) (h : page.shownBoxes? file reading.occasion = none) :
    page.sheet file reading device pixelsPerPoint asPixels = .error (.wrong ⟨0, .node⟩) := by
  unfold sheet
  simp [h, throw, throwThe, MonadExceptOf.throw]

/-- spec 070 FR12, FR22: a page without a box that is shown ends as a node that is wrong. -/
theorem sheet_of_no_shownBox (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat)
    (asPixels : Bool := false) (h : page.shownBox? file reading.occasion = none) :
    page.sheet file reading device pixelsPerPoint asPixels = .error (.wrong ⟨0, .node⟩) :=
  sheet_of_no_box page file reading device pixelsPerPoint asPixels ((shownBox?_eq_none_iff page file reading.occasion).mp h)

/-- spec 070 FR12, FR22: with no depth left, a page that has boxes ends as its marks do. -/
theorem sheet_of_no_depth (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat)
    (box clipBox : Rectangle) (asPixels : Bool := false) (hdepth : reading.limits.depth = 0)
    (hbox : page.shownBoxes? file reading.occasion = some (box, clipBox)) :
    match page.content file reading.limits with
    | .error stop => page.sheet file reading device pixelsPerPoint asPixels = .error stop
    | .ok _ => page.sheet file reading device pixelsPerPoint asPixels = .error nestLimit := by
  have hmarks := marks_of_no_depth page file { reading with overprints := device.supportsOverprint, isForScreen := device.isScreen }
    (toDevice box (page.quarters file reading.profile) (pixelsPerPoint * page.userUnit file reading.profile)).1 clipBox none hdepth
  unfold sheet
  cases hc : page.content file reading.limits with
  | error stop =>
    simp [hc] at hmarks
    simp [hbox, hmarks, Bind.bind, Except.bind]
  | ok bytes =>
    simp [hc] at hmarks
    simp [hbox, hmarks, Bind.bind, Except.bind]

/-- spec 070 FR15, FR22: with no operator budget left and nonzero depth, a page with boxes whose content starts with an operator stops with
the operator limit. -/
theorem sheet_of_no_budget (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat)
    (box clipBox : Rectangle) (asPixels : Bool := false) (bytes : ByteArray) (operands : List Object) (operator : String) (next : Nat)
    (hbox : page.shownBoxes? file reading.occasion = some (box, clipBox))
    (hcontent : page.content file reading.limits = .ok bytes)
    (hdepth : reading.limits.depth ≠ 0)
    (hbudget : reading.limits.operators = 0)
    (hobj : objectsAt bytes 0 false reading.limits.depth = .ok ((operands, .word operator), next)) :
    page.sheet file reading device pixelsPerPoint asPixels = .error operatorLimit := by
  have hmarks := marks_of_no_budget page file { reading with overprints := device.supportsOverprint, isForScreen := device.isScreen }
    (toDevice box (page.quarters file reading.profile) (pixelsPerPoint * page.userUnit file reading.profile)).1 clipBox none
    bytes operands operator next hcontent hdepth hbudget hobj
  unfold sheet
  simp [hbox, hmarks, Bind.bind, Except.bind]

/-- spec 070 FR12, FR22: a page whose content is a stream of `n` bytes reads that stream with the depth and operator budget of its limits.
When that depth is not none, the loop is given fuel `n + 1`, so at most `n + 1` operators of the page's own stream run. -/
theorem marks_fuel_of_content (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle)
    (bytes : ByteArray) (h : page.content file reading.limits = .ok bytes) (hdepth : reading.limits.depth ≠ 0) :
    page.marks file reading matrix box =
        (match Machine.runStream (page.context file reading matrix box) reading.limits.depth reading.limits.operators
            (page.context file reading matrix box).first false bytes with
          | .error stop => .error stop
          | .ok (marks, left) =>
            .ok ({ state := (page.context file reading matrix box).first },
              page.context file reading matrix box, marks, left)) ∧
      Machine.runStream (page.context file reading matrix box) reading.limits.depth reading.limits.operators
          (page.context file reading matrix box).first false bytes =
        Machine.run (page.context file reading matrix box) bytes
          (fun machine budget operator operands =>
            Machine.step (page.context file reading matrix box) (reading.limits.depth - 1) budget machine operator operands)
          (bytes.size + 1) 0 reading.limits.operators
          { state := (page.context file reading matrix box).first } := by
  constructor
  · have hmarks := marks_eq_runStream page file reading matrix box
    rw [h] at hmarks
    exact hmarks
  · cases hd : reading.limits.depth with
    | zero => exact (hdepth hd).elim
    | succ depth =>
      simp [Machine.runStream_succ]

end Page

/-- spec 070 FR12, FR15, FR22: interpreting a page answers with its marks or its sheet, or with a stop by name. A nesting of form XObjects,
of patterns and of glyphs of type 3 that has used all of `depth` ends with that limit, and so does a page whose `depth` is none. All content
streams of a page share `Limits.operators`: no stream, form, operator step, layer read, or page ever leaves more operators than it started
with, every operator token strictly consumes at least one unit of the budget, and hitting an operator with zero budget ends with
`operatorLimit`. -/
theorem interpret_total (page : Page) (file : File) (reading : Page.Reading) (matrix : Transform) (box : Rectangle)
    (device : Device) (pixelsPerPoint : Rat)
    (helse : (page.context file reading matrix box none).ElsewhereBounded) :
    (∀ context bytes step pos budget machine,
      Machine.run context bytes step 0 pos budget machine = .error (.wrong ⟨pos, .object⟩)) ∧
      (∀ context bytes step fuel pos machine operands operator next,
        objectsAt bytes pos false context.limits.depth = .ok ((operands, .word operator), next) →
        Machine.run context bytes step (fuel + 1) pos 0 machine = .error operatorLimit) ∧
      (∀ context bytes step,
        (∀ m b op ops m' left, step m b op ops = .ok (m', left) → left ≤ b) →
        ∀ fuel pos budget machine marks left,
          Machine.run context bytes step fuel pos budget machine = .ok (marks, left) → left ≤ budget) ∧
      (∀ context, context.ElsewhereBounded → ∀ depth budget state isUncolored bytes marks left,
        Machine.runStream context depth budget state isUncolored bytes = .ok (marks, left) → left ≤ budget) ∧
      (∀ context, context.ElsewhereBounded → ∀ depth budget marks layers left,
        Layer.ofMarks context depth budget marks = .ok (layers, left) → left ≤ budget) ∧
      (∀ machine context marks left,
        page.marks file reading matrix box = .ok (machine, context, marks, left) → left ≤ reading.limits.operators) ∧
      (∀ context budget state isUncolored bytes,
        Machine.runStream context 0 budget state isUncolored bytes = .error nestLimit) ∧
      (∀ context depth budget state isUncolored bytes,
        Machine.runStream context (depth + 1) budget state isUncolored bytes =
          Machine.run context bytes (fun machine budget operator operands => Machine.step context depth budget machine operator operands)
            (bytes.size + 1) 0 budget { state, isUncolored }) ∧
      (∀ context depth budget state isUncolored bytes,
        Machine.runStream context (depth + 1) budget state isUncolored bytes =
            Machine.run context bytes (fun machine budget operator operands => Machine.step context depth budget machine operator operands)
              (bytes.size + 1) 0 budget { state, isUncolored } ∧
          ∀ pos left machine,
            Machine.run context bytes (fun machine budget operator operands => Machine.step context depth budget machine operator operands)
              0 pos left machine = .error (.wrong ⟨pos, .object⟩)) ∧
      (∀ context budget machine entries data, Machine.paintForm context 0 budget machine entries data = .error nestLimit) ∧
      (∀ context budget machine object, Machine.paintObject context 0 budget machine object = .error nestLimit) ∧
      (∀ context budget machine font glyphs, Machine.paintGlyphs context 0 budget machine font glyphs = .error nestLimit) ∧
      (∀ context budget machine operator operands, Machine.step context 0 budget machine operator operands = .error nestLimit) ∧
      (∀ context budget cell first color, Layer.cellMarks context 0 budget cell first color = .error nestLimit) ∧
      (∀ context budget cell first color, Layer.sourceOf context 0 budget (.tiling cell first color) = .error nestLimit) ∧
      (∀ context budget look,
        Layer.maskOf context 0 budget look = if look.softMask.isSome then .error nestLimit else .ok (none, budget)) ∧
      (∀ context depth budget (marks : List Mark), marks.all Layer.isPlain →
        ∃ layers, Layer.ofMarks context depth budget marks = .ok (layers, budget)) ∧
      (∀ context, context.ElsewhereBounded → ∀ fuel budget marks answer left,
        Page.isTransparent context fuel budget marks = .ok (answer, left) → left ≤ budget) ∧
      (page.shownBoxes? file reading.occasion = none →
        page.sheet file reading device pixelsPerPoint = .error (.wrong ⟨0, .node⟩)) ∧
      (page.shownBox? file reading.occasion = none →
        page.sheet file reading device pixelsPerPoint = .error (.wrong ⟨0, .node⟩)) ∧
      (reading.limits.depth = 0 →
        match page.content file reading.limits with
        | .error stop => page.marks file reading matrix box = .error stop
        | .ok _ => page.marks file reading matrix box = .error nestLimit) ∧
      (∀ shown clipBox, page.shownBoxes? file reading.occasion = some (shown, clipBox) → reading.limits.depth = 0 →
        match page.content file reading.limits with
        | .error stop => page.sheet file reading device pixelsPerPoint = .error stop
        | .ok _ => page.sheet file reading device pixelsPerPoint = .error nestLimit) :=
  ⟨Machine.run_of_no_fuel, Machine.run_of_no_budget, Machine.run_ok_budget_le,
    Machine.runStream_ok_budget_le, Layer.ofMarks_ok_budget_le,
    Page.marks_ok_budget_le page file reading matrix box none helse,
    Machine.runStream_of_no_depth, Machine.runStream_succ, Machine.runStream_steps_le_size_succ,
    Machine.paintForm_of_no_depth, Machine.paintObject_of_no_depth, Machine.paintGlyphs_of_no_depth, Machine.step_of_no_depth,
    Layer.cellMarks_of_no_depth, Layer.sourceOf_of_no_depth, Layer.maskOf_of_no_depth, Layer.ofMarks_of_plain,
    Page.isTransparent_ok_budget_le,
    Page.sheet_of_no_box page file reading device pixelsPerPoint,
    Page.sheet_of_no_shownBox page file reading device pixelsPerPoint,
    Page.marks_of_no_depth page file reading matrix box none,
    fun shown clipBox hbox hdepth =>
      Page.sheet_of_no_depth page file reading device pixelsPerPoint shown clipBox false hdepth hbox⟩

end Pdf
