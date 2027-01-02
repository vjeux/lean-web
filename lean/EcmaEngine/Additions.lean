import EcmaEngine.Ends
import EcmaEngine.Tactic.Unfold

/-!
# An evaluation adds to the store, and changes nothing in it

What an expression makes is new: « 1, 2 » is another List each time. Nothing that is in the store already becomes another one by evaluating an expression, or by asking a condition: only the steps
that say so change something (`Ecma.Machine.Act`, "Set …"). So what one knows of an object or a Record holds after the evaluation as it did before. `M.implementation` has a store of its own to give,
and `Answers` says of it that it does the same.
-/

namespace EcmaEngine.Additions

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect

variable {M : Model} {σ σ₁ σ₂ σ' : M.Store} {α β : Type}

/-- The store `σ'` has all that `σ` has, as it is there, and nothing new comes with activations that wait, or with a key twice. -/
structure Grows (σ σ' : M.Store) : Prop where
  keeps : Keeps σ σ'
  calm : ∀ r, M.suspended σ' r = M.suspended σ r
  keys : ∀ r, (M.propKeys σ r).Nodup → (M.propKeys σ' r).Nodup

theorem Grows.refl (σ : M.Store) : Grows σ σ := ⟨.refl σ, fun _ => rfl, fun _ h => h⟩

theorem Grows.trans (h : Grows σ σ₁) (h' : Grows σ₁ σ₂) : Grows σ σ₂ := ⟨h.keeps.trans h'.keeps, fun r => (h'.calm r).trans (h.calm r), fun r hr => h'.keys r (h.keys r hr)⟩

/-- What an evaluation gives has all that was in the store, as it was. -/
def Adds (σ : M.Store) : Res M α → Prop
  | .ok _ σ' | .fail _ σ' => Grows σ σ'

/-- What the implementation makes for an answer is new, too. -/
def Answers (M : Model) : Prop := ∀ operation args σ v σ', M.implementation operation args σ = some (.ok (v, σ')) → Grows (M := M) σ σ'

/-! ## What is new -/

/-- `r` is new since `σ`, and everything else that was there is as it was. -/
structure Since (σ σ' : M.Store) (r : Ref) : Prop where
  keeps : Grows σ σ'
  new : M.contents σ r = .none M.toSorts
  kind : M.kind σ' r ≠ none

theorem Since.alloc (hk : Grows σ σ₁) {k : Name} {fs : List (Name × Value M)} {x : Ref × M.Store} (h : M.alloc σ₁ k fs = x) : Since σ x.2 x.1 := by
  subst h
  have he := M.laws.alloc_contents σ₁ k fs
  have hn := M.laws.alloc_new σ₁ k fs
  refine ⟨hk.trans ⟨fun r hr => ?_, fun r => ?_, fun r hr => ?_⟩, ?_, ?_⟩
  · rw [he r, ite_eq_right]; rintro rfl; exact hr hn
  · show (M.contents _ r).suspended = _
    rw [he r]; split
    · next e => rw [e]; exact (congrArg Contents.suspended hn).symm
    · rfl
  · show (M.contents _ r).propKeys.Nodup
    rw [he r]; split
    · exact .nil
    · exact hr
  · refine Classical.byContradiction fun hr => ?_
    exact hr ((hk.keeps _ hr).symm.trans hn)
  · rw [show M.kind (M.alloc σ₁ k fs).2 _ = _ from congrArg Contents.kind ((he _).trans (ite_eq_left rfl))]; exact nofun

theorem Since.changed {r : Ref} {c : Contents M.toSorts} (h : Since σ σ₁ r) (hc : M.Changed σ₁ σ₂ r c) (hk : c.kind = M.kind σ₁ r) (hq : c.suspended = M.suspended σ₁ r)
    (hp : c.propKeys = M.propKeys σ₁ r := by rfl) : Since σ σ₂ r := by
  refine ⟨⟨fun s hs => ?_, fun s => (?_ : _ = M.suspended σ₁ s).trans (h.keeps.calm s), fun s hs => ?_⟩, h.new, ?_⟩
  · rw [hc s, ite_eq_right]; exact h.keeps.keeps s hs; rintro rfl; exact hs h.new
  · show (M.contents _ s).suspended = _
    rw [hc s]; split
    · next e => rw [hq, e]
    · rfl
  · have hs := h.keeps.keys s hs
    show (M.contents _ s).propKeys.Nodup
    rw [hc s]; split
    · next e => rw [hp, ← e]; exact hs
    · exact hs
  · rw [show M.kind σ₂ r = c.kind from congrArg Contents.kind ((hc r).trans (ite_eq_left rfl)), hk]; exact h.kind

theorem Since.setElems {r : Ref} (h : Since σ σ₁ r) (vs : List (Value M)) : Since σ (M.setElems σ₁ r vs) r := h.changed (M.laws.setElems_eq _ _ _ h.kind) rfl rfl
theorem Since.extend {r : Ref} (h : Since σ σ₁ r) (r' : Ref) (vs : List (Value M)) : Since σ (M.extend σ₁ r r' vs) r := h.changed (M.laws.extend_eq _ _ _ _ h.kind) rfl rfl
theorem Since.setField {r : Ref} (h : Since σ σ₁ r) (f : Name) (v : Value M) : Since σ (M.setField σ₁ r f v) r := h.changed (M.laws.setField_eq _ _ _ _ h.kind) rfl rfl

/-- One more new thing leaves the one before new. -/
theorem Since.later {r : Ref} (h : Since σ σ₁ r) (hk : Grows σ₁ σ₂) : Since σ σ₂ r :=
  ⟨h.keeps.trans hk, h.new, by rw [show M.kind σ₂ r = M.kind σ₁ r from congrArg Contents.kind (hk.keeps r (there_of_kind h.kind))]; exact h.kind⟩

theorem alloc_keeps {k : Name} {fs : List (Name × Value M)} {x : Ref × M.Store} (h : M.alloc σ k fs = x) : Grows σ x.2 := (Since.alloc (.refl _) h).keeps

theorem newList_adds {vs : List (Value M)} : Adds σ (Prim.newList vs σ) := ((Since.alloc (.refl _) rfl).setElems vs).keeps

theorem extended_adds {r : Ref} {vs : List (Value M)} : Adds σ (Prim.extended r vs σ) := ((Since.alloc (.refl _) rfl).extend r vs).keeps

theorem newBlock_adds {k : Name} {vs : List (Value M)} : Adds σ (Prim.newBlock k vs σ) := by
  unfold Prim.newBlock
  split
  · split
    · exact ((Since.alloc (.refl _) rfl).setElems _).keeps
    · exact Grows.refl _
  · exact Grows.refl _

theorem newSharedDataBlock_adds {E : Env M} {vs : List (Value M)} : Adds σ (Prim.newSharedDataBlock E vs σ) := by
  have h := newBlock_adds (σ := σ) (k := n%"Shared Data Block") (vs := vs)
  have is : ∀ {r σ₁}, Prim.newBlock n%"Shared Data Block" vs σ = .ok (.record r) σ₁ → Since σ σ₁ r := by
    intro r σ₁ he
    unfold Prim.newBlock at he
    split at he
    · split at he
      · cases he; exact (Since.alloc (.refl _) rfl).setElems _
      · cases he
    · cases he
  unfold Prim.newSharedDataBlock
  split
  · next he => exact ((is he).later ((Since.alloc (.refl _) rfl).setElems _).keeps |>.setField _ _).keeps
  · exact h

theorem pairs_keeps : ∀ (fs : List (Name × Value M)) (σ : M.Store), Grows σ (Prim.pairs fs σ).2
  | [], _ => .refl _
  | (_, _) :: fs, _ => ((Since.alloc (.refl _) rfl).setElems _).keeps.trans (pairs_keeps fs _)

theorem newLists_keeps : ∀ (ss : List (List Nat)) (σ : M.Store), Grows σ (Prim.newLists ss σ).2
  | [], _ => .refl _
  | _ :: ss, _ => ((Since.alloc (.refl _) rfl).setElems _).keeps.trans (newLists_keeps ss _)

theorem Adds.after {r : Res M α} (hk : Grows σ σ₁) (h : Adds σ₁ r) : Adds σ r := by
  cases r with
  | ok _ _ => exact hk.trans h
  | fail _ _ => exact hk.trans h

theorem createObject_keeps {fs : List (Name × Value M)} {x : Ref × M.Store} (h : Prim.createObject fs σ = x) : Since σ x.2 x.1 := by
  subst h; exact .alloc (Since.alloc (.refl _) rfl).keeps rfl

/-! ## Every primitive -/

/-- What has a result of its own: nothing new, something new, or what the implementation says. Each lemma is tried only where the evaluation has the form for it: with all of them tried everywhere, Lean
unfolds a primitive whole for each that does not fit, and this module takes stock Lean 157 s of a processor instead of 21 (spec 003 FR17). -/
syntax "adds" (" using " term)? : tactic
macro_rules
  | `(tactic| adds) => `(tactic| adds using Grows.refl _)
  | `(tactic| adds using $a) => `(tactic| repeat' first
    | (at_result; first
        | exact Grows.refl _
        | exact (Since.alloc (Grows.refl _) ‹_›).keeps | exact (Since.alloc (Grows.refl _) rfl).keeps
        | exact ((Since.alloc (Grows.refl _) ‹_›).setField _ _).keeps | exact ((Since.alloc (Grows.refl _) rfl).setField _ _).keeps
        | exact (createObject_keeps ‹_›).keeps | exact (createObject_keeps rfl).keeps
        | exact $a _ _ _ _ _ ‹_›)
    | with_reducible exact newList_adds | with_reducible exact extended_adds | with_reducible exact newSharedDataBlock_adds | with_reducible exact newBlock_adds
    | (at_question; split) | unfold_eval)

theorem lookUp_adds {E : Env M} {is : Value M → Bool} : ∀ rows, Adds σ (Prim.lookUp E is σ rows)
  | [] => Grows.refl _
  | (k, v) :: rows => by
    unfold Prim.lookUp
    split
    · split
      · split
        · exact Grows.refl _
        · exact Grows.refl _
      · exact lookUp_adds rows
    · exact Grows.refl _

theorem tableValue_adds {E : Env M} {vs : List (Value M)} : Adds σ (Prim.tableValue E vs σ) := by
  unfold Prim.tableValue
  repeat' first | exact lookUp_adds _ | exact Grows.refl _ | split

theorem entries_adds {E : Env M} {vs : List (Value M)} : Adds σ (Prim.entries E vs σ) := by
  unfold Prim.entries
  split
  · split
    · next fs _ =>
      have h := pairs_keeps fs σ
      revert h
      cases Prim.pairs fs σ with
      | mk vs σ₁ => intro h; exact newList_adds.after h
    · exact Grows.refl _
  · exact Grows.refl _

theorem listOfLists_adds (ss : List (List Nat)) : Adds σ (Prim.listOfLists ss σ) := by
  unfold Prim.listOfLists
  have h := newLists_keeps ss σ
  revert h
  cases Prim.newLists ss σ with
  | mk vs σ₁ => intro h; exact newList_adds.after h

theorem strings_adds {E : Env M} {vs : List (Value M)} : Adds σ (Prim.stringsByLength E vs σ) := by
  unfold Prim.stringsByLength
  repeat' first | exact listOfLists_adds _ | exact Grows.refl _ | split

theorem elements_adds {E : Env M} {vs : List (Value M)} : Adds σ (Prim.charSetElements E vs σ) := by
  unfold Prim.charSetElements
  repeat' first | exact listOfLists_adds _ | exact Grows.refl _ | split

theorem run_adds1 (_ : Answers M) (p : Notation.Prim) (h : p.ctorIdx / 25 = 0) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  cases p <;> first | exact absurd h (by decide) | exact tableValue_adds | exact entries_adds (E := E) | exact strings_adds (E := E) | exact elements_adds (E := E) | (clear h; adds using ha)

theorem run_adds2 (ha : Answers M) (p : Notation.Prim) (h : p.ctorIdx / 25 = 1) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  cases p <;> first | exact absurd h (by decide) | exact tableValue_adds | exact entries_adds (E := E) | exact strings_adds (E := E) | exact elements_adds (E := E) | (clear h; adds using ha)

theorem run_adds3 (ha : Answers M) (p : Notation.Prim) (h : p.ctorIdx / 25 = 2) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  cases p <;> first | exact absurd h (by decide) | exact tableValue_adds | exact entries_adds (E := E) | exact strings_adds (E := E) | exact elements_adds (E := E) | (clear h; adds using ha)

theorem run_adds4 (_ : Answers M) (p : Notation.Prim) (h : p.ctorIdx / 25 = 3) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  cases p <;> first | exact absurd h (by decide) | exact tableValue_adds | exact entries_adds (E := E) | exact strings_adds (E := E) | exact elements_adds (E := E) | (clear h; adds using ha)

theorem run_adds5 (_ : Answers M) (p : Notation.Prim) (h : p.ctorIdx / 25 = 4) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  cases p <;> first | exact absurd h (by decide) | exact tableValue_adds | exact entries_adds (E := E) | exact strings_adds (E := E) | exact elements_adds (E := E) | (clear h; adds using ha)

theorem run_adds6 (_ : Answers M) (p : Notation.Prim) (h : p.ctorIdx / 25 = 5) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  cases p <;> first | exact absurd h (by decide) | exact tableValue_adds | exact entries_adds (E := E) | exact strings_adds (E := E) | exact elements_adds (E := E) | (clear h; adds using ha)

theorem run_adds7 (ha : Answers M) (p : Notation.Prim) (h : p.ctorIdx / 25 = 6) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  cases p <;> first | exact absurd h (by decide) | exact tableValue_adds | exact entries_adds (E := E) | exact strings_adds (E := E) | exact elements_adds (E := E) | (clear h; adds using ha)

theorem run_adds8 (_ : Answers M) (p : Notation.Prim) (h : p.ctorIdx / 25 = 7) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  cases p <;> first | exact absurd h (by decide) | exact tableValue_adds | exact entries_adds (E := E) | exact strings_adds (E := E) | exact elements_adds (E := E) | (clear h; adds using ha)

/-- Every primitive. There are more than one theorem can go through: stock Lean gives each 200,000 heartbeats. -/
theorem run_adds (ha : Answers M) (p : Notation.Prim) (E : Env M) (vs : List (Value M)) : Adds σ (Prim.run p E vs σ) := by
  have h : p.ctorIdx / 25 < 8 := by cases p <;> decide
  match hg : p.ctorIdx / 25, h with
  | 0, _ => exact run_adds1 ha p hg E vs
  | 1, _ => exact run_adds2 ha p hg E vs
  | 2, _ => exact run_adds3 ha p hg E vs
  | 3, _ => exact run_adds4 ha p hg E vs
  | 4, _ => exact run_adds5 ha p hg E vs
  | 5, _ => exact run_adds6 ha p hg E vs
  | 6, _ => exact run_adds7 ha p hg E vs
  | 7, _ => exact run_adds8 ha p hg E vs

/-! ## Every expression -/

theorem fieldOf_adds {r : Ref} {f : Name} : Adds σ (Prim.fieldOf σ r f) := by unfold Prim.fieldOf; split <;> first | exact Grows.refl _ | exact .refl _

theorem makeList_adds {r : Res M (List (Value M))} (h : Adds σ r) : Adds σ (makeList r) := by
  cases r with
  | ok vs σ₁ => exact newList_adds.after h
  | fail _ _ => exact h

theorem makeRecord_adds {k : Name} {fs : List Name} {r : Res M (List (Value M))} (h : Adds σ r) : Adds σ (makeRecord k fs r) := by
  cases r with
  | ok vs σ₁ =>
    refine Adds.after h ?_
    unfold_eval; unfold_eval
    split
    · unfold makeCompletion; split <;> first | exact Grows.refl _ | exact Grows.refl _
    · exact alloc_keeps rfl
  | fail _ _ => exact h

theorem getField_adds {E : Env M} {f : Name} {r : Res M (Value M)} (h : Adds σ r) : Adds σ (getField E f r) := by
  cases r with
  | fail _ _ => exact h
  | ok v σ₁ =>
    refine Adds.after h ?_
    cases v <;> (unfold_eval; unfold_eval; first | exact Grows.refl _ | exact fieldOf_adds | (repeat' first | exact Grows.refl _ | exact Grows.refl _ | split | unfold_eval))

theorem getElement_adds {i : M.Store → Res M (Value M)} {r : Res M (Value M)} (h : Adds σ r) (hi : ∀ σ, Adds σ (i σ)) : Adds σ (getElement i r) := by
  cases r with
  | fail _ _ => exact h
  | ok v σ₁ =>
    refine Adds.after h ?_
    unfold_eval; unfold_eval
    split
    · next r _ =>
      have h := hi σ₁
      revert h
      cases i σ₁ with
      | fail _ _ => exact id
      | ok w σ₂ =>
        intro h
        refine Adds.after h ?_
        unfold elementAt
        split <;> (next he => cases he <;> first | exact Grows.refl _ | (split <;> exact Grows.refl _))
    · exact Grows.refl _

theorem andThen_adds {rest : M.Store → Res M (List (Value M))} {r : Res M (Value M)} (h : Adds σ r) (hr : ∀ σ, Adds σ (rest σ)) : Adds σ (andThen rest r) := by
  cases r with
  | fail _ _ => exact h
  | ok v σ₁ =>
    refine Adds.after h ?_
    have h := hr σ₁
    revert h
    show _ → Adds σ₁ (prependTo v (rest σ₁))
    cases rest σ₁ <;> exact id

theorem prependTo_adds {v : Value M} {r : Res M (List (Value M))} (h : Adds σ r) : Adds σ (prependTo v r) := by cases r <;> exact h

theorem runPrim_adds (ha : Answers M) {p : Notation.Prim} {E : Env M} {r : Res M (List (Value M))} (h : Adds σ r) : Adds σ (runPrim p E r) := by
  cases r with
  | ok vs σ₁ => exact (run_adds ha p E vs).after h
  | fail _ _ => exact h

theorem runPrimByValue_adds (ha : Answers M) {p : Notation.Prim} {E : Env M} {r : Res M (List (Value M))} (h : Adds σ r) : Adds σ (runPrimByValue p E r) := by
  cases r with
  | ok vs σ₁ => exact (run_adds ha p E _).after h
  | fail _ _ => exact h

theorem parseText_adds {E : Env M} {text : M.Str} {goal : Name} : Adds σ (parseText E text goal σ) := by
  unfold parseText
  split
  · exact ((Since.alloc (.refl _) rfl).setField _ _).keeps
  all_goals first | exact Grows.refl _ | exact Grows.refl _

theorem parseValues_adds {E : Env M} {r : Res M (List (Value M))} (h : Adds σ r) : Adds σ (parseValues E r) := by
  cases r with
  | fail _ _ => exact h
  | ok vs σ₁ =>
    refine Adds.after h ?_
    unfold parseValues
    split
    · next he => cases he; exact parseText_adds
    · next he => cases he; exact parseText_adds
    · next he => cases he; repeat' first | exact Grows.refl _ | exact parseText_adds | split
    · next he => cases he; exact Grows.refl _
    · next he => cases he

mutual
/-- The value of an expression. -/
theorem eval_adds (ha : Answers M) (E : Env M) (L : Locals M) : ∀ (e : Exp) (σ : M.Store), Adds σ (eval E L e σ)
  | .var i, σ => by unfold eval readLocal; split <;> first | exact Grows.refl _ | exact Grows.refl _
  | .lit l, σ => by unfold eval readLiteral; split <;> first | exact Grows.refl _ | exact Grows.refl _
  | .list es, σ => by unfold eval; exact makeList_adds (evalAll_adds ha E L es σ)
  | .record k fs es, σ => by unfold eval; exact makeRecord_adds (evalAll_adds ha E L es σ)
  | .field e f, σ => by unfold eval; exact getField_adds (eval_adds ha E L e σ)
  | .index e i, σ => by unfold eval; exact getElement_adds (eval_adds ha E L e σ) (eval_adds ha E L i)
  | .prim p es, σ => by unfold eval; exact runPrim_adds ha (evalArgs_adds ha E L es σ)
  | .closure _ _, σ => by unfold eval; exact Grows.refl _
  | .elements e, σ => by
    unfold eval
    have h := eval_adds ha E L e σ
    revert h
    cases eval E L e σ with
    | fail _ _ => exact id
    | ok v σ₁ => intro h; cases v <;> first | exact Grows.refl _ | exact h
  | .childNodes es, σ => by
    unfold eval
    have h := evalArgs_adds ha E L es σ
    revert h
    cases evalArgs E L es σ with
    | fail _ _ => exact id
    | ok vs σ₁ => intro h; unfold childNodesOf; split <;> (next he => cases he; try exact h)
  | .asCompletion e, σ => by
    unfold eval
    have h := eval_adds ha E L e σ
    revert h
    cases eval E L e σ with
    | fail _ _ => exact id
    | ok v σ₁ => intro h; cases v <;> exact h
  | .parse e g, σ => by
    unfold eval
    exact parseValues_adds (andThen_adds (eval_adds ha E L e σ) fun σ => andThen_adds (eval_adds ha E L g σ) fun _ => Grows.refl _)
  | .earlyErrors e, σ => by
    unfold eval
    have h := eval_adds ha E L e σ
    revert h
    cases eval E L e σ with
    | fail _ _ => exact id
    | ok v σ₁ => intro h; cases v <;> first | exact Grows.refl _ | exact h
  | .byValue p es, σ => by unfold eval; exact runPrimByValue_adds ha (evalArgs_adds ha E L es σ)
  | .same how a b, σ => by
    unfold eval
    have h := andThen_adds (eval_adds ha E L a σ) fun σ => andThen_adds (rest := .ok []) (eval_adds ha E L b σ) fun _ => Grows.refl _
    revert h
    cases andThen (fun σ => andThen (.ok []) (eval E L b σ)) (eval E L a σ) with
    | fail _ _ => exact id
    | ok vs σ₁ => intro h; unfold compareTwoValues; split <;> (next he => cases he; try exact h)
/-- The values of expressions. -/
theorem evalAll_adds (ha : Answers M) (E : Env M) (L : Locals M) : ∀ (es : List Exp) (σ : M.Store), Adds σ (evalAll E L es σ)
  | [], σ => by unfold evalAll; exact Grows.refl _
  | e :: es, σ => by unfold evalAll; exact andThen_adds (eval_adds ha E L e σ) (evalAll_adds ha E L es)
/-- The values of arguments. -/
theorem evalArgs_adds (ha : Answers M) (E : Env M) (L : Locals M) : ∀ (es : List Exp) (σ : M.Store), Adds σ (evalArgs E L es σ)
  | [], σ => by unfold evalArgs; exact Grows.refl _
  | e :: es, σ => by
    have h := andThen_adds (eval_adds ha E L e σ) (evalArgs_adds ha E L es)
    cases e <;> first
      | (unfold evalArgs; exact h)
      | (unfold evalArgs; exact prependTo_adds (evalArgs_adds ha E L es σ))
end

/-! ## Every condition -/

theorem ofExcept_adds {r : Except Fault Bool} : Adds σ (Res.ofExcept σ r) := by cases r <;> first | exact Grows.refl _ | exact Grows.refl _

theorem about_adds {f : Value M → M.Store → Except Fault Bool} {r : Res M (Value M)} (h : Adds σ r) : Adds σ (about f r) := by
  cases r with
  | fail _ _ => exact h
  | ok v σ₁ => exact ofExcept_adds.after h

theorem aboutAll_adds {f : List (Value M) → M.Store → Except Fault Bool} {r : Res M (List (Value M))} (h : Adds σ r) : Adds σ (aboutAll f r) := by
  cases r with
  | fail _ _ => exact h
  | ok v σ₁ => exact ofExcept_adds.after h

theorem ifTrue_adds {b : M.Store → Res M Bool} {r : Res M Bool} (h : Adds σ r) (hb : ∀ σ, Adds σ (b σ)) : Adds σ (ifTrue b r) := by
  cases r with
  | fail _ _ => exact h
  | ok c σ₁ => cases c with
    | true => exact (hb σ₁).after h
    | false => exact h

theorem ifFalse_adds {b : M.Store → Res M Bool} {r : Res M Bool} (h : Adds σ r) (hb : ∀ σ, Adds σ (b σ)) : Adds σ (ifFalse b r) := by
  cases r with
  | fail _ _ => exact h
  | ok c σ₁ => cases c with
    | false => exact (hb σ₁).after h
    | true => exact h

mutual
/-- Whether a condition holds. -/
theorem test_adds (ha : Answers M) (E : Env M) (L : Locals M) : ∀ (t : Test) (σ : M.Store), Adds σ (test E L t σ)
  | .is a b, σ => by unfold test; exact aboutAll_adds (evalAll_adds ha E L _ σ)
  | .isOneOf a bs, σ => by unfold test; exact aboutAll_adds (evalAll_adds ha E L _ σ)
  | .isA e t, σ => by unfold test; exact about_adds (eval_adds ha E L e σ)
  | .compare op a b, σ => by unfold test; exact aboutAll_adds (evalAll_adds ha E L _ σ)
  | .not c, σ => by
    unfold test
    have h := test_adds ha E L c σ
    revert h
    cases test E L c σ <;> exact id
  | .and cs, σ => by unfold test; exact testAll_adds ha E L cs σ
  | .or cs, σ => by unfold test; exact testAny_adds ha E L cs σ
  | .implies c d, σ => by unfold test; exact ifFalse_adds (ifTrue_adds (test_adds ha E L c σ) (test_adds ha E L d)) fun _ => Grows.refl _
  | .isPresent e, σ => by unfold test; exact aboutAll_adds (evalArgs_adds ha E L _ σ)
  | .hasField e f, σ => by unfold test; exact about_adds (eval_adds ha E L e σ)
  | .hasSlot e f, σ => by unfold test; exact about_adds (eval_adds ha E L e σ)
  | .hasInternalMethod e m, σ => by unfold test; exact about_adds (eval_adds ha E L e σ)
  | .contains xs x, σ => by unfold test; exact aboutAll_adds (evalAll_adds ha E L _ σ)
  | .isInstanceOf e alts, σ => by unfold test; exact about_adds (eval_adds ha E L e σ)
  | .pred p args, σ => by unfold test; exact aboutAll_adds (evalAll_adds ha E L _ σ)
  | .isByValue a bs, σ => by unfold test; exact aboutAll_adds (evalAll_adds ha E L _ σ)
  | .isAByValue a t, σ => by unfold test; exact about_adds (eval_adds ha E L a σ)
  | .compareByValue op a b, σ => by unfold test; exact aboutAll_adds (evalAll_adds ha E L _ σ)
  | .containsByValue xs x, σ => by unfold test; exact aboutAll_adds (evalAll_adds ha E L _ σ)
theorem testAll_adds (ha : Answers M) (E : Env M) (L : Locals M) : ∀ (cs : List Test) (σ : M.Store), Adds σ (testAll E L cs σ)
  | [], σ => by unfold testAll; exact Grows.refl _
  | c :: cs, σ => by unfold testAll; exact ifTrue_adds (test_adds ha E L c σ) (testAll_adds ha E L cs)
theorem testAny_adds (ha : Answers M) (E : Env M) (L : Locals M) : ∀ (cs : List Test) (σ : M.Store), Adds σ (testAny E L cs σ)
  | [], σ => by unfold testAny; exact Grows.refl _
  | c :: cs, σ => by unfold testAny; exact ifFalse_adds (test_adds ha E L c σ) (testAny_adds ha E L cs)
end

/-! ## Every search -/

section
variable (ha : Answers M) (E : Env M) (c : Test) (x r : Nat)
include ha

theorem seek_adds (wanted : Bool) : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store), Adds σ (seek E c x wanted vs L σ)
  | [], L, σ => Grows.refl _
  | v :: vs, L, σ => by
    unfold seek
    have h := test_adds ha E (setLocal L x v) c σ
    revert h
    simp only
    cases test E (setLocal L x v) c σ with
    | fail _ _ => exact id
    | ok b σ₁ => intro h; cases b <;> cases wanted <;> first | exact h | exact (seek_adds _ vs _ σ₁).after h

theorem seekOne_adds : ∀ (vs : List (Value M)) (found : Option (Value M)) (L : Locals M) (σ : M.Store), Adds σ (seekOne E c x vs found L σ)
  | [], _, L, σ => Grows.refl _
  | v :: vs, found, L, σ => by
    unfold seekOne
    have h := test_adds ha E (setLocal L x v) c σ
    revert h
    simp only
    cases test E (setLocal L x v) c σ with
    | fail _ _ => exact id
    | ok b σ₁ => intro h; cases b <;> cases found <;> first | exact (seekOne_adds vs _ _ σ₁).after h | exact h

theorem seekFirst_adds : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store), Adds σ (seekFirst E c x vs L σ)
  | [], L, σ => Grows.refl _
  | v :: vs, L, σ => by
    unfold seekFirst
    have h := test_adds ha E (setLocal L x v) c σ
    revert h
    simp only
    cases test E (setLocal L x v) c σ with
    | fail _ _ => exact id
    | ok b σ₁ => intro h; cases b <;> first | exact (seekFirst_adds vs _ σ₁).after h | exact h

theorem seekNext_adds : ∀ (most : Nat) (L : Locals M) (σ : M.Store), Adds σ (seekNext E c x r most L σ)
  | 0, L, σ => Grows.refl _
  | most + 1, L, σ => by
    unfold seekNext
    split
    · next v rest _ =>
      have h := test_adds ha E (setLocal (setLocal L r rest) x v) c σ
      revert h
      simp only
      cases test E (setLocal (setLocal L r rest) x v) c σ with
      | fail _ _ => exact id
      | ok b σ₁ => intro h; cases b <;> first | exact (seekNext_adds most _ σ₁).after h | exact h
    · exact Grows.refl _
    · exact Grows.refl _

theorem lookFor_adds (L : Locals M) (what : Search) (xs : Exp) (σ : M.Store) : Adds σ (lookFor E L what x xs c σ) := by
  unfold lookFor
  have h := eval_adds ha E L (.elements xs) σ
  revert h
  cases eval E L (.elements xs) σ with
  | fail _ _ => exact id
  | ok v σ₁ =>
    intro h
    have all : Adds σ₁ (allElements (.ok v σ₁)) := by
      unfold allElements
      split <;> (next he => cases he <;> first | exact Grows.refl _ | (split <;> exact Grows.refl _))
    refine Adds.after h ?_
    revert all
    cases allElements (.ok v σ₁) with
    | fail _ _ => exact id
    | ok vs σ₂ => intro h; refine Adds.after h ?_; cases what <;> first | exact seek_adds ha E c x _ _ _ _ | exact seekOne_adds ha E c x _ _ _ _

theorem lookForFirst_adds (L : Locals M) (xs : Exp) (σ : M.Store) : Adds σ (lookForFirst E L x r xs c σ) := by
  unfold lookForFirst
  have h := eval_adds ha E L (.elements xs) σ
  revert h
  cases eval E L (.elements xs) σ with
  | fail _ _ => exact id
  | ok v σ₁ =>
    intro h
    refine Adds.after h ?_
    show Adds σ₁ (match itemsOf v with | some (vs, left) => withLeft r left (seekFirst E c x vs L σ₁) | none => _)
    split
    · next vs left _ =>
      have h := seekFirst_adds ha E c x vs L σ₁
      revert h
      cases seekFirst E c x vs L σ₁ <;> exact id
    · exact Grows.refl _
end

theorem bindArgs_adds {lenient : Bool} : ∀ (ps : List Notation.ParamMode) (args : List (Value M)) (σ : M.Store), Adds σ (bindArgs lenient ps args σ)
  | [], [], σ => by unfold bindArgs; exact Grows.refl _
  | [], _ :: _, σ => by unfold bindArgs; split <;> first | exact Grows.refl _ | exact Grows.refl _
  | .rest :: ps, args, σ => by
    unfold bindArgs
    have h := newList_adds (σ := σ) (vs := args.take (args.length - ps.length))
    revert h
    cases Prim.newList (args.take (args.length - ps.length)) σ with
    | fail _ _ => exact id
    | ok v σ₁ => intro h; exact prependTo_adds ((bindArgs_adds ps _ σ₁).after h)
  | .required :: ps, [], σ => by unfold bindArgs; split <;> first | exact Grows.refl _ | exact prependTo_adds (bindArgs_adds ps _ σ)
  | .optional :: ps, [], σ => by unfold bindArgs; exact prependTo_adds (bindArgs_adds ps _ σ)
  | .required :: ps, v :: args, σ => by unfold bindArgs; exact prependTo_adds (bindArgs_adds ps args σ)
  | .optional :: ps, v :: args, σ => by unfold bindArgs; exact prependTo_adds (bindArgs_adds ps args σ)

end EcmaEngine.Additions
