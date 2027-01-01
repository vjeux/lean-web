import Shaders.Wgsl.ParseTable

/-!
# The parser of WGSL finds every module

Spec 067 FR1, FR16.

1. A tree of `translation_unit` takes at most `101 * leaves + 18` steps, which is never more than the `(chars.length + 1) * 1024` that `treeOf` has, so the run does not end for want of steps.
2. `parse_complete`, `parse_complete_standard` and `parse_unique`: a text without the code point 0 from which `removeComments` leaves `chars`, and a tree of `translation_unit` whose tokens are those that the scanner takes
   of it, state after state (`Lexes`: the longest one, with the marks of template lists and without reserved words as names), is parsed as that tree and as no other one. Under `Profile.standard` the removal of comments
   never fails (`removeComments_standard_ok`).
3. `parse_complete_contextual_keyword`: what that says of `fn f() { let size = 1; }`, where `size` is a name and not the word that it is behind `@`.

The parts that are about any grammar are in `Shaders.Syntax.Complete`, and the check of WGSL's table is in `Shaders.Wgsl.ParseTable`.
-/

namespace Shaders.Wgsl

open Shaders.Syntax

/-! ## 5. Linear size and fuel bound for `Shaders.Wgsl.grammar` -/

private def checkNullSize : Bool :=
  allProds.all fun p =>
    let rhs := Production.right p
    if rhs.all symNull then
      let sz := rhs.foldl (fun acc s => acc + match s with | .token _ => 0 | .list B => nullMax B) 1
      sz ≤ nullMax (Production.left p)
    else true

private theorem checkNullSize_ok : checkNullSize = true :=
  allProds_all_split _ rfl rfl

private def symNullWt : Symbol Token Nonterminal → Nat
  | .token _ => 0
  | .list B => nullMax B

private theorem wgsl_null_bound {B : Nonterminal} {t : Tree Token Production}
    (hd : Derives grammar (.list B) t) (hl : t.leaves = []) :
    nodeCount t ≤ nullMax B := by
  have isNull_sym : ∀ (s : Symbol Token Nonterminal) (u : Tree Token Production),
      Derives grammar s u → u.leaves = [] → symNull s = true := by
    intro s u hu hlu
    cases s with
    | token _ => cases hu; simp [Tree.leaves] at hlu
    | list C => exact wgsl_isNull_sound C u hu hlu
  suffices h : ∀ n sym t, Derives grammar sym t → nodeCount t ≤ n → t.leaves = [] →
      nodeCount t ≤ match sym with | .token _ => 0 | .list C => nullMax C by
    exact h _ _ _ hd (Nat.le_refl _) hl
  intro n
  induction n with
  | zero =>
    intro sym t hd hsz hl
    cases hd with
    | token _ _ _ => simp [Tree.leaves] at hl
    | node _ _ _ => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t hd hsz hl
    cases hd with
    | token _ _ _ => simp [Tree.leaves] at hl
    | node p parts hparts =>
      simp only [nodeCount] at hsz ⊢
      have gen : ∀ (syms : List (Symbol Token Nonterminal)) (ts : List (Tree Token Production)) (acc : Nat),
          DerivesAll grammar syms ts → nodeCountAll ts ≤ n → Tree.leavesOfAll ts = [] →
          syms.all symNull = true ∧
          acc + nodeCountAll ts ≤ syms.foldl (fun acc s => acc + match s with | .token _ => 0 | .list C => nullMax C) acc := by
        intro syms
        induction syms with
        | nil => intro ts acc hda _ _; cases hda; simp [nodeCountAll]
        | cons s syms ihs =>
          intro ts acc hda hns hls
          cases hda with
          | @cons _ u _ us hu hus =>
            simp only [nodeCountAll] at hns ⊢
            simp only [Tree.leavesOfAll, List.append_eq_nil_iff] at hls
            have hu_null := isNull_sym s u hu hls.1
            have hu_sz : nodeCount u ≤ symNullWt s := by
              cases s with
              | token _ => cases hu; simp [nodeCount, symNullWt]
              | list C => exact ih (.list C) u hu (by omega) hls.1
            obtain ⟨hs_null, hs_sz⟩ := ihs us (acc + symNullWt s) hus (by omega) hls.2
            refine ⟨by simp [hu_null, hs_null], ?_⟩
            simp only [List.foldl_cons]
            exact Nat.le_trans (by omega) hs_sz
      obtain ⟨hall, hfold⟩ := gen (Production.right p) parts 1 hparts (by omega) hl
      have hchk := (List.all_eq_true.1 checkNullSize_ok) p (allProds_mem p)
      dsimp only at hchk
      rw [hall] at hchk
      simp only [ite_true, decide_eq_true_eq] at hchk
      exact Nat.le_trans hfold hchk

private theorem nullMax_le_three (B : Nonterminal) : nullMax B ≤ 3 := by
  cases B <;> decide

private theorem symNullWt_le_three (s : Symbol Token Nonterminal) : symNullWt s ≤ 3 := by
  cases s with
  | token _ => simp [symNullWt]
  | list B => exact nullMax_le_three B

private theorem ntCost_le_seventeen (B : Nonterminal) : ntCost B ≤ 17 := by
  cases B <;> decide

private def symCost : Symbol Token Nonterminal → Nat
  | .token _ => 0
  | .list B => ntCost B

private def checkNtCostOne (p : Production) (rhs : List (Symbol Token Nonterminal)) : Bool :=
  let rec go (pref : List (Symbol Token Nonterminal)) : List (Symbol Token Nonterminal) → Bool
    | [] => true
    | s :: suff =>
      let ok :=
        if (pref ++ suff).all symNull then
          let nullSum := (pref ++ suff).foldl (fun acc x => acc + match x with | .token _ => 0 | .list B => nullMax B) 1
          nullSum + symCost s ≤ ntCost (Production.left p)
        else true
      ok && go (pref ++ [s]) suff
  go [] rhs

private def checkNtCosts : Bool :=
  allProds.all fun p => (Production.right p).length ≤ 10 && checkNtCostOne p (Production.right p)

private theorem checkNtCosts_ok : checkNtCosts = true :=
  allProds_all_split _ rfl rfl

private theorem fold_nullWt_add (xs : List (Symbol Token Nonterminal)) (a b : Nat) :
    xs.foldl (fun acc x => acc + symNullWt x) (a + b) =
    a + xs.foldl (fun acc x => acc + symNullWt x) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, Nat.add_assoc]; exact ih _

private theorem fold_nullWt_eq (xs : List (Symbol Token Nonterminal)) (a : Nat) :
    xs.foldl (fun acc x => acc + symNullWt x) a =
    a + xs.foldl (fun acc x => acc + symNullWt x) 0 := by
  simpa using fold_nullWt_add xs a 0

private theorem fold_nullWt_le (xs : List (Symbol Token Nonterminal)) :
    xs.foldl (fun acc x => acc + symNullWt x) 0 ≤ 3 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
    rw [fold_nullWt_eq xs (symNullWt x)]
    have h2 := symNullWt_le_three x
    omega

private theorem wgsl_nonempty_bound {sym : Symbol Token Nonterminal} {t : Tree Token Production}
    (hd : Derives grammar sym t) (hne : t.leaves ≠ []) :
    nodeCount t + 100 ≤ 100 * t.leaves.length + symCost sym := by
  suffices h : ∀ n sym t, Derives grammar sym t → nodeCount t ≤ n → t.leaves ≠ [] →
      nodeCount t + 100 ≤ 100 * t.leaves.length + symCost sym from h _ _ _ hd (Nat.le_refl _) hne
  intro n
  induction n with
  | zero =>
    intro sym t hd hsz hne
    cases hd with
    | token _ _ _ => simp [Tree.leaves, nodeCount, symCost]
    | node _ _ _ => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t hd hsz hne
    cases hd with
    | token _ _ _ => simp [Tree.leaves, nodeCount, symCost]
    | node p parts hparts =>
      simp only [nodeCount] at hsz ⊢
      have hchk := (List.all_eq_true.1 checkNtCosts_ok) p (allProds_mem p)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hlen, hcost_ok⟩ := hchk
      -- Walk siblings with exact `k = 0 | 1 | ≥ 2` accounting:
      -- in the `k ≥ 2` case, we have `nodeCountAll ts + 100 * k ≤ 100 * leaves + 17 * k + 3 * nullCount`!
      -- Even simpler: `nodeCountAll ts + 100 ≤ 100 * leaves - 3 * syms.length` (Wait: with `-3*nullCount`, i.e., `3*nullCount ≤ 3*length`!)
      -- Actually SUPER clean: `nodeCountAll ts + 135 ≤ 100 * leaves + 3 * syms.length`?!
      -- No, simply track `nodeCountAll ts ≤ 100 * leaves + 3 * nullCount - 166` (or `nodeCountAll ts + 166 ≤ 100 * leaves + 3 * nullCount`)!
      -- Check: for `k ≥ 2`, each nonempty child gives `nodeCount + 100 ≤ 100 * L + 17`, i.e. `nodeCount + 83 ≤ 100 * L`.
      -- Two nonempty children give `nodeCount_1 + nodeCount_2 + 166 ≤ 100 * (L_1 + L_2)`.
      -- Adding a null child (`≤ 3`) increases `3 * nullCount` by 3 and `nodeCount` by ≤ 3!
      -- Adding another nonempty child (`+ 83`) increases the margin by `+83`!
      -- So for ALL `k ≥ 2`: `nodeCountAll ts + 166 ≤ 100 * leaves + 3 * syms.length`!
      -- And since `syms.length ≤ 10`, `1 + nodeCountAll ts + 100 ≤ 100 * leaves + 1 + 100 + 30 - 166 = 100 * leaves - 35 ≤ 100 * leaves`!
      have walk : ∀ (syms : List (Symbol Token Nonterminal)) (ts : List (Tree Token Production)),
          DerivesAll grammar syms ts → nodeCountAll ts ≤ n →
          (Tree.leavesOfAll ts = [] ∧ syms.all symNull = true ∧
            nodeCountAll ts ≤ syms.foldl (fun acc x => acc + symNullWt x) 0) ∨
          (∃ (pref suff : List (Symbol Token Nonterminal)) (s : Symbol Token Nonterminal),
            syms = pref ++ s :: suff ∧ (pref ++ suff).all symNull = true ∧
            nodeCountAll ts ≤ 100 * (Tree.leavesOfAll ts).length +
              (pref ++ suff).foldl (fun acc x => acc + symNullWt x) 0 + symCost s - 100 ∧
            100 ≤ 100 * (Tree.leavesOfAll ts).length) ∨
          (nodeCountAll ts + 166 ≤ 100 * (Tree.leavesOfAll ts).length + 3 * syms.length) := by
        intro syms
        induction syms with
        | nil =>
          intro ts hda _
          cases hda
          left; exact ⟨rfl, rfl, Nat.le_refl _⟩
        | cons s syms ihs =>
          intro ts hda hns
          cases hda with
          | @cons _ u _ us hu hus =>
            simp only [nodeCountAll] at hns ⊢
            simp only [Tree.leavesOfAll, List.length_append, List.length_cons]
            have hsym_le : symCost s ≤ 17 := by
              cases s with | token _ => simp [symCost] | list B => exact ntCost_le_seventeen B
            have hw3 : symNullWt s ≤ 3 := symNullWt_le_three s
            cases hlu : u.leaves with
            | nil =>
              have hu_null : symNull s = true := by
                cases s with
                | token _ => cases hu; simp [Tree.leaves] at hlu
                | list B => exact wgsl_isNull_sound B u hu hlu
              have hu_sz : nodeCount u ≤ symNullWt s := by
                cases s with
                | token _ => cases hu; simp [nodeCount, symNullWt]
                | list B => exact wgsl_null_bound hu hlu
              rcases ihs us hus (by omega) with ⟨hrl, hrm, hrs⟩ | ⟨pref, suff, s0, heq, hm, hb, h100⟩ | h2
              · left
                refine ⟨by simp [hrl], by simp [hu_null, hrm], ?_⟩
                simp only [List.foldl_cons, Nat.zero_add]
                rw [fold_nullWt_eq syms (symNullWt s)]
                omega
              · right; left
                refine ⟨s :: pref, suff, s0, by simp [heq], by simp [hu_null, hm], ?_, by simp; exact h100⟩
                simp only [List.cons_append, List.foldl_cons, Nat.zero_add, List.length_nil] at hb ⊢
                rw [fold_nullWt_eq (pref ++ suff) (symNullWt s)]
                omega
              · right; right
                simp only [List.length_nil]
                omega
            | cons _ _ =>
              have hu_ne : u.leaves ≠ [] := by simp [hlu]
              have hu_bd := ih s u hu (by omega) hu_ne
              have hu_pos : 1 ≤ u.leaves.length := by simp [hlu]
              rcases ihs us hus (by omega) with ⟨hrl, hrm, hrs⟩ | ⟨pref, suff, s0, heq, hm, hb, h100⟩ | h2
              · right; left
                have h100 : 100 ≤ 100 * (u.leaves.length + (Tree.leavesOfAll us).length) :=
                  Nat.le_trans (Nat.le_refl 100) (Nat.mul_le_mul_left 100 (by omega : 1 ≤ _))
                refine ⟨[], syms, s, by simp, by simpa using hrm, ?_, by rw [← hlu]; exact h100⟩
                have hl0 : (Tree.leavesOfAll us).length = 0 := by rw [hrl]; rfl
                have hbd' : nodeCount u + nodeCountAll us + 100 ≤
                    100 * u.leaves.length + syms.foldl (fun acc x => acc + symNullWt x) 0 + symCost s := by
                  omega
                rw [← hlu, List.nil_append, hl0, Nat.add_zero]
                omega
              · right; right
                have hs0_le : symCost s0 ≤ 17 := by
                  cases s0 with | token _ => simp [symCost] | list B => exact ntCost_le_seventeen B
                have h3 := fold_nullWt_le (pref ++ suff)
                have hlen_ps : (pref ++ suff).length ≤ syms.length := by
                  have := congrArg List.length heq
                  simp only [List.length_append, List.length_cons] at this ⊢
                  omega
                rw [← hlu, List.length_append] at *
                omega
              · right; right
                have hlen_u := congrArg List.length hlu
                simp only [List.length_cons] at hlen_u ⊢
                omega
      simp only [grammar]
      have hsym_eq : symCost (.list (Production.left p)) = ntCost (Production.left p) := rfl
      rw [hsym_eq]
      rcases walk (Production.right p) parts hparts (by omega) with ⟨hrl, _, _⟩ | ⟨pref, suff, s0, heq, hm, hb, h100⟩ | h2
      · exact absurd hrl hne
      · have split_go : ∀ (pr acc rs : List (Symbol Token Nonterminal)),
            checkNtCostOne.go p acc (pr ++ rs) = true →
            checkNtCostOne.go p (acc ++ pr) rs = true := by
          intro pr
          induction pr with
          | nil => intro acc rs h; simpa using h
          | cons x pr ihp =>
            intro acc rs h
            simp only [List.cons_append, checkNtCostOne.go, Bool.and_eq_true] at h
            have := ihp (acc ++ [x]) rs h.2
            simpa [List.append_assoc] using this
        have hgo := split_go pref [] (s0 :: suff) (by rw [← heq]; exact hcost_ok)
        simp only [List.nil_append, checkNtCostOne.go, hm, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hgo
        have hfold_eq : (pref ++ suff).foldl (fun a x => a + symNullWt x) 1 =
            1 + (pref ++ suff).foldl (fun a x => a + symNullWt x) 0 := fold_nullWt_eq (pref ++ suff) 1
        have hle : 1 + (pref ++ suff).foldl (fun a x => a + symNullWt x) 0 + symCost s0 ≤ ntCost (Production.left p) := by
          rw [← hfold_eq]
          exact hgo.1
        simp only [Tree.leaves]
        omega
      · simp only [Tree.leaves]
        omega

/-- Linear step bound for any derivation tree of `translation_unit` in WGSL's grammar. -/
theorem wgsl_tree_steps_le {tree : SyntaxTree}
    (hderives : Derives grammar (.list .translation_unit) tree) :
    treeSteps tree ≤ 101 * tree.leaves.length + 18 := by
  by_cases hl : tree.leaves = []
  · have hnb := wgsl_null_bound hderives hl
    have h3 : nullMax .translation_unit ≤ 3 := nullMax_le_three .translation_unit
    simp only [treeSteps, hl, List.length_nil]
    omega
  · have hbd : nodeCount tree + 100 ≤ 100 * tree.leaves.length + ntCost .translation_unit :=
      wgsl_nonempty_bound hderives hl
    have h17 : ntCost .translation_unit ≤ 17 := ntCost_le_seventeen .translation_unit
    have hmul : 100 * tree.leaves.length + tree.leaves.length = 101 * tree.leaves.length := by
      have := Nat.succ_mul 100 tree.leaves.length; omega
    unfold treeSteps
    omega

/-! ## 6. Scanner completeness and `Shaders.Wgsl.parse_complete` -/

/-- Token-list lookup helper for `tokensFromAscii` vs `tokensFrom`. -/
private theorem tokensFromAt_eq (c : Char) :
    (match tokensFromAscii[c.toNat]? with | some all => all | none => tokensFrom c) = tokensFrom c := by
  unfold tokensFromAscii
  by_cases h : c.toNat < 128
  · have hget : (Array.map (fun x => tokensFrom (Char.ofNat x)) (Array.range 128))[c.toNat]? =
        some (tokensFrom (Char.ofNat c.toNat)) := by
      simp [h]
    rw [hget, Char.ofNat_toNat]
  · have hge : (Array.map (fun x => tokensFrom (Char.ofNat x)) (Array.range 128)).size ≤ c.toNat := by
      simp; omega
    simp [Array.getElem?_eq_none hge]

/-- `longestToken` returns `some (t, n)` when `t` is the winning token in `tokens = pre ++ t :: post`. -/
private theorem longestToken_eq_some {tokens : List Token} {text : List Char} {t : Token} {n : Nat}
    (hmatch : t.pattern.longest text = some n)
    (pre post : List Token) (hsplit : tokens = pre ++ t :: post)
    (hpre : ∀ u ∈ pre, ∀ m, u.pattern.longest text = some m → m < n)
    (hpost : ∀ u ∈ post, ∀ m, u.pattern.longest text = some m → m ≤ n) :
    longestToken tokens text = some (t, n) := by
  let step : Option (Token × Nat) → Token → Option (Token × Nat) := fun best u =>
    match best, u.pattern.longest text with
    | some (v, m), some k => if m < k then some (u, k) else some (v, m)
    | none, some k => some (u, k)
    | best, none => best
  have hpre_fold : ∀ (xs : List Token) (best : Option (Token × Nat)),
      (∀ v m, best = some (v, m) → m < n) →
      (∀ u ∈ xs, ∀ m, u.pattern.longest text = some m → m < n) →
      ∀ v m, xs.foldl step best = some (v, m) → m < n := by
    intro xs
    induction xs with
    | nil => intro best hb _ v m h; exact hb v m h
    | cons u xs ih =>
      intro best hb hxs v m h
      apply ih (step best u) _ (fun w hw => hxs w (.tail _ hw)) v m h
      intro w k hw
      dsimp only [step] at hw
      split at hw
      · split at hw
        · cases hw; exact hxs u (.head _) _ ‹_›
        · cases hw; exact hb _ _ rfl
      · cases hw; exact hxs u (.head _) _ ‹_›
      · exact hb w k hw
  have hpost_fold : ∀ (xs : List Token),
      (∀ u ∈ xs, ∀ m, u.pattern.longest text = some m → m ≤ n) →
      xs.foldl step (some (t, n)) = some (t, n) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons u xs ih =>
      intro hxs
      simp only [List.foldl_cons]
      have hst : step (some (t, n)) u = some (t, n) := by
        dsimp only [step]
        cases hu : u.pattern.longest text with
        | none => rfl
        | some k =>
          have hle := hxs u (.head _) k hu
          simp [Nat.not_lt.2 hle]
      rw [hst]
      exact ih (fun w hw => hxs w (.tail _ hw))
  unfold longestToken
  rw [hsplit, List.foldl_append, List.foldl_cons]
  have hmid : step (pre.foldl step none) t = some (t, n) := by
    cases hpf : pre.foldl step none with
    | none => simp [step, hmatch]
    | some b =>
      obtain ⟨v, m⟩ := b
      have hlt := hpre_fold pre none nofun hpre v m hpf
      simp [step, hmatch, hlt]
  show post.foldl step (step (pre.foldl step none) t) = some (t, n)
  rw [hmid]
  exact hpost_fold post hpost

/-- Character-level condition ensuring `scan profile` reads a token stream `tokens` starting at
the actual parser stack `stack` and `(place, chars, marks)` under maximal munch, template-list
marks, and WGSL §3.7 keyword rules. Unlike a `∀ stack` requirement, `nextToken` is only asked of
the stack that the parser actually reaches at each token (so contextual keywords such as `size`
used as variable names satisfy `Lexes`). -/
inductive Lexes (profile : Profile) :
    Stack Token Nonterminal Production →
    (place : Nat) → List Char → List (Nat × Bool) → List (Token × String × Nat) → Prop where
  | done (stack : Stack Token Nonterminal Production)
      (place : Nat) (gap : List Char) (marks : List (Nat × Bool)) :
      gap.all isBlank = true →
      Lexes profile stack place gap marks []
  | template_start (stack stack' : Stack Token Nonterminal Production)
      (place : Nat) (gap tail : List Char) (marks : List (Nat × Bool))
      (tokens : List (Token × String × Nat)) :
      gap.all isBlank = true →
      (marks.dropWhile (·.1 < place + gap.length)).head? = some (place + gap.length, true) →
      ShiftStep grammar actionOf afterOf stack (.template_args_start, "<", place + gap.length) stack' →
      Lexes profile stack' (place + gap.length + 1) tail ((marks.dropWhile (·.1 < place + gap.length)).tail) tokens →
      Lexes profile stack place (gap ++ '<' :: tail) marks ((.template_args_start, "<", place + gap.length) :: tokens)
  | template_end (stack stack' : Stack Token Nonterminal Production)
      (place : Nat) (gap tail : List Char) (marks : List (Nat × Bool))
      (tokens : List (Token × String × Nat)) :
      gap.all isBlank = true →
      (marks.dropWhile (·.1 < place + gap.length)).head? = some (place + gap.length, false) →
      ShiftStep grammar actionOf afterOf stack (.template_args_end, ">", place + gap.length) stack' →
      Lexes profile stack' (place + gap.length + 1) tail ((marks.dropWhile (·.1 < place + gap.length)).tail) tokens →
      Lexes profile stack place (gap ++ '>' :: tail) marks ((.template_args_end, ">", place + gap.length) :: tokens)
  | token (stack stack' : Stack Token Nonterminal Production)
      (place : Nat) (gap : List Char) (c : Char) (chars tail : List Char)
      (marks : List (Nat × Bool)) (t : Token) (text : String) (tokens : List (Token × String × Nat)) :
      gap.all isBlank = true →
      isBlank c = false →
      (profile.passesSemicolons = false ∨ c ≠ ';') →
      (∀ starts, (marks.dropWhile (·.1 < place + gap.length)).head? = some (place + gap.length, starts) →
        ¬(starts = true ∧ c = '<') ∧ ¬(starts = false ∧ c = '>')) →
      c :: chars = text.toList ++ tail →
      t.pattern.longest (c :: chars) = some text.length →
      (t = .ident_pattern_token → ¬(Gen.keywords.contains text || Gen.reservedWords.contains text)) →
      nextToken profile stack (tokensFrom c) (c :: chars) = some (t, text.length) →
      ShiftStep grammar actionOf afterOf stack (t, text, place + gap.length) stack' →
      Lexes profile stack' (place + gap.length + text.length) tail (marks.dropWhile (·.1 < place + gap.length)) tokens →
      Lexes profile stack place (gap ++ c :: chars) marks ((t, text, place + gap.length) :: tokens)

/-- Helper: `countGap` stops at the first non-blank (and non-semicolon when `passesSemicolons`). -/
private theorem countGap_append_stop (semicolons : Bool) (count : Nat) (gap : List Char) (c : Char) (rest : List Char)
    (hgap : gap.all isBlank = true) (hc : isBlank c = false) (hsemi : semicolons = false ∨ c ≠ ';') :
    countGap semicolons count (gap ++ c :: rest) = count + gap.length := by
  induction gap generalizing count with
  | nil =>
    simp only [List.nil_append, countGap, hc, Bool.false_or, List.length_nil, Nat.add_zero]
    rcases hsemi with h | h <;> simp [h]
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hgap
    simp only [List.cons_append, countGap, hgap.1, Bool.true_or, ite_true, List.length_cons]
    have := ih (count + 1) hgap.2
    omega

private theorem countGap_all_blank (semicolons : Bool) (count : Nat) (gap : List Char)
    (hgap : gap.all isBlank = true) :
    countGap semicolons count gap = count + gap.length := by
  induction gap generalizing count with
  | nil => simp [countGap]
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hgap
    simp only [countGap, hgap.1, Bool.true_or, ite_true, List.length_cons]
    have := ih (count + 1) hgap.2
    omega

private theorem parser_action_eq (profile : Profile) : (parser profile).action = actionOf := by
  simp only [parser]
private theorem parser_after_eq (profile : Profile) : (parser profile).after = afterOf := by
  simp only [parser]
private theorem parser_grammar_eq (profile : Profile) : (parser profile).grammar = grammar := rfl
private theorem parser_start_eq (profile : Profile) : (parser profile).start = .translation_unit := rfl

/-- `Lexes` implies `ScannerFeeds` for `Shaders.Wgsl.parser profile`. -/
private theorem scannerFeeds_of_lexes {profile : Profile} {stack : Stack Token Nonterminal Production}
    {place : Nat} {chars : List Char}
    {marks : List (Nat × Bool)} {tokens : List (Token × String × Nat)}
    (hl : Lexes profile stack place chars marks tokens) :
    ScannerFeeds (parser profile) stack tokens ⟨place, chars, marks⟩ := by
  induction hl with
  | done st place gap marks hgap =>
    refine ⟨⟨place + gap.length, [], marks.dropWhile (·.1 < place + gap.length)⟩, ?_⟩
    simp only [parser, scan, countGap_all_blank _ 0 gap hgap, Nat.zero_add, List.drop_length]
  | template_start st st' place gap tail marks tokens hgap hhead hstep _ ih =>
    have hstop : isBlank '<' = false := by decide
    have hsemi : (profile.passesSemicolons && isBreakIfDone (top st)) = false ∨ '<' ≠ ';' := Or.inr (by decide)
    have hstep' : ShiftStep (parser profile).grammar (parser profile).action (parser profile).after
        st (.template_args_start, "<", place + gap.length) st' := by
      rw [parser_grammar_eq, parser_action_eq, parser_after_eq]; exact hstep
    refine ⟨⟨place + gap.length + 1, tail, (marks.dropWhile (·.1 < place + gap.length)).tail⟩, st', ?_, hstep', ih⟩
    simp only [parser, scan, countGap_append_stop _ 0 gap '<' tail hgap hstop hsemi, Nat.zero_add,
      List.drop_left]
    cases hm : marks.dropWhile (·.1 < place + gap.length) with
    | nil => simp [hm] at hhead
    | cons m ms =>
      simp only [hm, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp
  | template_end st st' place gap tail marks tokens hgap hhead hstep _ ih =>
    have hstop : isBlank '>' = false := by decide
    have hsemi : (profile.passesSemicolons && isBreakIfDone (top st)) = false ∨ '>' ≠ ';' := Or.inr (by decide)
    have hstep' : ShiftStep (parser profile).grammar (parser profile).action (parser profile).after
        st (.template_args_end, ">", place + gap.length) st' := by
      rw [parser_grammar_eq, parser_action_eq, parser_after_eq]; exact hstep
    refine ⟨⟨place + gap.length + 1, tail, (marks.dropWhile (·.1 < place + gap.length)).tail⟩, st', ?_, hstep', ih⟩
    simp only [parser, scan, countGap_append_stop _ 0 gap '>' tail hgap hstop hsemi, Nat.zero_add,
      List.drop_left]
    cases hm : marks.dropWhile (·.1 < place + gap.length) with
    | nil => simp [hm] at hhead
    | cons m ms =>
      simp only [hm, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp
  | token st st' place gap c chars tail marks t text tokens hgap hc hsemi hnomark hchars hlong hnotres hnt hstep _ ih =>
    have hsemi' : (profile.passesSemicolons && isBreakIfDone (top st)) = false ∨ c ≠ ';' := by
      rcases hsemi with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr h
    have hcand : candidate profile st (place + gap.length) (c :: chars) c
        (marks.dropWhile (·.1 < place + gap.length)) =
        .ok (some (t, text, place + gap.length),
          ⟨place + gap.length + text.length, tail, marks.dropWhile (·.1 < place + gap.length)⟩) := by
      have htake : String.ofList ((c :: chars).take text.length) = text := by
        rw [hchars, ← String.length_toList, List.take_left, String.ofList_toList]
      have hdrop : (c :: chars).drop text.length = tail := by
        rw [hchars, ← String.length_toList, List.drop_left]
      have hnotword : (decide (t = Token.ident_pattern_token) && (Gen.keywords.contains text || Gen.reservedWords.contains text)) = false := by
        by_cases hid : t = Token.ident_pattern_token
        · rw [hid]; simp only [decide_true, Bool.true_and]
          exact Bool.eq_false_iff.2 (hnotres hid)
        · simp [hid]
      have hstep_all : ∀ (all : List Token), all = tokensFrom c →
          (match nextToken profile st all (c :: chars) with
            | none => Except.error (SyntaxError.noToken (place + gap.length))
            | some (u, n) =>
              let word := String.ofList ((c :: chars).take n)
              let isWord := u = Token.ident_pattern_token && (Gen.keywords.contains word || Gen.reservedWords.contains word)
              if isWord && !(profile.takesWordsForNames || (profile.takesWordsForRules && isRuleNext (top st))) then Except.error (SyntaxError.reserved (place + gap.length) word)
              else Except.ok (some (u, word, place + gap.length), Rest.mk (place + gap.length + n) ((c :: chars).drop n) (marks.dropWhile (·.1 < place + gap.length)))) =
          Except.ok (some (t, text, place + gap.length), Rest.mk (place + gap.length + text.length) tail (marks.dropWhile (·.1 < place + gap.length))) := by
        rintro _ rfl
        rw [hnt]
        dsimp only
        rw [htake, hdrop, hnotword]
        simp
      exact hstep_all _ (tokensFromAt_eq c)
    have hstep' : ShiftStep (parser profile).grammar (parser profile).action (parser profile).after
        st (t, text, place + gap.length) st' := by
      rw [parser_grammar_eq, parser_action_eq, parser_after_eq]; exact hstep
    refine ⟨⟨place + gap.length + text.length, tail, marks.dropWhile (·.1 < place + gap.length)⟩, st', ?_, hstep', ih⟩
    simp only [parser, scan, countGap_append_stop _ 0 gap c chars hgap hc hsemi', Nat.zero_add, List.drop_left]
    cases hm : marks.dropWhile (·.1 < place + gap.length) with
    | nil => simpa [hm] using hcand
    | cons m ms =>
      obtain ⟨at_, starts⟩ := m
      have hcand' : candidate profile st (place + gap.length) (c :: chars) c ((at_, starts) :: ms) =
          .ok (some (t, text, place + gap.length), ⟨place + gap.length + text.length, tail, (at_, starts) :: ms⟩) := by
        simpa [hm] using hcand
      by_cases hat : at_ = place + gap.length
      · subst hat
        have hnm := hnomark starts (by simp [hm])
        simp only [true_and]
        rw [ite_eq_right hnm.1, ite_eq_right hnm.2]
        exact hcand'
      · simp only [hat, false_and, ite_false]
        exact hcand'

/-- `Lexes` implies `tokens.length ≤ chars.length` (since every WGSL token is non-empty). -/
private theorem length_le_of_lexes {profile : Profile} {stack : Stack Token Nonterminal Production}
    {place : Nat} {chars : List Char}
    {marks : List (Nat × Bool)} {tokens : List (Token × String × Nat)}
    (hl : Lexes profile stack place chars marks tokens) :
    tokens.length ≤ chars.length := by
  induction hl with
  | done _ _ _ _ _ => simp
  | template_start _ _ _ gap tail _ _ _ _ _ _ ih => simp at ih ⊢; omega
  | template_end _ _ _ gap tail _ _ _ _ _ _ ih => simp at ih ⊢; omega
  | token _ _ _ gap c chars tail _ t text _ _ _ _ _ hchars hlong _ _ _ _ ih =>
    have hspec := Pattern.longest_matches hlong
    have hne : text.length ≠ 0 := by
      intro hz
      have hnil : (c :: chars).take text.length = [] := by simp [hz]
      rw [hnil] at hspec
      exact Token.pattern_not_empty t hspec.2
    have hlen : chars.length + 1 = text.length + tail.length := by
      have := congrArg List.length hchars
      simpa [String.length_toList] using this
    simp at ih ⊢
    omega

/-- The sorted template-list delimiter marks for a comment-free character list. -/
def marksOf (profile : Profile) (chars : List Char) : List (Nat × Bool) :=
  let lists := templateLists profile chars
  ((lists.map fun l => (l.start, true)) ++ lists.map fun l => (l.stop, false)).mergeSort fun a b => a.1 ≤ b.1

/-- spec 067 FR1, FR16: completeness of `Shaders.Wgsl.parse`. If `source` has no null code point,
comment removal yields `chars`, `tree` derives `translation_unit` in the WGSL grammar with no
disallowed `__` identifiers (§3.7), and `Lexes` holds for `tree.leaves` starting from the initial
stack `[]` with the template-list marks of `chars`, then `parse source profile` succeeds and
returns `tree`.

Both the LALR(1) table completeness invariant for all 524 states of `Gen.states` and the
linear fuel bound `(chars.length + 1) * 1024` are proved unconditionally in this file. -/
theorem parse_complete {source : String} {profile : Profile} {chars : List Char} {tree : SyntaxTree}
    (hnoNull : source.toList.findIdx? (· = '\u0000') = none)
    (hcomments : removeComments profile source.toList = .ok chars)
    (hderives : Derives grammar (.list .translation_unit) tree)
    (hlex : Lexes profile [] 0 chars (marksOf profile chars) tree.leaves)
    (hunderscored : underscored profile tree = none) :
    parse source profile = .ok tree := by
  have h1 := wgsl_tree_steps_le hderives
  have h2 := length_le_of_lexes hlex
  have hsteps_le : treeSteps tree ≤ (chars.length + 1) * 1024 := by omega
  have hlist := wgsl_listDriver_parse_complete hderives
  have hfeed := scannerFeeds_of_lexes hlex
  have hdp : (parser profile).parse (treeSteps tree) ⟨0, chars, marksOf profile chars⟩ = .ok tree := by
    have hlist' : (listDriver (parser profile).grammar (parser profile).start
        (parser profile).action (parser profile).after).parse (treeSteps tree) tree.leaves = .ok tree := by
      rw [parser_grammar_eq, parser_start_eq, parser_action_eq, parser_after_eq]
      exact hlist
    exact driver_parse_of_listParse (parser profile) hlist' hfeed
  have htree : treeOf profile chars = .ok tree :=
    Driver.parse_fuel_mono (parser profile) hdp hsteps_le
  simp [parse, hnoNull, hcomments, htree, hunderscored]

/-- spec 067 FR16: completeness under `Profile.standard`, where comment removal never fails. -/
theorem parse_complete_standard {source : String} {tree : SyntaxTree}
    (hnoNull : source.toList.findIdx? (· = '\u0000') = none)
    (hderives : ∀ chars, removeComments .standard source.toList = .ok chars →
      Derives grammar (.list .translation_unit) tree ∧
      Lexes .standard [] 0 chars (marksOf .standard chars) tree.leaves)
    (hunderscored : underscored .standard tree = none) :
    parse source .standard = .ok tree := by
  obtain ⟨chars, hcomm⟩ := removeComments_standard_ok source.toList
  obtain ⟨hd, hl⟩ := hderives chars hcomm
  exact parse_complete hnoNull hcomm hd hl hunderscored

/-- spec 067 FR16: uniqueness (round-trip) of the WGSL parser: any derivation tree of
`translation_unit` having the same token stream as a tree returned by `parse` is identical to it. -/
theorem parse_unique {source : String} {profile : Profile} {t₁ t₂ : SyntaxTree}
    (hparse : parse source profile = .ok t₁)
    (hderives : Derives grammar (.list .translation_unit) t₂)
    (hleaves : t₁.leaves = t₂.leaves) :
    t₁ = t₂ := by
  obtain ⟨chars, _, htree⟩ := parse_tree hparse
  have h1 := listParse_of_driver_parse (parser profile) htree
  have h2 : (listDriver (parser profile).grammar (parser profile).start
      (parser profile).action (parser profile).after).parse (treeSteps t₂) t₂.leaves = .ok t₂ := by
    rw [parser_grammar_eq, parser_start_eq, parser_action_eq, parser_after_eq]
    exact wgsl_listDriver_parse_complete hderives
  rw [hleaves] at h1
  simp only [Driver.parse, listDriver, bind, Except.bind] at h1 h2
  cases hl : t₂.leaves with
  | nil => simp only [hl] at h1 h2; exact listRun_det h1 h2
  | cons hd tl => simp only [hl] at h1 h2; exact listRun_det h1 h2

/-! ## 7. Concrete example: contextual keyword `size` in `fn f() { let size = 1; }` -/

/-- Chunked lookup in `Gen.states` (max drop depth 150) for fast pure-kernel reduction. -/
private def getStateFast (s : Nat) : Option (State Token Nonterminal Production) :=
  if s < 150 then Gen.states[s]?
  else if s < 300 then (Gen.states.drop 150)[s - 150]?
  else if s < 450 then ((Gen.states.drop 150).drop 150)[s - 300]?
  else (((Gen.states.drop 150).drop 150).drop 150)[s - 450]?

private theorem getStateFast_eq (s : Nat) : getStateFast s = Gen.states[s]? := by
  have aux : ∀ (gs : List (State Token Nonterminal Production)),
      (if s < 150 then gs[s]?
       else if s < 300 then (gs.drop 150)[s - 150]?
       else if s < 450 then ((gs.drop 150).drop 150)[s - 300]?
       else (((gs.drop 150).drop 150).drop 150)[s - 450]?) = gs[s]? := by
    intro gs
    by_cases h1 : s < 150
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : s < 300
      · rw [ite_eq_left h2, List.getElem?_drop, show 150 + (s - 150) = s by omega]
      · rw [ite_eq_right h2]
        by_cases h3 : s < 450
        · rw [ite_eq_left h3, List.drop_drop, List.getElem?_drop, show 150 + 150 + (s - 300) = s by omega]
        · rw [ite_eq_right h3, List.drop_drop, List.drop_drop, List.getElem?_drop, show 150 + 150 + 150 + (s - 450) = s by omega]
  unfold getStateFast
  exact aux Gen.states

private def fastAction (s : Nat) (la : Option Token) : Action Production :=
  match getStateFast s with
  | some st => st.action la
  | none => .refuse

private def fastAfter (s : Nat) (nt : Nonterminal) : Option Nat :=
  (getStateFast s).bind (·.after.lookup nt)

private def fastIsValid (s : Nat) (t : Token) : Bool :=
  match fastAction s (some t) with | .refuse => false | _ => true

private theorem actionOf_eq_fastAction (s : Nat) (la : Option Token) :
    actionOf s la = fastAction s la := by
  unfold fastAction
  rw [getStateFast_eq]
  cases hs : Gen.states[s]? with
  | none =>
    unfold actionOf actions
    simp [List.getElem?_toArray, List.getElem?_map, hs]
  | some st =>
    rw [actionOf_eq_row hs la]
    have hck := wgsl_states_ok s st hs
    unfold checkOneState at hck
    dsimp only at hck
    simp only [Bool.and_eq_true] at hck
    have hsok : (shiftMaskOf st.shifts).2 = true := hck.1.1.1
    have hrok : checkReduces (shiftMaskOf st.shifts).1 st.isEnd st.reduces = true := hck.1.2
    have hred_fn : (fun row (x : Production × Bool × List Token) =>
        if x.2.1 = true then
          (x.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce x.1)) row).setIfInBounds
            actions.count (.reduce x.1)
        else x.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce x.1)) row) = redStepFn := rfl
    cases la with
    | none =>
      dsimp only [State.action]
      cases hend : st.isEnd
      · rw [ite_eq_right Bool.false_ne_true]
        cases hfind : st.reduces.find? (·.2.1) with
        | some e =>
          obtain ⟨p, atEnd, ts⟩ := e
          have hmem : (p, atEnd, ts) ∈ st.reduces := List.mem_of_find?_eq_some hfind
          have hat : atEnd = true := List.find?_some hfind
          have hbit : (reduceEntryMask (p, atEnd, ts)).testBit (optTokenIdx none) = true :=
            (reduceEntryMask_spec (p, atEnd, ts) none).2 hat
          have hpm : (prodRedMask p st.reduces).testBit (optTokenIdx none) = true := by
            unfold prodRedMask
            rw [prodRedMask_spec]
            exact Or.inr ⟨(p, atEnd, ts), hmem, rfl, hbit⟩
          exact row_reduce_eq hsok hrok hpm
        | none =>
          have hall : ∀ e ∈ st.reduces, (reduceEntryMask e).testBit (optTokenIdx none) = false := by
            intro e he
            have hne : e.2.1 ≠ true := fun h => by
              have := List.find?_eq_none.1 hfind e he
              simp [h] at this
            exact Bool.eq_false_iff.2 fun hb => hne ((reduceEntryMask_spec e none).1 hb)
          have hsh_miss := foldl_setIfInBounds_miss st.shifts
            (st.reduces.foldl redStepFn (Array.replicate (actions.count + 1) Action.refuse))
            (fun x => x.1.ctorIdx) (fun x => Action.shift x.2) (optTokenIdx none)
            (fun x _ => by
              have := Token.ctorIdx_lt x.1
              have heof : Token.all.length = eofBit := rfl
              show x.1.ctorIdx ≠ eofBit
              omega)
          unfold actions.row
          dsimp only
          rw [hend, ite_eq_right Bool.false_ne_true, hred_fn, hsh_miss,
            red_fold_miss st.reduces _ none hall, Array.getElem?_replicate]
          simp [optTokenIdx_lt_row none]
      · rw [ite_eq_left rfl]
        exact row_accept_eq hend
    | some t =>
      dsimp only [State.action]
      cases hshf : st.shifts.find? (·.1 = t) with
      | some e =>
        obtain ⟨u, to⟩ := e
        have hmem : (u, to) ∈ st.shifts := List.mem_of_find?_eq_some hshf
        have hu : u = t := by simpa using List.find?_some hshf
        subst hu
        exact row_shift_eq hsok hmem
      | none =>
        have hno_sh : ∀ x ∈ st.shifts, x.1.ctorIdx ≠ optTokenIdx (some t) := by
          intro x hx heq
          have hxt : x.1 = t := Token.ctorIdx_inj heq
          have := List.find?_eq_none.1 hshf x hx
          simp [hxt] at this
        have hcont_eq : (fun x : Production × Bool × List Token => x.2.2.contains t) =
            (fun x : Production × Bool × List Token => decide (t ∈ x.2.2)) := by
          funext x; simp
        rw [hcont_eq]
        cases hredf : st.reduces.find? (fun x => decide (t ∈ x.2.2)) with
        | some e =>
          obtain ⟨p, atEnd, ts⟩ := e
          have hmem : (p, atEnd, ts) ∈ st.reduces := List.mem_of_find?_eq_some hredf
          have ht : t ∈ ts := by simpa using List.find?_some hredf
          have hbit : (reduceEntryMask (p, atEnd, ts)).testBit (optTokenIdx (some t)) = true :=
            (reduceEntryMask_spec (p, atEnd, ts) (some t)).2 ht
          have hpm : (prodRedMask p st.reduces).testBit (optTokenIdx (some t)) = true := by
            unfold prodRedMask
            rw [prodRedMask_spec]
            exact Or.inr ⟨(p, atEnd, ts), hmem, rfl, hbit⟩
          exact row_reduce_eq hsok hrok hpm
        | none =>
          have hall : ∀ e ∈ st.reduces, (reduceEntryMask e).testBit (optTokenIdx (some t)) = false := by
            intro e he
            have hnt : t ∉ e.2.2 := by
              have := List.find?_eq_none.1 hredf e he
              simpa using this
            exact Bool.eq_false_iff.2 fun hb => hnt ((reduceEntryMask_spec e (some t)).1 hb)
          have hsh_miss := foldl_setIfInBounds_miss st.shifts
            (st.reduces.foldl redStepFn (Array.replicate (actions.count + 1) Action.refuse))
            (fun x => x.1.ctorIdx) (fun x => Action.shift x.2) (optTokenIdx (some t)) hno_sh
          have hne_end : actions.count ≠ optTokenIdx (some t) := by
            rw [actions_count_eq]
            have := Token.ctorIdx_lt t
            show eofBit ≠ t.ctorIdx
            have heof : Token.all.length = eofBit := rfl
            omega
          unfold actions.row
          dsimp only
          rw [hred_fn]
          cases st.isEnd
          · rw [ite_eq_right Bool.false_ne_true, hsh_miss,
              red_fold_miss st.reduces _ (some t) hall, Array.getElem?_replicate]
            simp [optTokenIdx_lt_row (some t)]
          · rw [ite_eq_left rfl, Array.getElem?_setIfInBounds, ite_eq_right hne_end,
              hsh_miss, red_fold_miss st.reduces _ (some t) hall, Array.getElem?_replicate]
            simp [optTokenIdx_lt_row (some t)]

private theorem afterOf_eq_fastAfter (s : Nat) (nt : Nonterminal) :
    afterOf s nt = fastAfter s nt := by
  unfold afterOf afters fastAfter
  rw [getStateFast_eq]
  cases hs : Gen.states[s]? <;> simp [List.getElem?_toArray, List.getElem?_map, hs]

private theorem isValid_eq_fastIsValid (s : Nat) (t : Token) :
    isValid s t = fastIsValid s t := by
  unfold isValid fastIsValid
  rw [actionOf_eq_fastAction]
  rfl

/-- Fast kernel lemma for `nextToken` without unfolding the `10^12` fuel of `goesOnWith`:
if `t` is valid, goes on in `f ≤ 10^12` steps, and wins `longestToken` among all valid tokens
in `all` (strictly beating any earlier token and tying or beating any later token), then
`nextToken` returns `some (t, n)`. -/
private theorem nextToken_eq_of_valid {profile : Profile}
    {stack : Stack Token Nonterminal Production} {all : List Token} {chars : List Char}
    {t : Token} {n f : Nat}
    (hevery : profile.takesEveryToken = false)
    (hmatch : t.pattern.longest chars = some n)
    (hgoes : goesOn fastAction fastAfter grammar t f [] stack = true)
    (hf : f ≤ 1000000000000)
    (pre post : List Token)
    (hvalid : all.filter (fastIsValid (top stack)) = pre ++ t :: post)
    (hpre : ∀ u ∈ pre, ∀ m, u.pattern.longest chars = some m → m < n)
    (hpost : ∀ u ∈ post, ∀ m, u.pattern.longest chars = some m → m ≤ n) :
    nextToken profile stack all chars = some (t, n) := by
  have hact_fun : actionOf = fastAction := funext fun s => funext fun la => actionOf_eq_fastAction s la
  have hafter_fun : afterOf = fastAfter := funext fun s => funext fun nt => afterOf_eq_fastAfter s nt
  have hval_fun : isValid (top stack) = fastIsValid (top stack) :=
    funext fun u => isValid_eq_fastIsValid (top stack) u
  have hg : goesOnWith stack t = true := by
    unfold goesOnWith
    rw [hact_fun, hafter_fun]
    have := goesOn_fuel_mono (extra := 1000000000000 - f) hgoes
    rwa [Nat.add_sub_cancel' hf] at this
  have hfilt : (all.filter (isValid (top stack))).filter (goesOnWith stack) =
      pre.filter (goesOnWith stack) ++ t :: post.filter (goesOnWith stack) := by
    rw [hval_fun, hvalid, List.filter_append, List.filter_cons, hg, ite_eq_left rfl]
  have hlong := longestToken_eq_some hmatch
    (pre.filter (goesOnWith stack)) (post.filter (goesOnWith stack)) hfilt
    (fun u hu => hpre u (List.mem_filter.1 hu).1)
    (fun u hu => hpost u (List.mem_filter.1 hu).1)
  unfold nextToken
  rw [hevery, ite_eq_right Bool.false_ne_true, hlong]
  rfl

private theorem removeComments_no_slash (profile : Profile) (text : List Char) (h : '/' ∉ text) :
    removeComments profile text = .ok text := by
  have go : ∀ (n : Nat) (passed : Bool) (done rest : List Char),
      rest.length ≤ n → '/' ∉ rest → withoutComments profile passed done rest = .ok (done.reverse ++ rest) := by
    intro n
    induction n with
    | zero =>
      intro passed done rest hlen _
      cases rest with
      | nil => simp [withoutComments]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro passed done rest hlen hn
      cases rest with
      | nil => simp [withoutComments]
      | cons c r =>
        have hne : c ≠ '/' := fun he => hn (he ▸ .head _)
        have hrest : '/' ∉ r := fun hm => hn (.tail _ hm)
        have hlen' : r.length ≤ n := by simp at hlen; omega
        rw [withoutComments]
        · rw [ih passed (c :: done) r hlen' hrest]
          simp [List.reverse_cons]
        · intro _ hc _; exact hne hc
        · intro _ hc _; exact hne hc
  simpa [removeComments] using go text.length false [] text (Nat.le_refl _) h

private theorem templateLists_no_lt (profile : Profile) (text : List Char) (h : '<' ∉ text) :
    templateLists profile text = [] := by
  have go : ∀ (n : Nat) (d : Discovery) (place : Nat) (rest : List Char),
      rest.length ≤ n → d.pending = [] → d.found = [] → '<' ∉ rest →
      d.go profile place rest = [] := by
    intro n
    induction n with
    | zero =>
      intro d place rest hlen _ hfound _
      cases rest with
      | nil => simp [Discovery.go, hfound]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro d place rest hlen hpend hfound hlt
      cases rest with
      | nil => simp [Discovery.go, hfound]
      | cons c rest =>
        rw [Discovery.go]
        have hlen' : (rest.drop (d.step profile place c rest).2).length ≤ n := by
          simp only [List.length_cons] at hlen; simp only [List.length_drop]; omega
        have hlt' : '<' ∉ rest.drop (d.step profile place c rest).2 := fun hm =>
          hlt (.tail _ (List.mem_of_mem_drop hm))
        have hstep : (d.step profile place c rest).1.pending = [] ∧
            (d.step profile place c rest).1.found = [] := by
          unfold Discovery.step
          split
          · exact ⟨hpend, hfound⟩
          · split
            · exact ⟨hpend, hfound⟩
            · split
              · dsimp only
                split
                · exact ⟨hpend, hfound⟩
                · split
                  · exact ⟨hpend, hfound⟩
                  · exact ⟨hpend, hfound⟩
                  · rename_i heq
                    exfalso
                    exact hlt (.tail _ (List.mem_of_mem_drop (heq ▸ List.mem_cons_self)))
                  · exact ⟨hpend, hfound⟩
              · split <;> simp [hpend, hfound, Discovery.pop, Discovery.clear]
        exact ih _ _ _ hlen' hstep.1 hstep.2 hlt'
  exact go text.length {} 0 text (Nat.le_refl _) rfl rfl h

/-- The syntax tree for `fn f() { let size = 1; }`. -/
private def contextualKeywordTree : SyntaxTree :=
  .node .translation_unit
    [.node .abbreviation_1_1 [],
     .node .abbreviation_2_2
       [.node .abbreviation_2_1 [],
        .node .abbreviation_31_1
          [.node .global_decl_5
            [.node .function_decl
              [.node .abbreviation_8_1 [],
               .node .function_header
                 [.token .fn "fn" 0,
                  .node .ident [.node .ident_pattern_token [.token .ident_pattern_token "f" 3]],
                  .token .paren_left "(" 4,
                  .node .abbreviation_27_1 [],
                  .token .paren_right ")" 5,
                  .node .abbreviation_28_1 []],
               .node .compound_statement
                 [.node .abbreviation_8_1 [],
                  .token .brace_left "{" 7,
                  .node .abbreviation_15_2
                    [.node .abbreviation_15_1 [],
                     .node .statement_9
                       [.node .variable_or_value_statement_3
                         [.token .let "let" 9,
                          .node .optionally_typed_ident
                            [.node .ident [.node .ident_pattern_token [.token .ident_pattern_token "size" 13]],
                             .node .abbreviation_10_1 []],
                          .token .equal "=" 18,
                          .node .expression_1
                            [.node .relational_expression_1
                              [.node .shift_expression_1
                                [.node .additive_expression_1
                                  [.node .multiplicative_expression_1
                                    [.node .unary_expression_1
                                      [.node .singular_expression
                                        [.node .primary_expression_3
                                          [.node .literal_1
                                            [.node .int_literal_1
                                              [.node .decimal_int_literal_2
                                                [.token .decimal_int_literal_2 "1" 20]]]],
                                         .node .abbreviation_14_1 []]]]]]]]],
                        .token .semicolon ";" 21]],
                  .token .brace_right "}" 23]]]]]]

private def checkDerives : SyntaxTree → Nonterminal → Bool
  | .node p parts, n => p.left == n && checkDerivesAll p.right parts
  | .token _ _ _, _ => false
where
  checkDerivesAll : List (Symbol Token Nonterminal) → List SyntaxTree → Bool
    | [], [] => true
    | .token t :: syms, .token t' _ _ :: ts => t == t' && checkDerivesAll syms ts
    | .list n :: syms, tr :: ts => checkDerives tr n && checkDerivesAll syms ts
    | _, _ => false

private theorem checkDerives_sound {tr : SyntaxTree} {n : Nonterminal}
    (h : checkDerives tr n = true) : Derives grammar (.list n) tr := by
  have go : ∀ k, (∀ t m, nodeCount t ≤ k → checkDerives t m = true → Derives grammar (.list m) t) ∧
      (∀ syms ts, nodeCountAll ts ≤ k → checkDerives.checkDerivesAll syms ts = true →
        DerivesAll grammar syms ts) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t m hle hc => ?_, fun syms ts hle hc => ?_⟩
      · cases t with
        | token _ _ _ => simp [checkDerives] at hc
        | node _ _ => simp [nodeCount] at hle
      · induction syms generalizing ts with
        | nil =>
          cases ts with
          | nil => exact .nil
          | cons _ _ => simp [checkDerives.checkDerivesAll] at hc
        | cons s syms ih =>
          cases ts with
          | nil => cases s <;> simp [checkDerives.checkDerivesAll] at hc
          | cons t ts =>
            cases s with
            | token tok =>
              cases t with
              | node _ _ => simp [checkDerives.checkDerivesAll] at hc
              | token tok' text place =>
                simp only [checkDerives.checkDerivesAll, Bool.and_eq_true, beq_iff_eq] at hc
                rcases hc with ⟨rfl, hc'⟩
                simp only [nodeCountAll, nodeCount, Nat.zero_add] at hle
                exact .cons (.token tok text place) (ih ts hle hc')
            | list m =>
              cases t with
              | token _ _ _ => simp [checkDerives.checkDerivesAll, checkDerives] at hc
              | node _ _ => simp [nodeCountAll, nodeCount] at hle
    | succ k ih =>
      have single : ∀ t m, nodeCount t ≤ k + 1 → checkDerives t m = true → Derives grammar (.list m) t := by
        intro t m hle hc
        cases t with
        | token _ _ _ => simp [checkDerives] at hc
        | node p parts =>
          simp only [nodeCount] at hle
          simp only [checkDerives, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨rfl, hc'⟩
          exact .node p parts (ih.2 p.right parts (by omega) hc')
      refine ⟨single, fun syms ts hle hc => ?_⟩
      induction syms generalizing ts with
      | nil =>
        cases ts with
        | nil => exact .nil
        | cons _ _ => simp [checkDerives.checkDerivesAll] at hc
      | cons s syms ihs =>
        cases ts with
        | nil => cases s <;> simp [checkDerives.checkDerivesAll] at hc
        | cons t ts =>
          simp only [nodeCountAll] at hle
          cases s with
          | token tok =>
            cases t with
            | node _ _ => simp [checkDerives.checkDerivesAll] at hc
            | token tok' text place =>
              simp only [checkDerives.checkDerivesAll, Bool.and_eq_true, beq_iff_eq] at hc
              rcases hc with ⟨rfl, hc'⟩
              exact .cons (.token tok text place) (ihs ts (by omega) hc')
          | list m =>
            simp only [checkDerives.checkDerivesAll, Bool.and_eq_true] at hc
            exact .cons (single t m (by omega) hc.1) (ihs ts (by omega) hc.2)
  exact (go (nodeCount tr)).1 tr n (Nat.le_refl _) h

/-- Behind `@` (state 100), `size` lexes as `.size` rather than `.ident_pattern_token`, showing
why `Lexes` must be indexed by the actual parser stack rather than quantifying over all stacks. -/
theorem size_after_at_is_keyword :
    actionOf 100 (some .size) = .shift 186 ∧
    nextToken .standard [(100, .token .attr, .token .attr "@" 0)]
      (tokensFrom 's') "size = 1; }".toList = some (.size, 4) := by
  refine ⟨by rw [actionOf_eq_fastAction]; rfl, ?_⟩
  exact nextToken_eq_of_valid rfl rfl (f := 1) rfl (by omega) [] [.subgroup_size, .ident_pattern_token] rfl
    nofun fun u hu m hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · cases hm
      · change some 4 = some m at hm; cases hm; omega

/-- Concrete example showing that `fn f() { let size = 1; }` (using the contextual keyword `size`
as a variable name) satisfies every hypothesis of `Shaders.Wgsl.parse_complete` and is accepted
by `Shaders.Wgsl.parse`. -/
theorem parse_complete_contextual_keyword :
    parse "fn f() { let size = 1; }" .standard = .ok contextualKeywordTree := by
  have hnoNull : "fn f() { let size = 1; }".toList.findIdx? (· = '\u0000') = none := rfl
  have hcomm : removeComments .standard "fn f() { let size = 1; }".toList =
      .ok "fn f() { let size = 1; }".toList :=
    removeComments_no_slash .standard _ (by decide)
  have hmarks : marksOf .standard "fn f() { let size = 1; }".toList = [] := by
    unfold marksOf
    rw [templateLists_no_lt .standard "fn f() { let size = 1; }".toList (by decide)]
    simp
  have hder : Derives grammar (.list .translation_unit) contextualKeywordTree :=
    checkDerives_sound rfl
  have hunder : underscored .standard contextualKeywordTree = none := by
    unfold contextualKeywordTree
    simp [underscored, underscoredIn, Tree.leavesOfAll, Tree.leaves, show Profile.standard.takesWordsForNames = false from rfl]
  have hact_sh : ∀ {s : Nat} {t : Token} {to : Nat},
      fastAction s (some t) = .shift to → actionOf s (some t) = .shift to := fun h => by
    rwa [actionOf_eq_fastAction]
  have hact_rd : ∀ {s : Nat} {t : Token} {p : Production},
      fastAction s (some t) = .reduce p → actionOf s (some t) = .reduce p := fun h => by
    rwa [actionOf_eq_fastAction]
  have hgo_nt : ∀ {s : Nat} {nt : Nonterminal} {to : Nat},
      fastAfter s nt = some to → afterOf s nt = some to := fun h => by
    rwa [afterOf_eq_fastAfter]
  have hlex : Lexes .standard [] 0 "fn f() { let size = 1; }".toList [] contextualKeywordTree.leaves := by
    show Lexes .standard [] 0 "fn f() { let size = 1; }".toList []
      [(.fn, "fn", 0), (.ident_pattern_token, "f", 3), (.paren_left, "(", 4),
       (.paren_right, ")", 5), (.brace_left, "{", 7), (.let, "let", 9),
       (.ident_pattern_token, "size", 13), (.equal, "=", 18),
       (.decimal_int_literal_2, "1", 20), (.semicolon, ";", 21), (.brace_right, "}", 23)]
    -- Token 1: "fn" at state 0
    refine .token [] _ 0 [] 'f' "n f() { let size = 1; }".toList " f() { let size = 1; }".toList []
      .fn "fn" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 4) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
            (.shift (hact_sh rfl))))) ?_
    -- Token 2: "f" at state 99
    refine .token _ _ 2 [' '] 'f' "() { let size = 1; }".toList "() { let size = 1; }".toList []
      .ident_pattern_token "f" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro _; decide)
      (nextToken_eq_of_valid rfl rfl (f := 1) rfl (by omega) [] [] rfl nofun nofun)
      (.shift (hact_sh rfl)) ?_
    -- Token 3: "(" at state 11
    refine .token _ _ 4 [] '(' ") { let size = 1; }".toList ") { let size = 1; }".toList []
      .paren_left "(" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 3) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.shift (hact_sh rfl)))) ?_
    -- Token 4: ")" at state 247
    refine .token _ _ 5 [] ')' " { let size = 1; }".toList " { let size = 1; }".toList []
      .paren_right ")" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 2) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.shift (hact_sh rfl))) ?_
    -- Token 5: "{" at state 309
    refine .token _ _ 6 [' '] '{' " let size = 1; }".toList " let size = 1; }".toList []
      .brace_left "{" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 4) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
            (.shift (hact_sh rfl))))) ?_
    -- Token 6: "let" at state 263
    refine .token _ _ 8 [' '] 'l' "et size = 1; }".toList " size = 1; }".toList []
      .let "let" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 2) rfl (by omega) [] [.loop, .ident_pattern_token] rfl
        nofun fun u hu m hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · cases hm
          · change some 3 = some m at hm; cases hm; decide)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.shift (hact_sh rfl))) ?_
    -- Token 7: contextual keyword "size" at state 326 (after `let`!)
    refine .token _ _ 12 [' '] 's' "ize = 1; }".toList " = 1; }".toList []
      .ident_pattern_token "size" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro _; decide)
      (nextToken_eq_of_valid rfl rfl (f := 1) rfl (by omega) [] [] rfl nofun nofun)
      (.shift (hact_sh rfl)) ?_
    -- Token 8: "=" at state 11
    refine .token _ _ 17 [' '] '=' " 1; }".toList " 1; }".toList []
      .equal "=" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 5) rfl (by omega) [] [.equal_equal] rfl
        nofun (by intro u hu m hm; simp at hu; subst hu; cases hm))
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
            (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
              (.shift (hact_sh rfl)))))) ?_
    -- Token 9: "1" at state 436
    refine .token _ _ 19 [' '] '1' "; }".toList "; }".toList []
      .decimal_int_literal_2 "1" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 1) rfl (by omega) []
        [.decimal_float_literal_2, .decimal_float_literal_3, .decimal_float_literal_4, .decimal_float_literal_5] rfl
        nofun (by intro u hu m hm; simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> cases hm))
      (.shift (hact_sh rfl)) ?_
    -- Token 10: ";" at state 50
    refine .token _ _ 21 [] ';' " }".toList " }".toList []
      .semicolon ";" _ rfl rfl (Or.inl rfl) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 14) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
            (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
              (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                  (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                    (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                            (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                              (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                                (.shift (hact_sh rfl))))))))))))))) ?_
    -- Token 11: "}" at state 399
    refine .token _ _ 22 [' '] '}' "".toList "".toList []
      .brace_right "}" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 3) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.shift (hact_sh rfl)))) ?_
    exact .done _ 24 [] [] rfl
  rw [← hmarks] at hlex
  exact parse_complete hnoNull hcomm hder hlex hunder

end Shaders.Wgsl
