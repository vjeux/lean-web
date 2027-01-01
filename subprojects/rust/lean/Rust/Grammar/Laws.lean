import Rust.Grammar.Run

/-!
# What a run keeps (spec 073 FR20)

A run takes what it matches from the start of the input and leaves the rest: what its trees were made from, with what is left behind it, is the input. So nothing of a file gets lost between its
characters and its tokens, and nothing between these and its syntax.
-/

namespace Rust.Grammar

section
variable {N α : Type}

/-- That what was matched and what is left are the input. -/
def Match.Keeps (input : List α) : Match N α → Prop
  | .ok trees rest => leaves trees ++ rest = input
  | _ => True

/-- That the signs that are found are the start of the input. -/
def Reads.Keeps (reads : Reads α) : Prop :=
  (∀ signs input items rest, reads.signs signs input = some (items, rest) → items ++ rest = input) ∧
  ∀ first last input items rest, reads.number first last input = some (items, rest) → items ++ rest = input

theorem leaves_append (one other : List (Tree N α)) : leaves (one ++ other) = leaves one ++ leaves other := by
  induction one with
  | nil => simp [leaves]
  | cons tree rest ih => simp [leaves, ih]

theorem leaves_map_leaf (items : List α) : leaves (items.map (.leaf : α → Tree N α)) = items := by
  induction items with
  | nil => simp [leaves]
  | cons item rest ih => simp [leaves, Tree.leaves, ih]

theorem leaves_reverse_reverseAux (trees done : List (Tree N α)) :
    leaves (trees.reverseAux done).reverse = leaves done.reverse ++ leaves trees := by
  simp [List.reverseAux_eq, leaves_append]

theorem repeated_keeps {one : List α → Match N α} (h : ∀ input, (one input).Keeps input) (most : Option Nat) (whole : List α) :
    ∀ (bound count : Nat) (done : List (Tree N α)) (input : List α),
      leaves done.reverse ++ input = whole → (repeated one most bound count done input).1.Keeps whole
  | 0, _, _, _, _ => by simp [repeated, Match.Keeps]
  | bound + 1, count, done, input, hw => by
    unfold repeated
    split
    · simpa [Match.Keeps] using hw
    · have h1 := h input
      split
      · simpa [Match.Keeps] using hw
      · simpa [Match.Keeps] using hw
      · rename_i trees rest _ he
        rw [he] at h1
        refine repeated_keeps h most whole bound (count + 1) _ rest ?_
        rw [leaves_reverse_reverseAux, List.append_assoc]
        simp only [Match.Keeps] at h1
        rw [h1, hw]
      · simp [Match.Keeps]
      · simp [Match.Keeps]

theorem atLeast_keeps {least : Nat} {found : Match N α × Nat} {input : List α} (h : found.1.Keeps input) :
    (atLeast least found).Keeps input := by
  obtain ⟨m, count⟩ := found
  cases m <;> simp only [atLeast]
  · split
    · exact h
    · simp [Match.Keeps]
  all_goals simp [Match.Keeps]

theorem behind_keeps {trees : List (Tree N α)} {rest input : List α} (h : (Match.ok trees rest : Match N α).Keeps input) {next : Match N α} (hn : next.Keeps rest) :
    (next.behind trees).Keeps input := by
  cases next with
  | ok more rest' =>
    simp only [Match.Keeps, Match.behind] at h hn ⊢
    rw [leaves_append, List.append_assoc, hn, h]
  | _ => simp [Match.Keeps, Match.behind]

variable {reads : Reads α} {bound : Nat} {call : N → List (String × Nat) → List α → Match N α}

mutual
theorem run_keeps (hr : reads.Keeps) (hc : ∀ n counts input, (call n counts input).Keeps input) :
    ∀ (e : Expr N) (counts : List (String × Nat)) (input : List α), (run reads bound call e counts input).Keeps input
  | .name n, counts, input => by simpa [run] using hc n counts input
  | .text signs, _, input => by
    unfold run
    split
    · rename_i items rest he
      simpa [Match.Keeps, leaves_map_leaf] using hr.1 _ _ _ _ he
    · simp [Match.Keeps]
  | .range first last, _, input => by
    unfold run
    split
    · split <;> simp [Match.Keeps, leaves, Tree.leaves]
    · simp [Match.Keeps]
  | .number first last, _, input => by
    unfold run
    split
    · rename_i items rest he
      simpa [Match.Keeps, leaves_map_leaf] using hr.2 _ _ _ _ _ he
    · simp [Match.Keeps]
  | .property p, _, input => by
    unfold run
    split
    · split <;> simp [Match.Keeps, leaves, Tree.leaves]
    · simp [Match.Keeps]
  | .except what, counts, input => by
    unfold run
    split <;> simp [Match.Keeps, leaves, Tree.leaves]
  | .seq parts, counts, input => by simpa [run] using runAll_keeps hr hc parts counts input
  | .choice ways, counts, input => by simpa [run] using runFirst_keeps hr hc ways counts input
  | .times what least most, counts, input => by
    unfold run
    exact atLeast_keeps (repeated_keeps (run_keeps hr hc what counts) most input bound 0 [] input (by simp [leaves]))
  | .counted _ what least most, counts, input => by
    unfold run
    exact atLeast_keeps (repeated_keeps (run_keeps hr hc what counts) most input bound 0 [] input (by simp [leaves]))
  | .again number what, counts, input => by
    unfold run
    split
    · exact atLeast_keeps (repeated_keeps (run_keeps hr hc what counts) _ input bound 0 [] input (by simp [leaves]))
    · simp [Match.Keeps]
  | .isNext what, counts, input => by
    unfold run
    split
    · simp [Match.Keeps, leaves]
    · rename_i other h
      cases hw : run reads bound call what counts input <;> simp_all [Match.Keeps]
  | .notNext what, counts, input => by
    unfold run
    split
    · simp [Match.Keeps]
    · simp [Match.Keeps, leaves]
    · rename_i h1 h2
      cases hw : run reads bound call what counts input <;> simp_all [Match.Keeps]
  | .cut, _, input => by simp [run, Match.Keeps, leaves]
  | .such what that these, counts, input => by
    have h := run_keeps hr hc what counts input
    unfold run
    split
    · rename_i trees rest he
      rw [he] at h
      simp only
      split <;> split <;> first | exact h | simp [Match.Keeps]
    · rename_i other h1
      cases hw : run reads bound call what counts input <;> simp_all [Match.Keeps]

theorem runAll_keeps (hr : reads.Keeps) (hc : ∀ n counts input, (call n counts input).Keeps input) :
    ∀ (parts : List (Expr N)) (counts : List (String × Nat)) (input : List α), (runAll reads bound call parts counts input).Keeps input
  | [], _, input => by simp [runAll, Match.Keeps, leaves]
  | part :: parts, counts, input => by
    have hp := runAll_keeps hr hc parts
    have hone := run_keeps hr hc part counts input
    cases part with
    | cut =>
      have h := hp counts input
      unfold runAll
      split
      · simp [Match.Keeps]
      · exact h
    | counted number what least most =>
      have h := repeated_keeps (run_keeps hr hc what counts) most input bound 0 [] input (by simp [leaves])
      unfold runAll
      revert h
      cases repeated (run reads bound call what counts) most bound 0 [] input with
      | mk m count =>
        intro h
        cases m with
        | ok trees rest =>
          simp only
          split
          · exact behind_keeps h (hp _ rest)
          · simp [Match.Keeps]
        | _ => simp [Match.Keeps]
    | _ =>
      unfold runAll
      revert hone
      split
      · rename_i he; rw [he]; intro h; exact behind_keeps h (hp counts _)
      · intro h; exact h

theorem runFirst_keeps (hr : reads.Keeps) (hc : ∀ n counts input, (call n counts input).Keeps input) :
    ∀ (ways : List (Expr N)) (counts : List (String × Nat)) (input : List α), (runFirst reads bound call ways counts input).Keeps input
  | [], _, input => by simp [runFirst, Match.Keeps]
  | way :: ways, counts, input => by
    have h := run_keeps hr hc way counts input
    have h2 := runFirst_keeps hr hc ways counts input
    unfold runFirst
    split
    · exact h2
    · exact h
end

/-- spec 073 FR20: what a production matches and what it leaves are the input, for every grammar. -/
theorem parse_keeps {reads : Reads α} (hr : reads.Keeps) (bound : Nat) (rule : N → Expr N) (may : N → List α → Bool) :
    ∀ (depth : Nat) (n : N) (counts : List (String × Nat)) (input : List α), (parse reads bound rule may depth n counts input).Keeps input
  | 0, _, _, _ => by simp [parse, Match.Keeps]
  | depth + 1, n, counts, input => by
    have h := run_keeps (bound := bound) hr (parse_keeps hr bound rule may depth) (rule n) counts input
    unfold parse
    split
    · simp [Match.Keeps]
    split
    · rename_i he
      rw [he] at h
      simpa [Match.Keeps, leaves, Tree.leaves] using h
    · simp [Match.Keeps]
    · rename_i hn _
      cases hw : run reads bound (parse reads bound rule may depth) (rule n) counts input <;> simp_all [Match.Keeps]

end
end Rust.Grammar
