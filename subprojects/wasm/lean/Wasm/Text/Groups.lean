import Wasm.Text.Types

/-!
# Parameters, results, fields and locals are read as the grammars have them

`(param i32 i64)` is an abbreviation of `(param i32) (param i64)`, and each of these groups is read by the same function, `groups` (spec 016 FR2). Here it is held against the four grammars with such an abbreviation, through what they have in
common.
-/

namespace Wasm.Text

variable {β : Type}

/-! ## Wholes -/

/-- One token that is no bracket, or one pair of brackets with what is in it. -/
def Whole (us : List String) : Prop := (∃ t, us = [t] ∧ t ≠ "(" ∧ t ≠ ")") ∨ ∃ inner, us = "(" :: (inner ++ [")"]) ∧ Balanced inner

theorem Whole.balanced {us : List String} (h : Whole us) : Balanced us := by
  rcases h with ⟨t, rfl, ht⟩ | ⟨inner, rfl, h⟩
  · exact balanced_word ht
  · exact balanced_group h

theorem Whole.some {us : List String} (h : Whole us) : us ≠ [] := by rcases h with ⟨t, rfl, _⟩ | ⟨inner, rfl, _⟩ <;> simp

/-- The bracket that closes is the first one behind something well nested. -/
theorem bracket_cut {a b x y : List String} (ha : Balanced a) (hb : Balanced b) (e : a ++ ")" :: x = b ++ ")" :: y) : a = b ∧ x = y := by
  have longer {a b c x y : List String} (ha : Balanced a) (hb : Balanced b) (e : b = a ++ c) (e' : ")" :: x = c ++ ")" :: y) : a = b ∧ x = y := by
    cases c with
    | nil => exact ⟨by simpa using e.symm, by simpa using e'⟩
    | cons d c =>
      obtain rfl : d = ")" := (List.cons.inj e').1.symm
      have := hb.2 (a ++ [")"]) ⟨c, by rw [e]; simp⟩
      have same := ha.1
      have one : [")"].count ")" = 1 := by decide
      have none_ : [")"].count "(" = 0 := by decide
      rw [List.count_append, List.count_append, one, none_] at this; omega
  rcases List.append_eq_append_iff.mp e with ⟨c, e₁, e₂⟩ | ⟨c, e₁, e₂⟩
  · exact longer ha hb e₁ e₂
  · obtain ⟨rfl, rfl⟩ := longer hb ha e₁ e₂; exact ⟨rfl, rfl⟩

theorem whole_cut {a b x y : List String} (ha : Whole a) (hb : Whole b) (e : a ++ x = b ++ y) : a = b ∧ x = y := by
  rcases ha with ⟨t, rfl, ht⟩ | ⟨i, rfl, hi⟩ <;> rcases hb with ⟨u, rfl, hu⟩ | ⟨j, rfl, hj⟩
  · obtain ⟨rfl, rfl⟩ : t = u ∧ x = y := by simpa using e
    exact ⟨rfl, rfl⟩
  · exact absurd (List.cons.inj e).1 ht.1
  · exact absurd (List.cons.inj e).1.symm hu.1
  · have e : i ++ ")" :: x = j ++ ")" :: y := by simpa using e
    obtain ⟨rfl, rfl⟩ := bracket_cut hi hj e; exact ⟨rfl, rfl⟩

/-- Words divide into wholes in one way. -/
theorem wholes_unique {a b : List (List String)} (ha : ∀ u ∈ a, Whole u) (hb : ∀ u ∈ b, Whole u) (e : a.flatten = b.flatten) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons u b => have := (hb u (by simp)).some; rw [List.flatten_nil, List.flatten_cons] at e; exact absurd (List.append_eq_nil_iff.mp e.symm).1 this
  | cons u a ih =>
    cases b with
    | nil => have := (ha u (by simp)).some; rw [List.flatten_nil, List.flatten_cons] at e; exact absurd (List.append_eq_nil_iff.mp e).1 this
    | cons v b =>
      obtain ⟨rfl, e'⟩ := whole_cut (ha u (by simp)) (hb v (by simp)) (by simpa using e)
      rw [ih (b := b) (fun w h => ha w (by simp [h])) (fun w h => hb w (by simp [h])) e']

theorem node_is_whole {n : Node} (ok : n.Ok) : Whole n.words := by
  cases n with
  | atom t => exact .inl ⟨_, rfl, ok.2⟩
  | list source ns => exact .inr ⟨_, rfl, balanced_all ns ok⟩

theorem words_flatten (ns : List Node) : wordsOf ns = (ns.map (·.words)).flatten := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [wordsOf, ih]

theorem ok_mem {ns : List Node} (ok : OkAll ns) : ∀ n ∈ ns, n.Ok := by
  induction ns with
  | nil => simp
  | cons m ns ih =>
    intro n h
    rcases List.mem_cons.mp h with rfl | h
    · exact ok.1
    · exact ih ok.2 n h

/-- Wholes that are the words of nodes are the words of each of them. -/
theorem wholes_nodes {ns : List Node} (ok : OkAll ns) {uss : List (List String)} (h : ∀ u ∈ uss, Whole u) (e : uss.flatten = wordsOf ns) : uss = ns.map (·.words) :=
  wholes_unique h (by intro u hu; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hu; exact node_is_whole (ok_mem ok n hn)) (by rw [e, words_flatten])

/-! ## What the grammars of groups have in common -/

/-- A group with a name and one thing, or one without a name and any number of things. -/
inductive Grouped (word : String) (G : List String → β → Prop) : List String → List (β × Option Name) → Prop where
  | nil : Grouped word G [] []
  | named {id : String} {nm : Name} {us rest : List String} {b : β} {vs : List (β × Option Name)} : Spec.Tid id.toList nm → G us b → Grouped word G rest vs → Grouped word G (["(", word, id] ++ us ++ [")"] ++ rest) ((b, some nm) :: vs)
  | plain {uss : List (List String)} {bs : List β} {rest : List String} {vs : List (β × Option Name)} : uss.length = bs.length → (∀ us b, (us, b) ∈ List.zip uss bs → G us b) → Grouped word G rest vs →
      Grouped word G (["(", word] ++ uss.flatten ++ [")"] ++ rest) (bs.map (·, none) ++ vs)

/-- An identifier, or nothing, as the grammars have it in front of a type. -/
theorem id_cases {id? : Option Name} {bs? : Option (List String)} (same : id?.isSome = bs?.isSome) (each : ∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) :
    id? = none ∧ bs?.getD [] = [] ∨ ∃ nm t, id? = some nm ∧ bs?.getD [] = [t] ∧ Spec.Tid t.toList nm := by
  cases id? with
  | none => cases bs? with | none => exact .inl ⟨rfl, rfl⟩ | some => cases same
  | some nm =>
    cases bs? with
    | none => cases same
    | some bs =>
      have g := each nm bs rfl
      cases g with
      | nothing g => obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> cases e
      | token _ g => exact .inr ⟨nm, _, rfl, rfl, g⟩

theorem id_lexeme {t : String} {nm : Name} (g : Spec.Tid t.toList nm) : Lexeme Spec.Tid [t] nm := by
  refine .token ?_ g
  rintro rfl
  obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> cases e

/-- Groups of one thing each, one behind the other. -/
theorem grouped_ones {word : String} {G : List String → β → Prop} {uss : List (List String)} {bs : List β} {rest : List String} {vs : List (β × Option Name)} (same : uss.length = bs.length)
    (each : ∀ us b, (us, b) ∈ List.zip uss bs → G us b) (one : ∀ {us b rest vs}, G us b → Grouped word G rest vs → Grouped word G (["(", word] ++ us ++ [")"] ++ rest) ((b, none) :: vs)) (h : Grouped word G rest vs) :
    Grouped word G ((uss.map fun us => ["(", word] ++ us ++ [")"]).flatten ++ rest) (bs.map (·, none) ++ vs) := by
  induction uss generalizing bs with
  | nil => cases bs with | nil => exact h | cons => cases same
  | cons us uss ih =>
    cases bs with
    | nil => cases same
    | cons b bs =>
      have := one (each us b (by simp)) (ih (by simpa using same) fun us' b' h => each us' b' (by simp [h]))
      simpa using this

end Wasm.Text
