import Unicode.Segmentation.Lines

/-!
# What holds of every list of rules (UAX #14 §6)

A text of `n` characters has `n + 1` places, and each has a decision. Two lists that say the same at every place say the same of every text. And no tailoring changes what the rules of §6.1 say.
-/

namespace Unicode.Segmentation

namespace Rules

variable (rules : Rules)

theorem length_seenAfter (letter : Traits) (done : List Seen) (last : Option Traits) (text : List (Traits × Bool)) : (rules.seenAfter letter done last text).length = done.length + text.length := by
  induction text generalizing done last with
  | nil => simp [seenAfter]
  | cons c text ih => simp [seenAfter, ih, Nat.add_assoc, Nat.add_comm 1]

theorem length_decisionsFrom (done : List (Option Decision)) (before after : List Seen) : (rules.decisionsFrom done before after).length = done.length + after.length + 1 := by
  induction after generalizing done before with
  | nil => simp [decisionsFrom]
  | cons c after ih => simp [decisionsFrom, ih, Nat.add_assoc, Nat.add_comm 1]

/-- spec 061 FR4: a text of `n` characters has a decision for each of its `n + 1` places. [UAX #14: 6.1/prose-5/1, 2] -/
theorem length_decisions (letter : Traits) (text : List (Traits × Bool)) : (rules.decisions letter text).length = text.length + 1 := by
  simp [decisions, length_decisionsFrom, length_seenAfter]

/-- Whether two lists of rules say the same: what they take a character for that stands alone or is not seen, and what decides at a place, whatever stands around it. -/
def AreEquivalent (one other : Rules) : Prop := (∀ letter last own, one.later letter last own = other.later letter last own) ∧ ∀ before after, one.decision before after = other.decision before after

theorem seenAfter_congr {one other : Rules} (h : AreEquivalent one other) (letter : Traits) (done : List Seen) (last : Option Traits) (text : List (Traits × Bool)) :
    one.seenAfter letter done last text = other.seenAfter letter done last text := by
  induction text generalizing done last with
  | nil => rfl
  | cons c text ih => simp only [seenAfter, h.1, ih]

theorem decisionsFrom_congr {one other : Rules} (h : AreEquivalent one other) (done : List (Option Decision)) (before after : List Seen) :
    one.decisionsFrom done before after = other.decisionsFrom done before after := by
  induction after generalizing done before with
  | nil => simp only [decisionsFrom, h.2]
  | cons c after ih => simp only [decisionsFrom, h.2, ih]

/-- spec 061 FR4: two lists of rules that are equivalent have the same effect on every text. [UAX #14: 6/requirement-2/3, 4] -/
theorem decisions_congr {one other : Rules} (h : AreEquivalent one other) (letter : Traits) (text : List (Traits × Bool)) : one.decisions letter text = other.decisions letter text := by
  simp only [decisions, seenAfter_congr h, decisionsFrom_congr h]


section
variable {α β : Type} {see : α → Option Traits} {see' : β → Option Traits} {f : α → β}

private theorem next_map (h : ∀ c, see' (f c) = see c) (text : List α) : next? see' (text.map f) = (next? see text).map fun (own, rest) => (own, rest.map f) := by
  induction text with
  | nil => rfl
  | cons c text ih =>
    simp only [List.map_cons, next?, h]
    cases see c with
    | none => exact ih
    | some own => rfl

private theorem afterMany_map (h : ∀ c, see' (f c) = see c) (s : Chars) {isRight : List α → Bool} {isRight' : List β → Bool} (hr : ∀ text, isRight' (text.map f) = isRight text) (text : List α) :
    afterMany see' s isRight' (text.map f) = afterMany see s isRight text := by
  induction text with
  | nil => exact hr []
  | cons c text ih =>
    have hc := hr (c :: text)
    simp only [List.map_cons] at hc ⊢
    simp only [afterMany, h]
    cases see c with
    | none => exact ih
    | some own => simp only [hc, ih]

private theorem afterPairs_map (h : ∀ c, see' (f c) = see c) (s : Chars) {isRight : List α → Bool} {isRight' : List β → Bool} (hr : ∀ text, isRight' (text.map f) = isRight text) (isOdd : Bool) (text : List α) :
    afterPairs see' s isRight' isOdd (text.map f) = afterPairs see s isRight isOdd text := by
  induction text generalizing isOdd with
  | nil =>
    have hn := hr []
    simp only [List.map_nil] at hn ⊢
    simp only [afterPairs, hn]
  | cons c text ih =>
    have hc := hr (c :: text)
    simp only [List.map_cons] at hc ⊢
    simp only [afterPairs, h]
    cases see c with
    | none => exact ih isOdd
    | some own => simp only [hc, ih]

/-- What a rule finds in a text is what it finds in another one that it sees in the same way. -/
theorem begins_map (h : ∀ c, see' (f c) = see c) (parts : List Part) (text : List α) : begins see' parts (text.map f) = begins see parts text := by
  induction parts generalizing text with
  | nil => simp [begins]
  | cons part parts ih =>
    have hn := ih []
    simp only [List.map_nil] at hn
    cases part with
    | one s =>
      simp only [begins, next_map h]
      cases next? see text with
      | none => rfl
      | some own => simp only [Option.map_some, ih]
    | atEnd =>
      simp only [begins, next_map h]
      cases next? see text with
      | none => simp only [Option.map_none, hn]
      | some own => rfl
    | oneOrEnd s =>
      simp only [begins, next_map h]
      cases next? see text with
      | none => simp only [Option.map_none, hn]
      | some own => simp only [Option.map_some, ih]
    | many s => simpa only [begins] using afterMany_map h s ih text
    | pairs s => simpa only [begins] using afterPairs_map h s ih false text

end

/-- What the rules of §6.1 say of a place, if one of them decides there. -/
def fixedDecision (before after : List (Traits × Option Traits)) : Option Decision :=
  let of (rule : Rule) : Decision := ⟨rule.name, rule.says⟩
  match rules.first.find? (·.holds (some ∘ Prod.fst) before after), after with
  | some rule, _ => some (of rule)
  | none, (_, none) :: _ => some ⟨rules.ignore.name, .no⟩
  | none, _ => (rules.second.find? (·.holds Prod.snd before after)).map of

/-- spec 061 FR4: where a rule of §6.1 decides, no other rules for §6.2 change that, whichever characters these see. `Tailoring` has nothing else. [UAX #14: 6.1/requirement-1] -/
theorem decision_of_fixed {before after : List Seen} {own : Decision} (others : List Rule) (h : rules.fixedDecision (before.map fun c => (c.own, c.second)) (after.map fun c => (c.own, c.second)) = some own) :
    ({ rules with others } : Rules).decision before after = some own := by
  have first (rule : Rule) : rule.holds (some ∘ Prod.fst) (before.map fun c => (c.own, c.second)) (after.map fun c => (c.own, c.second)) = rule.holds (some ∘ Seen.own) before after := by
    simp only [Rule.holds, begins_map (see := some ∘ Seen.own) (see' := some ∘ Prod.fst) (f := fun c : Seen => (c.own, c.second)) (fun _ => rfl)]
  have second (rule : Rule) : rule.holds Prod.snd (before.map fun c => (c.own, c.second)) (after.map fun c => (c.own, c.second)) = rule.holds Seen.second before after := by
    simp only [Rule.holds, begins_map (see := Seen.second) (see' := Prod.snd) (f := fun c : Seen => (c.own, c.second)) (fun _ => rfl)]
  simp only [fixedDecision, first, second] at h
  unfold decision
  simp only
  cases hf : rules.first.find? fun rule => rule.holds (some ∘ Seen.own) before after with
  | some rule => rw [hf] at h; exact h
  | none =>
    rw [hf] at h
    have decided {text : List Seen} (hs : (rules.second.find? fun rule => rule.holds Seen.second before text).map (fun rule => (⟨rule.name, rule.says⟩ : Decision)) = some own) :
        ∃ rule, rules.second.find? (fun rule => rule.holds Seen.second before text) = some rule ∧ (⟨rule.name, rule.says⟩ : Decision) = own := Option.map_eq_some_iff.1 hs
    cases after with
    | nil => obtain ⟨rule, hs, rfl⟩ := decided h; simp only [hs]
    | cons c after =>
      obtain ⟨c, later, sees⟩ := c
      cases later with
      | none => exact h
      | some later => obtain ⟨rule, hs, rfl⟩ := decided h; simp only [hs]

end Rules

end Unicode.Segmentation
