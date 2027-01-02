import Wasm.Text.Lexing

/-!
# What stands between the tokens is white space of the grammar

"The only relevance of white space is to separate tokens. It is otherwise ignored" (`text/lexical.rst`). `Tokens` has white space by the words of the chapter, where a line comment goes on to the end of its line and an annotation is a bracketed sequence of
tokens. Here each of these is a phrase of the grammar for white space, too, `Spec.Tspace` (spec 016 FR2). The other direction does not hold, since by the grammar alone a line comment can end anywhere (`Wasm.Test.TwoMeanings.line_comments_end_anywhere`).
-/

namespace Wasm.Text

/-- A text by the grammar: tokens, with white space in front of each of them and behind the last one. -/
inductive Divided : List Char → List String → Prop where
  | nil {s : List Char} : Spec.Tspace s → Divided s []
  | cons {s t rest : List Char} {ts : List String} : Spec.Tspace s → Spec.Ttoken t → Divided rest ts → Divided (s ++ (t ++ rest)) (String.ofList t :: ts)

/-- What is in an annotation with `d` brackets open in it: items, and behind the end of each bracket others. -/
def Groups : Nat → List Char → Prop
  | 0, cs => ∃ items : List (List Char), (∀ i ∈ items, Spec.Tannotitem i) ∧ cs = items.flatten
  | d + 1, cs => ∃ (items : List (List Char)) (rest : List Char), (∀ i ∈ items, Spec.Tannotitem i) ∧ cs = items.flatten ++ ')' :: rest ∧ Groups d rest

theorem Groups.item {d : Nat} {i cs : List Char} (h : Spec.Tannotitem i) (g : Groups d cs) : Groups d (i ++ cs) := by
  have both {items : List (List Char)} (hs : ∀ i ∈ items, Spec.Tannotitem i) : ∀ j ∈ i :: items, Spec.Tannotitem j := fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ h) (hs j)
  cases d with
  | zero => obtain ⟨items, hs, rfl⟩ := g; exact ⟨i :: items, both hs, rfl⟩
  | succ d => obtain ⟨items, rest, hs, rfl, g⟩ := g; exact ⟨i :: items, rest, both hs, by simp, g⟩

theorem token_item {t : List Char} (h : Spec.Ttoken t) (open_ : t ≠ ['(']) (close : t ≠ [')']) : Spec.Tannotitem t := by
  cases h with
  | keyword g => exact .keyword g
  | uNplain g => exact .uNplain g
  | sNplain g => exact .sNplain g
  | fNplain g => exact .fNplain g
  | string g => exact .string g
  | id g => exact .id g
  | reserved g => exact .reserved g
  | _ => first | exact absurd rfl open_ | exact absurd rfl close

theorem space_one {s : List Char} (h : Spec.Tspace.or1 s) : Spec.Tspace s := by
  have := Spec.Tspace.mk (bss := [s]) (by simpa using h)
  simpa using this

theorem space_append {s t : List Char} (hs : Spec.Tspace s) (ht : Spec.Tspace t) : Spec.Tspace (s ++ t) := by
  cases hs with
  | @mk a ha => cases ht with
    | @mk b hb =>
      rw [← List.flatten_append]
      exact .mk fun bs h => (List.mem_append.mp h).elim (ha bs) (hb bs)

mutual
/-- What is passed over is one piece of the grammar's white space. -/
theorem blank_space {s rest : List Char} : Blank s rest → Spec.Tspace.or1 s
  | .space => .case_1
  | .format h => .case_2 h
  | .line h => .case_3 (.linecomment h.comment)
  | .block h => .case_3 (.blockcomment h)
  | .annotation (id := id) hid _ h bal => by
    obtain ⟨items, hs, rfl⟩ := tokens_groups h 0 (balanced_iff.mp bal)
    have := Spec.Tannot.mk hid hs
    exact .case_4 (by simpa using this)
theorem tokens_groups {inside : Bool} {behind cs : List Char} {ts : List String} : Tokens inside behind cs ts → ∀ d, Closing d ts → Groups d cs
  | .nil => fun d h => by obtain rfl := closing_nil.mp h; exact ⟨[], nofun, rfl⟩
  | .blank b h => fun d hd => (tokens_groups h d hd).item (.space (space_one (blank_space b)))
  | .token (t := t) (rest := rest) n h => fun d hd => by
    have token : Spec.Ttoken t := n.1.2.1
    by_cases o : t = ['(']
    · subst o
      obtain ⟨items, more, hs, rfl, g⟩ := tokens_groups h (d + 1) (closing_open.mp hd)
      have := g.item (.annotitem hs)
      simpa using this
    · by_cases c : t = [')']
      · subst c
        obtain ⟨e, rfl, he⟩ := closing_close.mp hd
        exact ⟨[], rest, nofun, rfl, tokens_groups h e he⟩
      · have ho : String.ofList t ≠ "(" := fun e => o (by have := congrArg String.toList e; simpa using this)
        have hc : String.ofList t ≠ ")" := fun e => c (by have := congrArg String.toList e; simpa using this)
        exact (tokens_groups h d ((closing_other ⟨ho, hc⟩).mp hd)).item (token_item token o c)
end

theorem tokens_divided {inside : Bool} {behind cs : List Char} {ts : List String} : Tokens inside behind cs ts → ∀ {s : List Char}, Spec.Tspace s → Divided (s ++ cs) ts
  | .nil, s, hs => by rw [List.append_nil]; exact .nil hs
  | .blank b h, s, hs => by rw [← List.append_assoc]; exact tokens_divided h (space_append hs (space_one (blank_space b)))
  | .token n h, s, hs => .cons hs n.1.2.1 (by simpa using tokens_divided h (s := []) (.mk (bss := []) nofun))

/-- Every sequence of Lean's characters is a source: they are the Unicode scalar values. -/
theorem source_chars (cs : List Char) : Spec.Tsource cs := by
  have := Spec.Tsource.mk (bss := cs.map fun c => [c]) (chars := cs) (by simp) (by
    intro bs c h
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
    have e : [cs[i]'(by simpa using hi)] = bs ∧ cs[i]'(by simpa using hi) = c := by simpa using e
    obtain ⟨rfl, rfl⟩ := e
    exact char_iff.mpr rfl)
  rwa [flatten_chars] at this

/-- spec 016 FR2: a text whose tokens are read is a source of the grammar, divided into tokens with white space of the grammar between them. -/
theorem text_divided {source : List Char} {ts : List Token} (h : tokens source = .ok ts) : Spec.Tsource source ∧ Divided source (ts.map (·.text)) := by
  have := tokens_divided (tokens_sound h).1 (s := []) (.mk (bss := []) nofun)
  exact ⟨source_chars source, by simpa using this⟩

end Wasm.Text
