import Wasm.Text.Entries

/-!
# Declarations one behind the other

The grammar writes an inline export, the contents of a memory or a table, and an import of several things out as declarations of their own, and reads these. Here what a declaration is by its words (`DeclIs`) is a phrase of that grammar (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J K : IdCtxt} {s : Scope} {c : Counts} {name : Option Name} {ns : List Node} {us vs ids : List String} {es fs : List Entry} {k : Extern}

/-! ## Nodes for words -/

theorem token_for (w : String) : ∃ t : Token, t.text = w ∧ t.Ok := by
  by_cases h₁ : w = "("
  · exact ⟨⟨w, .opening, []⟩, rfl, h₁⟩
  by_cases h₂ : w = ")"
  · exact ⟨⟨w, .closing, []⟩, rfl, h₂⟩
  by_cases h₃ : ∃ nm, Spec.Tid w.toList nm
  · obtain ⟨nm, h₃⟩ := h₃; exact ⟨⟨w, .id nm, []⟩, rfl, h₃⟩
  by_cases h₄ : ∃ bs, Spec.Tstring w.toList bs
  · obtain ⟨bs, h₄⟩ := h₄; exact ⟨⟨w, .string bs, []⟩, rfl, h₄⟩
  · exact ⟨⟨w, .word, []⟩, rfl, h₁, h₂, fun nm h => h₃ ⟨nm, h⟩, fun bs h => h₄ ⟨bs, h⟩⟩

/-- Words that are well nested have nodes, whatever they are, so what is read from nodes says something of all words. -/
theorem nodes_for (h : Balanced us) : ∃ ns, OkAll ns ∧ wordsOf ns = us := by
  have tokens : ∀ us : List String, ∃ ts : List Token, ts.map (·.text) = us ∧ ∀ t ∈ ts, t.Ok := by
    intro us
    induction us with
    | nil => exact ⟨[], rfl, nofun⟩
    | cons w us ih =>
      obtain ⟨t, rfl, ok⟩ := token_for w
      obtain ⟨ts, rfl, oks⟩ := ih
      exact ⟨t :: ts, rfl, fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ ok) (oks u)⟩
  obtain ⟨ts, rfl, ok⟩ := tokens us
  obtain ⟨ns, h⟩ := nodesFrom_complete (open_ := []) (acc := []) ok (balanced_iff.mp h)
  obtain ⟨_, e, oks⟩ := nodesFrom_sound ok h
  exact ⟨ns, oks nofun trivial, by simpa [before, wordsOf] using e⟩

/-! ## What a declaration is, is whole, and one thing only -/

theorem Extern.noBracket (k : Extern) : k.word ≠ "(" ∧ k.word ≠ ")" := by cases k <;> decide

/-- The keyword and what is behind it. -/
theorem declIs_inner (once : Once J.TYPES) (g : DeclIs J s c us es) : ∃ w inner, us = "(" :: w :: (inner ++ [")"]) ∧ w ≠ "(" ∧ w ≠ ")" := by
  cases g with
  | type g _ => obtain ⟨w, inner, rfl, hw, _⟩ := rectype_shape once g; exact ⟨w, inner, rfl, by rcases hw with rfl | rfl <;> decide⟩
  | @behind k us vs => exact ⟨k.word, us ++ vs, by simp, k.noBracket⟩
  | import_ _ => exact ⟨_, _, rfl, by decide⟩
  | @export_ w us => exact ⟨"export", w :: us, by simp, by decide⟩
  | start _ => exact ⟨_, _, rfl, by decide⟩
  | @data us vs => exact ⟨"data", us ++ vs, by simp, by decide⟩
  | @dataAt us vs ws ts => exact ⟨"data", us ++ (vs ++ (ws ++ ts)), by simp, by decide⟩
  | @elem us vs => exact ⟨"elem", us ++ vs, by simp, by decide⟩

theorem behind_balanced (h : Behind J s c name k us es) : Balanced us := by
  induction h with
  | export_ g _ _ ih => have := (balanced_group ((balanced_word (t := "export") (by decide)).append (balanced_word (name_word g)))).append ih; simpa using this
  | import_ g g' h => have := (balanced_group ((balanced_word (t := "import") (by decide)).append ((balanced_word (name_word g)).append (balanced_word (name_word g'))))).append (external_balanced h); simpa using this
  | define g =>
    cases k with
    | tag => obtain ⟨_, ⟨g⟩, _⟩ := g; exact use_balanced g
    | global => obtain ⟨_, _, _, _, rfl, g, ⟨g'⟩, _⟩ := g; exact (globaltype_whole g).balanced.append (all_closed g').closed.balanced
    | memory =>
      rcases g with ⟨_, g, _⟩ | ⟨_, _, _, _, _, _, rfl, g, g', _⟩
      · exact external_balanced (k := .memory) ⟨_, g, rfl⟩
      · exact (address_balanced g).append (group_part (by decide) (strings_balanced g'))
    | table =>
      cases g with
      | init g g' _ => obtain ⟨g'⟩ := g'; exact (external_balanced (k := .table) ⟨_, g, rfl⟩).append (all_closed g').closed.balanced
      | alone g => exact external_balanced (k := .table) ⟨_, g, rfl⟩
      | elems g g' g'' _ _ =>
        refine (address_balanced g).append ((ref_one g').1.append (group_part (by decide) ?_))
        rcases g'' with g'' | ⟨_, _, g'', _⟩
        · exact list_whole item_whole g''
        · exact list_whole funcidx_whole g''
    | func =>
      cases g with
      | mk g g' g'' _ _ => obtain ⟨g''⟩ := g''; exact (use_balanced g).append ((grouped_balanced (by decide) value_whole g').append (all_closed g'').closed.balanced)

theorem offset_balanced {e : Expr} (g : Spec.Toffsetexpr_ J us e) : Balanced us := (within_offset.whole (by decide) g).balanced

theorem elemlist_balanced {v : RefType × List Expr} (g : Spec.Telemlist_ J us v) : Balanced us := by
  cases g with
  | mk g g' => exact (ref_one g).1.append (list_whole item_whole g')
  | abbrev_func same each _ => exact (balanced_word (t := "func") (by decide)).append (flatten_balanced (all_whole (G := Spec.Tfuncidx_ J) funcidx_whole same.symm fun us x hm => each x us (mem_zip_swap hm)))

theorem use_or_balanced {word : String} {sp : Space} {x : Idx} (hw : word ≠ "(" ∧ word ≠ ")") (h : (∃ bs, us = "(" :: word :: (bs ++ [")"]) ∧ Indexed J sp bs x) ∨ us = [] ∧ x = 0) : Balanced us := by
  rcases h with ⟨bs, rfl, h⟩ | ⟨rfl, _⟩
  · obtain ⟨w, rfl, hw'⟩ := h.word; exact group_part hw (balanced_word hw')
  · exact balanced_nil

theorem segment_balanced {el : Elem} (g : Segment J us el) : Balanced us := by
  cases g with
  | passive g => exact elemlist_balanced g
  | declare g => exact (balanced_word (t := "declare") (by decide)).append (elemlist_balanced g)
  | active g g' g'' => exact (use_or_balanced (by decide) (tableuse_words.mp g)).append ((offset_balanced g').append (elemlist_balanced g''))
  | short g g' => exact (offset_balanced g).append (list_whole funcidx_whole g')

theorem declIs_whole (once : Once J.TYPES) (g : DeclIs J s c us es) : Whole us := by
  have make {w : String} {inner : List String} (hw : w ≠ "(" ∧ w ≠ ")") (b : Balanced inner) : Whole ("(" :: w :: (inner ++ [")"])) := .inr ⟨w :: inner, by simp, (balanced_word hw).append b⟩
  cases g with
  | behind hi h => rw [← List.append_assoc]; exact make (Extern.noBracket _) ((idIs_balanced hi).append (behind_balanced h))
  | type g _ => obtain ⟨w, inner, rfl, hw, b⟩ := rectype_shape once g; exact make (by rcases hw with rfl | rfl <;> decide) b
  | import_ g =>
    refine make (by decide) ?_
    cases g with
    | one g h => obtain ⟨g', h⟩ := h; exact (balanced_word (name_word g)).append ((balanced_word (name_word g')).append (externalIs_whole h).balanced)
    | items g h => exact (balanced_word (name_word g)).append (items_end h)
    | names g h h' => exact (balanced_word (name_word g)).append ((items_end h).append (externalIs_whole h').balanced)
  | @export_ w us nm xx g g' =>
    refine make (inner := w :: us) (by decide) ((balanced_word (name_word g)).append ?_)
    obtain ⟨k, v, x, rfl, h, _⟩ := externidx_words.mp g'
    obtain ⟨v', e, hv⟩ := h.word
    exact group_part (inner := [v]) (Extern.noBracket k) (balanced_word (by cases e; exact hv))
  | start g => exact make (by decide) (funcidx_whole g).balanced
  | data hi g => rw [← List.append_assoc]; exact make (by decide) ((idIs_balanced hi).append (strings_balanced g))
  | @dataAt us vs ws ts _ _ _ _ hi g g' g'' =>
    have := make (w := "data") (inner := us ++ (vs ++ (ws ++ ts))) (by decide) ((idIs_balanced hi).append ((use_or_balanced (by decide) (memuse_words.mp g)).append ((offset_balanced g').append (strings_balanced g''))))
    simpa using this
  | elem hi g => rw [← List.append_assoc]; exact make (by decide) ((idIs_balanced hi).append (segment_balanced g))

/-- A declaration by its words has one reading, so what is known of its words is known of what it adds. -/
theorem declIs_unique (f : (⟨s, [], []⟩ : Around).Fits J) (g : DeclIs J s c us es) (h : DeclIs J s c us fs) : es = fs := by
  obtain ⟨w, inner, rfl, hw⟩ := declIs_inner (f.once .typeidx) g
  have b : Balanced inner := by
    rcases declIs_whole (f.once .typeidx) g with ⟨t, e, _⟩ | ⟨i, e, b⟩
    · cases e
    · have e : w :: inner = i := List.append_cancel_right (bs := [")"]) (List.cons.inj e).2
      subst e
      exact (balanced_cut (a := [w]) b (balanced_word hw))
  obtain ⟨ns, ok, rfl⟩ := nodes_for b
  exact reads_same ((entries_iff (d := ⟨[], w, ns⟩) f ok).mpr g) ((entries_iff (d := ⟨[], w, ns⟩) f ok).mpr h)

end Wasm.Text
