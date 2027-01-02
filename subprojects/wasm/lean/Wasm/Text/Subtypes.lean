import Wasm.Text.Definitions

/-!
# Sub types and recursive types are read as the grammars have them

`(sub …)`, `(type …)` and `(rec …)` (spec 016 FR2).
-/

namespace Wasm.Text

/-! ## Sub types -/

/-- What an index is for the reader that asks whether one stands there. -/
theorem index_first {names : List (Option Name)} {t : Token} (ok : t.Ok) {x : Idx} (g : Spec.Tidx_ names [t.text] x) (rest : List Node) : isIndex (.atom t :: rest) = true := by
  have cases_ : (∃ nm, Spec.Tid t.text.toList nm) ∨ ∃ n : U32, Spec.TuN 32 t.text.toList n := by
    generalize e : [t.text] = us at g
    cases g with
    | u32 h => cases h with
      | nothing h => cases e
      | token _ h => cases e; cases h with | mk h => exact .inr ⟨_, h⟩
    | id h => cases h with
      | nothing h => cases e
      | token _ h => cases e; exact .inl ⟨_, h⟩
  obtain ⟨text, kind, source⟩ := t
  rcases cases_ with ⟨nm, h⟩ | ⟨n, h⟩
  · obtain rfl : kind = .id nm := id_kind ok h
    rfl
  · obtain ⟨d, cs, e, hd⟩ := uN_head h
    have plain := digit_plain hd
    obtain rfl : kind = .word := word_kind ok e plain.1 plain.2.1 plain.2.2.1 plain.2.2.2
    exact number_first ok h rest

theorem bracket_no_index {ns : List Node} {w : String} {us : List String} (e : wordsOf ns = "(" :: w :: us) (ok : OkAll ns) : isIndex ns = false := by
  cases ns with
  | nil => cases e
  | cons n ns => cases n with
    | list source inside => rfl
    | atom t => have : t.text = "(" := (List.cons.inj e).1; exact absurd this ok.1.2.1

/-- The supertypes are all the indices that stand there. -/
theorem supertypes_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {fuel : Nat} {acc us : List TypeUse} {ns rest : List Node} (ok : OkAll ns) (enough : ns.length ≤ fuel) :
    Reads (supertypes s fuel acc ns) (us, rest) ↔ ∃ ms xs, ns = ms ++ rest ∧ us = acc.reverse ++ xs.map TypeUse.IDX ∧ xs.length = ms.length ∧ (∀ x us, (x, us) ∈ List.zip xs (ms.map (·.words)) → Spec.Ttypeidx_ I us x) ∧ isIndex rest = false := by
  induction fuel generalizing acc ns with
  | zero =>
    obtain rfl : ns = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp enough)
    constructor
    · intro h; cases reads_pure.mp h; exact ⟨[], [], rfl, by simp, rfl, nofun, rfl⟩
    · rintro ⟨ms, xs, e, rfl, same', _, _⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp same'
      exact reads_pure.mpr (by simp)
  | succ n ih =>
    have step : supertypes s (n + 1) acc ns = if isIndex ns then index "type" s.types ns >>= fun p => supertypes s n (.IDX p.1 :: acc) p.2 else pure (acc.reverse, ns) := rfl
    rw [step]
    constructor
    · intro h
      split at h
      · obtain ⟨⟨x, r⟩, h₁, h₂⟩ := reads_bind.mp h
        obtain ⟨t, rfl, g⟩ := (index_iff ok (same ▸ once)).mp h₁
        obtain ⟨ms, xs, e, rfl, same', each, no⟩ := (ih ok.2 (by simpa using enough)).mp h₂
        have e : r = ms ++ rest := e
        subst e
        refine ⟨.atom t :: ms, x :: xs, rfl, by simp, by simp [same'], ?_, no⟩
        intro y vs h
        rcases List.mem_cons.mp h with h | h
        · cases h; exact .mk (by rw [← same]; exact g)
        · exact each _ _ h
      · next no => cases reads_pure.mp h; exact ⟨[], [], rfl, by simp, rfl, nofun, by simpa using no⟩
    · rintro ⟨ms, xs, rfl, rfl, same', each, no⟩
      cases ms with
      | nil =>
        obtain rfl : xs = [] := List.length_eq_zero_iff.mp same'
        rw [List.nil_append, no]
        exact reads_pure.mpr (by simp)
      | cons m ms =>
        obtain ⟨x, xs, rfl⟩ : ∃ x xs', xs = x :: xs' := by cases xs with | nil => cases same' | cons x xs => exact ⟨_, _, rfl⟩
        obtain ⟨g⟩ := each x m.words (by simp)
        obtain ⟨w, ew, hw⟩ := index_words g
        obtain ⟨t, et, rfl, okt⟩ := atom_of (ms := [m]) ⟨ok.1, trivial⟩ (by simpa [wordsOf] using ew)
        obtain rfl := (List.cons.inj et).1
        have g : Spec.Tidx_ I.TYPES [t.text] x := by rw [← ew]; exact g
        rw [List.cons_append, index_first okt g, ite_eq_left rfl]
        refine reads_bind.mpr ⟨(x, ms ++ rest), (index_iff ok (same ▸ once)).mpr ⟨t, rfl, by rw [same]; exact g⟩, (ih ok.2 (by simpa using enough)).mpr ⟨ms, xs, rfl, by simp, by simpa using same', fun y vs h => each y vs (by simp [h]), no⟩⟩

def finalFirst : List Node → Option Final × List Node
  | .atom ⟨"final", .word, _⟩ :: inside => (some .FINAL, inside)
  | inside => (none, inside)

theorem sub_eq {s : Scope} {source src : List Char} {inside : List Node} : subtype s [.list source (.atom ⟨"sub", .word, src⟩ :: inside)] = supertypes s (finalFirst inside).2.length [] (finalFirst inside).2 >>= fun p =>
    few p.1 [.list source (.atom ⟨"sub", .word, src⟩ :: inside)] >>= fun _ => comptype s p.2 >>= fun q => pure (.SUB (finalFirst inside).1 p.1 q.1, q.2) := rfl

theorem index_list {I : IdCtxt} {ms : List Node} {xs : List Idx} : Spec.Tlist (Spec.Ttypeidx_ I) (wordsOf ms) xs → OkAll ms → xs.length = ms.length ∧ (∀ x us, (x, us) ∈ List.zip xs (ms.map (·.words)) → Spec.Ttypeidx_ I us x) ∧ xs.length < 2 ^ 32 := by
  intro g ok
  generalize e : wordsOf ms = us at g
  obtain ⟨same, each, small⟩ := g
  rename_i bss
  have whole : ∀ u ∈ bss, Whole u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨g⟩ := each (xs[i]'(by omega)) bss[i] (by rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
    obtain ⟨w, ew, hw⟩ := index_words g
    exact .inl ⟨w, ew, hw⟩
  have := wholes_nodes ok whole e.symm
  subst this
  exact ⟨by simpa using same, each, small⟩

theorem list_index {I : IdCtxt} {ms : List Node} {xs : List Idx} (same : xs.length = ms.length) (each : ∀ x us, (x, us) ∈ List.zip xs (ms.map (·.words)) → Spec.Ttypeidx_ I us x) (small : xs.length < 2 ^ 32) : Spec.Tlist (Spec.Ttypeidx_ I) (wordsOf ms) xs := by
  rw [words_flatten]
  exact .mk (by simpa using same) each small

theorem list_balanced {I : IdCtxt} {us : List String} {xs : List Idx} (g : Spec.Tlist (Spec.Ttypeidx_ I) us xs) : Balanced us := by
  obtain ⟨same, each, small⟩ := g
  refine flatten_balanced fun u hu => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  rename_i bss
  obtain ⟨g⟩ := each (xs[i]'(by omega)) bss[i] (by rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
  obtain ⟨w, ew, hw⟩ := index_words g
  exact .inl ⟨w, ew, hw⟩

/-- What a list of indices begins with is an index. -/
theorem list_start {I : IdCtxt} {us : List String} {xs : List Idx} (g : Spec.Tlist (Spec.Ttypeidx_ I) us xs) : us = [] ∧ xs = [] ∨ ∃ t more x, us = t :: more ∧ t ≠ "(" ∧ Spec.Tidx_ I.TYPES [t] x := by
  obtain ⟨same, each, small⟩ := g
  rename_i bss
  cases xs with
  | nil => obtain rfl : bss = [] := List.length_eq_zero_iff.mp same.symm; exact .inl ⟨rfl, rfl⟩
  | cons x xs => cases bss with
    | nil => cases same
    | cons b bss =>
      obtain ⟨g⟩ := each x b (by simp)
      obtain ⟨w, rfl, hw⟩ := index_words g
      exact .inr ⟨w, bss.flatten, x, rfl, hw.1, g⟩

/-- A composite type is one group, and its word says which. -/
theorem comp_words {I : IdCtxt} (once : Once I.TYPES) {us : List String} {v : CompType × IdCtxt} (g : Spec.Tcomptype_ I us v) : ∃ w inner, us = "(" :: w :: (inner ++ [")"]) ∧ w ∈ ["struct", "array", "func"] ∧ Balanced inner := by
  cases g with
  | STRUCT _ g _ => exact ⟨_, _, rfl, by decide, fields_balanced once g⟩
  | ARRAY g => exact ⟨_, _, rfl, by decide, (field_whole g).balanced⟩
  | @FUNC _ _ _ bs bs_1 _ g _ g' _ => exact ⟨"func", bs ++ bs_1, by simp, by decide, (param_balanced once g).append (result_balanced once g')⟩

/-- It adds the names of its fields to the context, and nothing else. -/
theorem comp_fields {I I' : IdCtxt} {us : List String} {ct : CompType} (g : Spec.Tcomptype_ I us (ct, I')) : ∃ names, I' = withFields names := by
  cases g with
  | STRUCT _ _ _ => exact ⟨_, rfl⟩
  | ARRAY _ => exact ⟨_, rfl⟩
  | FUNC _ _ _ _ _ => exact ⟨_, rfl⟩

/-- What a sub type is: `(sub …)` with `final` or not, the indices and a composite type, or a composite type by itself. -/
theorem sub_words {I : IdCtxt} (once : Once I.TYPES) {us : List String} {v : SubType × IdCtxt} (g : Spec.Tsubtype_ I us v) : (∃ final? ids vs xs ct, us = "(" :: "sub" :: ((if final? = none then [] else ["final"]) ++ ids ++ vs ++ [")"]) ∧
    Spec.Tlist (Spec.Ttypeidx_ I) ids xs ∧ Spec.Tcomptype_ I vs (ct, v.2) ∧ v.1 = .SUB final? (xs.map .IDX) ct) ∨ ∃ ct, Spec.Tcomptype_ I us (ct, v.2) ∧ v.1 = .SUB (some .FINAL) [] ct := by
  induction g with
  | @mk fin? xs ct I' bs? bs_1 bs_2 same each g g' =>
    refine .inl ⟨fin?, bs_1, bs_2, xs, ct, ?_, g, g', rfl⟩
    match fin?, bs?, same with
    | none, none, _ => simp
    | some f, some b, _ => cases each f b (by simp [zip?]); simp
  | @abbrev_comptype bs v v_1 g h ih =>
    obtain ⟨w, inner, rfl, hw, _⟩ := comp_words once g
    refine .inr ?_
    rcases ih with ⟨final?, ids, vs, xs, ct, e, l, g', e'⟩ | ⟨ct, g', _⟩
    · have e : "final" :: ("(" :: w :: (inner ++ [")"])) = (if final? = none then [] else ["final"]) ++ ids ++ vs := by
        refine List.append_cancel_right (bs := [")"]) ?_
        simpa using e
      obtain ⟨w', inner', rfl, _, _⟩ := comp_words once g'
      cases final? with
      | none =>
        -- `final` is no index, and no composite type begins with it.
        rcases list_start l with ⟨rfl, _⟩ | ⟨t, more, x, rfl, _, gx⟩
        · simp at e
        · obtain rfl : "final" = t := by simp at e; exact e.1
          exact absurd (index_no_letter gx) (by decide)
      | some f =>
        cases f
        rcases list_start l with ⟨rfl, rfl⟩ | ⟨t, more, x, rfl, ht, _⟩
        · have e : "(" :: w :: (inner ++ [")"]) = "(" :: w' :: (inner' ++ [")"]) := by simpa using e
          rw [e]
          exact ⟨ct, g', e'⟩
        · have e : "(" = t := by simp at e; exact e.1
          exact absurd e.symm ht
    · obtain ⟨w', inner', e, hw', _⟩ := comp_words once g'
      obtain rfl : "sub" = w' := by simp at e; exact e.1
      exact absurd hw' (by decide)

theorem final_first {inside : List Node} (ok : OkAll inside) {us : List String} (e : wordsOf inside = us) {final? : Option Final} {more : List String} (h : us = (if final? = none then [] else ["final"]) ++ more) (no : more.head? ≠ some "final") :
    (finalFirst inside).1 = final? ∧ wordsOf (finalFirst inside).2 = more ∧ OkAll (finalFirst inside).2 := by
  cases final? with
  | none =>
    have h : us = more := by simpa using h
    subst h
    have : finalFirst inside = (none, inside) := by
      unfold finalFirst
      split
      · rw [← e] at no; exact absurd rfl no
      · rfl
    rw [this]; exact ⟨rfl, e, ok⟩
  | some f =>
    cases f
    obtain ⟨src, rest, rfl, e'⟩ := list_head ok (w := "final") (more := more) (by decide) (by rw [e, h]; rfl)
    exact ⟨rfl, e', ok.2⟩

theorem final_is_read : ∀ (f : Final) (us : List String), (f, us) ∈ zip? (some Final.FINAL) (some ["final"]) → Spec.Tfinal us f := by
  intro f us h
  cases f
  obtain rfl : us = ["final"] := by simpa [zip?, eq_comm] using h
  exact .mk

/-- spec 016 FR2: a sub type is read as the grammar has it. -/
theorem subtype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns : List Node} (ok : OkAll ns) {st : SubType} {names : List (Option Name)} : Reads (subtype s ns) (st, names) ↔ Spec.Tsubtype_ I (wordsOf ns) (st, withFields names) := by
  constructor
  · intro h
    unfold subtype at h
    split at h
    · next source src inside =>
      replace h : Reads (subtype s [.list source (.atom ⟨"sub", .word, src⟩ :: inside)]) (st, names) := h
      rw [sub_eq] at h
      have oki := ok.1.2
      obtain ⟨⟨us, r⟩, h₁, h⟩ := reads_bind.mp h
      obtain ⟨_, h₂, h⟩ := reads_bind.mp h
      obtain ⟨⟨ct, names⟩, h₃, h⟩ := reads_bind.mp h
      cases reads_pure.mp h
      have okr : OkAll (finalFirst inside).2 ∧ wordsOf inside = (if (finalFirst inside).1 = none then [] else ["final"]) ++ wordsOf (finalFirst inside).2 := by
        unfold finalFirst; split
        · exact ⟨oki.2, rfl⟩
        · exact ⟨oki, rfl⟩
      obtain ⟨ms, xs, e, rfl, same', each, _⟩ := (supertypes_iff same once okr.1 (Nat.le_refl _)).mp h₁
      have e : (finalFirst inside).2 = ms ++ r := e
      have okm : OkAll (ms ++ r) := e ▸ okr.1
      have g := (comptype_iff same once (okAll_append.mp okm).2).mp h₃
      have small : xs.length < 2 ^ 32 := by simpa using reads_few.mp h₂
      have l := list_index same' each small
      have words : wordsOf [.list source (.atom ⟨"sub", .word, src⟩ :: inside)] = ["(", "sub"] ++ (if (finalFirst inside).1 = none then [] else ["final"]) ++ wordsOf ms ++ wordsOf r ++ [")"] := by
        simp [wordsOf, Node.words, okr.2, e, wordsOf_append]
      rw [words]
      cases hf : (finalFirst inside).1 with
      | none => simpa using Spec.Tsubtype_.mk (I := I) (fin? := none) (bs? := none) rfl (by simp [zip?]) l g
      | some f =>
        cases f
        simpa using Spec.Tsubtype_.mk (I := I) (fin? := some .FINAL) (bs? := some ["final"]) rfl final_is_read l g
    · obtain ⟨⟨ct, names⟩, h₁, h⟩ := reads_bind.mp h
      cases reads_pure.mp h
      have g := (comptype_iff same once ok).mp h₁
      have := Spec.Tsubtype_.mk (I := I) (fin? := some .FINAL) (bs? := some ["final"]) rfl final_is_read (.mk (els := []) (bss := []) rfl (by simp) (by simp)) g
      exact .abbrev_comptype g (by simpa using this)
  · intro g
    rcases sub_words once g with ⟨final?, ids, vs, xs, ct, e, l, g', e'⟩ | ⟨ct, g', e'⟩
    · obtain rfl : st = .SUB final? (xs.map .IDX) ct := e'
      obtain ⟨w', inner', rfl, hw', hb'⟩ := comp_words once g'
      have balf : Balanced (if final? = none then [] else ["final"]) := by
        split
        · exact balanced_nil
        · exact balanced_word (by decide)
      have bal' : Balanced ("(" :: w' :: (inner' ++ [")"])) := by
        have hw : w' ≠ "(" ∧ w' ≠ ")" := by constructor <;> rintro rfl <;> exact absurd hw' (by decide)
        simpa using balanced_group ((balanced_word hw).append hb')
      obtain ⟨source, src, inside, rfl, e₁⟩ := group_node (w := "sub") (inner := (if final? = none then [] else ["final"]) ++ ids ++ ("(" :: w' :: (inner' ++ [")"]))) ok (by decide) ((balf.append (list_balanced l)).append bal') (by rw [e])
      have oki := ok.1.2
      have no : (ids ++ ("(" :: w' :: (inner' ++ [")"]))).head? ≠ some "final" := by
        rcases list_start l with ⟨rfl, _⟩ | ⟨t, more, x, rfl, _, gx⟩
        · simp
        · intro h; have h : t = "final" := Option.some.inj h
          subst h
          exact absurd (index_no_letter gx) (by decide)
      obtain ⟨h₁, h₂, h₃⟩ := final_first oki e₁ (by rw [List.append_assoc]) no
      obtain ⟨ms, r, e₂, e₃, e₄⟩ := nodes_cut h₃ (list_balanced l) h₂
      have l' := index_list (by rw [e₃]; exact l) (okAll_append.mp (e₂ ▸ h₃)).1
      rw [sub_eq, h₁, e₂]
      refine reads_bind.mpr ⟨(xs.map .IDX, r), (supertypes_iff same once (e₂ ▸ h₃) (Nat.le_refl _)).mpr ⟨ms, xs, rfl, by simp, l'.1, l'.2.1, bracket_no_index e₄ (okAll_append.mp (e₂ ▸ h₃)).2⟩, reads_bind.mpr ⟨(), reads_few.mpr (by simpa using l'.2.2), ?_⟩⟩
      exact reads_bind.mpr ⟨(ct, names), (comptype_iff same once (okAll_append.mp (e₂ ▸ h₃)).2).mpr (by rw [e₄]; exact g'), reads_pure.mpr rfl⟩
    · obtain rfl : st = .SUB (some .FINAL) [] ct := e'
      obtain ⟨w, inner, ew, hw, hb⟩ := comp_words once g'
      have letter : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true := by
        rcases List.mem_cons.mp hw with rfl | hw
        · decide
        · rcases List.mem_cons.mp hw with rfl | hw
          · decide
          · obtain rfl := List.mem_singleton.mp hw; decide
      obtain ⟨source, src, rest, rfl, _⟩ := group_node ok letter hb ew
      have unfolded : subtype s [.list source (.atom ⟨w, .word, src⟩ :: rest)] = comptype s [.list source (.atom ⟨w, .word, src⟩ :: rest)] >>= fun q => pure (.SUB (some .FINAL) [] q.1, q.2) := by
        unfold subtype
        split
        · next h => cases h; exact absurd hw (by decide)
        · rfl
      rw [unfolded]
      exact reads_bind.mpr ⟨(ct, names), (comptype_iff same once ok).mpr g', reads_pure.mpr rfl⟩

end Wasm.Text
