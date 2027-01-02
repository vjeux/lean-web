import Wasm.Text.Sequences

/-!
# The reader of instructions follows the sequences

(spec 016 FR2)
-/

namespace Wasm.Text

variable {I I' : Around} {J J' : IdCtxt} {ns ms rest : List Node} {name : Option Name} {n : Nat} {open_ : List Open} {acc : List Instr} {t : Token} {b : Open}

/-! ## Each step of the reader -/

theorem instrs_nil : instrs n I [] acc [] = pure acc.reverse := by cases n <;> rfl

theorem instrs_list {source : List Char} {inside : List Node} : instrs (n + 1) I open_ acc (.list source inside :: rest) = folded n I source inside >>= fun more => instrs n I open_ (more.reverseAux acc) rest := rfl

theorem instrs_block (w : t.isWord = true) (h : isBlockWord t.text = true) : instrs (n + 1) I open_ acc (.atom t :: rest) =
    label I rest >>= fun p => head I t.text p.2.2 >>= fun q => instrs n p.2.1 (⟨I, p.1, acc, q.1⟩ :: open_) [] q.2 := by
  simp only [instrs, w, h, Bool.true_eq_false, ite_false, ite_true]

theorem calm_words {w : String} (h : isCalm w = true) : isNext w = true ∧ isBlockWord w = false ∧ ∀ v ∈ structure_, w ≠ v := by
  unfold isCalm at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1, h.1.2, ?_⟩
  rintro v hv rfl
  have := h.1.1.2
  rw [List.contains_iff_mem.mpr hv] at this; cases this

theorem instrs_plain (w : t.isWord = true) (h : isCalm t.text = true) : instrs (n + 1) I open_ acc (.atom t :: rest) = plain I t.text t.source rest >>= fun p => instrs n I open_ (p.1 :: acc) p.2 := by
  obtain ⟨_, noBlock, other⟩ := calm_words h
  simp only [instrs, w, noBlock, Bool.true_eq_false, Bool.false_eq_true, ite_false]
  split
  · next e => exact absurd e (other _ (by decide))
  · next e => exact absurd e (other _ (by decide))
  · next e => exact absurd e (other _ (by decide))
  · next e => exact absurd e (other _ (by decide))
  · next e => exact absurd e (other _ (by decide))
  · rfl

theorem not_block {v : String} (h : isBlockWord v = false) (e : t.text = v) : ¬isBlockWord t.text = true := by rw [e, h]; decide

theorem instrs_end (w : t.isWord = true) (e : t.text = "end") : instrs (n + 1) I (b :: open_) acc (.atom t :: rest) = sameLabel b.name rest >>= fun rest => instrs n b.around open_ (b.form.close acc.reverse :: b.before) rest := by
  simp only [instrs, w, Bool.true_eq_false, ite_false]
  rw [ite_eq_right (not_block (by decide) e)]
  simp only [e]

theorem instrs_else (w : t.isWord = true) (e : t.text = "else") {form : Form} (h : b.form.withElse acc.reverse = some form) : instrs (n + 1) I (b :: open_) acc (.atom t :: rest) = sameLabel b.name rest >>= fun rest => instrs n I ({ b with form } :: open_) [] rest := by
  simp only [instrs, w, Bool.true_eq_false, ite_false]
  rw [ite_eq_right (not_block (by decide) e)]
  simp only [e, h]

theorem instrs_catch (w : t.isWord = true) (e : t.text = "catch") {form : TagIdx → Form} (h : b.form.withCatch acc.reverse = some form) : instrs (n + 1) I (b :: open_) acc (.atom t :: rest) =
    labelBeforeIndex b.name rest >>= fun rest => b.around.index .tagidx rest >>= fun p => instrs n I ({ b with form := form p.1 } :: open_) [] p.2 := by
  simp only [instrs, w, Bool.true_eq_false, ite_false]
  rw [ite_eq_right (not_block (by decide) e)]
  simp only [e, h]

theorem instrs_catch_all (w : t.isWord = true) (e : t.text = "catch_all") {form : Form} (h : b.form.withCatchAll acc.reverse = some form) : instrs (n + 1) I (b :: open_) acc (.atom t :: rest) = sameLabel b.name rest >>= fun rest => instrs n I ({ b with form } :: open_) [] rest := by
  simp only [instrs, w, Bool.true_eq_false, ite_false]
  rw [ite_eq_right (not_block (by decide) e)]
  simp only [e, h]

theorem instrs_delegate (w : t.isWord = true) (e : t.text = "delegate") {f : LabelIdx → Instr} (h : b.form.withDelegate acc.reverse = some f) : instrs (n + 1) I (b :: open_) acc (.atom t :: rest) =
    labelBeforeIndex b.name rest >>= fun rest => b.around.index .labelidx rest >>= fun p => instrs n b.around open_ (f p.1 :: b.before) p.2 := by
  simp only [instrs, w, Bool.true_eq_false, ite_false]
  rw [ite_eq_right (not_block (by decide) e)]
  simp only [e, h]

theorem folded_plain {source : List Char} (w : t.isWord = true) (h : isCalm t.text = true) : folded (n + 1) I source (.atom t :: rest) = plain I t.text t.source rest >>= fun p => instrs n I [] [] p.2 >>= fun before => pure (before ++ [p.1]) := by
  obtain ⟨_, noBlock, other⟩ := calm_words h
  simp only [folded, w, noBlock, other "if" (by decide), other "try" (by decide), Bool.true_eq_false, Bool.false_eq_true, ite_false]

theorem folded_block {source : List Char} (w : t.isWord = true) (h : isBlockWord t.text = true) (i : t.text ≠ "if") (y : t.text ≠ "try") : folded (n + 1) I source (.atom t :: rest) =
    label I rest >>= fun p => head I t.text p.2.2 >>= fun q => instrs n p.2.1 [] [] q.2 >>= fun body => pure [q.1.close body] := by
  simp only [folded, w, h, i, y, Bool.true_eq_false, ite_false, ite_true]

theorem folded_if {source : List Char} (w : t.isWord = true) (e : t.text = "if") : folded (n + 1) I source (.atom t :: rest) =
    label I rest >>= fun p => blocktype I.scope p.2.2 >>= fun q => foldedUpToThen n I [] q.2 >>= fun c => match group? "then" c.2 with
      | none => unexpected c.2
      | some (inside, rest') => instrs n p.2.1 [] [] inside >>= fun first => match group? "else" rest' with
        | none => done rest' >>= fun _ => pure (c.1 ++ [.IF_ELSE q.1 first []])
        | some (inside, rest') => instrs n p.2.1 [] [] inside >>= fun second => done rest' >>= fun _ => pure (c.1 ++ [.IF_ELSE q.1 first second]) := by
  simp only [folded, w, e, Bool.true_eq_false, ite_false, ite_true]
  rfl

theorem folded_try {source : List Char} (w : t.isWord = true) (e : t.text = "try") : folded (n + 1) I source (.atom t :: rest) =
    label I rest >>= fun p => blocktype I.scope p.2.2 >>= fun q => match group? "do" q.2 with
      | none => unexpected q.2
      | some (inside, rest') => instrs n p.2.1 [] [] inside >>= fun body => match group? "delegate" rest' with
        | some (inside, rest') => I.index .labelidx inside >>= fun l => done l.2 >>= fun _ => done rest' >>= fun _ => pure [.TRY_DELEGATE q.1 body l.1]
        | none => foldedClauses n I p.2.1 [] rest' >>= fun cs => pure [.TRY q.1 body cs] := by
  simp only [folded, w, e, show ¬("try" = "if") by decide, Bool.true_eq_false, ite_false, ite_true]
  rfl

/-! ## What stands behind an instruction is no operand of it -/

theorem next_stops {t : Token} (ok : t.Ok) (w : t.isWord = true) (h : isNext t.text = true) (rest : List Node) : Stops (.atom t :: rest) := by
  obtain ⟨text, kind, source⟩ := t
  have hk : kind = .word := by unfold Token.isWord at w; split at w <;> first | assumption | cases w
  subst hk
  unfold isNext at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨?_, h₂, ?_, rfl, rfl, rfl⟩
  · show (nat? text.toList).isSome = false
    rw [h₁]; rfl
  · show ((behind? "offset=" text).isSome || (behind? "align=" text).isSome) = false
    rw [h₃, h₄]; rfl

theorem nil_stops : Stops [] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A bracket that begins with a word that is no part of an instruction. -/
theorem list_stops {source : List Char} {inside : List Node} (h : ∀ t rest, inside = .atom t :: rest → t.text ≠ "type" ∧ t.text ≠ "param" ∧ t.text ≠ "result") (rest : List Node) : Stops (.list source inside :: rest) := by
  have no {word : String} (hw : word = "type" ∨ word = "param" ∨ word = "result") : group? word (.list source inside :: rest) = none := by
    unfold group?
    split
    · next s t more rest' e =>
      cases e
      obtain ⟨h₁, h₂, h₃⟩ := h t more rfl
      rw [ite_eq_right ?_]
      rcases hw with rfl | rfl | rfl <;> assumption
    · rfl
  exact ⟨rfl, rfl, rfl, no (.inl rfl), no (.inr (.inl rfl)), no (.inr (.inr rfl))⟩

theorem next_of {w : String} (h : w ∈ structure_) : isNext w = true := structure_next w h

theorem Head.word {w : String} {hd : List Node} {form : Form} (h : Head J w hd form) : isBlockWord w = true := by cases h <;> rfl
theorem block_next {w : String} (h : isBlockWord w = true) : w ∈ structure_ := by
  simp only [isBlockWord, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide

/-- The word that begins what is in the brackets of a folded instruction. -/
theorem Fold.first {is : List Instr} (h : Fold J ns is) : ∃ t rest, ns = .atom t :: rest ∧ t.isWord = true ∧ (isCalm t.text = true ∨ isBlockWord t.text = true) := by
  cases h with
  | plain w g _ => exact ⟨_, _, rfl, w, .inl g.calm⟩
  | block w _ _ _ h _ => exact ⟨_, _, rfl, w, .inr h.word⟩
  | if_ w e _ _ _ _ _ => exact ⟨_, _, rfl, w, .inr (by rw [e]; rfl)⟩
  | ifElse w e _ _ _ _ _ _ _ => exact ⟨_, _, rfl, w, .inr (by rw [e]; rfl)⟩
  | try_ w e _ _ _ _ _ => exact ⟨_, _, rfl, w, .inr (by rw [e]; rfl)⟩
  | delegate w e _ _ _ _ _ _ => exact ⟨_, _, rfl, w, .inr (by rw [e]; rfl)⟩

/-- The words that begin what is in brackets and no instruction. -/
def notInstructions : List String := ["type", "param", "result", "then", "else", "catch", "catch_all", "catch_ref", "catch_all_ref", "do", "delegate"]

theorem calm_not {w v : String} (h : isCalm w = true ∨ isBlockWord w = true) (hv : v ∈ notInstructions) : w ≠ v := by
  have all : ∀ v ∈ notInstructions, isCalm v = false ∧ isBlockWord v = false := by decide +kernel
  rintro rfl
  rcases h with h | h
  · rw [(all _ hv).1] at h; cases h
  · rw [(all _ hv).2] at h; cases h

theorem fold_stops {source : List Char} {is : List Instr} (h : Fold J ns is) (rest : List Node) : Stops (.list source ns :: rest) := by
  refine list_stops ?_ rest
  rintro t more rfl
  obtain ⟨t', _, e, _, hw⟩ := h.first
  cases e
  exact ⟨calm_not hw (by decide), calm_not hw (by decide), calm_not hw (by decide)⟩

/-- Instructions begin with no operand, where what follows them doesn't. -/
theorem Seq.stops {is : List Instr} (h : Seq J ns is) (ok : OkAll ns) (stop : Stops rest) : Stops (ns ++ rest) := by
  cases h with
  | nil => exact stop
  | plain w g _ => exact next_stops ok.1.1 w (calm_words g.calm).1 _
  | block w _ h _ _ _ => exact next_stops ok.1.1 w (next_of (block_next h.word)) _
  | folded h _ => exact fold_stops h _

theorem Tail.stops {is : List Instr} {form : Form} {i : Instr} (h : Tail J J' name form is ns i) (ok : OkAll ns) (rest : List Node) : Stops (ns ++ rest) := by
  cases h with
  | end_ w e _ => exact next_stops ok.1.1 w (next_of (by rw [e]; decide)) _
  | else_ w e _ _ _ _ => exact next_stops ok.1.1 w (next_of (by rw [e]; decide)) _
  | catch_ w e _ _ _ _ _ => exact next_stops ok.1.1 w (next_of (by rw [e]; decide)) _
  | catchAll w e _ _ _ _ => exact next_stops ok.1.1 w (next_of (by rw [e]; decide)) _
  | delegate w e _ _ _ => exact next_stops ok.1.1 w (next_of (by rw [e]; decide)) _

/-- What begins with no operand begins with no identifier and no clause either, where instructions or their end stand there. -/
def NoName (ns : List Node) : Prop := (id? ns).1 = none

theorem index_no_name (h : isIndex ns = false) : (id? ns).1 = none := by
  unfold isIndex at h; unfold id?
  split at h
  · cases h
  · rfl
  · next other _ =>
    split
    · next name source rest => exact absurd rfl (other _ _ _ _)
    · rfl

/-! ## The label once more -/

theorem again_end (ok : OkAll ns) : Reads (sameLabel name ns) rest ↔ ∃ lab, ns = lab ++ rest ∧ Again name lab ∧ (lab = [] → (id? rest).1 = none) := by
  unfold sameLabel
  constructor
  · intro h
    split at h
    · next rest' e =>
      cases reads_pure.mp h
      have := id_rest (ns := ns) (by rw [e]); rw [this] at e
      obtain rfl := (Prod.mk.inj e).2
      exact ⟨[], rfl, .none, fun _ => by rw [this]⟩
    · next x rest' e =>
      split at h
      · next same =>
        cases reads_pure.mp h
        obtain ⟨t, rfl, g⟩ := (id_first ok).mp e
        subst same
        exact ⟨[.atom t], rfl, .some (id_kind ok.1.1 g), nofun⟩
      · exact absurd h reads_fail
  · rintro ⟨lab, rfl, h, stop⟩
    cases h with
    | none =>
      have := id_rest (stop rfl)
      rw [show id? ([] ++ rest) = (none, rest) from this]
      exact reads_pure.mpr rfl
    | @some t nm hk =>
      have g : Spec.Tid t.text.toList nm := by have := ok.1.1; unfold Token.Ok at this; rw [hk] at this; exact this
      rw [show id? ([Node.atom t] ++ rest) = (some nm, rest) from (id_first ok).mpr ⟨t, rfl, g⟩]
      simp only [ite_true]; exact reads_pure.mpr rfl

/-- In front of an index, one identifier is the index. -/
theorem again_index (f : I.Fits J) {s : Space} {x : Idx} (ok : OkAll ns) (stop : isIndex rest = false) : Reads (labelBeforeIndex name ns >>= fun more => I.index s more) (x, rest) ↔
    ∃ lab u, ns = lab ++ .atom u :: rest ∧ Again name lab ∧ Indexed J s [u.text] x := by
  rw [reads_bind]
  constructor
  · rintro ⟨more, h, h'⟩
    unfold labelBeforeIndex at h
    split at h
    · obtain ⟨lab, rfl, again, _⟩ := (again_end ok).mp h
      obtain ⟨u, rfl, g⟩ := (aroundIndex_iff f (okAll_append.mp ok).2).mp h'
      exact ⟨lab, u, rfl, again, g⟩
    · cases reads_pure.mp h
      obtain ⟨u, rfl, g⟩ := (aroundIndex_iff f ok).mp h'
      exact ⟨[], u, rfl, .none, g⟩
  · rintro ⟨lab, u, rfl, again, g⟩
    have oku := (okAll_append.mp ok).2
    refine ⟨.atom u :: rest, ?_, (aroundIndex_iff f oku).mpr ⟨u, rfl, g⟩⟩
    unfold labelBeforeIndex
    cases again with
    | none =>
      rw [ite_eq_right (by show ¬isIndex rest = true; rw [stop]; decide)]
      exact reads_pure.mpr rfl
    | @some t nm hk =>
      rw [ite_eq_left (show isIndex (([Node.atom t] ++ Node.atom u :: rest).drop 1) = true from index_first oku.1.1 (indexed_iff.mp g) rest)]
      exact (again_end ok).mpr ⟨[.atom t], rfl, .some hk, nofun⟩

end Wasm.Text
