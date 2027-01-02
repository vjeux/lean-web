import Wasm.Text.Levels

/-!
# What the grammar derives is a sequence

(spec 016 FR2)
-/

namespace Wasm.Text

variable {I I' : Around} {J J' : IdCtxt} {ns ms rest body : List Node} {name : Option Name} {t : Token} {us vs : List String} {w : String}

/-! ## What the reader says of sequences -/

/-- A text is one sequence and no other. -/
theorem seq_unique (f : I.Fits J) (ok : OkAll ns) {is js : List Instr} (h : Seq J ns is) (h' : Seq J ns js) : is = js := by
  have r := (seq_iff f ok (Nat.le_refl _)).mpr h
  have r' := (seq_iff f ok (Nat.le_refl _)).mpr h'
  unfold Reads at r r'; rw [r] at r'; exact Except.ok.inj r'

/-- What is behind a sequence in a sequence is one, too. -/
theorem seq_behind (f : I.Fits J) {xs js : List Instr} (ok : OkAll (ns ++ rest)) (stop : Stops rest) (h : Seq J ns xs) (h' : Seq J (ns ++ rest) js) : ∃ ys, js = xs ++ ys ∧ Seq J rest ys := by
  have r := (seq_iff f ok (Nat.le_refl _)).mpr h'
  obtain ⟨m, _, e⟩ := seq_complete h (open_ := []) (acc := []) (rest := rest) (n := sizes (ns ++ rest)) f ok stop (by rw [sizes_append]; omega)
  rw [e] at r
  have := (all_sound m).1 f (fun _ hb => by cases hb) (okAll_append.mp ok).2 r
  generalize ea : xs.reverse ++ [] = acc at this
  cases this with
  | nil s => subst ea; exact ⟨_, by simp, s⟩

theorem Seq.append {xs ys : List Instr} (h : Seq J ns xs) (h' : Seq J rest ys) : Seq J (ns ++ rest) (xs ++ ys) := by
  have all : ∀ {J : IdCtxt} {ns : List Node} {xs : List Instr}, Seq J ns xs → ∀ {rest ys}, Seq J rest ys → Seq J (ns ++ rest) (xs ++ ys) := by
    intro J ns xs h
    refine Seq.rec (motive_1 := fun J ns xs _ => ∀ {rest ys}, Seq J rest ys → Seq J (ns ++ rest) (xs ++ ys)) (motive_2 := fun _ _ _ _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ => True) (motive_5 := fun _ _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    case refine_1 => intro J rest ys h; exact h
    case refine_2 => intro J t ms ns i is w g _ ih rest ys h; have := Seq.plain w g (ih h); simpa using this
    case refine_3 => intro J J' t lab hd body tail ns name form is js i w gl gh s tl _ _ _ ih rest ys h; have := Seq.block w gl gh s tl (ih h); simpa using this
    case refine_4 => intro J source inside ns is js g _ _ ih rest ys h; have := Seq.folded (source := source) g (ih h); simpa using this
    all_goals (intros; exact True.intro)
  exact all h h'

/-! ## Tokens of keywords -/

theorem letter_word (ok : t.Ok) (h : (t.text.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : t.isWord = true := by
  cases e : t.text.toList with
  | nil => rw [e] at h; cases h
  | cons c cs =>
    rw [e] at h
    have hk := word_kind ok e (by rintro rfl; exact absurd h (by simp)) (by rintro rfl; exact absurd h (by simp)) (by rintro rfl; exact absurd h (by simp)) (by rintro rfl; exact absurd h (by simp))
    unfold Token.isWord; rw [hk]

theorem start_word (ok : t.Ok) (h : isStart t.text = true) : t.isWord = true := letter_word ok (start_letter h)
theorem structure_word (ok : t.Ok) (h : t.text ∈ structure_) : t.isWord = true := by
  have all : ∀ w ∈ structure_, (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true := by decide
  exact letter_word ok (all _ h)

/-- The token `end`, which a folded block leaves out. -/
def endToken : Token := ⟨"end", .word, []⟩
theorem keyword_ok {w : String} (h : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : Token.Ok ⟨w, .word, []⟩ := by
  refine ⟨by rintro rfl; exact absurd h (by decide), by rintro rfl; exact absurd h (by decide), fun nm g => ?_, fun bs g => ?_⟩
  · obtain ⟨_, ⟨e, _⟩ | ⟨_, e, _⟩⟩ := id_iff.mp g <;> (rw [e] at h; exact absurd h (by simp))
  · obtain ⟨u, e, _⟩ := string_cut g
    rw [e] at h; exact absurd h (by simp)

theorem keyword_node {w : String} (h : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : Node.Ok (.atom ⟨w, .word, []⟩) := ⟨keyword_ok h, by rintro rfl; exact absurd h (by decide), by rintro rfl; exact absurd h (by decide)⟩

/-! ## Cutting a block -/

/-- Nodes that are closed come to the end or a divider of the block around them at one place. -/
theorem node_cut {a b x y : List Node} {v w : Token} (ha : Closed (wordsOf a)) (hb : Closed (wordsOf b)) (hv : isStop v.text = true) (hw : isStop w.text = true) (e : a ++ .atom v :: x = b ++ .atom w :: y) : a = b ∧ v = w ∧ x = y := by
  rcases List.append_eq_append_iff.mp e with ⟨c, rfl, e'⟩ | ⟨c, rfl, e'⟩
  · cases c with
    | nil => cases e'; exact ⟨by simp, rfl, rfl⟩
    | cons n c => cases e'; rw [wordsOf_append, words_atom] at hb; exact absurd hb (not_closed ha hv)
  · cases c with
    | nil => cases e'; exact ⟨by simp, rfl, rfl⟩
    | cons n c => cases e'; rw [wordsOf_append, words_atom] at ha; exact absurd ha (not_closed hb hw)

/-- A node with its words is where those words are. -/
theorem words_end {ms : List Node} (ok : OkAll ms) {a : List String} {more : List String} (ha : Balanced a) (hw : w ≠ "(" ∧ w ≠ ")") (e : wordsOf ms = a ++ w :: more) : ∃ ms₁ t ms₂, ms = ms₁ ++ .atom t :: ms₂ ∧ wordsOf ms₁ = a ∧ t.text = w ∧ wordsOf ms₂ = more := by
  obtain ⟨ms₁, rest, rfl, e₁, e₂⟩ := nodes_cut ok ha e
  obtain ⟨t, ms₂, rfl, ht, e₃⟩ := words_cons (okAll_append.mp ok).2 hw.1 e₂
  exact ⟨ms₁, t, ms₂, rfl, e₁, ht, e₃⟩

theorem words_cut {ms : List Node} (ok : OkAll ms) {a b c : List String} (ha : Balanced a) (hb : Balanced b) (e : wordsOf ms = a ++ (b ++ c)) : ∃ m₁ m₂ m₃, ms = m₁ ++ (m₂ ++ m₃) ∧ wordsOf m₁ = a ∧ wordsOf m₂ = b ∧ wordsOf m₃ = c := by
  obtain ⟨m₁, rest, rfl, e₁, e₂⟩ := nodes_cut ok ha e
  obtain ⟨m₂, m₃, rfl, e₂, e₃⟩ := nodes_cut (okAll_append.mp ok).2 hb e₂
  exact ⟨m₁, m₂, m₃, rfl, e₁, e₂, e₃⟩

/-- A group in brackets is one node. -/
theorem cut_group {ms : List Node} (ok : OkAll ms) {word : String} {inner more : List String} (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (balanced : Balanced inner) (e : wordsOf ms = "(" :: word :: (inner ++ ")" :: more)) :
    ∃ source u inside rest, ms = .list source (.atom u :: inside) :: rest ∧ u.text = word ∧ wordsOf inside = inner ∧ wordsOf rest = more := by
  have hw : word ≠ "(" ∧ word ≠ ")" := by constructor <;> (rintro rfl; exact absurd letter (by decide))
  obtain ⟨m₁, rest, rfl, e₁, e₂⟩ := nodes_cut ok (a := "(" :: (word :: inner ++ [")"])) (b := more) (group_part hw balanced) (by rw [e]; simp)
  obtain ⟨source, src, inside, rfl, e₃⟩ := group_node (okAll_append.mp ok).1 letter balanced e₁
  exact ⟨source, _, inside, rest, rfl, rfl, e₃, e₂⟩

theorem group_one {ms : List Node} (ok : OkAll ms) (h : IsGroup us) (e : wordsOf ms = us) : ∃ source inside, ms = [.list source inside] ∧ us = "(" :: (wordsOf inside ++ [")"]) := by
  obtain ⟨w, more, rfl, b, hw⟩ := h
  have hn : w ≠ "(" ∧ w ≠ ")" := by
    rcases start_calm hw with h | h
    · exact calm_word h
    · exact structure_words (block_next h)
  have b' : Balanced more := balanced_iff.mpr ((closing_other hn).mp (balanced_iff.mp b))
  obtain ⟨source, src, inside, rfl, rfl⟩ := group_node ok (start_letter hw) b' e
  exact ⟨source, _, rfl, by simp [words_atom]⟩

/-! ## What begins with an instruction -/

theorem not_start_bracket : isStart "(" = false ∧ isStart ")" = false := by
  have no {w : String} (h : w = "(" ∨ w = ")") : isStart w = false := by
    cases hs : isStart w with
    | false => rfl
    | true =>
      have hn : w ≠ "(" ∧ w ≠ ")" := by
        rcases start_calm hs with h | h
        · exact calm_word h
        · exact structure_words (block_next h)
      rcases h with h | h
      · exact absurd h hn.1
      · exact absurd h hn.2
  exact ⟨no (.inl rfl), no (.inr rfl)⟩

theorem start_next (h : isStart w = true) : isNext w = true := by
  rcases start_calm h with h | h
  · exact (calm_words h).1
  · exact next_of (block_next h)

theorem IsSeq.stops (h : IsSeq (wordsOf ns)) (ok : OkAll ns) (stop : Stops rest) : Stops (ns ++ rest) := by
  cases ns with
  | nil => exact stop
  | cons n ns =>
    cases n with
    | atom t =>
      rcases h.begins with e | ⟨w, more, e, hw⟩ | ⟨w, more, e, _⟩
      · cases e
      · obtain ⟨rfl, _⟩ := List.cons.inj (show t.text :: wordsOf ns = w :: more from e)
        exact next_stops ok.1.1 (start_word ok.1.1 hw) (start_next hw) _
      · exact absurd (List.cons.inj (show t.text :: wordsOf ns = "(" :: w :: more from e)).1 ok.1.2.1
    | list source inside =>
      have words : wordsOf (.list source inside :: ns) = "(" :: (wordsOf inside ++ ")" :: wordsOf ns) := words_list ..
      rcases h.begins with e | ⟨w, more, e, hw⟩ | ⟨w, more, e, hw⟩
      · rw [words] at e; cases e
      · rw [words] at e; obtain ⟨rfl, _⟩ := List.cons.inj e; rw [not_start_bracket.1] at hw; cases hw
      · rw [words] at e
        have e := (List.cons.inj e).2
        refine list_stops ?_ _
        rintro t more' rfl
        obtain ⟨rfl, _⟩ := List.cons.inj (show t.text :: (wordsOf more' ++ ")" :: wordsOf ns) = w :: more from e)
        exact ⟨calm_not (start_calm hw) (by decide), calm_not (start_calm hw) (by decide), calm_not (start_calm hw) (by decide)⟩

theorem stop_stops {v : Token} (ok : v.Ok) (h : isStop v.text = true) (rest : List Node) : Stops (.atom v :: rest) := next_stops ok (structure_word ok (stop_structure h)) (next_of (stop_structure h)) rest

theorem Repeated.again {lab : List Node} (h : Repeated name (wordsOf lab)) (ok : OkAll lab) : Again name lab := by
  obtain ⟨id?, bs?, same, each, is, e⟩ := h
  rcases id_cases same each with ⟨rfl, hb⟩ | ⟨nm, t, rfl, hb, hid⟩
  · rw [hb] at e; obtain rfl := no_words e; exact .none
  · rw [hb] at e
    obtain ⟨u, rfl, rfl, oku⟩ := atom_of ok e
    rcases is with h | rfl
    · cases h
    · exact .some (id_kind oku hid)

theorem again_nothing {lab x y : List Node} (h : Again name lab) (e : lab ++ x = y) (no : (id? y).1 = none) : lab = [] ∧ x = y := by
  cases h with
  | none => exact ⟨rfl, e⟩
  | @some t nm hk =>
    subst e
    obtain ⟨text, kind, source⟩ := t
    obtain rfl : kind = .id nm := hk
    cases no

/-! ## The tail of a block, by its first word -/

theorem Tail.first {form : Form} {is : List Instr} {i : Instr} (h : Tail J J' name form is ns i) : ∃ t more, ns = .atom t :: more ∧ isStop t.text = true := by
  cases h with
  | end_ _ e _ => exact ⟨_, _, rfl, by rw [e]; rfl⟩
  | else_ _ e _ _ _ _ => exact ⟨_, _, rfl, by rw [e]; rfl⟩
  | catch_ _ e _ _ _ _ _ => exact ⟨_, _, rfl, by rw [e]; rfl⟩
  | catchAll _ e _ _ _ _ => exact ⟨_, _, rfl, by rw [e]; rfl⟩
  | delegate _ e _ _ _ => exact ⟨_, _, rfl, by rw [e]; rfl⟩

section
variable {form : Form} {is : List Instr} {i : Instr} {tail post : List Node} {v : Token}

theorem tail_end_inv (h : Tail J J' name form is tail i) (e : .atom v :: post = tail ++ ns) (hv : v.text = "end") : ∃ lab, Again name lab ∧ i = form.close is ∧ post = lab ++ ns := by
  cases h with
  | end_ _ _ again => cases e; exact ⟨_, again, rfl, rfl⟩
  | else_ _ h _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | catch_ _ h _ _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | catchAll _ h _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | delegate _ h _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)

theorem tail_else_inv (h : Tail J J' name form is tail i) (e : .atom v :: post = tail ++ ns) (hv : v.text = "else") :
    ∃ lab next js body tail', Again name lab ∧ form.withElse is = some next ∧ Seq J' body js ∧ Tail J J' name next js tail' i ∧ post = lab ++ (body ++ (tail' ++ ns)) := by
  cases h with
  | end_ _ h _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | else_ _ _ again hf s tl => cases e; exact ⟨_, _, _, _, _, again, hf, s, tl, by simp⟩
  | catch_ _ h _ _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | catchAll _ h _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | delegate _ h _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)

theorem tail_catch_inv (h : Tail J J' name form is tail i) (e : .atom v :: post = tail ++ ns) (hv : v.text = "catch") :
    ∃ lab next js body tail' u x, Again name lab ∧ Indexed J .tagidx [u.text] x ∧ form.withCatch is = some next ∧ Seq J' body js ∧ Tail J J' name (next x) js tail' i ∧ post = lab ++ (.atom u :: (body ++ (tail' ++ ns))) := by
  cases h with
  | end_ _ h _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | else_ _ h _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | catch_ _ _ again g hf s tl => cases e; exact ⟨_, _, _, _, _, _, _, again, g, hf, s, tl, by simp⟩
  | catchAll _ h _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | delegate _ h _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)

theorem tail_all_inv (h : Tail J J' name form is tail i) (e : .atom v :: post = tail ++ ns) (hv : v.text = "catch_all") :
    ∃ lab next js body tail', Again name lab ∧ form.withCatchAll is = some next ∧ Seq J' body js ∧ Tail J J' name next js tail' i ∧ post = lab ++ (body ++ (tail' ++ ns)) := by
  cases h with
  | end_ _ h _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | else_ _ h _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | catch_ _ h _ _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | catchAll _ _ again hf s tl => cases e; exact ⟨_, _, _, _, _, again, hf, s, tl, by simp⟩
  | delegate _ h _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)

theorem tail_delegate_inv (h : Tail J J' name form is tail i) (e : .atom v :: post = tail ++ ns) (hv : v.text = "delegate") :
    ∃ lab next u l, Again name lab ∧ Indexed J .labelidx [u.text] l ∧ form.withDelegate is = some next ∧ i = next l ∧ post = lab ++ (.atom u :: ns) := by
  cases h with
  | end_ _ h _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | else_ _ h _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | catch_ _ h _ _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | catchAll _ h _ _ _ _ => cases e; rw [hv] at h; exact absurd h (by decide)
  | delegate _ _ again g hf => cases e; exact ⟨_, _, _, _, again, g, hf, rfl, by simp⟩
end

/-! ## A block, from its first word on -/

theorem Head.closed {hd : List Node} {form : Form} (h : Head J w hd form) : Closed (wordsOf hd) := by
  cases h with
  | block g => exact (block_fine g).follows
  | loop g => exact (block_fine g).follows
  | if_ g => exact (block_fine g).follows
  | try_ g => exact (block_fine g).follows
  | @table hd cl bt cs g c =>
    rw [wordsOf_append]
    refine Follows.append (block_fine g).follows ?_
    generalize wordsOf cl = us at c
    induction c with
    | nil => exact follows_nil
    | cons g _ ih => exact (clause_follows g).append ih

theorem Seq.closed {is : List Instr} (h : Seq J ns is) (ok : OkAll ns) : IsSeq (wordsOf ns) := all_closed (seq_derived h ok)

/-- What a sequence that begins with a block is, where the words up to the first end or divider of this block are known. -/
theorem block_inv {pre post : List Node} {v : Token} {js : List Instr} (ok : OkAll (.atom t :: (pre ++ .atom v :: post))) (hb : isBlockWord t.text = true) (hc : Closed (wordsOf pre)) (hv : isStop v.text = true) (h : Seq J (.atom t :: (pre ++ .atom v :: post)) js) :
    ∃ name J' lab hd body form is tail i ns js', pre = lab ++ (hd ++ body) ∧ Spec.Tlabel_ J (wordsOf lab) (name, J') ∧ Head J t.text hd form ∧ Seq J' body is ∧ Tail J J' name form is tail i ∧ Seq J ns js' ∧ .atom v :: post = tail ++ ns ∧ js = i :: js' := by
  generalize e : Node.atom t :: (pre ++ .atom v :: post) = ns at h ok
  cases h with
  | nil => cases e
  | plain _ g _ =>
    obtain ⟨e₁, _⟩ := List.cons.inj e
    have := (calm_words g.calm).2.1
    cases e₁; rw [hb] at this; cases this
  | @block _ J' t' lab hd body tail ns name form is js' i w gl gh s tl sn =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    cases e₁
    obtain ⟨v', more, rfl, hv'⟩ := tl.first
    have okb : OkAll body := (okAll_append.mp (okAll_append.mp (okAll_append.mp ok.2).2).2).1
    have c : Closed (wordsOf (lab ++ (hd ++ body))) := by
      rw [wordsOf_append, wordsOf_append]
      exact Follows.append (label_fine gl).follows (Follows.append gh.closed (s.closed okb).closed)
    obtain ⟨e₃, rfl, rfl⟩ := node_cut (b := lab ++ (hd ++ body)) (w := v') (y := more ++ ns) hc c hv hv' (by rw [e₂]; simp)
    exact ⟨name, J', lab, hd, body, form, is, _, i, ns, js', e₃, gl, gh, s, tl, sn, rfl, rfl⟩
  | folded _ _ => cases (List.cons.inj e).1

/-! ## Folded instructions: what they stand for, taken apart -/

/-- What the phrases of the grammar are as sequences. -/
def SeqOf (J : IdCtxt) (us : List String) (is : List Instr) : Prop := ∀ (I : Around) (ns : List Node), I.Fits J → OkAll ns → wordsOf ns = us → Seq J ns is
/-- The same for a folded instruction, which is one node. -/
def FoldOf (J : IdCtxt) (us : List String) (is : List Instr) : Prop := ∀ (I : Around) (inside : List Node), I.Fits J → OkAll inside → us = "(" :: (wordsOf inside ++ [")"]) → Fold J inside is
def TailOf (J J' : IdCtxt) (name : Option Name) (form : Form) (is : List Instr) (us : List String) (i : Instr) : Prop := ∀ {I I' : Around} {ns : List Node}, I.Fits J → I'.Fits J' → OkAll ns → wordsOf ns = us → Tail J J' name form is ns i

/-- What stands in the brackets of a folded instruction. -/
theorem in_brackets {us vs : List String} {inside : List Node} (e : us = "(" :: (wordsOf inside ++ [")"])) (e' : us = "(" :: (vs ++ [")"])) : wordsOf inside = vs := List.append_cancel_right (List.cons.inj (e.symm.trans e')).2

theorem closed_seq {ns : List Node} (h : IsSeq (wordsOf ns)) : Closed (wordsOf ns) := h.closed

/-- The label and the type of a block, which are read before anything else of it. -/
theorem head_apart (f : I.Fits J) {lab lab' hd hd' body body' : List Node} {name' : Option Name} {form : Form} (ok : OkAll (lab ++ (hd ++ body))) (e : lab ++ (hd ++ body) = lab' ++ (hd' ++ body')) {v : (Option Name) × IdCtxt} (gl : Spec.Tlabel_ J (wordsOf lab) v) (gl' : Spec.Tlabel_ J (wordsOf lab') (name', J'))
    (gh : Head J w hd form) (gh' : ∃ form', Head J w hd' form') (sb : IsSeq (wordsOf body)) (sb' : IsSeq (wordsOf body')) : lab = lab' ∧ hd = hd' ∧ body = body' ∧ v = (name', J') ∧ Head J w hd' form := by
  obtain ⟨form', gh'⟩ := gh'
  have ok₁ := (okAll_append.mp ok).2
  have ok' : OkAll (lab' ++ (hd' ++ body')) := by rw [← e]; exact ok
  have ok₁' := (okAll_append.mp ok').2
  have stops : Stops body := by have := sb.stops (okAll_append.mp ok₁).2 nil_stops; rwa [List.append_nil] at this
  have stops' : Stops body' := by have := sb'.stops (okAll_append.mp ok₁').2 nil_stops; rwa [List.append_nil] at this
  have noClause {b : List Node} (h : IsSeq (wordsOf b)) (ok : OkAll b) : isClause b = false := by
    cases b with
    | nil => rfl
    | cons n b =>
      cases n with
      | atom _ => rfl
      | list source inside =>
        refine list_no_clause ?_ _
        rintro t rest rfl
        have words : wordsOf (.list source (.atom t :: rest) :: b) = "(" :: t.text :: (wordsOf rest ++ ")" :: wordsOf b) := by rw [words_list, words_atom]; rfl
        rw [show wordsOf (Node.list source (Node.atom t :: rest) :: b) = _ from words] at h
        rcases h.begins with e | ⟨w, more, e, hw⟩ | ⟨w, more, e, hw⟩
        · cases e
        · obtain ⟨rfl, _⟩ := List.cons.inj e; rw [not_start_bracket.1] at hw; cases hw
        · obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj e).2; exact not_catch (start_calm hw)
  have l : (id? (hd ++ body)).1 = none := gh.no_name (okAll_append.mp ok₁).1 (index_no_name stops.index)
  have l' : (id? (hd' ++ body')).1 = none := gh'.no_name (okAll_append.mp ok₁').1 (index_no_name stops'.index)
  obtain ⟨n, K⟩ := v
  have r := label_reads f ok gl l
  have r' := label_reads f ok' gl' l'
  rw [← e] at r'
  unfold Reads at r r'; rw [r] at r'
  obtain ⟨rfl, e₂⟩ := Prod.mk.inj (Except.ok.inj r')
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
  have labs : lab = lab' := by rw [← e₃] at e; exact List.append_cancel_right e
  subst labs
  obtain rfl := Around.Fits.same (label_fits f gl) (e₂ ▸ label_fits f gl')
  have h := head_reads f ok₁ gh stops (noClause sb (okAll_append.mp ok₁).2)
  have h' := head_reads f ok₁' gh' stops' (noClause sb' (okAll_append.mp ok₁').2)
  rw [← e₃] at h'
  unfold Reads at h h'; rw [h] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h')
  obtain rfl := List.append_cancel_right e₃
  exact ⟨rfl, rfl, rfl, rfl, gh⟩

theorem closed_append {a b : List Node} (h : Closed (wordsOf a)) (h' : Closed (wordsOf b)) : Closed (wordsOf (a ++ b)) := by rw [wordsOf_append]; exact Follows.append h h'

/-- A block written out, from its nodes: `pre` is what stands in front of its instructions. -/
theorem written_block {lab hd body post : List Node} {v : Token} {form₀ : Form} {js : List Instr} {u : (Option Name) × IdCtxt} (f : I.Fits J) (ok : OkAll (.atom t :: (lab ++ (hd ++ (body ++ .atom v :: post))))) (hb : isBlockWord t.text = true) (hv : isStop v.text = true)
    (gl : Spec.Tlabel_ J (wordsOf lab) u) (gh : Head J t.text hd form₀) (sb : IsSeq (wordsOf body)) (h : Seq J (.atom t :: (lab ++ (hd ++ (body ++ .atom v :: post)))) js) :
    ∃ name J' is tail i ns js', u = (name, J') ∧ Seq J' body is ∧ Tail J J' name form₀ is tail i ∧ Seq J ns js' ∧ .atom v :: post = tail ++ ns ∧ js = i :: js' := by
  have shape : Node.atom t :: (lab ++ (hd ++ (body ++ .atom v :: post))) = .atom t :: ((lab ++ (hd ++ body)) ++ .atom v :: post) := by simp
  have c : Closed (wordsOf (lab ++ (hd ++ body))) := closed_append (label_fine gl).follows (closed_append gh.closed sb.closed)
  rw [shape] at h
  obtain ⟨name, J', lab', hd', body', form, is, tail, i, ns, js', e, gl', gh', s, tl, sn, e', rfl⟩ := block_inv (by rw [← shape]; exact ok) hb c hv h
  have okp : OkAll (lab ++ (hd ++ body)) := (okAll_append.mp (show OkAll ((lab ++ (hd ++ body)) ++ .atom v :: post) by simpa using ok.2)).1
  have okb : OkAll body' := by rw [e] at okp; exact (okAll_append.mp (okAll_append.mp okp).2).2
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := head_apart f okp e gl gl' gh ⟨form, gh'⟩ sb (s.closed okb)
  -- Both forms are what the head of this block is.
  have same : form = form₀ := by
    have noClause := (s.no_clause (rest := []) rfl)
    have stops := s.stops okb nil_stops
    rw [List.append_nil] at noClause stops
    have r := head_reads f (okAll_append.mp okp).2 gh stops noClause
    have r' := head_reads f (okAll_append.mp okp).2 gh' stops noClause
    unfold Reads at r r'; rw [r] at r'
    exact (Prod.mk.inj (Except.ok.inj r')).1.symm
  subst same
  exact ⟨name, J', is, tail, i, ns, js', rfl, s, tl, sn, e', rfl⟩

def endNode : Node := .atom ⟨"end", .word, []⟩
theorem end_ok : Node.Ok endNode := keyword_node (by decide)

theorem nothing_behind {js : List Instr} {ns : List Node} (h : Seq J ns js) (e : ns = []) : js = [] := by subst e; cases h; rfl

/-- No instructions are no nodes: what is folded has one at least. -/
theorem seq_empty {js : List Instr} {ns : List Node} (h : Seq J ns js) (e : js = []) : ns = [] := by
  cases h with
  | nil => rfl
  | plain _ _ _ => cases e
  | block _ _ _ _ _ _ => cases e
  | folded h _ =>
    have some_ := (List.append_eq_nil_iff.mp e).1
    cases h <;> simp at some_

theorem end_behind {lab ns post : List Node} (_ : Again name lab) (e : post = lab ++ ns) (no : post = []) : ns = [] := by subst no; exact (List.append_eq_nil_iff.mp e.symm).2

/-- `(block …)`, `(loop …)` and `(try_table …)` stand for the block with its `end`. -/
theorem fold_block_of {lab hd body : List Node} {form : Form} {js : List Instr} {u : (Option Name) × IdCtxt} (f : I.Fits J) (ok : OkAll (.atom t :: (lab ++ (hd ++ body)))) (hb : isBlockWord t.text = true) (no : t.text ≠ "if") (no' : t.text ≠ "try")
    (gl : Spec.Tlabel_ J (wordsOf lab) u) (gh : Head J t.text hd form) (sb : IsSeq (wordsOf body)) (h : Seq J (.atom t :: (lab ++ (hd ++ (body ++ [endNode])))) js) : Fold J (.atom t :: (lab ++ (hd ++ body))) js := by
  have ok' : OkAll (.atom t :: (lab ++ (hd ++ (body ++ [endNode])))) := by
    have : OkAll ((.atom t :: (lab ++ (hd ++ body))) ++ [endNode]) := okAll_append.mpr ⟨ok, end_ok, trivial⟩
    simpa using this
  obtain ⟨name, J', is, tail, i, ns, js', rfl, s, tl, sn, e, rfl⟩ := written_block (post := []) f ok' hb rfl gl gh sb h
  obtain ⟨lab', again, rfl, e'⟩ := tail_end_inv tl e rfl
  obtain rfl := nothing_behind sn (end_behind again e' rfl)
  exact .block (start_word ok.1.1 (start_block hb)) no no' gl gh s

/-- `(… …)` with a plain instruction stands for its operands and the instruction. -/
theorem fold_plain_of {ms ns : List Node} {i : Instr} {is js : List Instr} (f : I.Fits J) (ok : OkAll (.atom t :: (ms ++ ns))) (g : Found J (t.text :: wordsOf ms) i) (s : Seq J ns is) (h : Seq J (ns ++ .atom t :: ms) js) : Fold J (.atom t :: (ms ++ ns)) js := by
  have okm := okAll_append.mp ok.2
  have one : Seq J (.atom t :: ms) [i] := by have := Seq.plain (start_word ok.1.1 g.start) g (Seq.nil (J := J)); simpa using this
  have okt : OkAll (.atom t :: ms) := ⟨ok.1, okm.1⟩
  have stop : Stops (.atom t :: ms) := next_stops ok.1.1 (start_word ok.1.1 g.start) (start_next g.start) _
  obtain ⟨ys, rfl, s'⟩ := seq_behind f (okAll_append.mpr ⟨okm.2, okt⟩) stop s h
  obtain rfl := seq_unique f okt s' one
  exact .plain (start_word ok.1.1 g.start) g s

/-! ## Conditions of a folded `if` -/

/-- Folded instructions in front of something else are conditions. -/
theorem conditions_of {bss : List (List String)} {iss : List (List Instr)} {ms : List Node} (f : I.Fits J) (ok : OkAll ms) (same : bss.length = iss.length) (groups : ∀ bs ∈ bss, IsGroup bs) (ih : ∀ bs is, (bs, is) ∈ List.zip bss iss → FoldOf J bs is) (e : wordsOf ms = bss.flatten) :
    Conditions J ms iss.flatten := by
  induction bss generalizing iss ms with
  | nil => obtain rfl := List.length_eq_zero_iff.mp same.symm; obtain rfl := no_words e; exact .nil
  | cons bs bss hs =>
    cases iss with
    | nil => cases same
    | cons is iss =>
      have g := groups bs (List.mem_cons_self ..)
      obtain ⟨m₁, m₂, rfl, e₁, e₂⟩ := nodes_cut ok g.seq.closed.balanced e
      obtain ⟨source, inside, rfl, rfl⟩ := group_one (okAll_append.mp ok).1 g e₁
      exact .cons (ih _ is (List.mem_cons_self ..) _ _ f (okAll_append.mp ok).1.1 rfl) (hs (okAll_append.mp ok).2 (Nat.succ.inj same) (fun b hm => groups b (List.mem_cons_of_mem _ hm)) (fun b i hm => ih b i (List.mem_cons_of_mem _ hm)) e₂)

theorem conditions_seq {is : List Instr} (h : Conditions J ms is) : Seq J ms is := by
  have all : ∀ {J : IdCtxt} {ms : List Node} {is : List Instr}, Conditions J ms is → Seq J ms is := by
    intro J ms is h
    refine Conditions.rec (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ => True) (motive_4 := fun J ms is _ => Seq J ms is) (motive_5 := fun _ _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    case refine_16 => intro J; exact .nil
    case refine_17 => intro J source inside ns is js s _ _ ih; exact .folded s ih
    all_goals (intros; exact True.intro)
  exact all h

/-- `(if … (then …))`, with or without `(else …)`. -/
theorem fold_if_of {lab hd cond first : List Node} {second? : Option (List Node)} {bt : BlockType} {is js : List Instr} {u : (Option Name) × IdCtxt} {source source' : List Char} {th el : Token} (f : I.Fits J) (ht : t.text = "if") (hth : th.text = "then") (hel : el.text = "else")
    (ok : OkAll (.atom t :: (lab ++ (hd ++ (cond ++ .list source (.atom th :: first) :: (second?.map fun second => Node.list source' (.atom el :: second)).toList))))) (gl : Spec.Tlabel_ J (wordsOf lab) u) (gt : Spec.Tblocktype_ J (wordsOf hd) bt)
    (c : Conditions J cond is) (sf : IsSeq (wordsOf first)) (ss : ∀ second ∈ second?, IsSeq (wordsOf second))
    (h : Seq J (cond ++ .atom t :: (lab ++ (hd ++ (first ++ ((second?.map fun second => (Node.atom ⟨"else", .word, []⟩) :: second).getD [] ++ [endNode]))))) js) :
    Fold J (.atom t :: (lab ++ (hd ++ (cond ++ .list source (.atom th :: first) :: (second?.map fun second => Node.list source' (.atom el :: second)).toList)))) js := by
  have ok₁ := okAll_append.mp ok.2
  have ok₂ := okAll_append.mp ok₁.2
  have ok₃ := okAll_append.mp ok₂.2
  have okf : OkAll first := ok₃.2.1.2
  have hw : isBlockWord t.text = true := by rw [ht]; rfl
  have w := start_word ok.1.1 (start_block hw)
  have oke : Node.Ok (.atom ⟨"else", .word, []⟩) := keyword_node (by decide)
  have gh : Head J t.text hd (.first bt) := by rw [ht]; exact .if_ gt
  have stop : ∀ rest, Stops (.atom t :: rest) := fun rest => next_stops ok.1.1 w (next_of (block_next hw)) rest
  cases second? with
  | none =>
    have okw : OkAll (.atom t :: (lab ++ (hd ++ (first ++ [endNode])))) := ⟨ok.1, okAll_append.mpr ⟨ok₁.1, okAll_append.mpr ⟨ok₂.1, okAll_append.mpr ⟨okf, end_ok, trivial⟩⟩⟩⟩
    obtain ⟨ys, rfl, hw'⟩ := seq_behind f (rest := .atom t :: (lab ++ (hd ++ (first ++ [endNode])))) (okAll_append.mpr ⟨ok₃.1, okw⟩) (stop _) (conditions_seq c) (by simpa using h)
    obtain ⟨name, J', js, tail, i, ns, js', rfl, s, tl, sn, e, rfl⟩ := written_block (post := []) f okw hw rfl gl gh sf hw'
    obtain ⟨lab', again, rfl, e'⟩ := tail_end_inv tl e rfl
    obtain rfl := nothing_behind sn (end_behind again e' rfl)
    exact .if_ w ht gl gt c hth s
  | some second =>
    have oks : OkAll second := ok₃.2.2.1.2
    have okw : OkAll (.atom t :: (lab ++ (hd ++ (first ++ .atom ⟨"else", .word, []⟩ :: (second ++ [endNode]))))) :=
      ⟨ok.1, okAll_append.mpr ⟨ok₁.1, okAll_append.mpr ⟨ok₂.1, okAll_append.mpr ⟨okf, oke, okAll_append.mpr ⟨oks, end_ok, trivial⟩⟩⟩⟩⟩
    obtain ⟨ys, rfl, hw'⟩ := seq_behind f (rest := .atom t :: (lab ++ (hd ++ (first ++ .atom ⟨"else", .word, []⟩ :: (second ++ [endNode]))))) (okAll_append.mpr ⟨ok₃.1, okw⟩) (stop _) (conditions_seq c) (by simpa using h)
    obtain ⟨name, J', js, tail, i, ns, js', rfl, s, tl, sn, e, rfl⟩ := written_block f okw hw rfl gl gh sf hw'
    obtain ⟨lab', next, ks, body, tail', again, hf, s', tl', e'⟩ := tail_else_inv tl e rfl
    cases hf
    have q := (ss second rfl).stops (rest := [endNode]) oks (stop_stops (keyword_ok (by decide)) rfl _)
    obtain ⟨rfl, e'⟩ := again_nothing again e'.symm (index_no_name q.index)
    have e' : body ++ (tail' ++ ns) = second ++ [endNode] := e'.symm
    obtain ⟨v', more, rfl, hv'⟩ := tl'.first
    have okb : OkAll body := by
      have : OkAll (second ++ [endNode]) := okAll_append.mpr ⟨oks, end_ok, trivial⟩
      rw [← e'] at this; exact (okAll_append.mp this).1
    obtain ⟨rfl, rfl, e''⟩ := node_cut (v := v') (w := ⟨"end", .word, []⟩) (x := more ++ ns) (y := []) (s'.closed okb).closed (ss second rfl).closed hv' rfl (by simpa [endNode] using e')
    obtain ⟨lab'', again', rfl, e₃⟩ := tail_end_inv (post := []) (ns := ns) tl' (by rw [← e'']; rfl) rfl
    obtain rfl := nothing_behind sn (end_behind again' e₃ rfl)
    exact .ifElse w ht gl gt c hth s hel s'

/-! ## A folded `try` -/

def word (w : String) : Node := .atom ⟨w, .word, []⟩

/-- What a `try` has so far: its type, its instructions, and the clauses in front of the instructions that it is at, with the one of these. -/
def Form.At (form : Form) (is : List Instr) (bt : BlockType) (body : List Instr) (cs : List Clause) : Prop :=
  form = .tried bt ∧ body = is ∧ cs = [] ∨ ∃ before x, form = .caught bt body before x ∧ cs = before.reverse ++ [.CATCH x is]

section
variable {form : Form} {is body : List Instr} {bt : BlockType} {cs : List Clause}

theorem Form.At.close (h : form.At is bt body cs) : form.close is = .TRY bt body cs := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨before, x, rfl, rfl⟩ <;> simp [Form.close]

theorem Form.At.withCatch (h : form.At is bt body cs) : ∃ next, form.withCatch is = some next ∧ ∀ x js, (next x).At js bt body (cs ++ [.CATCH x js]) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨before, x, rfl, rfl⟩
  · exact ⟨_, rfl, fun x js => .inr ⟨[], x, rfl, rfl⟩⟩
  · exact ⟨_, rfl, fun y js => .inr ⟨_, y, rfl, by simp⟩⟩

theorem Form.At.withCatchAll (h : form.At is bt body cs) : form.withCatchAll is = some (.last fun js => .TRY bt body (cs ++ [.CATCH_ALL js])) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨before, x, rfl, rfl⟩ <;> simp [Form.withCatchAll]
end

/-- Clauses in brackets, and the same written out up to the end of the block. -/
inductive Written (J : IdCtxt) : List Node → List Node → Prop where
  | nil : Written J [] [endNode]
  | all {source : List Char} {c : Token} {body : List Node} : c.text = "catch_all" → IsSeq (wordsOf body) → Written J [.list source (.atom c :: body)] (word "catch_all" :: (body ++ [endNode]))
  | cons {source : List Char} {c u : Token} {x : TagIdx} {body ns ms : List Node} : c.text = "catch" → Indexed J .tagidx [u.text] x → IsSeq (wordsOf body) → Written J ns ms →
      Written J (.list source (.atom c :: .atom u :: body) :: ns) (word "catch" :: .atom u :: (body ++ ms))

theorem Written.first {ns ms : List Node} (h : Written J ns ms) : ∃ v post, ms = .atom v :: post ∧ isStop v.text = true ∧ v.Ok := by
  cases h with
  | nil => exact ⟨_, _, rfl, rfl, keyword_ok (by decide)⟩
  | all _ _ => exact ⟨_, _, rfl, rfl, keyword_ok (by decide)⟩
  | cons _ _ _ _ => exact ⟨_, _, rfl, rfl, keyword_ok (by decide)⟩

/-- What the tail of a `try` is whose clauses are written out. -/
theorem written_inv {ns ms tail post : List Node} {form : Form} {is body : List Instr} {bt : BlockType} {cs₀ : List Clause} {i : Instr} (h : Written J ns ms) (ok : OkAll ms) (at_ : form.At is bt body cs₀) (tl : Tail J J' name form is tail i) (e : ms = tail ++ post) :
    ∃ cs, Caught J J' ns cs ∧ post = [] ∧ i = .TRY bt body (cs₀ ++ cs) := by
  induction h generalizing tail form is cs₀ with
  | nil =>
    obtain ⟨lab, again, rfl, e'⟩ := tail_end_inv tl e rfl
    exact ⟨[], .nil, end_behind again e' rfl, by rw [at_.close]; simp⟩
  | @all source c inner hc s =>
    obtain ⟨lab, next, js, inner', tail', again, hf, s', tl', e'⟩ := tail_all_inv tl e rfl
    rw [at_.withCatchAll] at hf; cases hf
    have oki := okAll_append.mp ok.2
    have q := s.stops (rest := [endNode]) oki.1 (stop_stops (keyword_ok (by decide)) rfl _)
    obtain ⟨rfl, e'⟩ := again_nothing again e'.symm (index_no_name q.index)
    have e' : inner' ++ (tail' ++ post) = inner ++ [endNode] := e'.symm
    obtain ⟨v, more, rfl, hv⟩ := tl'.first
    have ok' : OkAll inner' := by have := ok.2; rw [← e'] at this; exact (okAll_append.mp this).1
    obtain ⟨rfl, rfl, e''⟩ := node_cut (v := v) (w := ⟨"end", .word, []⟩) (x := more ++ post) (y := []) (s'.closed ok').closed s.closed hv rfl (by simpa [endNode] using e')
    obtain ⟨lab', again', rfl, e₃⟩ := tail_end_inv (post := []) (ns := post) tl' (by rw [← e'']; rfl) rfl
    exact ⟨[.CATCH_ALL js], .catchAll hc s', end_behind again' e₃ rfl, by simp [Form.close]⟩
  | @cons source c u x inner ns ms hc g s w ih =>
    obtain ⟨lab, next, js, inner', tail', u', x', again, g', hf, s', tl', e'⟩ := tail_catch_inv tl e rfl
    obtain ⟨next', hf', at'⟩ := at_.withCatch
    rw [hf] at hf'; cases hf'
    have oki := okAll_append.mp ok.2.2
    obtain ⟨v, more, rfl, hv, okv⟩ := w.first
    have q := s.stops (rest := .atom v :: more) oki.1 (stop_stops okv hv _)
    -- The label isn't there once more, since behind the tag no index follows.
    have nothing : lab = [] := by
      cases again with
      | none => rfl
      | @some t nm hk =>
        exfalso
        have e' : inner ++ .atom v :: more = .atom u' :: (inner' ++ (tail' ++ post)) := (List.cons.inj e').2
        have oku : u'.Ok := by have := ok.2.2; rw [e'] at this; exact this.1.1
        have := index_first oku (indexed_iff.mp g') (inner' ++ (tail' ++ post))
        rw [← e', q.index] at this; cases this
    subst nothing
    obtain ⟨e₁, e₂⟩ := List.cons.inj (show Node.atom u :: (inner ++ .atom v :: more) = .atom u' :: (inner' ++ (tail' ++ post)) from e')
    cases e₁
    obtain ⟨v', more', rfl, hv'⟩ := tl'.first
    have ok' : OkAll inner' := by have := ok.2.2; rw [e₂] at this; exact (okAll_append.mp this).1
    obtain ⟨rfl, rfl, rfl⟩ := node_cut (v := v) (w := v') (x := more) (y := more' ++ post) s.closed (s'.closed ok').closed hv hv' e₂
    obtain ⟨cs, caught, rfl, rfl⟩ := ih oki.2 (at' x' js) tl' rfl
    exact ⟨.CATCH x' js :: cs, .catch_ hc g' s' caught, rfl, by simp⟩

/-- The clauses of the grammar in brackets are so written. -/
theorem written_of {as bs : List (List String)} {xs : List TagIdx} {ns : List Node} {vs vs' : List String} (ok : OkAll ns) (l : as.length = xs.length) (l' : as.length = bs.length) (h₁ : ∀ a x, (a, x) ∈ List.zip as xs → Spec.Ttagidx_ J a x) (h₂ : ∀ b ∈ bs, IsSeq b)
    (e : wordsOf ns = ((List.zip as bs).map fun (a, b) => ["(", "catch"] ++ a ++ b ++ [")"]).flatten ++ vs) (base : ∀ ms, OkAll ms → wordsOf ms = vs → ∃ ms', Written J ms ms' ∧ OkAll ms' ∧ wordsOf ms' = vs') :
    ∃ ms', Written J ns ms' ∧ OkAll ms' ∧ wordsOf ms' = ((List.zip as bs).map fun (a, b) => ["catch"] ++ a ++ b).flatten ++ vs' := by
  induction as generalizing xs bs ns with
  | nil => exact base ns ok e
  | cons a as ih =>
    cases xs with
    | nil => cases l
    | cons x xs => cases bs with
      | nil => cases l'
      | cons b bs =>
        have g : Indexed J .tagidx a x := h₁ a x (List.mem_cons_self ..)
        have s := h₂ b (List.mem_cons_self ..)
        obtain ⟨w, rfl, hw, _⟩ := g.word
        obtain ⟨source, c, inside, rest, rfl, hc, e₁, e₂⟩ := cut_group (word := "catch") (inner := [w] ++ b) (more := ((List.zip as bs).map fun (a, b) => ["(", "catch"] ++ a ++ b ++ [")"]).flatten ++ vs) ok (by decide)
          ((index_balanced g).append s.closed.balanced) (by rw [e]; simp)
        have oki : OkAll inside := ok.1.2
        obtain ⟨u, body, rfl, rfl, rfl⟩ := words_cons oki hw e₁
        obtain ⟨ms', wr, ok', e'⟩ := ih (xs := xs) (bs := bs) ok.2 (Nat.succ.inj l) (Nat.succ.inj l') (fun a x hm => h₁ a x (List.mem_cons_of_mem _ hm)) (fun b hm => h₂ b (List.mem_cons_of_mem _ hm)) e₂
        exact ⟨_, .cons hc g s wr, ⟨keyword_node (by decide), oki.1, okAll_append.mpr ⟨oki.2, ok'⟩⟩, by simp [word, words_atom, wordsOf_append, e']⟩

/-- `(try … (do …) …)` with clauses. -/
theorem fold_try_of {lab hd body clauses ms : List Node} {d : Token} {bt : BlockType} {js : List Instr} {u : (Option Name) × IdCtxt} {source : List Char} (f : I.Fits J) (ht : t.text = "try") (hd' : d.text = "do") (ok : OkAll (.atom t :: (lab ++ (hd ++ (.list source (.atom d :: body) :: clauses)))))
    (okm : OkAll ms) (gl : Spec.Tlabel_ J (wordsOf lab) u) (gt : Spec.Tblocktype_ J (wordsOf hd) bt) (sb : IsSeq (wordsOf body)) (wr : Written J clauses ms) (h : Seq J (.atom t :: (lab ++ (hd ++ (body ++ ms)))) js) :
    Fold J (.atom t :: (lab ++ (hd ++ (.list source (.atom d :: body) :: clauses)))) js := by
  have ok₁ := okAll_append.mp ok.2
  have ok₂ := okAll_append.mp ok₁.2
  have hw : isBlockWord t.text = true := by rw [ht]; rfl
  have w := start_word ok.1.1 (start_block hw)
  have gh : Head J t.text hd (.tried bt) := by rw [ht]; exact .try_ gt
  obtain ⟨v, post, rfl, hv, _⟩ := wr.first
  have okw : OkAll (.atom t :: (lab ++ (hd ++ (body ++ .atom v :: post)))) := ⟨ok.1, okAll_append.mpr ⟨ok₁.1, okAll_append.mpr ⟨ok₂.1, okAll_append.mpr ⟨ok₂.2.1.2, okm⟩⟩⟩⟩
  obtain ⟨name, J', is, tail, i, ns, js', rfl, s, tl, sn, e, rfl⟩ := written_block f okw hw hv gl gh sb h
  obtain ⟨cs, caught, rfl, rfl⟩ := written_inv wr okm (.inl ⟨rfl, rfl, rfl⟩) tl e
  obtain rfl := nothing_behind sn rfl
  exact .try_ w ht gl gt hd' s (by simpa using caught)

/-- `(try … (do …) (delegate …))`. -/
theorem fold_delegate_of {lab hd body : List Node} {d del z : Token} {bt : BlockType} {js : List Instr} {u : (Option Name) × IdCtxt} {source source' : List Char} (f : I.Fits J) (ht : t.text = "try") (hd' : d.text = "do") (hdel : del.text = "delegate")
    (ok : OkAll (.atom t :: (lab ++ (hd ++ [.list source (.atom d :: body), .list source' [.atom del, .atom z]])))) (gl : Spec.Tlabel_ J (wordsOf lab) u) (gt : Spec.Tblocktype_ J (wordsOf hd) bt) (sb : IsSeq (wordsOf body))
    (h : Seq J (.atom t :: (lab ++ (hd ++ (body ++ word "delegate" :: [.atom z])))) js) : Fold J (.atom t :: (lab ++ (hd ++ [.list source (.atom d :: body), .list source' [.atom del, .atom z]]))) js := by
  have ok₁ := okAll_append.mp ok.2
  have ok₂ := okAll_append.mp ok₁.2
  have hw : isBlockWord t.text = true := by rw [ht]; rfl
  have w := start_word ok.1.1 (start_block hw)
  have gh : Head J t.text hd (.tried bt) := by rw [ht]; exact .try_ gt
  have okw : OkAll (.atom t :: (lab ++ (hd ++ (body ++ word "delegate" :: [.atom z])))) := ⟨ok.1, okAll_append.mpr ⟨ok₁.1, okAll_append.mpr ⟨ok₂.1, okAll_append.mpr ⟨ok₂.2.1.2, keyword_node (by decide), ok₂.2.2.1.2.1, trivial⟩⟩⟩⟩
  obtain ⟨name, J', is, tail, i, ns, js', rfl, s, tl, sn, e, rfl⟩ := written_block f okw hw rfl gl gh sb h
  obtain ⟨lab', next, z', l, again, g, hf, rfl, e'⟩ := tail_delegate_inv tl e rfl
  cases hf
  cases again with
  | none =>
    cases e'
    obtain rfl := nothing_behind sn rfl
    exact .delegate w ht gl gt hd' s hdel g
  | some _ => exact absurd (congrArg List.length e') (by simp)

/-! ## Blocks that are written out -/

theorem cut_list {ms : List Node} (ok : OkAll ms) {a b : List String} (ha : Balanced a) (e : wordsOf ms = a ++ b) : ∃ m₁ m₂, ms = m₁ ++ m₂ ∧ OkAll m₁ ∧ OkAll m₂ ∧ wordsOf m₁ = a ∧ wordsOf m₂ = b := by
  obtain ⟨m₁, m₂, rfl, e₁, e₂⟩ := nodes_cut ok ha e
  exact ⟨m₁, m₂, rfl, (okAll_append.mp ok).1, (okAll_append.mp ok).2, e₁, e₂⟩

theorem cut_token {ms : List Node} (ok : OkAll ms) {w : String} {more : List String} (hw : w ≠ "(" ∧ w ≠ ")") (e : wordsOf ms = w :: more) : ∃ t m₂, ms = .atom t :: m₂ ∧ Node.Ok (.atom t) ∧ OkAll m₂ ∧ t.text = w ∧ wordsOf m₂ = more := by
  obtain ⟨t, m₂, rfl, ht, e₂⟩ := words_cons ok hw.1 e
  exact ⟨t, m₂, rfl, ok.1, ok.2, ht, e₂⟩

/-- The nodes of a block that is written out: its first word, its label, its type and what is behind them. -/
theorem cut_head {ms : List Node} (ok : OkAll ms) {w : String} {bs bs_1 more : List String} {u : (Option Name) × IdCtxt} {bt : BlockType} (hw : isBlockWord w = true) (gl : Spec.Tlabel_ J bs u) (gt : Spec.Tblocktype_ J bs_1 bt) (e : wordsOf ms = w :: (bs ++ (bs_1 ++ more))) :
    ∃ t lab hd rest, ms = .atom t :: (lab ++ (hd ++ rest)) ∧ Node.Ok (.atom t) ∧ OkAll lab ∧ OkAll hd ∧ OkAll rest ∧ t.text = w ∧ wordsOf lab = bs ∧ wordsOf hd = bs_1 ∧ wordsOf rest = more := by
  obtain ⟨t, m, rfl, okt, okm, ht, e⟩ := cut_token ok (structure_words (block_next hw)) e
  obtain ⟨lab, m, rfl, okl, okm, el, e⟩ := cut_list okm (label_fine gl).balanced e
  obtain ⟨hd, rest, rfl, okh, okr, eh, e⟩ := cut_list okm (block_fine gt).balanced e
  exact ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, el, eh, e⟩

/-- The label once more, in nodes. -/
theorem repeated_again {lab : List Node} {id? : Option Name} {bs? : Option (List String)} (ok : OkAll lab) (e₁ : id?.isSome = bs?.isSome) (e₂ : ∀ nm bs, (nm, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs nm) (e₃ : id? = none ∨ id? = name) (e : wordsOf lab = bs?.getD []) : Again name lab :=
  Repeated.again ⟨id?, bs?, e₁, e₂, e₃, e⟩ ok

theorem ok_join {a b : List Node} (h : OkAll a) (h' : OkAll b) : OkAll (a ++ b) := okAll_append.mpr ⟨h, h'⟩

/-- A block with its tail is a sequence. -/
theorem one_block {lab hd body tail : List Node} {form : Form} {is : List Instr} {i : Instr} (okt : Node.Ok (.atom t)) (hw : isBlockWord t.text = true) (gl : Spec.Tlabel_ J (wordsOf lab) (name, J')) (gh : Head J t.text hd form) (s : Seq J' body is)
    (tl : Tail J J' name form is tail i) : Seq J (.atom t :: (lab ++ (hd ++ (body ++ tail)))) [i] := by
  have := Seq.block (start_word okt.1 (start_block hw)) gl gh s tl (Seq.nil (J := J))
  simpa using this

theorem end_tail {lab : List Node} {form : Form} {is : List Instr} {v : Token} (okv : Node.Ok (.atom v)) (hv : v.text = "end") (again : Again name lab) : Tail J J' name form is (.atom v :: lab) (form.close is) :=
  .end_ (structure_word okv.1 (by rw [hv]; decide)) hv again

/-- The clauses of a `try` that is written out. -/
theorem catches_tail {cl : List String} {cs : List Clause} (h : Catches J (fun us is => IsSeq us ∧ SeqOf J' us is) name cl cs) {ms : List Node} {more : List String} {form : Form} {is body : List Instr} {bt : BlockType} {cs₀ : List Clause} {i : Instr} (f' : I'.Fits J')
    (ok : OkAll ms) (e : wordsOf ms = cl ++ more) (at_ : form.At is bt body cs₀) (last : ∀ {ms form is}, OkAll ms → wordsOf ms = more → form.At is bt body (cs₀ ++ cs) → Tail J J' name form is ms i) : Tail J J' name form is ms i := by
  induction h generalizing ms form is cs₀ with
  | nil => exact last ok e (by simpa using at_)
  | @cons again xs bs rest x js cs r g s _ ih =>
    obtain ⟨next, hf, at'⟩ := at_.withCatch
    have rb : Fine again := by obtain ⟨_, _, e₁, e₂, _, rfl⟩ := r; exact repeated_fine e₁ e₂
    obtain ⟨t, m, rfl, okt, okm, ht, e1'⟩ := cut_token ok (w := "catch") (by decide) (by rw [e]; rfl)
    obtain ⟨lab, m, rfl, okl, okm, el, e2'⟩ := cut_list okm rb.balanced (b := xs ++ (bs ++ (rest ++ more))) (by rw [e1']; simp)
    obtain ⟨tg, m', rfl, okg, okm', eg, e3'⟩ := cut_list okm (index_balanced (s := .tagidx) g) e2'
    obtain ⟨u, rfl, g', _⟩ := indexed_node (s := .tagidx) (rest := []) (ok_join okg trivial) eg g
    obtain ⟨inner, last', rfl, okb, okr, eb, e4'⟩ := cut_list okm' s.1.closed.balanced e3'
    have again' : Again name lab := Repeated.again (by rw [el]; exact r) okl
    have := Tail.catch_ (structure_word okt.1 (by rw [ht]; decide)) ht again' g' hf (s.2 _ _ f' okb eb) (ih okr e4' (at' x js) fun ok e h => last ok e (by simpa using h))
    simpa using this

/-- spec 016 FR2: what the grammar derives is a sequence of instructions. -/
theorem derived_seq {us : List String} {is : List Instr} (h : Spec.Tinstrs_ J us is) : SeqOf J us is := by
  have fits {I : Around} {J K : IdCtxt} {us : List String} {nm : Option Name} (f : I.Fits J) (gl : Spec.Tlabel_ J us (nm, K)) := label_fits f gl
  have all := @Spec.Tinstrs_.rec (fun J us is _ => FoldOf J us is) (fun J us i _ => SeqOf J us [i]) (fun J us is _ => SeqOf J us is) (fun J us i _ => SeqOf J us [i])
    ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20 ?c21
  · exact all h
  case c1 =>
    intro J bs i bs_1 is js g _ _ ih ih' I inside f ok e
    have h := plain_words.mp g
    have first : ∃ w more, bs = w :: more := by cases h <;> exact ⟨_, _, rfl⟩
    obtain ⟨w, more, rfl⟩ := first
    have e1' : wordsOf inside = w :: (more ++ bs_1) := in_brackets e (by simp)
    obtain ⟨t, m, rfl, okt, okm, rfl, e2'⟩ := cut_token ok (calm_word h.calm) e1'
    obtain ⟨ms, ns, rfl, okms, okns, rfl, rfl⟩ := cut_list okm h.fine.balanced e2'
    exact fold_plain_of f ok h (ih _ _ f okns rfl) (ih' _ _ f (ok_join okns ⟨okt, okms⟩) (by simp [wordsOf_append, words_atom]))
  case c2 =>
    intro J K bs v bs_1 bt bs_2 is js gl gt s _ _ ih' I inside f ok e
    have e1' : wordsOf inside = "block" :: (bs ++ (bs_1 ++ bs_2)) := in_brackets e (by simp)
    obtain ⟨t, lab, hd, body, rfl, okt, okl, okh, okb, ht, rfl, rfl, rfl⟩ := cut_head ok rfl gl gt e1'
    have hw : isBlockWord t.text = true := by rw [ht]; rfl
    exact fold_block_of f ok hw (by rw [ht]; decide) (by rw [ht]; decide) gl (by rw [ht]; exact .block gt) (all_closed s)
      (ih' _ _ f ⟨okt, ok_join okl (ok_join okh (ok_join okb ⟨end_ok, trivial⟩))⟩ (by simp [wordsOf_append, words_atom, ht, endNode, words_nil]))
  case c3 =>
    intro J K bs v bs_1 bt bs_2 is js gl gt s _ _ ih' I inside f ok e
    have e1' : wordsOf inside = "loop" :: (bs ++ (bs_1 ++ bs_2)) := in_brackets e (by simp)
    obtain ⟨t, lab, hd, body, rfl, okt, okl, okh, okb, ht, rfl, rfl, rfl⟩ := cut_head ok rfl gl gt e1'
    have hw : isBlockWord t.text = true := by rw [ht]; rfl
    exact fold_block_of f ok hw (by rw [ht]; decide) (by rw [ht]; decide) gl (by rw [ht]; exact .loop gt) (all_closed s)
      (ih' _ _ f ⟨okt, ok_join okl (ok_join okh (ok_join okb ⟨end_ok, trivial⟩))⟩ (by simp [wordsOf_append, words_atom, ht, endNode, words_nil]))
  case c4 =>
    intro J is K js? bs v bs_1 bt bs_2s iss bs_3 bs_4? ks gl gt same each s opt sopt _ ih _ _ ih' I inside f ok e
    have groups : ∀ b ∈ bs_2s, IsGroup b := fun b hb => by obtain ⟨i, hi⟩ := mem_zip_of same.symm hb; exact fold_group (each b i (mem_zip_swap hi))
    have cb : Balanced bs_2s.flatten := (IsSeq.flatten fun b hb => (groups b hb).seq).closed.balanced
    have e1' : wordsOf inside = "if" :: (bs ++ (bs_1 ++ (bs_2s.flatten ++ ("(" :: "then" :: (bs_3 ++ ")" :: (bs_4?.map fun bs_4 => ["(", "else"] ++ bs_4 ++ [")"]).getD []))))) := in_brackets e (by simp)
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e2'⟩ := cut_head ok rfl gl gt e1'
    obtain ⟨cond, rest, rfl, okc, okr, ec, e3'⟩ := cut_list okr cb e2'
    obtain ⟨source, th, first, rest, rfl, hth, rfl, e4'⟩ := cut_group okr (by decide) (all_closed s).closed.balanced e3'
    have c := conditions_of f okc same groups ih ec
    have hif : isBlockWord t.text = true := by rw [ht]; rfl
    cases bs_4? with
    | none =>
      obtain rfl := no_words e4'
      exact fold_if_of (second? := none) (source' := []) (el := ⟨"else", .word, []⟩) f ht hth rfl ok gl gt c (all_closed s) nofun
        (ih' _ _ f (ok_join okc ⟨okt, ok_join okl (ok_join okh (ok_join okr.1.2 ⟨end_ok, trivial⟩))⟩) (by simp [wordsOf_append, words_atom, ht, endNode, words_nil, ec]))
    | some bs_4 =>
      cases js? with
      | none => cases opt
      | some js =>
        have s' := sopt js bs_4 (by simp [zip?])
        obtain ⟨source', el, second, rest, rfl, hel, rfl, e5'⟩ := cut_group (more := []) okr.2 (word := "else") (by decide) (all_closed s').closed.balanced (by rw [e4']; simp)
        obtain rfl := no_words e5'
        exact fold_if_of (second? := some second) f ht hth hel ok gl gt c (all_closed s) (fun _ h => by cases h; exact all_closed s')
          (ih' _ _ f (ok_join okc ⟨okt, ok_join okl (ok_join okh (ok_join okr.1.2 ⟨keyword_node (by decide), ok_join okr.2.1.2 ⟨end_ok, trivial⟩⟩))⟩) (by simp [wordsOf_append, words_atom, ht, endNode, words_nil, ec]))
  case c5 =>
    intro J is K iss bs v bs_1 bt bs_2 bs_3s xs bs_4s js gl gt s l₁ l₂ l₃ h₁ h₂ _ _ _ ih' I inside f ok e
    have e1' : wordsOf inside = "try" :: (bs ++ (bs_1 ++ ("(" :: "do" :: (bs_2 ++ ")" :: (((List.zip bs_3s bs_4s).map fun (a, b) => ["(", "catch"] ++ a ++ b ++ [")"]).flatten ++ []))))) := in_brackets e (by simp)
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e2'⟩ := cut_head ok rfl gl gt e1'
    obtain ⟨source, d, body, clauses, rfl, hd', rfl, e3'⟩ := cut_group okr (by decide) (all_closed s).closed.balanced e2'
    obtain ⟨ms, wr, okm, em⟩ := written_of (vs' := ["end"]) okr.2 (by omega) (by omega) h₁ (fun b hb => by obtain ⟨i, hi⟩ := mem_zip_of (as := iss) (by omega) hb; exact all_closed (h₂ i b hi)) e3'
      (fun ms _ e => by obtain rfl := no_words e; exact ⟨_, .nil, ⟨end_ok, trivial⟩, rfl⟩)
    exact fold_try_of f ht hd' ok okm gl gt (all_closed s) wr (ih' _ _ f ⟨okt, ok_join okl (ok_join okh (ok_join okr.1.2 okm))⟩ (by simp [wordsOf_append, words_atom, ht, em]))
  case c6 =>
    intro J is K iss is' bs v bs_1 bt bs_2 bs_3s xs bs_4s bs_5 js gl gt s l₁ l₂ l₃ h₁ h₂ s' _ _ _ _ ih' I inside f ok e
    have e1' : wordsOf inside = "try" :: (bs ++ (bs_1 ++ ("(" :: "do" :: (bs_2 ++ ")" :: (((List.zip bs_3s bs_4s).map fun (a, b) => ["(", "catch"] ++ a ++ b ++ [")"]).flatten ++ "(" :: "catch_all" :: (bs_5 ++ ")" :: [])))))) := in_brackets e (by simp)
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e2'⟩ := cut_head ok rfl gl gt e1'
    obtain ⟨source, d, body, clauses, rfl, hd', rfl, e3'⟩ := cut_group okr (by decide) (all_closed s).closed.balanced e2'
    obtain ⟨ms, wr, okm, em⟩ := written_of (vs' := "catch_all" :: (bs_5 ++ ["end"])) okr.2 (by omega) (by omega) h₁ (fun b hb => by obtain ⟨i, hi⟩ := mem_zip_of (as := iss) (by omega) hb; exact all_closed (h₂ i b hi)) e3'
      (fun ms ok e => by
        obtain ⟨source, c, last, rest, rfl, hc, rfl, e4'⟩ := cut_group ok (by decide) (all_closed s').closed.balanced e
        obtain rfl := no_words e4'
        exact ⟨_, .all hc (all_closed s'), ⟨keyword_node (by decide), ok_join ok.1.2 ⟨end_ok, trivial⟩⟩, by simp [word, words_atom, wordsOf_append, endNode, words_nil]⟩)
    exact fold_try_of f ht hd' ok okm gl gt (all_closed s) wr (ih' _ _ f ⟨okt, ok_join okl (ok_join okh (ok_join okr.1.2 okm))⟩ (by simp [wordsOf_append, words_atom, ht, em]))
  case c7 =>
    intro J K bs v bs_1 bt bs_2 is bs_3 l js gl gt s g _ _ ih' I inside f ok e
    have e1' : wordsOf inside = "try" :: (bs ++ (bs_1 ++ ("(" :: "do" :: (bs_2 ++ ")" :: ("(" :: "delegate" :: (bs_3 ++ ")" :: [])))))) := in_brackets e (by simp)
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e2'⟩ := cut_head ok rfl gl gt e1'
    obtain ⟨source, d, body, rest, rfl, hd', rfl, e3'⟩ := cut_group okr (by decide) (all_closed s).closed.balanced e2'
    obtain ⟨source', del, inner, rest, rfl, hdel, rfl, e4'⟩ := cut_group okr.2 (by decide) (index_balanced (s := .labelidx) g) e3'
    obtain rfl := no_words e4'
    obtain ⟨z, rfl, _, _⟩ := indexed_node (s := .labelidx) (rest := []) (ms := inner) (by simpa using okr.2.1.2) rfl g
    exact fold_delegate_of f ht hd' hdel ok gl gt (all_closed s) (ih' _ _ f ⟨okt, ok_join okl (ok_join okh (ok_join okr.1.2 ⟨keyword_node (by decide), okr.2.1.2.1, trivial⟩))⟩ (by simp [wordsOf_append, words_atom, ht, word, words_nil]))
  case c8 =>
    intro J K bs v bs_1 bt bs_2s cs bs_3 is js gl gt same each s _ _ ih' I inside f ok e
    have cb : Balanced bs_2s.flatten := flatten_balanced fun us hm => by obtain ⟨c, hc⟩ := mem_zip_of same.symm hm; exact clause_whole (each us c (mem_zip_swap hc))
    have e1' : wordsOf inside = "try_table" :: (bs ++ (bs_1 ++ (bs_2s.flatten ++ bs_3))) := in_brackets e (by simp)
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e2'⟩ := cut_head ok rfl gl gt e1'
    obtain ⟨cl, body, rfl, okc, okb, ec, rfl⟩ := cut_list okr cb e2'
    have hw : isBlockWord t.text = true := by rw [ht]; rfl
    have c : Clauses J (wordsOf cl) cs := clauses_iff.mpr ⟨bs_2s, ec, same.symm, fun c b hm => each b c (mem_zip_swap hm)⟩
    have okw : OkAll (.atom t :: (lab ++ (hd ++ (cl ++ (body ++ [endNode]))))) := ⟨okt, ok_join okl (ok_join okh (ok_join okc (ok_join okb ⟨end_ok, trivial⟩)))⟩
    have := fold_block_of (hd := hd ++ cl) f (by simpa using ok) hw (by rw [ht]; decide) (by rw [ht]; decide) gl (by rw [ht]; exact .table gt c) (all_closed s)
      (ih' _ _ f (by simpa using okw) (by simp [wordsOf_append, words_atom, ht, endNode, words_nil, ec]))
    simpa using this
  case c9 =>
    intro J i bs g I ns f ok e
    have h := plain_words.mp g
    have first : ∃ w more, bs = w :: more := by cases h <;> exact ⟨_, _, rfl⟩
    obtain ⟨w, more, rfl⟩ := first
    obtain ⟨t, m, rfl, okt, okm, rfl, rfl⟩ := cut_token ok (calm_word h.calm) e
    have := Seq.plain (start_word okt.1 h.start) h (Seq.nil (J := J))
    simpa using this
  case c10 => intro J i bs _ ih; exact ih
  case c11 =>
    intro J ins bss same each ih I ns f ok e
    induction ins generalizing bss ns with
    | nil => obtain rfl := List.length_eq_zero_iff.mp same.symm; obtain rfl := no_words e; exact .nil
    | cons i ins hs =>
      cases bss with
      | nil => cases same
      | cons bs bss =>
        have b : IsSeq bs := all_closed (derived_one (each i bs (List.mem_cons_self ..)))
        obtain ⟨m₁, m₂, rfl, ok₁, ok₂, e₁, e₂⟩ := cut_list ok b.closed.balanced e
        exact (ih i bs (List.mem_cons_self ..) _ _ f ok₁ e₁).append (hs (Nat.succ.inj same) (fun i b hm => each i b (List.mem_cons_of_mem _ hm)) (fun i b hm => ih i b (List.mem_cons_of_mem _ hm)) _ ok₂ e₂)
  case c12 =>
    intro J is js bs bs_1 g _ ih ih' I ns f ok e
    have b := fold_group g
    obtain ⟨m₁, m₂, rfl, ok₁, ok₂, e₁, e₂⟩ := cut_list ok b.seq.closed.balanced e
    obtain ⟨source, inside, rfl, e₃⟩ := group_one ok₁ b e₁
    exact .folded (ih _ _ f ok₁.1 e₃) (ih' _ _ f ok₂ e₂)
  case c13 =>
    intro J i js bs bs_1 g _ ih ih' I ns f ok e
    have b : IsSeq bs := all_closed (derived_one g)
    obtain ⟨m₁, m₂, rfl, ok₁, ok₂, e₁, e₂⟩ := cut_list ok b.closed.balanced e
    exact (ih _ _ f ok₁ e₁).append (ih' _ _ f ok₂ e₂)
  case c14 =>
    intro J bt is id? K id'? bs bs_1 bs_2 bs_3? gl gt s e₁ e₂ e₃ ih I ns f ok e
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e1'⟩ := cut_head (w := "block") (more := bs_2 ++ "end" :: bs_3?.getD []) ok rfl gl gt (by rw [e]; simp)
    obtain ⟨body, rest, rfl, okb, okr, rfl, e2'⟩ := cut_list okr (all_closed s).closed.balanced e1'
    obtain ⟨v, lab', rfl, okv, okl', hv, e3'⟩ := cut_token okr (by decide) e2'
    exact one_block okt (by rw [ht]; rfl) gl (by rw [ht]; exact .block gt) (ih _ _ (fits f gl) okb rfl) (end_tail okv hv (repeated_again okl' e₁ e₂ e₃ e3'))
  case c15 =>
    intro J bt is id? K id'? bs bs_1 bs_2 bs_3? gl gt s e₁ e₂ e₃ ih I ns f ok e
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e1'⟩ := cut_head (w := "loop") (more := bs_2 ++ "end" :: bs_3?.getD []) ok rfl gl gt (by rw [e]; simp)
    obtain ⟨body, rest, rfl, okb, okr, rfl, e2'⟩ := cut_list okr (all_closed s).closed.balanced e1'
    obtain ⟨v, lab', rfl, okv, okl', hv, e3'⟩ := cut_token okr (by decide) e2'
    exact one_block okt (by rw [ht]; rfl) gl (by rw [ht]; exact .loop gt) (ih _ _ (fits f gl) okb rfl) (end_tail okv hv (repeated_again okl' e₁ e₂ e₃ e3'))
  case c16 =>
    intro J bt is js id? K id_1? id_2? bs bs_1 bs_2 bs_3? bs_4 bs_5? gl gt s e₁ e₂ s' e₁' e₂' e₃ e₃' ih ih' I ns f ok e
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e1'⟩ := cut_head (w := "if") (more := bs_2 ++ "else" :: (bs_3?.getD [] ++ (bs_4 ++ "end" :: bs_5?.getD []))) ok rfl gl gt (by rw [e]; simp)
    obtain ⟨body, rest, rfl, okb, okr, rfl, e2'⟩ := cut_list okr (all_closed s).closed.balanced e1'
    obtain ⟨el, rest, rfl, oke, okr, hel, e3'⟩ := cut_token okr (by decide) e2'
    obtain ⟨lab', rest, rfl, okl', okr, el', e4'⟩ := cut_list okr (repeated_fine e₁ e₂).balanced e3'
    obtain ⟨second, rest, rfl, oks, okr, rfl, e5'⟩ := cut_list okr (all_closed s').closed.balanced e4'
    obtain ⟨v, lab'', rfl, okv, okl'', hv, e6'⟩ := cut_token okr (by decide) e5'
    have tl := Tail.else_ (J := J) (form := .first bt) (is := is) (structure_word oke.1 (by rw [hel]; decide)) hel (repeated_again okl' e₁ e₂ e₃ el') rfl (ih' _ _ (fits f gl) oks rfl) (end_tail okv hv (repeated_again okl'' e₁' e₂' e₃' e6'))
    have := one_block okt (by rw [ht]; rfl) gl (by rw [ht]; exact .if_ gt) (ih _ _ (fits f gl) okb rfl) tl
    simpa [Form.close] using this
  case c17 =>
    intro J bt is iss xs id? K ids id_2? bs bs_1 bs_2 as bs_4s bs_5s bs_6? gl gt s l₁ l₂ l₃ l₄ l₅ h₁ h₂ h₃ h₄ e₁ e₂ h₅ e₃ _ ih ihs I ns f ok e
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e1'⟩ := cut_head (w := "try")
      (more := bs_2 ++ (((List.zip as (List.zip bs_4s bs_5s)).map fun (a, b, b') => ["catch"] ++ a.getD [] ++ b ++ b').flatten ++ "end" :: bs_6?.getD [])) ok rfl gl gt (by rw [e]; simp)
    obtain ⟨body, rest, rfl, okb, okr, rfl, e2'⟩ := cut_list okr (all_closed s).closed.balanced e1'
    have cl := catches_of_lists (P := fun us is => IsSeq us ∧ SeqOf K us is) l₁ l₂ l₃ l₄ l₅ h₁ h₂ h₃ (fun i b hm => ⟨all_closed (h₄ i b hm), ihs i b hm⟩) h₅
    have tl := catches_tail (J' := K) cl (fits f gl) okr e2' (form := .tried bt) (is := is) (.inl ⟨rfl, rfl, rfl⟩) fun {ms form is} ok e at_ => by
      obtain ⟨v, lab', rfl, okv, okl', hv, e3'⟩ := cut_token ok (by decide) e
      have := end_tail (J := J) (J' := K) (form := form) (is := is) okv hv (repeated_again okl' e₁ e₂ e₃ e3')
      rw [at_.close] at this; simpa using this
    exact one_block okt (by rw [ht]; rfl) gl (by rw [ht]; exact .try_ gt) (ih _ _ (fits f gl) okb rfl) tl
  case c18 =>
    intro J bt is iss xs js id? K ids id_3? id_2? bs bs_1 bs_2 as bs_4s bs_5s bs_6? bs_7 bs_8? gl gt s l₁ l₂ l₃ l₄ l₅ h₁ h₂ h₃ h₄ e₁ e₂ s' e₁' e₂' h₅ e₃' e₃ _ ih ihs ih' I ns f ok e
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e1'⟩ := cut_head (w := "try")
      (more := bs_2 ++ (((List.zip as (List.zip bs_4s bs_5s)).map fun (a, b, b') => ["catch"] ++ a.getD [] ++ b ++ b').flatten ++ "catch_all" :: (bs_6?.getD [] ++ (bs_7 ++ "end" :: bs_8?.getD [])))) ok rfl gl gt (by rw [e]; simp)
    obtain ⟨body, rest, rfl, okb, okr, rfl, e2'⟩ := cut_list okr (all_closed s).closed.balanced e1'
    have cl := catches_of_lists (P := fun us is => IsSeq us ∧ SeqOf K us is) l₁ l₂ l₃ l₄ l₅ h₁ h₂ h₃ (fun i b hm => ⟨all_closed (h₄ i b hm), ihs i b hm⟩) h₅
    have tl := catches_tail (J' := K) cl (fits f gl) okr e2' (form := .tried bt) (is := is) (.inl ⟨rfl, rfl, rfl⟩) fun {ms form is} ok e at_ => by
      obtain ⟨c, rest, rfl, okc, okr, hc, e3'⟩ := cut_token ok (by decide) e
      obtain ⟨lab', rest, rfl, okl', okr, el', e4'⟩ := cut_list okr (repeated_fine e₁ e₂).balanced e3'
      obtain ⟨last, rest, rfl, oks, okr, rfl, e5'⟩ := cut_list okr (all_closed s').closed.balanced e4'
      obtain ⟨v, lab'', rfl, okv, okl'', hv, e6'⟩ := cut_token okr (by decide) e5'
      have := Tail.catchAll (J := J) (structure_word okc.1 (by rw [hc]; decide)) hc (repeated_again okl' e₁ e₂ e₃ el') at_.withCatchAll (ih' _ _ (fits f gl) oks rfl) (end_tail okv hv (repeated_again okl'' e₁' e₂' e₃' e6'))
      simpa [Form.close] using this
    exact one_block okt (by rw [ht]; rfl) gl (by rw [ht]; exact .try_ gt) (ih _ _ (fits f gl) okb rfl) tl
  case c19 =>
    intro J bt is l id? K id_2? bs bs_1 bs_2 bs_3? bs_4 gl gt s e₁ e₂ g e₃ ih I ns f ok e
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e1'⟩ := cut_head (w := "try") (more := bs_2 ++ "delegate" :: (bs_3?.getD [] ++ bs_4)) ok rfl gl gt (by rw [e]; simp)
    obtain ⟨body, rest, rfl, okb, okr, rfl, e2'⟩ := cut_list okr (all_closed s).closed.balanced e1'
    obtain ⟨v, rest, rfl, okv, okr, hv, e3'⟩ := cut_token okr (by decide) e2'
    obtain ⟨lab', tg, rfl, okl', okg, el', e4'⟩ := cut_list okr (repeated_fine e₁ e₂).balanced e3'
    obtain ⟨z, rfl, g', _⟩ := indexed_node (s := .labelidx) (rest := []) (ms := tg) (by simpa using okg) e4' g
    exact one_block okt (by rw [ht]; rfl) gl (by rw [ht]; exact .try_ gt) (ih _ _ (fits f gl) okb rfl) (.delegate (structure_word okv.1 (by rw [hv]; decide)) hv (repeated_again okl' e₁ e₂ e₃ el') g' rfl)
  case c20 =>
    intro J bt cs is id? K id'? bs bs_1 bs_2s bs_3 bs_4? gl gt same each s e₁ e₂ e₃ ih I ns f ok e
    have cb : Balanced bs_2s.flatten := flatten_balanced fun us hm => by obtain ⟨c, hc⟩ := mem_zip_of same hm; exact clause_whole (each c us hc)
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e1'⟩ := cut_head (w := "try_table") (more := bs_2s.flatten ++ (bs_3 ++ "end" :: bs_4?.getD [])) ok rfl gl gt (by rw [e]; simp)
    obtain ⟨cl, rest, rfl, okc, okr, ec, e2'⟩ := cut_list okr cb e1'
    obtain ⟨body, rest, rfl, okb, okr, rfl, e3'⟩ := cut_list okr (all_closed s).closed.balanced e2'
    obtain ⟨v, lab', rfl, okv, okl', hv, e4'⟩ := cut_token okr (by decide) e3'
    have c : Clauses J (wordsOf cl) cs := clauses_iff.mpr ⟨bs_2s, ec, same, each⟩
    have := one_block okt (by rw [ht]; rfl) gl (by rw [ht]; exact .table gt c) (ih _ _ (fits f gl) okb rfl) (end_tail okv hv (repeated_again okl' e₁ e₂ e₃ e4'))
    simpa [Form.close] using this
  case c21 =>
    intro J K bs v bs_1 bt bs_2 is bs_3? nm? i gl gt s e₁ e₂ _ _ ih' I ns f ok e
    obtain ⟨t, lab, hd, rest, rfl, okt, okl, okh, okr, ht, rfl, rfl, e1'⟩ := cut_head (w := "if") (more := bs_2 ++ "end" :: bs_3?.getD []) ok rfl gl gt (by rw [e]; simp)
    obtain ⟨body, rest, rfl, okb, okr, rfl, e2'⟩ := cut_list okr (all_closed s).closed.balanced e1'
    obtain ⟨v', lab', rfl, okv, okl', hv, e3'⟩ := cut_token okr (by decide) e2'
    -- The whole `if` has an `else` with nothing behind it.
    have whole := ih' _ (.atom t :: (lab ++ (hd ++ (body ++ word "else" :: .atom v' :: lab')))) f ⟨okt, ok_join okl (ok_join okh (ok_join okb ⟨keyword_node (by decide), okv, okl'⟩))⟩ (by simp [wordsOf_append, words_atom, ht, word, hv, e3'])
    have gh : Head J t.text hd (.first bt) := by rw [ht]; exact .if_ gt
    have okw : OkAll (.atom t :: (lab ++ (hd ++ (body ++ word "else" :: .atom v' :: lab')))) := ⟨okt, ok_join okl (ok_join okh (ok_join okb ⟨keyword_node (by decide), okv, okl'⟩))⟩
    obtain ⟨name, J', js, tail, i', ns', js', rfl, s', tl, sn, e', ej⟩ := written_block f okw (by rw [ht]; rfl) rfl gl gh (all_closed s) whole
    obtain ⟨lab'', next, ks, body', tail', again, hf, s'', tl', e''⟩ := tail_else_inv tl e' rfl
    cases hf
    have noName : (id? (Node.atom v' :: lab')).1 = none := index_no_name (stop_stops okv.1 (by rw [hv]; rfl) lab').index
    obtain ⟨rfl, e''⟩ := again_nothing again e''.symm noName
    have e'' : Node.atom v' :: lab' = body' ++ (tail' ++ ns') := e''
    obtain ⟨z, more, rfl, hz⟩ := tl'.first
    have okb' : OkAll body' := by have : OkAll (.atom v' :: lab') := ⟨okv, okl'⟩; rw [e''] at this; exact (okAll_append.mp this).1
    obtain ⟨rfl, rfl, rfl⟩ := node_cut (a := []) (v := v') (w := z) (x := lab') (y := more ++ ns') follows_nil (s''.closed okb').closed (by rw [hv]; rfl) hz e''
    obtain ⟨lab₁, again₁, rfl, e₃⟩ := tail_end_inv (post := more ++ ns') (ns := ns') tl' rfl hv
    obtain ⟨_, ej'⟩ := List.cons.inj ej
    obtain rfl := seq_empty sn ej'.symm
    obtain rfl := ej'
    cases s'' with
    | nil =>
      cases ej
      have again₂ : Again name (more ++ []) := by rw [e₃]; simpa using again₁
      have := one_block okt (by rw [ht]; rfl) gl gh s' (end_tail okv hv again₂)
      simpa [Form.close] using this

/-- spec 016 FR2: instructions are read exactly as the grammar has them: sequences with blocks and folded instructions. -/
theorem instrs_spec (f : I.Fits J) (ok : OkAll ns) {is : List Instr} : Reads (expr I ns) is ↔ Spec.Tinstrs_ J (wordsOf ns) is :=
  (seq_iff f ok (Nat.le_refl _)).trans ⟨fun h => seq_derived h ok, fun h => derived_seq h _ _ f ok rfl⟩

/-- spec 016 FR2: an expression is a sequence of instructions. -/
theorem expr_iff (f : I.Fits J) (ok : OkAll ns) {is : List Instr} : Reads (expr I ns) is ↔ Spec.Texpr_ J (wordsOf ns) is := (instrs_spec f ok).trans ⟨.mk, fun ⟨g⟩ => g⟩

/-- spec 016 FR2: one folded instruction alone, as an offset and an element can have it. -/
theorem folded_iff (f : I.Fits J) (ok : OkAll ns) {is : List Instr} : Reads (oneFolded I ns) (is, rest) ↔ ∃ n, ns = n :: rest ∧ Spec.Tfoldedinstr_ J n.words is := by
  cases ns with
  | nil => exact ⟨fun h => absurd (show Reads (unexpected []) (is, rest) from h) reads_unexpected, fun ⟨_, e, _⟩ => by cases e⟩
  | cons n more =>
    cases n with
    | atom t =>
      refine ⟨fun h => absurd (show Reads (unexpected (.atom t :: more)) (is, rest) from h) reads_unexpected, fun ⟨n, e, g⟩ => ?_⟩
      cases e
      obtain ⟨w, more, e, _⟩ := fold_group g
      exact absurd (List.cons.inj e).1 ok.1.2.1
    | list source inside =>
      have step : oneFolded I (.list source inside :: more) = folded (sizes inside) I source inside >>= fun is => pure (is, more) := rfl
      rw [step, reads_bind]
      constructor
      · rintro ⟨is', h, h'⟩
        cases reads_pure.mp h'
        exact ⟨_, rfl, all_derived.2 ((all_sound _).2.1 f ok.1 h) ok.1⟩
      · rintro ⟨n, e, g⟩
        cases e
        have s := derived_seq (.instrs g derived_nil) _ [.list source inside] f ⟨ok.1, trivial⟩ (by simp [wordsOf])
        refine ⟨is, ?_, reads_pure.mpr rfl⟩
        have one : OkAll [Node.list source inside] := ⟨ok.1, trivial⟩
        have whole := (seq_iff f (n := 1 + sizes inside) one (by simp [sizes, Node.size])).mpr s
        rw [Nat.add_comm, instrs_list] at whole
        obtain ⟨js, h, h'⟩ := reads_bind.mp whole
        rw [instrs_nil] at h'
        have := reads_pure.mp h'
        simp [List.reverseAux_eq] at this
        rw [← this]; exact h

end Wasm.Text
