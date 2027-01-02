import Wasm.Text.Steps

/-!
# Each sequence of instructions is read

(spec 016 FR2)
-/

namespace Wasm.Text

variable {I I' : Around} {J J' : IdCtxt} {ns ms rest : List Node} {name : Option Name} {open_ : List Open} {acc : List Instr} {t : Token}

/-! ## The head of a block -/

theorem head_plain {bt : BlockType} {form : Form} {word : String} (h : word = "block" ∧ form = .last (.BLOCK bt) ∨ word = "loop" ∧ form = .last (.LOOP bt) ∨ word = "if" ∧ form = .first bt ∨ word = "try" ∧ form = .tried bt)
    (r : Reads (blocktype I.scope ns) (bt, rest)) : Reads (head I word ns) (form, rest) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact reads_bind.mpr ⟨_, r, reads_pure.mpr rfl⟩

theorem clause_stops {cs : List Catch} (h : Clauses J (wordsOf ns) cs) (ok : OkAll ns) (stop : Stops rest) : Stops (ns ++ rest) := by
  generalize e : wordsOf ns = us at h
  cases h with
  | nil => obtain rfl := no_words e; exact stop
  | cons g _ =>
    have first : ∃ word more, wordsOf ns = "(" :: word :: more ∧ isCatchWord word = true ∧ word ≠ "(" := by rw [e]; cases g <;> exact ⟨_, _, rfl, by decide, by decide⟩
    obtain ⟨word, more, e, hw, plain⟩ := first
    cases ns with
    | nil => cases e
    | cons n ns =>
      cases n with
      | atom t => exact absurd (List.cons.inj e).1 ok.1.2.1
      | list source inside =>
        refine list_stops ?_ _
        rintro t rest rfl
        have : t.text = word := (List.cons.inj (List.cons.inj e).2).1
        rw [this]
        refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd hw (by decide))

theorem head_reads (f : I.Fits J) {word : String} {hd : List Node} {form : Form} (ok : OkAll (hd ++ rest)) (h : Head J word hd form) (stop : Stops rest) (no : isClause rest = false) : Reads (head I word (hd ++ rest)) (form, rest) := by
  have typed {hd rest : List Node} {bt : BlockType} (ok : OkAll (hd ++ rest)) (g : Spec.Tblocktype_ J (wordsOf hd) bt) (stop : Stops rest) := blocktype_complete f ok g stop.type stop.param stop.result
  cases h with
  | block g => exact head_plain (.inl ⟨rfl, rfl⟩) (typed ok g stop)
  | loop g => exact head_plain (.inr (.inl ⟨rfl, rfl⟩)) (typed ok g stop)
  | if_ g => exact head_plain (.inr (.inr (.inl ⟨rfl, rfl⟩))) (typed ok g stop)
  | try_ g => exact head_plain (.inr (.inr (.inr ⟨rfl, rfl⟩))) (typed ok g stop)
  | @table hd cl bt cs g c =>
    rw [List.append_assoc] at ok ⊢
    obtain ⟨_, ok'⟩ := okAll_append.mp ok
    refine reads_bind.mpr ⟨(bt, cl ++ rest), typed ok g (clause_stops c (okAll_append.mp ok').1 stop), reads_bind.mpr ⟨(cs, rest), ?_, reads_pure.mpr rfl⟩⟩
    exact (catches_iff f ok' (Nat.le_refl _)).mpr ⟨cl, cs, rfl, rfl, c, no⟩

/-! ## Nothing that begins instructions begins a clause -/

theorem word_no_clause (rest : List Node) : isClause (.atom t :: rest) = false := rfl

theorem list_no_clause {source : List Char} {inside : List Node} (h : ∀ t rest, inside = .atom t :: rest → isCatchWord t.text = false) (rest : List Node) : isClause (.list source inside :: rest) = false := by
  unfold isClause; split
  · next e => cases e; exact h _ _ rfl
  · rfl

theorem not_catch {w : String} (h : isCalm w = true ∨ isBlockWord w = true) : isCatchWord w = false := by
  have n₁ := calm_not h (v := "catch") (by decide); have n₂ := calm_not h (v := "catch_ref") (by decide); have n₃ := calm_not h (v := "catch_all") (by decide); have n₄ := calm_not h (v := "catch_all_ref") (by decide)
  simp [isCatchWord, n₁, n₂, n₃, n₄]

theorem Seq.no_clause {is : List Instr} (h : Seq J ns is) (stop : isClause rest = false) : isClause (ns ++ rest) = false := by
  cases h with
  | nil => exact stop
  | plain _ _ _ => rfl
  | block _ _ _ _ _ _ => rfl
  | folded h _ =>
    refine list_no_clause ?_ _
    rintro t rest rfl
    obtain ⟨_, _, e, _, hw⟩ := h.first
    cases e; exact not_catch hw

theorem Tail.no_clause {is : List Instr} {form : Form} {i : Instr} (h : Tail J J' name form is ns i) (rest : List Node) : isClause (ns ++ rest) = false := by cases h <;> rfl

/-- What stands behind a label in a block begins with no identifier. -/
theorem Head.no_name {word : String} {hd : List Node} {form : Form} (ok : OkAll hd) (h : Head J word hd form) (stop : (id? rest).1 = none) : (id? (hd ++ rest)).1 = none := by
  have typed {hd rest : List Node} {bt : BlockType} (ok : OkAll hd) (g : Spec.Tblocktype_ J (wordsOf hd) bt) (stop : (id? rest).1 = none) : (id? (hd ++ rest)).1 = none := by
    have first : wordsOf hd = [] ∨ (wordsOf hd).head? = some "(" := by
      generalize wordsOf hd = us at g
      cases g with
      | RESULT g g' =>
        rcases params_first g with rfl | h
        · exact results_first g'
        · refine .inr ?_; rw [List.head?_append, h]; rfl
      | IDX g _ _ _ => exact use_first g
    cases hd with
    | nil => exact stop
    | cons n hd =>
      cases n with
      | atom t =>
        rcases first with h | h
        · cases h
        · exact absurd (Option.some.inj h) ok.1.2.1
      | list _ _ => rfl
  cases h with
  | block g => exact typed ok g stop
  | loop g => exact typed ok g stop
  | if_ g => exact typed ok g stop
  | try_ g => exact typed ok g stop
  | @table hd cl bt cs g c =>
    rw [List.append_assoc]
    refine typed (okAll_append.mp ok).1 g ?_
    generalize e : wordsOf cl = us at c
    cases c with
    | nil => obtain rfl := no_words e; exact stop
    | cons g _ =>
      cases cl with
      | nil => exact stop
      | cons n cl =>
        cases n with
        | atom t => have : t.text = "(" := by cases g <;> exact (List.cons.inj e).1
                    exact absurd this (okAll_append.mp ok).2.1.2.1
        | list _ _ => rfl

/-! ## How much fuel a text needs -/

theorem sizes_append (a b : List Node) : sizes (a ++ b) = sizes a + sizes b := by
  induction a with
  | nil => simp [sizes]
  | cons n a ih => simp only [List.cons_append, sizes, ih]; omega

/-! ## What is read of each kind -/

def SeqReads (J : IdCtxt) (ns : List Node) (is : List Instr) : Prop := ∀ {I : Around} {open_ : List Open} {acc : List Instr} {rest : List Node} {n : Nat}, I.Fits J → OkAll (ns ++ rest) → Stops rest → sizes ns ≤ n →
  ∃ m, n ≤ m + sizes ns ∧ instrs n I open_ acc (ns ++ rest) = instrs m I open_ (is.reverse ++ acc) rest

def TailReads (J J' : IdCtxt) (name : Option Name) (form : Form) (is : List Instr) (ns : List Node) (i : Instr) : Prop := ∀ {I I' : Around} {open_ : List Open} {before acc : List Instr} {rest : List Node} {n : Nat}, I.Fits J → I'.Fits J' → acc.reverse = is →
  OkAll (ns ++ rest) → Stops rest → sizes ns ≤ n → ∃ m, n ≤ m + sizes ns ∧ instrs n I' (⟨I, name, before, form⟩ :: open_) acc (ns ++ rest) = instrs m I open_ (i :: before) rest

def FoldReads (J : IdCtxt) (ns : List Node) (is : List Instr) : Prop := ∀ {I : Around} {source : List Char} {n : Nat}, I.Fits J → OkAll ns → sizes ns ≤ n → Reads (folded n I source ns) is

def ConditionsRead (J : IdCtxt) (ns : List Node) (is : List Instr) : Prop := ∀ {I : Around} {acc : List Instr} {rest : List Node} {n : Nat}, I.Fits J → OkAll (ns ++ rest) → (group? "then" rest).isSome = true → sizes ns ≤ n →
  Reads (foldedUpToThen n I acc (ns ++ rest)) (acc ++ is, rest)

def CaughtReads (J J' : IdCtxt) (ns : List Node) (cs : List Clause) : Prop := ∀ {I I' : Around} {acc : List Clause} {n : Nat}, I.Fits J → I'.Fits J' → OkAll ns → sizes ns ≤ n → Reads (foldedClauses n I I' acc ns) (acc.reverse ++ cs)

/-- A whole sequence, as it stands in brackets. -/
theorem SeqReads.whole {is : List Instr} (h : SeqReads J ns is) {n : Nat} (f : I.Fits J) (ok : OkAll ns) (enough : sizes ns ≤ n) : Reads (instrs n I [] [] ns) is := by
  obtain ⟨m, _, e⟩ := h (open_ := []) (acc := []) (rest := []) f (by simpa using ok) nil_stops enough
  rw [List.append_nil] at e
  rw [e, instrs_nil]; exact reads_pure.mpr (by simp)

theorem read_step {α β : Type} {p : P α} {f : α → P β} {a : α} (h : Reads p a) : (p >>= f) = f a := by unfold Reads at h; rw [h]; rfl

theorem read_steps {α β γ : Type} {p : P α} {f : α → P β} {g : β → P γ} {b : β} (h : Reads (p >>= f) b) : (p >>= fun a => f a >>= g) = g b := by
  obtain ⟨a, h₁, h₂⟩ := reads_bind.mp h
  rw [read_step h₁, read_step h₂]

theorem seq_plain {ms ns : List Node} {i : Instr} {is : List Instr} (w : t.isWord = true) (g : Found J (t.text :: wordsOf ms) i) (s : Seq J ns is) (h : SeqReads J ns is) : SeqReads J (.atom t :: (ms ++ ns)) (i :: is) := by
  intro I open_ acc rest n f ok stop enough
  have ok : OkAll (.atom t :: (ms ++ (ns ++ rest))) := by simpa using ok
  simp only [sizes, Node.size, sizes_append] at enough ⊢
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have okr := (okAll_append.mp ok.2).2
  obtain ⟨m, small, e⟩ := h (open_ := open_) (acc := i :: acc) (n := n) f okr stop (by omega)
  refine ⟨m, by omega, ?_⟩
  rw [show Node.atom t :: (ms ++ ns) ++ rest = .atom t :: (ms ++ (ns ++ rest)) by simp, instrs_plain w g.calm, read_step (plain_complete f ok.2 g (s.stops (okAll_append.mp okr).1 stop)), e]
  simp

theorem label_reads (f : I.Fits J) {lab : List Node} (ok : OkAll (lab ++ rest)) (g : Spec.Tlabel_ J (wordsOf lab) (name, J')) (no : (id? rest).1 = none) : Reads (label I (lab ++ rest)) (name, { I with labels := J'.LABELS }, rest) :=
  (label_iff f ok).mpr ⟨lab, J', rfl, g, rfl, fun _ => no⟩

theorem seq_block {lab hd body tail ns : List Node} {form : Form} {is js : List Instr} {i : Instr} (w : t.isWord = true) (gl : Spec.Tlabel_ J (wordsOf lab) (name, J')) (gh : Head J t.text hd form) (sb : Seq J' body is) (st : Tail J J' name form is tail i)
    (sn : Seq J ns js) (hb : SeqReads J' body is) (ht : TailReads J J' name form is tail i) (hn : SeqReads J ns js) : SeqReads J (.atom t :: (lab ++ (hd ++ (body ++ (tail ++ ns))))) (i :: js) := by
  intro I open_ acc rest n f ok stop enough
  have shape : Node.atom t :: (lab ++ (hd ++ (body ++ (tail ++ ns)))) ++ rest = .atom t :: (lab ++ (hd ++ (body ++ (tail ++ (ns ++ rest))))) := by simp
  rw [shape] at ok ⊢
  simp only [sizes, Node.size, sizes_append] at enough ⊢
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ok₁ := (okAll_append.mp ok.2).2
  have ok₂ := (okAll_append.mp ok₁).2
  have ok₃ := (okAll_append.mp ok₂).2
  have ok₄ := (okAll_append.mp ok₃).2
  have stop₄ : Stops (ns ++ rest) := sn.stops (okAll_append.mp ok₄).1 stop
  have stop₃ : Stops (tail ++ (ns ++ rest)) := st.stops (okAll_append.mp ok₃).1 _
  have stop₂ : Stops (body ++ (tail ++ (ns ++ rest))) := sb.stops (okAll_append.mp ok₂).1 stop₃
  have fb : Around.Fits { I with labels := J'.LABELS } J' := label_fits f gl
  rw [instrs_block w gh.word, read_step (label_reads f ok.2 gl (gh.no_name (okAll_append.mp ok₁).1 (index_no_name stop₂.index)))]
  dsimp only
  rw [read_step (head_reads f ok₁ gh stop₂ (sb.no_clause (st.no_clause _)))]
  obtain ⟨m, small, e⟩ := hb (open_ := ⟨I, name, acc, form⟩ :: open_) (acc := []) (n := n) fb ok₂ stop₃ (by omega)
  obtain ⟨m', small', e'⟩ := ht (open_ := open_) (before := acc) (acc := is.reverse ++ []) (n := m) f fb (by simp) ok₃ stop₄ (by omega)
  obtain ⟨m'', small'', e''⟩ := hn (open_ := open_) (acc := i :: acc) (n := m') f ok₄ stop (by omega)
  exact ⟨m'', by omega, by dsimp only; rw [e, e', e'']; simp⟩

theorem seq_folded {source : List Char} {inside ns : List Node} {is js : List Instr} (hf : FoldReads J inside is) (hn : SeqReads J ns js) : SeqReads J (.list source inside :: ns) (is ++ js) := by
  intro I open_ acc rest n f ok stop enough
  simp only [sizes, Node.size] at enough ⊢
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, small, e⟩ := hn (open_ := open_) (acc := is.reverseAux acc) (n := n) f ok.2 stop (by omega)
  refine ⟨m, by omega, ?_⟩
  rw [List.cons_append, instrs_list, read_step (hf f ok.1 (by omega)), e]
  simp [List.reverseAux_eq]

theorem again_reads {lab : List Node} (ok : OkAll (lab ++ rest)) (h : Again name lab) (stop : isIndex rest = false) : Reads (sameLabel name (lab ++ rest)) rest := (again_end ok).mpr ⟨lab, rfl, h, fun _ => index_no_name stop⟩

theorem tail_end {lab : List Node} {form : Form} {is : List Instr} (w : t.isWord = true) (e : t.text = "end") (h : Again name lab) : TailReads J J' name form is (.atom t :: lab) (form.close is) := by
  intro I I' open_ before acc rest n f f' same ok stop enough
  simp only [sizes, Node.size] at enough ⊢
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨n, by omega, ?_⟩
  rw [List.cons_append, instrs_end w e, read_step (again_reads ok.2 h stop.index), same]

theorem tail_else {lab body tail : List Node} {form next : Form} {is js : List Instr} {i : Instr} (w : t.isWord = true) (e : t.text = "else") (h : Again name lab) (hf : form.withElse is = some next) (sb : Seq J' body js) (st : Tail J J' name next js tail i)
    (hb : SeqReads J' body js) (ht : TailReads J J' name next js tail i) : TailReads J J' name form is (.atom t :: (lab ++ (body ++ tail))) i := by
  intro I I' open_ before acc rest n f f' same ok stop enough
  have shape : Node.atom t :: (lab ++ (body ++ tail)) ++ rest = .atom t :: (lab ++ (body ++ (tail ++ rest))) := by simp
  rw [shape] at ok ⊢
  simp only [sizes, Node.size, sizes_append] at enough ⊢
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ok₁ := (okAll_append.mp ok.2).2
  have ok₂ := (okAll_append.mp ok₁).2
  have stop₂ : Stops (tail ++ rest) := st.stops (okAll_append.mp ok₂).1 _
  obtain ⟨m, small, e₁⟩ := hb (open_ := ⟨I, name, before, next⟩ :: open_) (acc := []) (n := n) f' ok₁ stop₂ (by omega)
  obtain ⟨m', small', e₂⟩ := ht (open_ := open_) (before := before) (acc := js.reverse ++ []) (n := m) f f' (by simp) ok₂ stop (by omega)
  exact ⟨m', by omega, by rw [instrs_else w e (form := next) (by rw [same]; exact hf), read_step (again_reads ok.2 h (sb.stops (okAll_append.mp ok₁).1 stop₂).index), e₁, e₂]⟩

theorem tail_catch_all {lab body tail : List Node} {form next : Form} {is js : List Instr} {i : Instr} (w : t.isWord = true) (e : t.text = "catch_all") (h : Again name lab) (hf : form.withCatchAll is = some next) (sb : Seq J' body js) (st : Tail J J' name next js tail i)
    (hb : SeqReads J' body js) (ht : TailReads J J' name next js tail i) : TailReads J J' name form is (.atom t :: (lab ++ (body ++ tail))) i := by
  intro I I' open_ before acc rest n f f' same ok stop enough
  have shape : Node.atom t :: (lab ++ (body ++ tail)) ++ rest = .atom t :: (lab ++ (body ++ (tail ++ rest))) := by simp
  rw [shape] at ok ⊢
  simp only [sizes, Node.size, sizes_append] at enough ⊢
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ok₁ := (okAll_append.mp ok.2).2
  have ok₂ := (okAll_append.mp ok₁).2
  have stop₂ : Stops (tail ++ rest) := st.stops (okAll_append.mp ok₂).1 _
  obtain ⟨m, small, e₁⟩ := hb (open_ := ⟨I, name, before, next⟩ :: open_) (acc := []) (n := n) f' ok₁ stop₂ (by omega)
  obtain ⟨m', small', e₂⟩ := ht (open_ := open_) (before := before) (acc := js.reverse ++ []) (n := m) f f' (by simp) ok₂ stop (by omega)
  exact ⟨m', by omega, by rw [instrs_catch_all w e (form := next) (by rw [same]; exact hf), read_step (again_reads ok.2 h (sb.stops (okAll_append.mp ok₁).1 stop₂).index), e₁, e₂]⟩

theorem tail_catch {u : Token} {x : TagIdx} {lab body tail : List Node} {form : Form} {next : TagIdx → Form} {is js : List Instr} {i : Instr} (w : t.isWord = true) (e : t.text = "catch") (h : Again name lab) (g : Indexed J .tagidx [u.text] x)
    (hf : form.withCatch is = some next) (sb : Seq J' body js) (st : Tail J J' name (next x) js tail i) (hb : SeqReads J' body js) (ht : TailReads J J' name (next x) js tail i) :
    TailReads J J' name form is (.atom t :: (lab ++ (.atom u :: (body ++ tail)))) i := by
  intro I I' open_ before acc rest n f f' same ok stop enough
  have shape : Node.atom t :: (lab ++ (.atom u :: (body ++ tail))) ++ rest = .atom t :: (lab ++ (.atom u :: (body ++ (tail ++ rest)))) := by simp
  rw [shape] at ok ⊢
  simp only [sizes, Node.size, sizes_append] at enough ⊢
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ok₁ := (okAll_append.mp ok.2).2.2
  have ok₂ := (okAll_append.mp ok₁).2
  have stop₂ : Stops (tail ++ rest) := st.stops (okAll_append.mp ok₂).1 _
  obtain ⟨m, small, e₁⟩ := hb (open_ := ⟨I, name, before, next x⟩ :: open_) (acc := []) (n := n) f' ok₁ stop₂ (by omega)
  obtain ⟨m', small', e₂⟩ := ht (open_ := open_) (before := before) (acc := js.reverse ++ []) (n := m) f f' (by simp) ok₂ stop (by omega)
  have index := (again_index (name := name) f ok.2 (sb.stops (okAll_append.mp ok₁).1 stop₂).index).mpr ⟨lab, u, rfl, h, g⟩
  exact ⟨m', by omega, by rw [instrs_catch w e (form := next) (by rw [same]; exact hf), read_steps index, e₁, e₂]⟩

theorem tail_delegate {u : Token} {l : LabelIdx} {lab : List Node} {form : Form} {next : LabelIdx → Instr} {is : List Instr} (w : t.isWord = true) (e : t.text = "delegate") (h : Again name lab) (g : Indexed J .labelidx [u.text] l)
    (hf : form.withDelegate is = some next) : TailReads J J' name form is (.atom t :: (lab ++ [.atom u])) (next l) := by
  intro I I' open_ before acc rest n f f' same ok stop enough
  have shape : Node.atom t :: (lab ++ [.atom u]) ++ rest = .atom t :: (lab ++ (.atom u :: rest)) := by simp
  rw [shape] at ok ⊢
  simp only [sizes, Node.size, sizes_append] at enough ⊢
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have index := (again_index (name := name) f ok.2 stop.index).mpr ⟨lab, u, rfl, h, g⟩
  exact ⟨n, by omega, by rw [instrs_delegate w e (f := next) (by rw [same]; exact hf), read_steps index]⟩

theorem fold_plain {ms ns : List Node} {i : Instr} {is : List Instr} (w : t.isWord = true) (g : Found J (t.text :: wordsOf ms) i) (s : Seq J ns is) (h : SeqReads J ns is) : FoldReads J (.atom t :: (ms ++ ns)) (is ++ [i]) := by
  intro I source n f ok enough
  simp only [sizes, Node.size, sizes_append] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have okr := (okAll_append.mp ok.2).2
  have stops : Stops ns := by have := s.stops okr nil_stops; rwa [List.append_nil] at this
  rw [folded_plain w g.calm, read_step (plain_complete f ok.2 g stops)]
  exact reads_bind.mpr ⟨_, h.whole f okr (by omega), reads_pure.mpr rfl⟩

theorem fold_block {lab hd body : List Node} {form : Form} {is : List Instr} (w : t.isWord = true) (no : t.text ≠ "if") (no' : t.text ≠ "try") (gl : Spec.Tlabel_ J (wordsOf lab) (name, J')) (gh : Head J t.text hd form) (sb : Seq J' body is)
    (hb : SeqReads J' body is) : FoldReads J (.atom t :: (lab ++ (hd ++ body))) [form.close is] := by
  intro I source n f ok enough
  simp only [sizes, Node.size, sizes_append] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ok₁ := (okAll_append.mp ok.2).2
  have ok₂ := (okAll_append.mp ok₁).2
  have stops : Stops body := by have := sb.stops ok₂ nil_stops; rwa [List.append_nil] at this
  have clause : isClause body = false := by have := sb.no_clause (rest := []) rfl; rwa [List.append_nil] at this
  rw [folded_block w gh.word no no', read_step (label_reads f ok.2 gl (gh.no_name (okAll_append.mp ok₁).1 (index_no_name stops.index)))]
  dsimp only
  rw [read_step (head_reads f ok₁ gh stops clause)]
  exact reads_bind.mpr ⟨_, hb.whole (label_fits f gl) ok₂ (by omega), reads_pure.mpr rfl⟩

theorem group_word {word : String} {u : Token} {source : List Char} {inside : List Node} (e : u.text = word) : group? word (.list source (.atom u :: inside) :: rest) = some (inside, rest) := by
  unfold group?; rw [ite_eq_left e]

theorem group_other {word : String} {u : Token} {source : List Char} {inside : List Node} (e : u.text ≠ word) : group? word (.list source (.atom u :: inside) :: rest) = none := by
  unfold group?; rw [ite_eq_right e]

theorem words_stop {u : Token} {source : List Char} {inside : List Node} (e : u.text ∈ ["then", "do"]) : Stops (.list source (.atom u :: inside) :: rest) ∧ (id? (.list source (.atom u :: inside) :: rest)).1 = none := by
  refine ⟨list_stops ?_ _, rfl⟩
  rintro t more h; cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with e | e <;> rw [e] <;> decide

theorem conditions_nil : ConditionsRead J [] [] := by
  intro I acc rest n f ok then_ _
  have : foldedUpToThen n I acc rest = pure (acc, rest) := by
    cases rest with
    | nil => cases n <;> rfl
    | cons m rest =>
      cases m with
      | atom t => cases n <;> rfl
      | list source inside => cases n <;> (unfold foldedUpToThen; rw [ite_eq_left then_])
  rw [List.nil_append, this]; exact reads_pure.mpr (by simp)

theorem conditions_cons {source : List Char} {inside ns : List Node} {is js : List Instr} (sf : Fold J inside is) (hf : FoldReads J inside is) (hc : ConditionsRead J ns js) : ConditionsRead J (.list source inside :: ns) (is ++ js) := by
  intro I acc rest n f ok then_ enough
  simp only [sizes, Node.size] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, more, rfl, _, hw⟩ := sf.first
  have no : ¬(group? "then" (.list source (.atom u :: more) :: (ns ++ rest))).isSome = true := by rw [group_other (calm_not hw (by decide))]; decide
  have step : foldedUpToThen (n + 1) I acc (.list source (.atom u :: more) :: (ns ++ rest)) = folded n I source (.atom u :: more) >>= fun more => foldedUpToThen n I (acc ++ more) (ns ++ rest) := by
    conv => lhs; unfold foldedUpToThen
    rw [ite_eq_right no]
  rw [List.cons_append, step, read_step (hf f ok.1 (by omega))]
  have := hc (acc := acc ++ is) (rest := rest) (n := n) f ok.2 then_ (by omega)
  rwa [List.append_assoc] at this

theorem conditions_stop {before : List Node} {is : List Instr} (h : Conditions J before is) (stop : Stops rest) (no : (id? rest).1 = none) : Stops (before ++ rest) ∧ (id? (before ++ rest)).1 = none := by
  cases h with
  | nil => exact ⟨stop, no⟩
  | cons h _ => exact ⟨fold_stops h _, rfl⟩

/-- What a folded `if` reads in front of `(then …)`. -/
theorem if_steps {source source' : List Char} {u : Token} {lab hd before first tail : List Node} {bt : BlockType} {is js : List Instr} {n : Nat} (f : I.Fits J) (ok : OkAll (.atom t :: (lab ++ (hd ++ (before ++ .list source' (.atom u :: first) :: tail)))))
    (w : t.isWord = true) (e : t.text = "if") (gl : Spec.Tlabel_ J (wordsOf lab) (name, J')) (gt : Spec.Tblocktype_ J (wordsOf hd) bt) (sc : Conditions J before is) (eu : u.text = "then") (hc : ConditionsRead J before is) (hs : SeqReads J' first js)
    (enough : sizes before ≤ n ∧ sizes first ≤ n) : folded (n + 1) I source (.atom t :: (lab ++ (hd ++ (before ++ .list source' (.atom u :: first) :: tail)))) = match group? "else" tail with
      | none => done tail >>= fun _ => pure (is ++ [.IF_ELSE bt js []])
      | some (inside, rest') => instrs n { I with labels := J'.LABELS } [] [] inside >>= fun second => done rest' >>= fun _ => pure (is ++ [.IF_ELSE bt js second]) := by
  obtain ⟨stop₀, no₀⟩ := words_stop (rest := tail) (source := source') (inside := first) (u := u) (by rw [eu]; decide)
  obtain ⟨stop₁, no₁⟩ := conditions_stop sc stop₀ no₀
  have ok₁ := (okAll_append.mp ok.2).2
  have ok₂ := (okAll_append.mp ok₁).2
  have okf : OkAll first := (okAll_append.mp ok₂).2.1.2
  have name_ : (id? (hd ++ (before ++ .list source' (.atom u :: first) :: tail))).1 = none := Head.no_name (okAll_append.mp ok₁).1 (.if_ gt) no₁
  rw [folded_if w e, read_step (label_reads f ok.2 gl name_)]
  dsimp only
  rw [read_step (blocktype_complete f ok₁ gt stop₁.type stop₁.param stop₁.result)]
  dsimp only
  rw [read_step (hc (acc := []) f ok₂ (by rw [group_word eu]; rfl) enough.1)]
  simp only [List.nil_append]
  rw [group_word eu]
  dsimp only
  rw [read_step (hs.whole (label_fits f gl) okf enough.2)]
  cases group? "else" tail <;> rfl

theorem fold_if {u : Token} {source : List Char} {lab hd before first : List Node} {bt : BlockType} {is js : List Instr} (w : t.isWord = true) (e : t.text = "if") (gl : Spec.Tlabel_ J (wordsOf lab) (name, J')) (gt : Spec.Tblocktype_ J (wordsOf hd) bt)
    (sc : Conditions J before is) (eu : u.text = "then") (hc : ConditionsRead J before is) (hs : SeqReads J' first js) : FoldReads J (.atom t :: (lab ++ (hd ++ (before ++ [.list source (.atom u :: first)])))) (is ++ [.IF_ELSE bt js []]) := by
  intro I source' n f ok enough
  simp only [sizes, Node.size, sizes_append] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [if_steps f ok w e gl gt sc eu hc hs ⟨by omega, by omega⟩]
  exact reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩

theorem fold_ifElse {u v : Token} {source source' : List Char} {lab hd before first second : List Node} {bt : BlockType} {is js ks : List Instr} (w : t.isWord = true) (e : t.text = "if") (gl : Spec.Tlabel_ J (wordsOf lab) (name, J'))
    (gt : Spec.Tblocktype_ J (wordsOf hd) bt) (sc : Conditions J before is) (eu : u.text = "then") (ev : v.text = "else") (hc : ConditionsRead J before is) (hs : SeqReads J' first js) (hs' : SeqReads J' second ks) :
    FoldReads J (.atom t :: (lab ++ (hd ++ (before ++ [.list source (.atom u :: first), .list source' (.atom v :: second)])))) (is ++ [.IF_ELSE bt js ks]) := by
  intro I source'' n f ok enough
  simp only [sizes, Node.size, sizes_append] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have okv : OkAll second := (okAll_append.mp (okAll_append.mp (okAll_append.mp ok.2).2).2).2.2.1.2
  rw [if_steps f ok w e gl gt sc eu hc hs ⟨by omega, by omega⟩, group_word ev]
  exact reads_bind.mpr ⟨ks, hs'.whole (label_fits f gl) okv (by omega), reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩

theorem caught_nil : CaughtReads J J' [] [] := by
  intro I I' acc n f f' ok _
  have : foldedClauses n I I' acc [] = pure acc.reverse := by cases n <;> rfl
  rw [this]; exact reads_pure.mpr (by simp)

theorem clauses_step {n : Nat} {acc : List Clause} {source : List Char} {inside : List Node} : foldedClauses (n + 1) I I' acc (.list source inside :: ns) = match group? "catch" (.list source inside :: ns) with
    | some (inside, rest) => I.index .tagidx inside >>= fun p => instrs n I' [] [] p.2 >>= fun is => foldedClauses n I I' (.CATCH p.1 is :: acc) rest
    | none => match group? "catch_all" (.list source inside :: ns) with
      | some (inside, rest) => instrs n I' [] [] inside >>= fun is => done rest >>= fun _ => pure (.CATCH_ALL is :: acc).reverse
      | none => unexpected (.list source inside :: ns) := rfl

theorem caught_catch {u : Token} {source : List Char} {x : TagIdx} {body ns : List Node} {is : List Instr} {cs : List Clause} (e : t.text = "catch") (g : Indexed J .tagidx [u.text] x) (hs : SeqReads J' body is) (hc : CaughtReads J J' ns cs) :
    CaughtReads J J' (.list source (.atom t :: .atom u :: body) :: ns) (.CATCH x is :: cs) := by
  intro I I' acc n f f' ok enough
  simp only [sizes, Node.size] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have okb : OkAll (.atom u :: body) := ok.1.2
  rw [clauses_step, group_word e]
  dsimp only
  rw [read_step ((aroundIndex_iff f okb).mpr ⟨u, rfl, g⟩)]
  dsimp only
  rw [read_step (hs.whole f' okb.2 (by omega))]
  have := hc (acc := .CATCH x is :: acc) (n := n) f f' ok.2 (by omega)
  simpa using this

theorem caught_all {source : List Char} {body : List Node} {is : List Instr} (e : t.text = "catch_all") (hs : SeqReads J' body is) : CaughtReads J J' [.list source (.atom t :: body)] [.CATCH_ALL is] := by
  intro I I' acc n f f' ok enough
  simp only [sizes, Node.size] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have okb : OkAll body := ok.1.2
  rw [clauses_step, group_other (by rw [e]; decide), group_word e]
  dsimp only
  rw [read_step (hs.whole f' okb (by omega))]
  exact reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr (by simp)⟩

/-- What a folded `try` reads up to its clauses. -/
theorem try_steps {source source' : List Char} {u : Token} {lab hd body tail : List Node} {bt : BlockType} {is : List Instr} {n : Nat} (f : I.Fits J) (ok : OkAll (.atom t :: (lab ++ (hd ++ .list source' (.atom u :: body) :: tail)))) (w : t.isWord = true)
    (e : t.text = "try") (gl : Spec.Tlabel_ J (wordsOf lab) (name, J')) (gt : Spec.Tblocktype_ J (wordsOf hd) bt) (eu : u.text = "do") (hs : SeqReads J' body is) (enough : sizes body ≤ n) :
    folded (n + 1) I source (.atom t :: (lab ++ (hd ++ .list source' (.atom u :: body) :: tail))) = match group? "delegate" tail with
      | some (inside, rest') => I.index .labelidx inside >>= fun l => done l.2 >>= fun _ => done rest' >>= fun _ => pure [.TRY_DELEGATE bt is l.1]
      | none => foldedClauses n I { I with labels := J'.LABELS } [] tail >>= fun cs => pure [.TRY bt is cs] := by
  obtain ⟨stop₀, no₀⟩ := words_stop (rest := tail) (source := source') (inside := body) (u := u) (by rw [eu]; decide)
  have ok₁ := (okAll_append.mp ok.2).2
  have okb : OkAll body := (okAll_append.mp ok₁).2.1.2
  rw [folded_try w e, read_step (label_reads f ok.2 gl (Head.no_name (okAll_append.mp ok₁).1 (.try_ gt) no₀))]
  dsimp only
  rw [read_step (blocktype_complete f ok₁ gt stop₀.type stop₀.param stop₀.result)]
  dsimp only
  rw [group_word eu]
  dsimp only
  rw [read_step (hs.whole (label_fits f gl) okb enough)]
  cases group? "delegate" tail <;> rfl

theorem fold_try {u : Token} {source : List Char} {lab hd body clauses : List Node} {bt : BlockType} {is : List Instr} {cs : List Clause} (w : t.isWord = true) (e : t.text = "try") (gl : Spec.Tlabel_ J (wordsOf lab) (name, J'))
    (gt : Spec.Tblocktype_ J (wordsOf hd) bt) (eu : u.text = "do") (sc : Caught J J' clauses cs) (hs : SeqReads J' body is) (hc : CaughtReads J J' clauses cs) :
    FoldReads J (.atom t :: (lab ++ (hd ++ (.list source (.atom u :: body) :: clauses)))) [.TRY bt is cs] := by
  intro I source' n f ok enough
  simp only [sizes, Node.size, sizes_append] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have okc : OkAll clauses := (okAll_append.mp (okAll_append.mp ok.2).2).2.2
  have no : group? "delegate" clauses = none := by
    cases sc with
    | nil => rfl
    | catch_ e _ _ _ => exact group_other (by rw [e]; decide)
    | catchAll e _ => exact group_other (by rw [e]; decide)
  rw [try_steps f ok w e gl gt eu hs (by omega), no]
  exact reads_bind.mpr ⟨cs, by simpa using hc (acc := []) f (label_fits f gl) okc (by omega), reads_pure.mpr rfl⟩

theorem fold_delegate {u v z : Token} {source source' : List Char} {lab hd body : List Node} {bt : BlockType} {is : List Instr} {l : LabelIdx} (w : t.isWord = true) (e : t.text = "try") (gl : Spec.Tlabel_ J (wordsOf lab) (name, J'))
    (gt : Spec.Tblocktype_ J (wordsOf hd) bt) (eu : u.text = "do") (ev : v.text = "delegate") (g : Indexed J .labelidx [z.text] l) (hs : SeqReads J' body is) :
    FoldReads J (.atom t :: (lab ++ (hd ++ [.list source (.atom u :: body), .list source' [.atom v, .atom z]]))) [.TRY_DELEGATE bt is l] := by
  intro I source'' n f ok enough
  simp only [sizes, Node.size, sizes_append] at enough
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have okz : OkAll [.atom z] := (okAll_append.mp (okAll_append.mp ok.2).2).2.2.1.2
  rw [try_steps f ok w e gl gt eu hs (by omega), group_word ev]
  exact reads_bind.mpr ⟨(l, []), (aroundIndex_iff f okz).mpr ⟨z, rfl, g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩⟩

/-- spec 016 FR2: every sequence of instructions is read, up to where no operand follows. -/
theorem seq_complete {is : List Instr} (h : Seq J ns is) : SeqReads J ns is := by
  refine Seq.rec (motive_1 := fun J ns is _ => SeqReads J ns is) (motive_2 := fun J J' name form is ns i _ => TailReads J J' name form is ns i) (motive_3 := fun J ns is _ => FoldReads J ns is) (motive_4 := fun J ns is _ => ConditionsRead J ns is)
    (motive_5 := fun J J' ns cs _ => CaughtReads J J' ns cs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro J I open_ acc rest n _ _ _ _; exact ⟨n, by simp [sizes], rfl⟩
  · intro J t ms ns i is w g s h; exact seq_plain w g s h
  · intro J J' t lab hd body tail ns name form is js i w gl gh sb st sn hb ht hn; exact seq_block w gl gh sb st sn hb ht hn
  · intro J source inside ns is js _ _ hf hn; exact seq_folded hf hn
  · intro J J' name form is t lab w e h; exact tail_end w e h
  · intro J J' name form next is js t lab body tail i w e h hf sb st hb ht; exact tail_else w e h hf sb st hb ht
  · intro J J' name form next is js t u x lab body tail i w e h g hf sb st hb ht; exact tail_catch w e h g hf sb st hb ht
  · intro J J' name form next is js t lab body tail i w e h hf sb st hb ht; exact tail_catch_all w e h hf sb st hb ht
  · intro J J' name form next is t u l lab w e h g hf; exact tail_delegate w e h g hf
  · intro J t ms ns i is w g s h; exact fold_plain w g s h
  · intro J J' t lab hd body name form is w no no' gl gh sb hb; exact fold_block w no no' gl gh sb hb
  · intro J J' t u source lab hd before first name bt is js w e gl gt sc eu _ hc hs; exact fold_if w e gl gt sc eu hc hs
  · intro J J' t u v source source' lab hd before first second name bt is js ks w e gl gt sc eu _ ev _ hc hs hs'; exact fold_ifElse w e gl gt sc eu ev hc hs hs'
  · intro J J' t u source lab hd body clauses name bt is cs w e gl gt eu _ sc hs hc; exact fold_try w e gl gt eu sc hs hc
  · intro J J' t u v z source source' lab hd body name bt is l w e gl gt eu _ ev g hs; exact fold_delegate w e gl gt eu ev g hs
  · intro J; exact conditions_nil
  · intro J source inside ns is js sf _ hf hc; exact conditions_cons sf hf hc
  · intro J J'; exact caught_nil
  · intro J J' source t u x body ns is cs e g _ _ hs hc; exact caught_catch e g hs hc
  · intro J J' source t body is e _ hs; exact caught_all e hs

end Wasm.Text
