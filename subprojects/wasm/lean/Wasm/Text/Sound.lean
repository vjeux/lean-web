import Wasm.Text.Complete

/-!
# What the reader of instructions reads is a sequence

(spec 016 FR2)
-/

namespace Wasm.Text

variable {I I' : Around} {J J' : IdCtxt} {ns ms rest : List Node} {name : Option Name} {open_ : List Open} {acc : List Instr} {t : Token}

theorem head_sound (f : I.Fits J) {word : String} {form : Form} (ok : OkAll ns) (hw : isBlockWord word = true) (h : Reads (head I word ns) (form, rest)) : ∃ hd, ns = hd ++ rest ∧ Head J word hd form := by
  have typed {form : BlockType → Form} {form' : Form} (h : Reads (blocktype I.scope ns >>= fun p => pure (form p.1, p.2)) (form', rest)) : ∃ hd bt, ns = hd ++ rest ∧ Spec.Tblocktype_ J (wordsOf hd) bt ∧ form' = form bt := by
    obtain ⟨⟨bt, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨hd, e, g⟩ := blocktype_sound f ok h₁
    exact ⟨hd, bt, e, g, rfl⟩
  simp only [isBlockWord, Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with (((rfl | rfl) | rfl) | rfl) | rfl
  · obtain ⟨hd, bt, e, g, rfl⟩ := typed (form := fun bt => .last (.BLOCK bt)) h; exact ⟨hd, e, .block g⟩
  · obtain ⟨hd, bt, e, g, rfl⟩ := typed (form := fun bt => .last (.LOOP bt)) h; exact ⟨hd, e, .loop g⟩
  · obtain ⟨hd, bt, e, g, rfl⟩ := typed (form := .first) h; exact ⟨hd, e, .if_ g⟩
  · have h : Reads (blocktype I.scope ns >>= fun p => catches I p.2.length [] p.2 >>= fun q => pure (.last (.TRY_TABLE p.1 q.1), q.2)) (form, rest) := h
    obtain ⟨⟨bt, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨⟨cs, rest₂⟩, h₂, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨hd, rfl, g⟩ := blocktype_sound f ok h₁
    obtain ⟨cl, more, rfl, rfl, c, _⟩ := (catches_iff f (okAll_append.mp ok).2 (Nat.le_refl _)).mp h₂
    exact ⟨hd ++ cl, by simp, by simpa using Head.table g c⟩
  · obtain ⟨hd, bt, e, g, rfl⟩ := typed (form := .tried) h; exact ⟨hd, e, .try_ g⟩

theorem label_sound (f : I.Fits J) (ok : OkAll ns) (h : Reads (label I ns) (name, I', rest)) : ∃ lab J', ns = lab ++ rest ∧ Spec.Tlabel_ J (wordsOf lab) (name, J') ∧ I'.Fits J' := by
  obtain ⟨lab, J', e, g, rfl, _⟩ := (label_iff f ok).mp h
  exact ⟨lab, J', e, g, label_fits f g⟩

/-! ## What the open blocks are still to get -/

/-- What follows inside of these blocks, the innermost first: the rest of each, and what stands behind it, up to the end. `is` has all the instructions, `acc` those of the innermost one that are read. -/
inductive Remaining : IdCtxt → List Open → (acc : List Instr) → List Node → (is : List Instr) → Prop where
  | nil {J : IdCtxt} {acc js : List Instr} {ns : List Node} : Seq J ns js → Remaining J [] acc ns (acc.reverse ++ js)
  | cons {J J' : IdCtxt} {b : Open} {open_ : List Open} {acc js is : List Instr} {body tail ns : List Node} {i : Instr} : b.around.Fits J → Seq J' body js → Tail J J' b.name b.form (acc.reverse ++ js) tail i →
      Remaining J open_ (i :: b.before) ns is → Remaining J' (b :: open_) acc (body ++ (tail ++ ns)) is

/-- Instructions that are read stand in front of what remains. -/
theorem Remaining.before {pre : List Node} {xs is : List Instr} (h : Remaining J open_ (xs.reverse ++ acc) ns is) (step : ∀ {ns js}, Seq J ns js → Seq J (pre ++ ns) (xs ++ js)) : Remaining J open_ acc (pre ++ ns) is := by
  have e (js : List Instr) : (xs.reverse ++ acc).reverse ++ js = acc.reverse ++ (xs ++ js) := by simp
  cases h with
  | nil s => rw [e]; exact .nil (step s)
  | cons f s t r => rw [e] at t; rw [← List.append_assoc]; exact .cons f (step s) t r

/-- The reader's names determine the context. -/
theorem Around.Fits.same (f : I.Fits J) (f' : I.Fits J') : J = J' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, _, _⟩ := f
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀, g₁₁, g₁₂, _, _⟩ := f'
  cases J; cases J'
  simp only at *
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  subst g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀ g₁₁ g₁₂
  rfl

def InstrsSound (n : Nat) : Prop := ∀ {I : Around} {J : IdCtxt} {open_ : List Open} {acc is : List Instr} {ns : List Node}, I.Fits J → (∀ b ∈ open_, ∃ J, b.around.Fits J) → OkAll ns → Reads (instrs n I open_ acc ns) is → Remaining J open_ acc ns is
def FoldedSound (n : Nat) : Prop := ∀ {I : Around} {J : IdCtxt} {source : List Char} {is : List Instr} {ns : List Node}, I.Fits J → OkAll ns → Reads (folded n I source ns) is → Fold J ns is
def ConditionsSound (n : Nat) : Prop := ∀ {I : Around} {J : IdCtxt} {acc is : List Instr} {ns rest : List Node}, I.Fits J → OkAll ns → Reads (foldedUpToThen n I acc ns) (is, rest) → ∃ before more, ns = before ++ rest ∧ is = acc ++ more ∧ Conditions J before more
def ClausesSound (n : Nat) : Prop := ∀ {I I' : Around} {J J' : IdCtxt} {acc cs : List Clause} {ns : List Node}, I.Fits J → I'.Fits J' → OkAll ns → Reads (foldedClauses n I I' acc ns) cs → ∃ more, cs = acc.reverse ++ more ∧ Caught J J' ns more

/-- A whole sequence, as it stands in brackets. -/
theorem InstrsSound.whole {n : Nat} {is : List Instr} (h : InstrsSound n) (f : I.Fits J) (ok : OkAll ns) (r : Reads (instrs n I [] [] ns) is) : Seq J ns is := by
  have := h f (fun _ hb => by cases hb) ok r
  cases this with
  | nil s => exact s

theorem label_before (ok : OkAll ns) (h : Reads (labelBeforeIndex name ns) rest) : ∃ lab, ns = lab ++ rest ∧ Again name lab := by
  unfold labelBeforeIndex at h
  split at h
  · obtain ⟨lab, e, again, _⟩ := (again_end ok).mp h; exact ⟨lab, e, again⟩
  · cases reads_pure.mp h; exact ⟨[], rfl, .none⟩

/-- An instruction, and the sequence behind it. -/
theorem sound_plain {n : Nat} (hi : InstrsSound n) {is : List Instr} (f : I.Fits J) (fits : ∀ b ∈ open_, ∃ J, b.around.Fits J) (ok : OkAll (.atom t :: rest)) (w : t.isWord = true)
    (h : Reads (plain I t.text t.source rest >>= fun p => instrs n I open_ (p.1 :: acc) p.2) is) : Remaining J open_ acc (.atom t :: rest) is := by
  obtain ⟨⟨i, rest₁⟩, h₁, h₂⟩ := reads_bind.mp h
  clear h
  obtain ⟨ms, rfl, d⟩ := plain_sound f ok.2 h₁
  have r : Remaining J open_ ([i].reverse ++ acc) rest₁ is := hi f fits (okAll_append.mp ok.2).2 h₂
  have := r.before (pre := .atom t :: ms) fun s => by have := Seq.plain w d s; simpa using this
  simpa using this

/-- The next part of the block that is open. -/
theorem sound_next {n : Nat} (hi : InstrsSound n) {is : List Instr} {b : Open} {form : Form} {pre : List Node} (f : I.Fits J) (fits : ∀ b' ∈ b :: open_, ∃ J, b'.around.Fits J) (ok : OkAll rest) (h : Reads (instrs n I ({ b with form } :: open_) [] rest) is)
    (tl : ∀ {J₁ body js tail i}, b.around.Fits J₁ → Seq J body js → Tail J₁ J b.name form js tail i → Tail J₁ J b.name b.form acc.reverse (pre ++ (body ++ tail)) i) : Remaining J (b :: open_) acc (pre ++ rest) is := by
  have r := hi f (fun b' hm => by rcases List.mem_cons.mp hm with rfl | hm; exact fits b (List.mem_cons_self ..); exact fits b' (List.mem_cons_of_mem _ hm)) ok h
  cases r with
  | @cons J₁ _ _ _ _ js _ body tail ns i f₁ s t' r =>
    have := Remaining.cons (b := b) (acc := acc) (js := []) (body := []) f₁ .nil (by rw [List.append_nil]; exact tl f₁ s t') r
    simpa using this

/-- A block, from its first word on. -/
theorem sound_block {n : Nat} (hi : InstrsSound n) {is : List Instr} (f : I.Fits J) (fits : ∀ b ∈ open_, ∃ J, b.around.Fits J) (ok : OkAll (.atom t :: rest)) (w : t.isWord = true) (hb : isBlockWord t.text = true)
    (h : Reads (instrs (n + 1) I open_ acc (.atom t :: rest)) is) : Remaining J open_ acc (.atom t :: rest) is := by
  rw [instrs_block w hb] at h
  obtain ⟨⟨name, I', rest₁⟩, h₁, h'⟩ := reads_bind.mp h
  obtain ⟨⟨form, rest₂⟩, h₂, h₃⟩ := reads_bind.mp h'
  clear h h'
  obtain ⟨lab, J', rfl, gl, f'⟩ := label_sound f ok.2 h₁
  have ok₁ := (okAll_append.mp ok.2).2
  obtain ⟨hd, rfl, gh⟩ := head_sound f ok₁ hb h₂
  have ok₂ := (okAll_append.mp ok₁).2
  have r := hi f' (fun b hm => by rcases List.mem_cons.mp hm with rfl | hm; exact ⟨J, f⟩; exact fits b hm) ok₂ h₃
  cases r with
  | @cons J₁ _ _ _ _ js _ body tail ns i f₁ s tl r =>
    obtain rfl := Around.Fits.same f f₁
    have r : Remaining J open_ ([i].reverse ++ acc) ns is := r
    have tl : Tail J J' name form js tail i := tl
    have := r.before (pre := .atom t :: (lab ++ (hd ++ (body ++ tail)))) fun {ns js'} s' => by have := Seq.block w gl gh s tl s'; simpa using this
    simpa using this

theorem sound_end {n : Nat} (hi : InstrsSound n) {is : List Instr} {b : Open} (fits : ∀ b' ∈ b :: open_, ∃ J, b'.around.Fits J) (ok : OkAll (.atom t :: rest)) (w : t.isWord = true) (e : t.text = "end")
    (h : Reads (instrs (n + 1) I (b :: open_) acc (.atom t :: rest)) is) : Remaining J (b :: open_) acc (.atom t :: rest) is := by
  rw [instrs_end w e] at h
  obtain ⟨rest₁, h₁, h₂⟩ := reads_bind.mp h
  clear h
  obtain ⟨lab, rfl, again, _⟩ := (again_end ok.2).mp h₁
  obtain ⟨J₁, f₁⟩ := fits b (List.mem_cons_self ..)
  have r := hi f₁ (fun b' hm => fits b' (List.mem_cons_of_mem _ hm)) (okAll_append.mp ok.2).2 h₂
  have := Remaining.cons (J' := J) (acc := acc) (js := []) (body := []) f₁ .nil (by rw [List.append_nil]; exact Tail.end_ (is := acc.reverse) w e again) r
  simpa using this

theorem sound_else {n : Nat} (hi : InstrsSound n) {is : List Instr} {b : Open} {form : Form} (f : I.Fits J) (fits : ∀ b' ∈ b :: open_, ∃ J, b'.around.Fits J) (ok : OkAll (.atom t :: rest)) (w : t.isWord = true) (e : t.text = "else")
    (hf : b.form.withElse acc.reverse = some form) (h : Reads (instrs (n + 1) I (b :: open_) acc (.atom t :: rest)) is) : Remaining J (b :: open_) acc (.atom t :: rest) is := by
  rw [instrs_else w e hf] at h
  obtain ⟨rest₁, h₁, h₂⟩ := reads_bind.mp h
  clear h
  obtain ⟨lab, rfl, again, _⟩ := (again_end ok.2).mp h₁
  exact sound_next hi (pre := .atom t :: lab) f fits (okAll_append.mp ok.2).2 h₂ fun _ s tl => Tail.else_ w e again hf s tl

theorem sound_catch_all {n : Nat} (hi : InstrsSound n) {is : List Instr} {b : Open} {form : Form} (f : I.Fits J) (fits : ∀ b' ∈ b :: open_, ∃ J, b'.around.Fits J) (ok : OkAll (.atom t :: rest)) (w : t.isWord = true) (e : t.text = "catch_all")
    (hf : b.form.withCatchAll acc.reverse = some form) (h : Reads (instrs (n + 1) I (b :: open_) acc (.atom t :: rest)) is) : Remaining J (b :: open_) acc (.atom t :: rest) is := by
  rw [instrs_catch_all w e hf] at h
  obtain ⟨rest₁, h₁, h₂⟩ := reads_bind.mp h
  clear h
  obtain ⟨lab, rfl, again, _⟩ := (again_end ok.2).mp h₁
  exact sound_next hi (pre := .atom t :: lab) f fits (okAll_append.mp ok.2).2 h₂ fun _ s tl => Tail.catchAll w e again hf s tl

theorem sound_catch {n : Nat} (hi : InstrsSound n) {is : List Instr} {b : Open} {form : TagIdx → Form} (f : I.Fits J) (fits : ∀ b' ∈ b :: open_, ∃ J, b'.around.Fits J) (ok : OkAll (.atom t :: rest)) (w : t.isWord = true) (e : t.text = "catch")
    (hf : b.form.withCatch acc.reverse = some form) (h : Reads (instrs (n + 1) I (b :: open_) acc (.atom t :: rest)) is) : Remaining J (b :: open_) acc (.atom t :: rest) is := by
  rw [instrs_catch w e hf] at h
  obtain ⟨rest₁, h₁, h'⟩ := reads_bind.mp h
  obtain ⟨⟨x, rest₂⟩, h₂, h₃⟩ := reads_bind.mp h'
  clear h h'
  obtain ⟨J₁, f₁⟩ := fits b (List.mem_cons_self ..)
  obtain ⟨lab, rfl, again⟩ := label_before ok.2 h₁
  obtain ⟨u, rfl, g⟩ := (aroundIndex_iff f₁ (okAll_append.mp ok.2).2).mp h₂
  have := sound_next hi (acc := acc) (pre := .atom t :: (lab ++ [.atom u])) f fits (okAll_append.mp ok.2).2.2 h₃ fun {J₂ body js tail i} f₂ s tl => by
    obtain rfl := Around.Fits.same f₁ f₂
    have := Tail.catch_ w e again g hf s tl
    simpa using this
  simpa using this

theorem sound_delegate {n : Nat} (hi : InstrsSound n) {is : List Instr} {b : Open} {next : LabelIdx → Instr} (fits : ∀ b' ∈ b :: open_, ∃ J, b'.around.Fits J) (ok : OkAll (.atom t :: rest)) (w : t.isWord = true) (e : t.text = "delegate")
    (hf : b.form.withDelegate acc.reverse = some next) (h : Reads (instrs (n + 1) I (b :: open_) acc (.atom t :: rest)) is) : Remaining J (b :: open_) acc (.atom t :: rest) is := by
  rw [instrs_delegate w e hf] at h
  obtain ⟨rest₁, h₁, h'⟩ := reads_bind.mp h
  obtain ⟨⟨l, rest₂⟩, h₂, h₃⟩ := reads_bind.mp h'
  clear h h'
  obtain ⟨J₁, f₁⟩ := fits b (List.mem_cons_self ..)
  obtain ⟨lab, rfl, again⟩ := label_before ok.2 h₁
  obtain ⟨u, rfl, g⟩ := (aroundIndex_iff f₁ (okAll_append.mp ok.2).2).mp h₂
  have r := hi f₁ (fun b' hm => fits b' (List.mem_cons_of_mem _ hm)) (okAll_append.mp ok.2).2.2 h₃
  have := Remaining.cons (J' := J) (acc := acc) (js := []) (body := []) f₁ .nil (by rw [List.append_nil]; exact Tail.delegate (is := acc.reverse) w e again g hf) r
  simpa using this

theorem instrs_sound {n : Nat} (hi : InstrsSound n) (hf : FoldedSound n) : InstrsSound (n + 1) := by
  intro I J open_ acc is ns f fits ok h
  cases ns with
  | nil =>
    cases open_ with
    | nil =>
      rw [instrs_nil] at h
      cases reads_pure.mp h
      simpa using Remaining.nil (acc := acc) (Seq.nil (J := J))
    | cons b open_ => exact absurd h reads_fail
  | cons node rest =>
    cases node with
    | list source inside =>
      rw [instrs_list] at h
      obtain ⟨more, h₁, h₂⟩ := reads_bind.mp h
      have s := hf f ok.1 h₁
      have r := hi f fits ok.2 h₂
      rw [List.reverseAux_eq] at r
      exact r.before (pre := [.list source inside]) fun s' => .folded s s'
    | atom t =>
      cases w : t.isWord with
      | false => unfold instrs at h; rw [ite_eq_left w] at h; exact absurd h reads_unexpected
      | true =>
        by_cases hb : isBlockWord t.text = true
        · exact sound_block hi f fits ok w hb h
        · have h' := h
          unfold instrs at h
          rw [ite_eq_right (by rw [w]; decide), ite_eq_right hb] at h
          split at h
          · next e => exact sound_end hi fits ok w e h'
          · next e => split at h
                      · next hform => exact sound_else hi f fits ok w e hform h'
                      · exact absurd h reads_unexpected
          · next e => split at h
                      · next hform => exact sound_catch hi f fits ok w e hform h'
                      · exact absurd h reads_unexpected
          · next e => split at h
                      · next hform => exact sound_catch_all hi f fits ok w e hform h'
                      · exact absurd h reads_unexpected
          · next e => split at h
                      · next hform => exact sound_delegate hi fits ok w e hform h'
                      · exact absurd h reads_unexpected
          · exact sound_plain hi f fits ok w h

/-! ## Folded instructions -/

theorem group_is {word : String} {inside : List Node} (h : group? word ns = some (inside, rest)) : ∃ source t, ns = .list source (.atom t :: inside) :: rest ∧ t.text = word := by
  unfold group? at h
  split at h
  · split at h
    · next e => cases h; exact ⟨_, _, rfl, e⟩
    · cases h
  · cases h

theorem conditions_sound {n : Nat} (hf : FoldedSound n) (hc : ConditionsSound n) : ConditionsSound (n + 1) := by
  intro I J acc is ns rest f ok h
  cases ns with
  | nil => cases reads_pure.mp h; exact ⟨[], [], rfl, by simp, .nil⟩
  | cons node more =>
    cases node with
    | atom t => cases reads_pure.mp h; exact ⟨[], [], rfl, by simp, .nil⟩
    | list source inside =>
      unfold foldedUpToThen at h
      split at h
      · cases reads_pure.mp h; exact ⟨[], [], rfl, by simp, .nil⟩
      · obtain ⟨xs, h₁, h₂⟩ := reads_bind.mp h
        obtain ⟨before, more', rfl, rfl, c⟩ := hc f ok.2 h₂
        exact ⟨.list source inside :: before, xs ++ more', rfl, by simp, .cons (hf f ok.1 h₁) c⟩

theorem clauses_sound {n : Nat} (hi : InstrsSound n) (hc : ClausesSound n) : ClausesSound (n + 1) := by
  intro I I' J J' acc cs ns f f' ok h
  cases ns with
  | nil =>
    have : foldedClauses (n + 1) I I' acc [] = pure acc.reverse := rfl
    rw [this] at h; cases reads_pure.mp h; exact ⟨[], by simp, .nil⟩
  | cons node more =>
    have step : foldedClauses (n + 1) I I' acc (node :: more) = match group? "catch" (node :: more) with
      | some (inside, rest) => I.index .tagidx inside >>= fun p => instrs n I' [] [] p.2 >>= fun is => foldedClauses n I I' (.CATCH p.1 is :: acc) rest
      | none => match group? "catch_all" (node :: more) with
        | some (inside, rest) => instrs n I' [] [] inside >>= fun is => done rest >>= fun _ => pure (.CATCH_ALL is :: acc).reverse
        | none => unexpected (node :: more) := rfl
    rw [step] at h
    split at h
    · next inside rest' e =>
      obtain ⟨source, t, hn, ht⟩ := group_is e
      cases hn
      obtain ⟨⟨x, inside'⟩, h₁, h₂⟩ := reads_bind.mp h
      obtain ⟨is, h₃, h₄⟩ := reads_bind.mp h₂
      obtain ⟨u, rfl, g⟩ := (aroundIndex_iff f ok.1.2).mp h₁
      obtain ⟨more', rfl, c⟩ := hc f f' ok.2 h₄
      exact ⟨.CATCH x is :: more', by simp, .catch_ ht g (hi.whole f' ok.1.2.2 h₃) c⟩
    · split at h
      · next inside rest' e =>
        obtain ⟨source, t, hn, ht⟩ := group_is e
        cases hn
        obtain ⟨is, h₁, h₂⟩ := reads_bind.mp h
        obtain ⟨_, h₃, h₄⟩ := reads_bind.mp h₂
        obtain rfl := reads_done.mp h₃
        cases reads_pure.mp h₄
        exact ⟨[.CATCH_ALL is], by simp, .catchAll ht (hi.whole f' ok.1.2 h₁)⟩
      · exact absurd h reads_unexpected

theorem folded_sound {n : Nat} (hi : InstrsSound n) (hc : ConditionsSound n) (hl : ClausesSound n) : FoldedSound (n + 1) := by
  intro I J source is ns f ok h
  cases ns with
  | nil => exact absurd h reads_fail
  | cons node rest =>
    cases node with
    | list _ _ => exact absurd h reads_fail
    | atom t =>
      cases w : t.isWord with
      | false => unfold folded at h; rw [ite_eq_left w] at h; exact absurd h reads_unexpected
      | true =>
        by_cases hif : t.text = "if"
        · rw [folded_if w hif] at h
          obtain ⟨⟨name, I', rest₁⟩, h₁, h'⟩ := reads_bind.mp h
          obtain ⟨⟨bt, rest₂⟩, h₂, h''⟩ := reads_bind.mp h'
          obtain ⟨⟨conditions, rest₃⟩, h₃, h₄⟩ := reads_bind.mp h''
          clear h h' h''
          obtain ⟨lab, J', rfl, gl, f'⟩ := label_sound f ok.2 h₁
          have ok₁ := (okAll_append.mp ok.2).2
          obtain ⟨hd, rfl, gt⟩ := blocktype_sound f ok₁ h₂
          have ok₂ := (okAll_append.mp ok₁).2
          obtain ⟨before, more, rfl, e, c⟩ := hc f ok₂ h₃
          obtain rfl : conditions = more := by simpa using e
          have ok₃ := (okAll_append.mp ok₂).2
          dsimp only at h₄
          split at h₄
          · exact absurd h₄ reads_unexpected
          · next inside rest' e =>
            obtain ⟨source', u, rfl, hu⟩ := group_is e
            obtain ⟨first, h₅, h₆⟩ := reads_bind.mp h₄
            have s := hi.whole f' ok₃.1.2 h₅
            split at h₆
            · obtain ⟨_, h₇, h₈⟩ := reads_bind.mp h₆
              obtain rfl := reads_done.mp h₇
              cases reads_pure.mp h₈
              exact .if_ w hif gl gt c hu s
            · next inside' rest'' e' =>
              obtain ⟨source'', v, rfl, hv⟩ := group_is e'
              obtain ⟨second, h₇, h₈⟩ := reads_bind.mp h₆
              obtain ⟨_, h₉, h₁₀⟩ := reads_bind.mp h₈
              obtain rfl := reads_done.mp h₉
              cases reads_pure.mp h₁₀
              exact .ifElse w hif gl gt c hu s hv (hi.whole f' ok₃.2.1.2 h₇)
        · by_cases htry : t.text = "try"
          · rw [folded_try w htry] at h
            obtain ⟨⟨name, I', rest₁⟩, h₁, h'⟩ := reads_bind.mp h
            obtain ⟨⟨bt, rest₂⟩, h₂, h₃⟩ := reads_bind.mp h'
            clear h h'
            obtain ⟨lab, J', rfl, gl, f'⟩ := label_sound f ok.2 h₁
            have ok₁ := (okAll_append.mp ok.2).2
            obtain ⟨hd, rfl, gt⟩ := blocktype_sound f ok₁ h₂
            have ok₂ := (okAll_append.mp ok₁).2
            dsimp only at h₃
            split at h₃
            · exact absurd h₃ reads_unexpected
            · next inside rest' e =>
              obtain ⟨source', u, rfl, hu⟩ := group_is e
              obtain ⟨body, h₅, h₆⟩ := reads_bind.mp h₃
              have s := hi.whole f' ok₂.1.2 h₅
              split at h₆
              · next inside' rest'' e' =>
                obtain ⟨source'', v, rfl, hv⟩ := group_is e'
                obtain ⟨⟨l, more⟩, h₇, h₈⟩ := reads_bind.mp h₆
                obtain ⟨_, h₉, h₁₀⟩ := reads_bind.mp h₈
                obtain ⟨_, h₁₁, h₁₂⟩ := reads_bind.mp h₁₀
                obtain rfl : more = [] := reads_done.mp h₉
                obtain rfl := reads_done.mp h₁₁
                cases reads_pure.mp h₁₂
                obtain ⟨z, rfl, g⟩ := (aroundIndex_iff f ok₂.2.1.2).mp h₇
                exact .delegate w htry gl gt hu s hv g
              · obtain ⟨cs, h₇, h₈⟩ := reads_bind.mp h₆
                cases reads_pure.mp h₈
                obtain ⟨more, rfl, c⟩ := hl f f' ok₂.2 h₇
                exact .try_ w htry gl gt hu s (by simpa using c)
          · by_cases hb : isBlockWord t.text = true
            · rw [folded_block w hb hif htry] at h
              obtain ⟨⟨name, I', rest₁⟩, h₁, h'⟩ := reads_bind.mp h
              obtain ⟨⟨form, rest₂⟩, h₂, h''⟩ := reads_bind.mp h'
              obtain ⟨body, h₃, h₄⟩ := reads_bind.mp h''
              clear h h' h''
              cases reads_pure.mp h₄
              obtain ⟨lab, J', rfl, gl, f'⟩ := label_sound f ok.2 h₁
              have ok₁ := (okAll_append.mp ok.2).2
              obtain ⟨hd, rfl, gh⟩ := head_sound f ok₁ hb h₂
              exact .block w hif htry gl gh (hi.whole f' (okAll_append.mp ok₁).2 h₃)
            · have h : Reads (plain I t.text t.source rest >>= fun p => instrs n I [] [] p.2 >>= fun before => pure (before ++ [p.1])) is := by
                unfold folded at h
                rwa [ite_eq_right (by rw [w]; decide), ite_eq_right hif, ite_eq_right htry, ite_eq_right hb] at h
              obtain ⟨⟨i, rest₁⟩, h₁, h'⟩ := reads_bind.mp h
              obtain ⟨before, h₂, h₃⟩ := reads_bind.mp h'
              cases reads_pure.mp h₃
              obtain ⟨ms, rfl, d⟩ := plain_sound f ok.2 h₁
              exact .plain w d (hi.whole f (okAll_append.mp ok.2).2 h₂)

theorem all_sound : ∀ n, InstrsSound n ∧ FoldedSound n ∧ ConditionsSound n ∧ ClausesSound n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro I J open_ acc is ns f fits ok h
      cases ns with
      | nil =>
        cases open_ with
        | nil => rw [instrs_nil] at h; cases reads_pure.mp h; simpa using Remaining.nil (acc := acc) (Seq.nil (J := J))
        | cons _ _ => exact absurd h reads_fail
      | cons _ _ => exact absurd h reads_unexpected
    · intro I J source is ns f ok h
      cases ns with
      | nil => exact absurd h reads_fail
      | cons node _ => cases node <;> exact absurd h reads_fail
    · intro I J acc is ns rest f ok h
      have none_ (h : Reads (pure (acc, ns)) (is, rest)) : ∃ before more, ns = before ++ rest ∧ is = acc ++ more ∧ Conditions J before more := by cases reads_pure.mp h; exact ⟨[], [], rfl, by simp, .nil⟩
      cases ns with
      | nil => exact none_ h
      | cons node more =>
        cases node with
        | atom t => exact none_ h
        | list source inside =>
          unfold foldedUpToThen at h
          split at h
          · exact none_ h
          · exact absurd h reads_unexpected
    · intro I I' J J' acc cs ns f f' ok h
      cases ns with
      | nil => have : foldedClauses 0 I I' acc [] = pure acc.reverse := rfl
               rw [this] at h; cases reads_pure.mp h; exact ⟨[], by simp, .nil⟩
      | cons _ _ => exact absurd h reads_unexpected
  | n + 1 => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := all_sound n
    exact ⟨instrs_sound h₁ h₂, folded_sound h₁ h₃ h₄, conditions_sound h₂ h₃, clauses_sound h₁ h₄⟩

/-- spec 016 FR2: instructions are read exactly where they are a sequence. -/
theorem seq_iff (f : I.Fits J) (ok : OkAll ns) {is : List Instr} {n : Nat} (enough : sizes ns ≤ n) : Reads (instrs n I [] [] ns) is ↔ Seq J ns is :=
  ⟨InstrsSound.whole (all_sound n).1 f ok, fun h => SeqReads.whole (seq_complete h) f ok enough⟩

end Wasm.Text
