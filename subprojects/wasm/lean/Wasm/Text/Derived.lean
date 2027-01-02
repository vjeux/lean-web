import Wasm.Text.Sound

/-!
# The grammar derives each sequence of instructions

(spec 016 FR2)
-/

namespace Wasm.Text

variable {J J' : IdCtxt} {ns ms rest : List Node} {name : Option Name} {t : Token}

/-! ## Sequences of the grammar -/

theorem derived_nil : Spec.Tinstrs_ J [] [] := by simpa using Spec.Tinstrs_.instr (I := J) (ins := []) (bss := []) rfl (by simp)

theorem derived_one {us : List String} {i : Instr} (g : Spec.Tinstr_ J us i) : Spec.Tinstrs_ J us [i] := by simpa using Spec.Tinstrs_.instrs_2 g derived_nil
theorem derived_block {us : List String} {i : Instr} (g : Spec.Tblockinstr_ J us i) : Spec.Tinstrs_ J us [i] := derived_one (.blockinstr g)

theorem derived_each {ins : List Instr} {bss : List (List String)} (same : ins.length = bss.length) (each : ∀ i bs, (i, bs) ∈ List.zip ins bss → Spec.Tinstr_ J bs i) {vs : List String} {ys : List Instr} (h : Spec.Tinstrs_ J vs ys) :
    Spec.Tinstrs_ J (bss.flatten ++ vs) (ins ++ ys) := by
  induction ins generalizing bss with
  | nil => obtain rfl := List.length_eq_zero_iff.mp same.symm; exact h
  | cons i ins ih =>
    cases bss with
    | nil => cases same
    | cons bs bss =>
      have := Spec.Tinstrs_.instrs_2 (each i bs (List.mem_cons_self ..)) (ih (Nat.succ.inj same) (fun i bs hm => each i bs (List.mem_cons_of_mem _ hm)))
      simpa using this

theorem derived_append {us vs : List String} {xs ys : List Instr} (h : Spec.Tinstrs_ J us xs) (h' : Spec.Tinstrs_ J vs ys) : Spec.Tinstrs_ J (us ++ vs) (xs ++ ys) := by
  have all : ∀ {J : IdCtxt} {us : List String} {xs : List Instr}, Spec.Tinstrs_ J us xs → ∀ {vs ys}, Spec.Tinstrs_ J vs ys → Spec.Tinstrs_ J (us ++ vs) (xs ++ ys) := by
    intro J us xs h
    refine Spec.Tinstrs_.rec (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True) (motive_3 := fun J us xs _ => ∀ {vs ys}, Spec.Tinstrs_ J vs ys → Spec.Tinstrs_ J (us ++ vs) (xs ++ ys)) (motive_4 := fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    case refine_11 => intro I ins bss same each _ vs ys h; exact derived_each same each h
    case refine_12 => intro I xs ys' us us' g _ _ ih vs ys h; rw [List.append_assoc, List.append_assoc]; exact .instrs g (ih h)
    case refine_13 => intro I i ys' us us' g _ _ ih vs ys h; rw [List.append_assoc, List.append_assoc]; exact .instrs_2 g (ih h)
    all_goals (intros; exact True.intro)
  exact all h h'

/-! ## The label once more -/

/-- The label of a block once more, as the grammar has it behind a keyword. -/
def Repeated (name : Option Name) (us : List String) : Prop :=
  ∃ (id? : Option Name) (bs? : Option (List String)), id?.isSome = bs?.isSome ∧ (∀ nm bs, (nm, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs nm) ∧ (id? = none ∨ id? = name) ∧ us = bs?.getD []

theorem repeated_none : Repeated name [] := ⟨none, none, rfl, by simp [zip?], .inl rfl, rfl⟩

theorem Again.repeated {lab : List Node} (h : Again name lab) (ok : OkAll lab) : Repeated name (wordsOf lab) := by
  cases h with
  | none => exact repeated_none
  | @some t nm hk =>
    have g : Spec.Tid t.text.toList nm := by have := ok.1.1; unfold Token.Ok at this; rw [hk] at this; exact this
    refine ⟨Option.some nm, Option.some [t.text], rfl, ?_, .inr rfl, rfl⟩
    intro nm' bs hm
    simp only [zip?, Option.mem_def, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact id_lexeme g

/-! ## The clauses of a `try` -/

/-- Clauses for tags one behind the other: `catch`, the label once more, a tag and instructions, which are `P`. -/
inductive Catches (J : IdCtxt) (P : List String → List Instr → Prop) (name : Option Name) : List String → List Clause → Prop where
  | nil : Catches J P name [] []
  | cons {lab xs bs rest : List String} {x : TagIdx} {is : List Instr} {cs : List Clause} : Repeated name lab → Spec.Ttagidx_ J xs x → P bs is → Catches J P name rest cs →
      Catches J P name ("catch" :: (lab ++ (xs ++ (bs ++ rest)))) (.CATCH x is :: cs)

theorem Catches.append {P : List String → List Instr → Prop} {us vs : List String} {cs ds : List Clause} (h : Catches J P name us cs) (h' : Catches J P name vs ds) : Catches J P name (us ++ vs) (cs ++ ds) := by
  induction h with
  | nil => exact h'
  | cons r g s _ ih => simpa using Catches.cons r g s ih

/-- The same as the lists of the grammar. -/
theorem Catches.lists {us : List String} {cs : List Clause} (h : Catches J (Spec.Tinstrs_ J') name us cs) : ∃ (in_2ss : List (List Instr)) (xs : List Idx) (id_1?s : List (Option Name)) (bs_3?s : List (Option (List String))) (bs_4s bs_5s : List (List String)),
    id_1?s.length = in_2ss.length ∧ id_1?s.length = xs.length ∧ id_1?s.length = bs_3?s.length ∧ id_1?s.length = bs_4s.length ∧ id_1?s.length = bs_5s.length ∧
    (∀ id_1? bs_3?, (id_1?, bs_3?) ∈ List.zip id_1?s bs_3?s → id_1?.isSome = bs_3?.isSome) ∧ (∀ id_1? bs_3?, (id_1?, bs_3?) ∈ List.zip id_1?s bs_3?s → ∀ nm bs, (nm, bs) ∈ zip? id_1? bs_3? → Lexeme Spec.Tid bs nm) ∧
    (∀ x bs_4, (x, bs_4) ∈ List.zip xs bs_4s → Spec.Ttagidx_ J bs_4 x) ∧ (∀ in_2s bs_5, (in_2s, bs_5) ∈ List.zip in_2ss bs_5s → Spec.Tinstrs_ J' bs_5 in_2s) ∧ (∀ id_1? ∈ id_1?s, id_1? = none ∨ id_1? = name) ∧
    us = ((List.zip bs_3?s (List.zip bs_4s bs_5s)).map fun (bs_3?, bs_4, bs_5) => ["catch"] ++ bs_3?.getD [] ++ bs_4 ++ bs_5).flatten ∧ cs = (List.zip in_2ss xs).map fun (in_2s_1, x_1) => Clause.CATCH x_1 in_2s_1 := by
  induction h with
  | nil => exact ⟨[], [], [], [], [], [], rfl, rfl, rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun, rfl, rfl⟩
  | @cons lab xs bs rest x is cs r g s _ ih =>
    obtain ⟨iss, xs', ids, as, bs', bs'', l₁, l₂, l₃, l₄, l₅, h₁, h₂, h₃, h₄, h₅, rfl, rfl⟩ := ih
    obtain ⟨id?, a?, e₁, e₂, e₃, rfl⟩ := r
    refine ⟨is :: iss, x :: xs', id? :: ids, a? :: as, xs :: bs', bs :: bs'', by simp [l₁], by simp [l₂], by simp [l₃], by simp [l₄], by simp [l₅], ?_, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · intro i b hm; rcases List.mem_cons.mp hm with e | hm; cases e; exact e₁; exact h₁ i b hm
    · intro i b hm; rcases List.mem_cons.mp hm with e | hm; cases e; exact e₂; exact h₂ i b hm
    · intro i b hm; rcases List.mem_cons.mp hm with e | hm; cases e; exact g; exact h₃ i b hm
    · intro i b hm; rcases List.mem_cons.mp hm with e | hm; cases e; exact s; exact h₄ i b hm
    · intro i hm; rcases List.mem_cons.mp hm with e | hm; cases e; exact e₃; exact h₅ i hm

/-- And the other way round, for clauses whose instructions are `P`. -/
theorem catches_of_lists {P : List String → List Instr → Prop} {in_2ss : List (List Instr)} {xs : List Idx} {ids : List (Option Name)} {as : List (Option (List String))} {bs bs' : List (List String)} (l₁ : ids.length = in_2ss.length) (l₂ : ids.length = xs.length)
    (l₃ : ids.length = as.length) (l₄ : ids.length = bs.length) (l₅ : ids.length = bs'.length) (h₁ : ∀ i b, (i, b) ∈ List.zip ids as → i.isSome = b.isSome) (h₂ : ∀ i b, (i, b) ∈ List.zip ids as → ∀ nm bs, (nm, bs) ∈ zip? i b → Lexeme Spec.Tid bs nm)
    (h₃ : ∀ x b, (x, b) ∈ List.zip xs bs → Spec.Ttagidx_ J b x) (h₄ : ∀ i b, (i, b) ∈ List.zip in_2ss bs' → P b i) (h₅ : ∀ i ∈ ids, i = none ∨ i = name) :
    Catches J P name ((List.zip as (List.zip bs bs')).map fun (a, b, b') => ["catch"] ++ a.getD [] ++ b ++ b').flatten ((List.zip in_2ss xs).map fun (i, x) => Clause.CATCH x i) := by
  induction ids generalizing in_2ss xs as bs bs' with
  | nil => obtain rfl := List.length_eq_zero_iff.mp l₁.symm; obtain rfl := List.length_eq_zero_iff.mp l₃.symm; exact .nil
  | cons id ids ih =>
    cases in_2ss with
    | nil => cases l₁
    | cons is iss => cases xs with
      | nil => cases l₂
      | cons x xs => cases as with
        | nil => cases l₃
        | cons a as => cases bs with
          | nil => cases l₄
          | cons b bs => cases bs' with
            | nil => cases l₅
            | cons b' bs' =>
              have := Catches.cons (P := P) ⟨id, a, h₁ id a (List.mem_cons_self ..), h₂ id a (List.mem_cons_self ..), h₅ id (List.mem_cons_self ..), rfl⟩ (h₃ x b (List.mem_cons_self ..)) (h₄ is b' (List.mem_cons_self ..))
                (ih (Nat.succ.inj l₁) (Nat.succ.inj l₂) (Nat.succ.inj l₃) (Nat.succ.inj l₄) (Nat.succ.inj l₅) (fun i b hm => h₁ i b (List.mem_cons_of_mem _ hm)) (fun i b hm => h₂ i b (List.mem_cons_of_mem _ hm)) (fun x b hm => h₃ x b (List.mem_cons_of_mem _ hm))
                  (fun i b hm => h₄ i b (List.mem_cons_of_mem _ hm)) (fun i hm => h₅ i (List.mem_cons_of_mem _ hm)))
              simpa using this

/-! ## What there is of a block so far -/

/-- The words of a block in front of the instructions that it is at, by what it is so far. -/
def Begun (J J' : IdCtxt) (name : Option Name) (pre : List String) : Form → Prop
  | .last f => ∀ {bs lab : List String} {is : List Instr}, Spec.Tinstrs_ J' bs is → Repeated name lab → Spec.Tblockinstr_ J (pre ++ (bs ++ "end" :: lab)) (f is)
  | .first bt => ∃ lab hd, pre = "if" :: (lab ++ hd) ∧ Spec.Tlabel_ J lab (name, J') ∧ Spec.Tblocktype_ J hd bt
  | .tried bt => ∃ lab hd, pre = "try" :: (lab ++ hd) ∧ Spec.Tlabel_ J lab (name, J') ∧ Spec.Tblocktype_ J hd bt
  | .caught bt body before x => ∃ lab hd bs cl again xs, pre = "try" :: (lab ++ (hd ++ (bs ++ (cl ++ "catch" :: (again ++ xs))))) ∧ Spec.Tlabel_ J lab (name, J') ∧ Spec.Tblocktype_ J hd bt ∧ Spec.Tinstrs_ J' bs body ∧
      Catches J (Spec.Tinstrs_ J') name cl before.reverse ∧ Repeated name again ∧ Spec.Ttagidx_ J xs x

theorem begun_if {lab hd : List String} {bt : BlockType} (gl : Spec.Tlabel_ J lab (name, J')) (gt : Spec.Tblocktype_ J hd bt) {bs cs again again' : List String} {is js : List Instr} (s : Spec.Tinstrs_ J' bs is) (r : Repeated name again)
    (s' : Spec.Tinstrs_ J' cs js) (r' : Repeated name again') : Spec.Tblockinstr_ J ("if" :: (lab ++ (hd ++ (bs ++ "else" :: (again ++ (cs ++ "end" :: again')))))) (.IF_ELSE bt is js) := by
  obtain ⟨id?, a?, e₁, e₂, e₃, rfl⟩ := r
  obtain ⟨id'?, a'?, e₁', e₂', e₃', rfl⟩ := r'
  simpa using Spec.Tblockinstr_.IF_ELSE gl gt s e₁ e₂ s' e₁' e₂' e₃ e₃'

theorem begun_short {lab hd : List String} {bt : BlockType} (gl : Spec.Tlabel_ J lab (name, J')) (gt : Spec.Tblocktype_ J hd bt) {bs again : List String} {is : List Instr} (s : Spec.Tinstrs_ J' bs is) (r : Repeated name again) :
    Spec.Tblockinstr_ J ("if" :: (lab ++ (hd ++ (bs ++ "end" :: again)))) (.IF_ELSE bt is []) := by
  have whole := begun_if gl gt s repeated_none derived_nil r
  obtain ⟨id?, a?, e₁, e₂, _, rfl⟩ := r
  have := Spec.Tblockinstr_.abbrev_if (bs_3? := a?) (name? := id?) gl gt s e₁.symm (fun bs nm hm => e₂ nm bs (by revert hm; cases a? <;> cases id? <;> simp [zip?]; intro a b; exact ⟨b, a⟩)) (by simpa using whole)
  simpa using this

theorem begun_try {lab hd : List String} {bt : BlockType} (gl : Spec.Tlabel_ J lab (name, J')) (gt : Spec.Tblocktype_ J hd bt) {bs cl again : List String} {is : List Instr} {cs : List Clause} (s : Spec.Tinstrs_ J' bs is) (c : Catches J (Spec.Tinstrs_ J') name cl cs)
    (r : Repeated name again) : Spec.Tblockinstr_ J ("try" :: (lab ++ (hd ++ (bs ++ (cl ++ "end" :: again))))) (.TRY bt is cs) := by
  obtain ⟨id?, a?, e₁, e₂, e₃, rfl⟩ := r
  obtain ⟨iss, xs', ids, as, bs', bs'', l₁, l₂, l₃, l₄, l₅, h₁, h₂, h₃, h₄, h₅, rfl, rfl⟩ := c.lists
  simpa using Spec.Tblockinstr_.TRY_CATCH gl gt s l₁ l₂ l₃ l₄ l₅ h₁ h₂ h₃ h₄ e₁ e₂ h₅ e₃ (by omega)

theorem begun_all {lab hd : List String} {bt : BlockType} (gl : Spec.Tlabel_ J lab (name, J')) (gt : Spec.Tblocktype_ J hd bt) {bs cl again ds again' : List String} {is js : List Instr} {cs : List Clause} (s : Spec.Tinstrs_ J' bs is)
    (c : Catches J (Spec.Tinstrs_ J') name cl cs) (r : Repeated name again) (s' : Spec.Tinstrs_ J' ds js) (r' : Repeated name again') :
    Spec.Tblockinstr_ J ("try" :: (lab ++ (hd ++ (bs ++ (cl ++ "catch_all" :: (again ++ (ds ++ "end" :: again'))))))) (.TRY bt is (cs ++ [.CATCH_ALL js])) := by
  obtain ⟨id?, a?, e₁, e₂, e₃, rfl⟩ := r
  obtain ⟨id'?, a'?, e₁', e₂', e₃', rfl⟩ := r'
  obtain ⟨iss, xs', ids, as, bs', bs'', l₁, l₂, l₃, l₄, l₅, h₁, h₂, h₃, h₄, h₅, rfl, rfl⟩ := c.lists
  simpa using Spec.Tblockinstr_.TRY_CATCH_CATCH_ALL gl gt s l₁ l₂ l₃ l₄ l₅ h₁ h₂ h₃ h₄ e₁ e₂ s' e₁' e₂' h₅ e₃' e₃ (by omega)

theorem begun_delegate {lab hd : List String} {bt : BlockType} (gl : Spec.Tlabel_ J lab (name, J')) (gt : Spec.Tblocktype_ J hd bt) {bs again ls : List String} {is : List Instr} {l : LabelIdx} (s : Spec.Tinstrs_ J' bs is) (r : Repeated name again)
    (g : Spec.Tlabelidx_ J ls l) : Spec.Tblockinstr_ J ("try" :: (lab ++ (hd ++ (bs ++ "delegate" :: (again ++ ls))))) (.TRY_DELEGATE bt is l) := by
  obtain ⟨id?, a?, e₁, e₂, e₃, rfl⟩ := r
  simpa using Spec.Tblockinstr_.TRY_DELEGATE gl gt s e₁ e₂ g e₃

/-! ## Each part of a sequence -/

/-- What the tail of a block adds to the words in front of it makes the block. -/
def TailDerived (J J' : IdCtxt) (name : Option Name) (form : Form) (is : List Instr) (ns : List Node) (i : Instr) : Prop :=
  OkAll ns → ∀ {pre bs : List String}, Begun J J' name pre form → Spec.Tinstrs_ J' bs is → Spec.Tblockinstr_ J (pre ++ (bs ++ wordsOf ns)) i

theorem words_nil : wordsOf [] = [] := rfl
theorem words_atom (t : Token) (ns : List Node) : wordsOf (.atom t :: ns) = t.text :: wordsOf ns := rfl
theorem words_list (source : List Char) (inside ns : List Node) : wordsOf (.list source inside :: ns) = "(" :: (wordsOf inside ++ ")" :: wordsOf ns) := by simp [wordsOf, Node.words]

theorem begun_close {form : Form} {pre bs again : List String} {is : List Instr} (b : Begun J J' name pre form) (s : Spec.Tinstrs_ J' bs is) (r : Repeated name again) : Spec.Tblockinstr_ J (pre ++ (bs ++ "end" :: again)) (form.close is) := by
  cases form with
  | last f => exact b s r
  | first bt => obtain ⟨lab, hd, rfl, gl, gt⟩ := b; simpa [Form.close] using begun_short gl gt s r
  | tried bt => obtain ⟨lab, hd, rfl, gl, gt⟩ := b; simpa [Form.close] using begun_try gl gt s .nil r
  | caught bt body before x =>
    obtain ⟨lab, hd, bs', cl, again', xs, rfl, gl, gt, s', c, r', g⟩ := b
    have := begun_try gl gt s' (c.append (.cons r' g s .nil)) r
    simpa [Form.close] using this

theorem derived_end {lab : List Node} {form : Form} {is : List Instr} (e : t.text = "end") (h : Again name lab) : TailDerived J J' name form is (.atom t :: lab) (form.close is) := by
  intro ok pre bs b s
  rw [words_atom, e]; exact begun_close b s (h.repeated ok.2)

theorem derived_else {lab body tail : List Node} {form next : Form} {is js : List Instr} {i : Instr} (e : t.text = "else") (h : Again name lab) (hf : form.withElse is = some next) (s : OkAll body → Spec.Tinstrs_ J' (wordsOf body) js)
    (ih : TailDerived J J' name next js tail i) : TailDerived J J' name form is (.atom t :: (lab ++ (body ++ tail))) i := by
  intro ok pre bs b s₀
  have ok₁ := (okAll_append.mp ok.2).2
  cases form with
  | first bt =>
    cases hf
    obtain ⟨lab', hd, rfl, gl, gt⟩ := b
    have r := h.repeated (okAll_append.mp ok.2).1
    have := ih (okAll_append.mp ok₁).2 (pre := "if" :: (lab' ++ (hd ++ (bs ++ "else" :: wordsOf lab)))) (bs := wordsOf body) (fun {cs again is'} s r' => by simpa using begun_if gl gt s₀ r s r') (s (okAll_append.mp ok₁).1)
    rw [words_atom, e]; simpa [wordsOf_append] using this
  | _ => cases hf

theorem derived_catch {u : Token} {x : TagIdx} {lab body tail : List Node} {form : Form} {next : TagIdx → Form} {is js : List Instr} {i : Instr} (e : t.text = "catch") (h : Again name lab) (g : Indexed J .tagidx [u.text] x) (hf : form.withCatch is = some next)
    (s : OkAll body → Spec.Tinstrs_ J' (wordsOf body) js) (ih : TailDerived J J' name (next x) js tail i) : TailDerived J J' name form is (.atom t :: (lab ++ (.atom u :: (body ++ tail)))) i := by
  intro ok pre bs b s₀
  have ok₁ := (okAll_append.mp ok.2).2.2
  have r := h.repeated (okAll_append.mp ok.2).1
  have whole {pre' : List String} (b' : Begun J J' name pre' (next x)) (e' : pre' = pre ++ (bs ++ "catch" :: (wordsOf lab ++ [u.text]))) : Spec.Tblockinstr_ J (pre ++ (bs ++ wordsOf (.atom t :: (lab ++ (.atom u :: (body ++ tail)))))) i := by
    have := ih (okAll_append.mp ok₁).2 b' (s (okAll_append.mp ok₁).1)
    rw [words_atom, e, wordsOf_append, words_atom, wordsOf_append]; rw [e'] at this; simpa using this
  cases form with
  | tried bt =>
    cases hf
    obtain ⟨lab', hd, rfl, gl, gt⟩ := b
    exact whole ⟨lab', hd, bs, [], wordsOf lab, [u.text], rfl, gl, gt, s₀, .nil, r, g⟩ (by simp)
  | caught bt body' before y =>
    cases hf
    obtain ⟨lab', hd, bs', cl, again', xs, rfl, gl, gt, s', c, r', g'⟩ := b
    exact whole ⟨lab', hd, bs', cl ++ "catch" :: (again' ++ (xs ++ bs)), wordsOf lab, [u.text], rfl, gl, gt, s', by rw [List.reverse_cons]; simpa using c.append (.cons r' g' s₀ .nil), r, g⟩ (by simp)
  | _ => cases hf

theorem derived_catch_all {lab body tail : List Node} {form next : Form} {is js : List Instr} {i : Instr} (e : t.text = "catch_all") (h : Again name lab) (hf : form.withCatchAll is = some next) (s : OkAll body → Spec.Tinstrs_ J' (wordsOf body) js)
    (ih : TailDerived J J' name next js tail i) : TailDerived J J' name form is (.atom t :: (lab ++ (body ++ tail))) i := by
  intro ok pre bs b s₀
  have ok₁ := (okAll_append.mp ok.2).2
  have r := h.repeated (okAll_append.mp ok.2).1
  cases form with
  | tried bt =>
    cases hf
    obtain ⟨lab', hd, rfl, gl, gt⟩ := b
    have := ih (okAll_append.mp ok₁).2 (pre := "try" :: (lab' ++ (hd ++ (bs ++ "catch_all" :: wordsOf lab)))) (bs := wordsOf body) (fun {cs again is'} s r' => by simpa using begun_all gl gt s₀ .nil r s r') (s (okAll_append.mp ok₁).1)
    rw [words_atom, e]; simpa [wordsOf_append] using this
  | caught bt body' before y =>
    cases hf
    obtain ⟨lab', hd, bs', cl, again', xs, rfl, gl, gt, s', c, r', g'⟩ := b
    have := ih (okAll_append.mp ok₁).2 (pre := "try" :: (lab' ++ (hd ++ (bs' ++ (cl ++ "catch" :: (again' ++ (xs ++ (bs ++ "catch_all" :: wordsOf lab)))))))) (bs := wordsOf body)
      (fun {cs again is'} s r'' => by simpa using begun_all gl gt s' (c.append (.cons r' g' s₀ .nil)) r s r'') (s (okAll_append.mp ok₁).1)
    rw [words_atom, e]; simpa [wordsOf_append] using this
  | _ => cases hf

theorem derived_delegate {u : Token} {l : LabelIdx} {lab : List Node} {form : Form} {next : LabelIdx → Instr} {is : List Instr} (e : t.text = "delegate") (h : Again name lab) (g : Indexed J .labelidx [u.text] l) (hf : form.withDelegate is = some next) :
    TailDerived J J' name form is (.atom t :: (lab ++ [.atom u])) (next l) := by
  intro ok pre bs b s₀
  have r := h.repeated (okAll_append.mp ok.2).1
  cases form with
  | tried bt =>
    cases hf
    obtain ⟨lab', hd, rfl, gl, gt⟩ := b
    have := begun_delegate gl gt s₀ r g
    rw [words_atom, e]; simpa [wordsOf_append, wordsOf, Node.words] using this
  | _ => cases hf

/-- The head of a block begins it. -/
theorem derived_head {word : String} {lab hd : List Node} {form : Form} (gl : Spec.Tlabel_ J (wordsOf lab) (name, J')) (h : Head J word hd form) : Begun J J' name (word :: (wordsOf lab ++ wordsOf hd)) form := by
  cases h with
  | block gt =>
    rintro bs again is s ⟨id?, a?, e₁, e₂, e₃, rfl⟩
    simpa using Spec.Tblockinstr_.BLOCK gl gt s e₁ e₂ e₃
  | loop gt =>
    rintro bs again is s ⟨id?, a?, e₁, e₂, e₃, rfl⟩
    simpa using Spec.Tblockinstr_.LOOP gl gt s e₁ e₂ e₃
  | if_ gt => exact ⟨_, _, rfl, gl, gt⟩
  | try_ gt => exact ⟨_, _, rfl, gl, gt⟩
  | table gt c =>
    rintro bs again is s ⟨id?, a?, e₁, e₂, e₃, rfl⟩
    obtain ⟨uss, e, same, each⟩ := clauses_iff.mp c
    have := Spec.Tblockinstr_.TRY_TABLE gl gt same each s e₁ e₂ e₃
    rw [wordsOf_append, e]; simpa using this

/-! ## Folded instructions -/

/-- Folded instructions one behind the other are as many phrases. -/
def ConditionsDerived (J : IdCtxt) (ns : List Node) (is : List Instr) : Prop := OkAll ns → ∃ (bss : List (List String)) (iss : List (List Instr)), wordsOf ns = bss.flatten ∧ is = iss.flatten ∧ bss.length = iss.length ∧
  (∀ bs is, (bs, is) ∈ List.zip bss iss → Spec.Tfoldedinstr_ J bs is)

def CaughtDerived (J J' : IdCtxt) (ns : List Node) (cs : List Clause) : Prop := OkAll ns → ∃ (iss : List (List Instr)) (as : List (List String)) (xs : List TagIdx) (bs : List (List String)) (last : Option (List Instr × List String)),
  iss.length = as.length ∧ iss.length = xs.length ∧ iss.length = bs.length ∧ (∀ a x, (a, x) ∈ List.zip as xs → Spec.Ttagidx_ J a x) ∧ (∀ i b, (i, b) ∈ List.zip iss bs → Spec.Tinstrs_ J' b i) ∧ (∀ p ∈ last, Spec.Tinstrs_ J' p.2 p.1) ∧
  wordsOf ns = ((List.zip as bs).map fun (a, b) => ["(", "catch"] ++ a ++ b ++ [")"]).flatten ++ (last.map fun p => "(" :: "catch_all" :: (p.2 ++ [")"])).getD [] ∧
  cs = (List.zip xs iss).map (fun (x, i) => Clause.CATCH x i) ++ (last.map fun p => [Clause.CATCH_ALL p.1]).getD []

/-- The clauses of a folded `try`, written out. -/
theorem caught_catches {iss : List (List Instr)} {as : List (List String)} {xs : List TagIdx} {bs : List (List String)} (l₁ : iss.length = as.length) (l₂ : iss.length = xs.length) (l₃ : iss.length = bs.length) (h : ∀ a x, (a, x) ∈ List.zip as xs → Spec.Ttagidx_ J a x)
    (h' : ∀ i b, (i, b) ∈ List.zip iss bs → Spec.Tinstrs_ J' b i) : Catches J (Spec.Tinstrs_ J') name ((List.zip as bs).map fun (a, b) => ["catch"] ++ a ++ b).flatten ((List.zip xs iss).map fun (x, i) => Clause.CATCH x i) := by
  induction iss generalizing as xs bs with
  | nil => obtain rfl := List.length_eq_zero_iff.mp l₁.symm; obtain rfl := List.length_eq_zero_iff.mp l₂.symm; exact .nil
  | cons i iss ih =>
    cases as with
    | nil => cases l₁
    | cons a as => cases xs with
      | nil => cases l₂
      | cons x xs => cases bs with
        | nil => cases l₃
        | cons b bs =>
          have := Catches.cons (name := name) (lab := []) repeated_none (h a x (List.mem_cons_self ..)) (h' i b (List.mem_cons_self ..))
            (ih (Nat.succ.inj l₁) (Nat.succ.inj l₂) (Nat.succ.inj l₃) (fun a x hm => h a x (List.mem_cons_of_mem _ hm)) (fun i b hm => h' i b (List.mem_cons_of_mem _ hm)))
          simpa using this

theorem conditions_written {bss : List (List String)} {iss : List (List Instr)} (same : bss.length = iss.length) (each : ∀ bs is, (bs, is) ∈ List.zip bss iss → Spec.Tfoldedinstr_ J bs is) : Spec.Tinstrs_ J bss.flatten iss.flatten := by
  induction bss generalizing iss with
  | nil => obtain rfl := List.length_eq_zero_iff.mp same.symm; exact derived_nil
  | cons bs bss ih =>
    cases iss with
    | nil => cases same
    | cons is iss => exact .instrs (each bs is (List.mem_cons_self ..)) (ih (Nat.succ.inj same) fun bs is hm => each bs is (List.mem_cons_of_mem _ hm))

theorem all_derived : (∀ {J : IdCtxt} {ns : List Node} {is : List Instr}, Seq J ns is → OkAll ns → Spec.Tinstrs_ J (wordsOf ns) is) ∧ ∀ {J : IdCtxt} {ns : List Node} {is : List Instr}, Fold J ns is → OkAll ns → Spec.Tfoldedinstr_ J ("(" :: (wordsOf ns ++ [")"])) is := by
  refine ⟨@Seq.rec (fun J ns is _ => OkAll ns → Spec.Tinstrs_ J (wordsOf ns) is) (fun J J' name form is ns i _ => TailDerived J J' name form is ns i) (fun J ns is _ => OkAll ns → Spec.Tfoldedinstr_ J ("(" :: (wordsOf ns ++ [")"])) is)
      (fun J ns is _ => ConditionsDerived J ns is) (fun J J' ns cs _ => CaughtDerived J J' ns cs) ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20,
    @Fold.rec (fun J ns is _ => OkAll ns → Spec.Tinstrs_ J (wordsOf ns) is) (fun J J' name form is ns i _ => TailDerived J J' name form is ns i) (fun J ns is _ => OkAll ns → Spec.Tfoldedinstr_ J ("(" :: (wordsOf ns ++ [")"])) is)
      (fun J ns is _ => ConditionsDerived J ns is) (fun J J' ns cs _ => CaughtDerived J J' ns cs) ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20⟩
  · intro J _; exact derived_nil
  · intro J t ms ns i is _ g _ ih ok
    have := Spec.Tinstrs_.instrs_2 (.plaininstr (plain_words.mpr g)) (ih (okAll_append.mp ok.2).2)
    simpa [words_atom, wordsOf_append] using this
  · intro J J' t lab hd body tail ns name form is js i _ gl gh _ _ _ hb ht hn ok
    have ok₁ := (okAll_append.mp ok.2).2
    have ok₂ := (okAll_append.mp ok₁).2
    have ok₃ := (okAll_append.mp ok₂).2
    have := Spec.Tinstrs_.instrs_2 (.blockinstr (ht (okAll_append.mp ok₃).1 (derived_head gl gh) (hb (okAll_append.mp ok₂).1))) (hn (okAll_append.mp ok₃).2)
    simpa [words_atom, wordsOf_append] using this
  · intro J source inside ns is js _ _ hf hn ok
    have := Spec.Tinstrs_.instrs (hf ok.1) (hn ok.2)
    simpa [words_list] using this
  · intro J J' name form is t lab _ e h; exact derived_end e h
  · intro J J' name form next is js t lab body tail i _ e h hf _ _ hb ht; exact derived_else e h hf hb ht
  · intro J J' name form next is js t u x lab body tail i _ e h g hf _ _ hb ht; exact derived_catch e h g hf hb ht
  · intro J J' name form next is js t lab body tail i _ e h hf _ _ hb ht; exact derived_catch_all e h hf hb ht
  · intro J J' name form next is t u l lab _ e h g hf; exact derived_delegate e h g hf
  · intro J t ms ns i is _ g _ ih ok
    have s := ih (okAll_append.mp ok.2).2
    have := Spec.Tfoldedinstr_.abbrev_plaininstr (plain_words.mpr g) s (derived_append s (derived_one (.plaininstr (plain_words.mpr g))))
    simpa [words_atom, wordsOf_append] using this
  · intro J J' t lab hd body name form is _ no no' gl gh _ hb ok
    have ok₁ := (okAll_append.mp ok.2).2
    have s := hb (okAll_append.mp ok₁).2
    have whole := derived_block (begun_close (derived_head gl gh) s repeated_none)
    generalize ew : t.text = w at gh whole no no'
    cases gh with
    | block gt => have := Spec.Tfoldedinstr_.abbrev_block gl gt s (by simpa using whole); simpa [words_atom, wordsOf_append, ew] using this
    | loop gt => have := Spec.Tfoldedinstr_.abbrev_loop gl gt s (by simpa using whole); simpa [words_atom, wordsOf_append, ew] using this
    | if_ _ => exact absurd rfl no
    | try_ _ => exact absurd rfl no'
    | table gt c =>
      obtain ⟨uss, e, same, each⟩ := clauses_iff.mp c
      have := Spec.Tfoldedinstr_.abbrev_try_table gl gt same.symm (fun a c hm => each c a (mem_zip_swap hm)) s (by simpa [wordsOf_append, e] using whole)
      simpa [words_atom, wordsOf_append, ew, e] using this
  · intro J J' t u source lab hd before first name bt is js _ e gl gt _ eu _ hc hs ok
    have ok₁ := (okAll_append.mp ok.2).2
    have ok₂ := (okAll_append.mp ok₁).2
    obtain ⟨bss, iss, ew, rfl, same, each⟩ := hc (okAll_append.mp ok₂).1
    have s := hs (okAll_append.mp ok₂).2.1.2
    have whole := derived_append (conditions_written same each) (derived_block (begun_short gl gt s repeated_none))
    have := Spec.Tfoldedinstr_.abbrev_if (in_2s? := none) (bs_4? := none) gl gt same each s rfl (by simp [zip?]) (by simpa using whole)
    simpa [words_atom, words_list, wordsOf_append, ew, e, eu, words_nil] using this
  · intro J J' t u v source source' lab hd before first second name bt is js ks _ e gl gt _ eu _ ev _ hc hs hs' ok
    have ok₁ := (okAll_append.mp ok.2).2
    have ok₂ := (okAll_append.mp ok₁).2
    obtain ⟨bss, iss, ew, rfl, same, each⟩ := hc (okAll_append.mp ok₂).1
    have s := hs (okAll_append.mp ok₂).2.1.2
    have s' := hs' (okAll_append.mp ok₂).2.2.1.2
    have whole := derived_append (conditions_written same each) (derived_block (begun_if gl gt s repeated_none s' repeated_none))
    have := Spec.Tfoldedinstr_.abbrev_if (in_2s? := some ks) (bs_4? := some (wordsOf second)) gl gt same each s rfl (by rintro i b hm; simp only [zip?, Option.mem_def, Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm; exact s') (by simpa using whole)
    simpa [words_atom, words_list, wordsOf_append, ew, e, eu, ev, words_nil] using this
  · intro J J' t u source lab hd body clauses name bt is cs _ e gl gt eu _ _ hs hc ok
    have ok₁ := (okAll_append.mp ok.2).2
    have ok₂ := (okAll_append.mp ok₁).2
    have s := hs ok₂.1.2
    obtain ⟨iss, as, xs, bs, last, l₁, l₂, l₃, h₁, h₂, h₃, ew, rfl⟩ := hc ok₂.2
    have c := caught_catches (name := name) l₁ l₂ l₃ h₁ h₂
    cases last with
    | none =>
      have whole := derived_block (begun_try gl gt s c repeated_none)
      have := Spec.Tfoldedinstr_.abbrev_try gl gt s l₁ l₂ l₃ h₁ h₂ (by simpa using whole)
      simpa [words_atom, words_list, wordsOf_append, ew, e, eu] using this
    | some p =>
      have s' := h₃ p rfl
      have whole := derived_block (begun_all gl gt s c repeated_none s' repeated_none)
      have := Spec.Tfoldedinstr_.abbrev_try_2 gl gt s l₁ l₂ l₃ h₁ h₂ s' (by simpa using whole)
      simpa [words_atom, words_list, wordsOf_append, ew, e, eu] using this
  · intro J J' t u v z source source' lab hd body name bt is l _ e gl gt eu _ ev g hs ok
    have ok₁ := (okAll_append.mp ok.2).2
    have ok₂ := (okAll_append.mp ok₁).2
    have s := hs ok₂.1.2
    have whole := derived_block (begun_delegate gl gt s repeated_none g)
    have := Spec.Tfoldedinstr_.abbrev_try_3 gl gt s g (by simpa using whole)
    simpa [words_atom, words_list, wordsOf_append, e, eu, ev, words_nil] using this
  · intro J _; exact ⟨[], [], rfl, rfl, rfl, nofun⟩
  · intro J source inside ns is js _ _ hf hc ok
    obtain ⟨bss, iss, ew, rfl, same, each⟩ := hc ok.2
    refine ⟨("(" :: (wordsOf inside ++ [")"])) :: bss, is :: iss, by simp [words_list, ew], rfl, by simp [same], fun b i hm => ?_⟩
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact hf ok.1
    · exact each b i hm
  · intro J J' _; exact ⟨[], [], [], [], none, rfl, rfl, rfl, nofun, nofun, nofun, rfl, rfl⟩
  · intro J J' source t u x body ns is cs e g _ _ hs hc ok
    obtain ⟨iss, as, xs, bs, last, l₁, l₂, l₃, h₁, h₂, h₃, ew, rfl⟩ := hc ok.2
    refine ⟨is :: iss, [u.text] :: as, x :: xs, wordsOf body :: bs, last, by simp [l₁], by simp [l₂], by simp [l₃], ?_, ?_, h₃, by simp [words_list, words_atom, ew, e], by simp⟩
    · intro a x hm; rcases List.mem_cons.mp hm with e | hm; cases e; exact g; exact h₁ a x hm
    · intro i b hm; rcases List.mem_cons.mp hm with e | hm; cases e; exact hs ok.1.2.2; exact h₂ i b hm
  · intro J J' source t body is e _ hs ok
    exact ⟨[], [], [], [], some (is, wordsOf body), rfl, rfl, rfl, nofun, nofun, by rintro p hp; cases hp; exact hs ok.1.2, by simp [words_list, words_atom, e, words_nil], rfl⟩

/-- spec 016 FR2: every sequence of instructions is derived by the grammar. -/
theorem seq_derived {is : List Instr} (h : Seq J ns is) (ok : OkAll ns) : Spec.Tinstrs_ J (wordsOf ns) is := all_derived.1 h ok

end Wasm.Text
