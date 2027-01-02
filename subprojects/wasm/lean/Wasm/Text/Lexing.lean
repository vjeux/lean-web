import Wasm.Binary.Values
import Wasm.Text.Numbers

/-!
# The tokens of a text are read as the grammar and its rule have them

`tokens` answers with the tokens that the relation `Tokens` has for a text, and for no other text with any (spec 016 FR2).
-/

namespace Wasm.Text

/-! ## A string is cut at its end -/

/-- What a string has in it, by its characters: neither the search for its end nor that for a comment stops there. -/
structure Crossed (t : List Char) : Prop where
  cut : ∀ acc rest, cutString acc (t ++ rest) = cutString (t.reverse ++ acc) rest
  comment : ∀ rest, hasComment true (t ++ rest) = hasComment true rest

theorem Crossed.nil : Crossed [] := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem Crossed.append {s t : List Char} (hs : Crossed s) (ht : Crossed t) : Crossed (s ++ t) :=
  ⟨fun acc rest => by rw [List.append_assoc, hs.cut, ht.cut, List.reverse_append, List.append_assoc], fun rest => by rw [List.append_assoc, hs.comment, ht.comment]⟩

theorem crossed_plain {c : Char} (quote : c ≠ '"') (escape : c ≠ '\\') : Crossed [c] where
  cut acc rest := by
    show cutString acc (c :: rest) = _
    rw [cutString]
    · rfl
    · intro _ _ e; exact absurd e escape
    · exact quote
  comment rest := by
    show hasComment true (c :: rest) = _
    rw [hasComment]
    · intro _ _ e; exact absurd e escape
    · exact quote

theorem crossed_escape (c : Char) : Crossed ['\\', c] := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem crossed_all {t : List Char} (h : ∀ c ∈ t, c ≠ '"' ∧ c ≠ '\\') : Crossed t := by
  induction t with
  | nil => exact .nil
  | cons c t ih => exact (crossed_plain (h c (by simp)).1 (h c (by simp)).2).append (ih fun x hx => h x (by simp [hx]))

theorem crossed_digit {c : Char} {n : Nat} (h : hexdigit? c = some n) : c ≠ '"' ∧ c ≠ '\\' := by
  constructor <;> rintro rfl
  · rw [show hexdigit? '"' = none by decide] at h; cases h
  · rw [show hexdigit? '\\' = none by decide] at h; cases h

theorem crossed_number {t : List Char} {n : Nat} (g : Spec.Thexnum t n) : ∀ c ∈ t, c ≠ '"' ∧ c ≠ '\\' := by
  intro c hc
  rcases number_chars (by decide) (hexnum_iff.mpr g) c hc with h | rfl
  · obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp h; exact crossed_digit h
  · decide

theorem crossed_element {t : List Char} {bs : List Byte} (g : Spec.Tstringelem t bs) : Crossed t := by
  cases g with
  | hexdigit g g' =>
    obtain ⟨c, rfl, _⟩ := hexdigit_iff.mp g
    obtain ⟨d, rfl, hd⟩ := hexdigit_iff.mp g'
    exact (crossed_escape c).append (crossed_plain (crossed_digit hd).1 (crossed_digit hd).2)
  | stringchar g =>
    cases g with
    | char g _ _ quote escape => cases char_iff.mp g; exact crossed_plain quote escape
    | hexnum g _ _ =>
      rename_i n digits _
      have := ((crossed_escape 'u').append (crossed_plain (c := '{') (by decide) (by decide))).append ((crossed_all (crossed_number g)).append (crossed_plain (c := '}') (by decide) (by decide)))
      simpa using this
    | _ => exact crossed_escape _

theorem crossed_elements {ts : List (List Char)} {bss : List (List Byte)} (same : bss.length = ts.length) (each : ∀ b t, (b, t) ∈ List.zip bss ts → Spec.Tstringelem t b) : Crossed ts.flatten := by
  induction ts generalizing bss with
  | nil => exact .nil
  | cons t ts ih =>
    cases bss with
    | nil => cases same
    | cons b bss => exact (crossed_element (each b t (by simp))).append (ih (by simpa using same) fun b' t' h => each b' t' (by simp [h]))

/-- A string of the grammar has one end, and it is found. -/
theorem string_cut {t : List Char} {bs : List Byte} (g : Spec.Tstring t bs) : ∃ u, t = '"' :: u ∧ ∀ rest, cutString ['"'] (u ++ rest) = some (t, rest) ∧ hasComment false (t ++ rest) = hasComment false rest := by
  obtain ⟨same, each, _⟩ := g
  rename_i bss ts _
  have crossed := crossed_elements same each
  refine ⟨ts.flatten ++ ['"'], by simp, fun rest => ⟨?_, ?_⟩⟩
  · rw [List.append_assoc, crossed.cut]
    show some _ = _
    simp
  · show hasComment true (ts.flatten ++ ['"'] ++ rest) = _
    rw [List.append_assoc, crossed.comment]; rfl

/-! ## What a token is made of -/

/-- A piece of a reserved token: an identifier's character, a sign, or a string. -/
inductive Piece : List Char → Prop where
  | char {c : Char} : isIdchar c = true → Piece [c]
  | sign {c : Char} : isSign c = true → Piece [c]
  | string {t : List Char} {bs : List Byte} : Spec.Tstring t bs → Piece t

theorem piece_iff {t : List Char} : Spec.Treserved.or1 t ↔ Piece t := by
  constructor
  · intro h
    cases h with
    | case_1 g => obtain ⟨rfl, h⟩ := idchar_iff.mp g; exact .char h
    | case_2 g => exact .string g
    | _ => exact .sign (by decide)
  · intro h
    cases h with
    | char h => exact .case_1 (idchar_iff.mpr ⟨rfl, h⟩)
    | string g => exact .case_2 g
    | sign h =>
      rename_i c
      simp only [isSign, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
      · exact .case_3
      · exact .case_4
      · exact .case_5
      · exact .case_6
      · exact .case_7
      · exact .case_8

/-- Pieces one behind the other. -/
def Pieces (t : List Char) : Prop := ∃ ps : List (List Char), (∀ p ∈ ps, Piece p) ∧ t = ps.flatten

theorem Piece.some {t : List Char} (h : Piece t) : t ≠ [] := by
  cases h with
  | string g => obtain ⟨u, rfl, _⟩ := string_cut g; simp
  | _ => simp

theorem Pieces.append {s t : List Char} : Pieces s → Pieces t → Pieces (s ++ t)
  | ⟨ps, hp, e⟩, ⟨qs, hq, e'⟩ => ⟨ps ++ qs, by simpa [or_imp, forall_and] using ⟨hp, hq⟩, by rw [e, e', List.flatten_append]⟩

theorem Pieces.one {t : List Char} (h : Piece t) : Pieces t := ⟨[t], by simpa using h, by simp⟩
theorem Pieces.nil : Pieces [] := ⟨[], by simp, rfl⟩

theorem reserved_iff {t : List Char} : Spec.Treserved t ↔ t ≠ [] ∧ Pieces t := by
  constructor
  · rintro ⟨some_, each⟩
    rename_i ps
    refine ⟨?_, ps, fun p hp => piece_iff.mp (each p hp), rfl⟩
    cases ps with
    | nil => exact absurd rfl some_
    | cons p ps => have := (piece_iff.mp (each p (by simp))).some; cases p with | nil => exact absurd rfl this | cons => simp
  · rintro ⟨some_, ps, each, rfl⟩
    exact .mk (by rintro rfl; exact some_ rfl) fun p hp => piece_iff.mpr (each p hp)

/-- Characters that a grammar gives with what they are, one by one: they are these characters. -/
theorem idchars {bss : List (List Char)} {cs : List Char} (same : bss.length = cs.length) (each : ∀ bs c, (bs, c) ∈ List.zip bss cs → Spec.Tidchar bs c) : bss.flatten = cs ∧ ∀ c ∈ cs, isIdchar c = true := by
  induction bss generalizing cs with
  | nil => cases cs with | nil => simp | cons => cases same
  | cons b bss ih =>
    cases cs with
    | nil => cases same
    | cons c cs =>
      obtain ⟨rfl, hc⟩ := idchar_iff.mp (each b c (by simp))
      obtain ⟨e, all⟩ := ih (by simpa using same) fun b' c' h => each b' c' (by simp [h])
      exact ⟨by rw [List.flatten_cons, e]; rfl, by simpa [hc] using all⟩

theorem pieces_of_idchars {cs : List Char} (h : ∀ c ∈ cs, isIdchar c = true) : Pieces cs :=
  ⟨cs.map fun c => [c], by simpa using fun c hc => Piece.char (h c hc), (flatten_chars cs).symm⟩

/-- A token that is not empty is a bracket, or pieces one behind the other. So none that is longer than a reserved one can begin where that begins. -/
theorem token_iff {t : List Char} (some_ : t ≠ []) : Spec.Ttoken t ↔ t = ['('] ∨ t = [')'] ∨ Pieces t := by
  constructor
  · intro h
    cases h with
    | mk => exact .inl rfl
    | mk_2 => exact .inr (.inl rfl)
    | uNplain g => cases g; exact absurd rfl some_
    | sNplain g => cases g; exact absurd rfl some_
    | fNplain g => cases g; exact absurd rfl some_
    | string g => exact .inr (.inr (.one (.string g)))
    | reserved g => exact .inr (.inr (reserved_iff.mp g).2)
    | keyword g =>
      obtain ⟨low, high, same, each⟩ := g
      rename_i b bss cs
      obtain ⟨e, all⟩ := idchars same each
      rw [e]
      refine .inr (.inr (Pieces.append (.one (.char ?_)) (pieces_of_idchars all)))
      exact (idchar_iff.mp (.mk_3 low high)).2
    | id g =>
      have dollar {u : List Char} (h : Pieces u) : Pieces ("$".toList ++ u) := Pieces.append (.one (.char (c := '$') (by decide))) h
      refine .inr (.inr ?_)
      cases g with
      | idchar _ same each =>
        obtain ⟨e, all⟩ := idchars same.symm fun bs c h => each c bs (by
          obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
          simp only [List.getElem_zip, Prod.mk.injEq] at e
          exact List.mem_iff_getElem.mpr ⟨i, by simpa [Nat.min_comm] using hi, by simp [e.1, e.2]⟩)
        rw [e]; exact dollar (pieces_of_idchars all)
      | name g _ => cases g with | mk g _ => exact dollar (.one (.string g))
  · rintro (rfl | rfl | h)
    · exact .mk
    · exact .mk_2
    · exact .reserved (reserved_iff.mpr ⟨some_, h⟩)

/-! ## The longest sequence -/

/-- Whether a comment stands nowhere in a sequence, nor begins with its last character. -/
def Clear (t rest : List Char) : Prop := hasComment false (t ++ rest.take 1) = false

/-- Pieces that no further one can follow: what is behind them is the end, a comment, a broken string, or a character that no piece begins with. -/
def Ends (rest : List Char) : Prop := ∀ p v, Piece p → rest = p ++ v → ¬Clear p v

theorem idchar_plain {c : Char} (h : isIdchar c = true) : c ≠ '"' ∧ c ≠ ';' ∧ c ≠ '(' ∧ c ≠ ')' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide

theorem sign_plain {c : Char} (h : isSign c = true) : c ≠ '"' ∧ c ≠ '(' ∧ c ≠ ')' := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide

/-- What a comment needs: outside of strings a character that is no quotation mark and no semicolon stands for itself. -/
theorem comment_plain {c : Char} {cs : List Char} (quote : c ≠ '"') (semi : c = ';' → cs.head? ≠ some ';') : hasComment false (c :: cs) = hasComment false cs := by
  rw [hasComment]
  · exact quote
  · rintro _ rfl rfl; exact semi rfl rfl

/-- One character alone begins no comment. -/
theorem comment_one (rest : List Char) : hasComment false (rest.take 1) = false := by
  cases rest with
  | nil => rfl
  | cons c rest =>
    show hasComment false [c] = false
    by_cases q : c = '"'
    · subst q; rfl
    · rw [comment_plain q (by simp)]; rfl

/-- A piece is clear of comments but for a semicolon in front of another one. -/
theorem clear_piece {p : List Char} (h : Piece p) (rest : List Char) : Clear p rest ↔ (p = [';'] → rest.head? ≠ some ';') := by
  have single {c : Char} (quote : c ≠ '"') : Clear [c] rest ↔ ([c] = [';'] → rest.head? ≠ some ';') := by
    unfold Clear
    by_cases semi : c = ';'
    · subst semi
      cases rest with
      | nil => simp [hasComment]
      | cons d rest =>
        by_cases e : d = ';'
        · subst e; simp [hasComment]
        · have one : hasComment false [d] = false := comment_one (d :: rest)
          simp only [List.singleton_append, List.take_succ_cons, List.take_zero, List.head?_cons]
          rw [comment_plain quote (by simpa using e), one]; simpa using e
    · have : [c] ≠ [';'] := by simpa using semi
      simp only [this, false_implies, iff_true]
      rw [List.singleton_append, comment_plain quote fun e => absurd e semi]
      exact comment_one rest
  cases h with
  | char h => exact single (idchar_plain h).1
  | sign h => exact single (sign_plain h).1
  | string g =>
    obtain ⟨u, rfl, all⟩ := string_cut g
    have : '"' :: u ≠ [';'] := by simp
    simp only [this, false_implies, iff_true]
    unfold Clear
    rw [(all _).2]
    exact comment_one rest

/-- A comment behind a piece is none of the piece. -/
theorem comment_piece {p : List Char} (h : Piece p) (rest : List Char) (clear : Clear p rest) : hasComment false (p ++ rest) = hasComment false rest := by
  cases h with
  | char h => exact comment_plain (idchar_plain h).1 fun e => absurd e (idchar_plain h).2.1
  | string g => obtain ⟨_, _, all⟩ := string_cut g; exact (all rest).2
  | sign h => exact comment_plain (sign_plain h).1 fun e => (clear_piece (.sign h) rest).mp clear (by rw [e])

/-- A sequence is clear in front of a rest if its first piece is, and what follows that. -/
theorem clear_append {p t rest : List Char} (h : Piece p) : Clear (p ++ t) rest ↔ Clear p (t ++ rest) ∧ Clear t rest := by
  have head : (t ++ rest.take 1).head? = (t ++ rest).head? := by cases t <;> cases rest <;> simp
  have same : Clear p (t ++ rest) ↔ Clear p (t ++ rest.take 1) := by rw [clear_piece h, clear_piece h, head]
  rw [same]
  show hasComment false (p ++ t ++ rest.take 1) = false ↔ _ ∧ hasComment false (t ++ rest.take 1) = false
  rw [List.append_assoc]
  generalize t ++ rest.take 1 = u
  by_cases clear : Clear p u
  · rw [comment_piece h u clear]; simp [clear]
  · have : hasComment false (p ++ u) = true := by
      have := fun e => clear ((clear_piece h u).mpr e)
      obtain ⟨rfl, first⟩ : p = [';'] ∧ u.head? = some ';' := by simpa using this
      cases u with
      | nil => cases first
      | cons c u => cases first; simp [hasComment]
    simp [clear, this]

theorem clear_nil (rest : List Char) : Clear [] rest := comment_one rest

/-- What a run begins with, as `run` and `plainRun` ask for it. -/
def goesOn (c : Char) (cs : List Char) : Bool := isIdchar c || (isSign c && !(c == ';' && cs.head? == some ';'))

theorem goesOn_iff {c : Char} {cs : List Char} : goesOn c cs = true ↔ Piece [c] ∧ Clear [c] cs := by
  unfold goesOn
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨.char h, (clear_piece (.char h) cs).mpr fun e => absurd (List.cons.inj e).1 (idchar_plain h).2.1⟩
    · obtain ⟨sign, no⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨.sign sign, (clear_piece (.sign sign) cs).mpr fun e first => ?_⟩
      obtain rfl := (List.cons.inj e).1
      simp [first] at no
  · rintro ⟨h, clear⟩
    cases h with
    | char h => simp [h]
    | string g =>
      obtain ⟨u, e, all⟩ := string_cut g
      cases e
      exact absurd (all []).1 (by simp [cutString])
    | sign h =>
      have := (clear_piece (.sign h) cs).mp clear
      by_cases semi : c = ';'
      · subst semi; simpa [show isIdchar ';' = false by decide, show isSign ';' = true by decide] using this rfl
      · simp [h, semi]

/-- spec 016 FR2: characters that are taken one by one: each is a piece, and the next one is none. -/
theorem plainRun_spec (acc cs : List Char) : ∃ t rest, plainRun acc cs = (t.reverse ++ acc, rest) ∧ cs = t ++ rest ∧ Pieces t ∧ Clear t rest ∧ ∀ c cs', rest = c :: cs' → goesOn c cs' = false := by
  induction cs generalizing acc with
  | nil => exact ⟨[], [], rfl, rfl, .nil, clear_nil _, nofun⟩
  | cons c cs ih =>
    have unfold_ : plainRun acc (c :: cs) = if goesOn c cs then plainRun (c :: acc) cs else (acc, c :: cs) := rfl
    rw [unfold_]
    by_cases h : goesOn c cs = true
    · rw [ite_eq_left h]
      obtain ⟨t, rest, e, rfl, pieces, clear, stops⟩ := ih (c :: acc)
      obtain ⟨piece, here⟩ := goesOn_iff.mp h
      exact ⟨c :: t, rest, by rw [e]; simp, rfl, Pieces.append (.one piece) pieces, (clear_append (p := [c]) piece).mpr ⟨here, clear⟩, stops⟩
    · rw [ite_eq_right h]
      refine ⟨[], c :: cs, rfl, rfl, .nil, clear_nil _, fun c' cs' e => ?_⟩
      cases e; simpa using h

/-- What stands behind a run is no string that reads, and no character that goes on with it. -/
theorem ends_iff {rest : List Char} : Ends rest ↔ (∀ c cs, rest = c :: cs → goesOn c cs = false) ∧ ∀ t bs v, Spec.Tstring t bs → rest ≠ t ++ v := by
  constructor
  · intro h
    refine ⟨fun c cs e => ?_, fun t bs v g e => h t v (.string g) e ((clear_piece (.string g) v).mpr fun e' => ?_)⟩
    · cases on : goesOn c cs with
      | false => rfl
      | true => obtain ⟨piece, clear⟩ := goesOn_iff.mp on; exact absurd clear (h [c] cs piece e)
    · obtain ⟨u, rfl, _⟩ := string_cut g; cases e'
  · rintro ⟨chars, strings⟩ p v piece e clear
    have one {c : Char} (piece : Piece [c]) (e : rest = [c] ++ v) (clear : Clear [c] v) : False := by
      have := chars c v e; rw [goesOn_iff.mpr ⟨piece, clear⟩] at this; cases this
    cases piece with
    | char h => exact one (.char h) e clear
    | sign h => exact one (.sign h) e clear
    | string g => exact strings _ _ v g e

/-- Cutting divides a text and drops nothing of it. -/
theorem cut_divides {acc cs t rest : List Char} (h : cutString acc cs = some (t, rest)) : acc.reverse ++ cs = t ++ rest := by
  induction acc, cs using cutString.induct with
  | case1 acc c cs ih => rw [cutString] at h; simpa using ih h
  | case2 acc cs => rw [cutString] at h; cases h; simp
  | case3 acc c cs not quote ih =>
    rw [cutString] at h
    · simpa using ih h
    · exact not
    · exact quote
  | case4 acc => cases h

/-- spec 016 FR2: a string that `quoted` reads is one of the grammar, and it finds each. -/
theorem quoted_iff {inside t : List Char} {bs : List Byte} {rest : List Char} : quoted inside = .ok (t, bs, rest) ↔ '"' :: inside = t ++ rest ∧ Spec.Tstring t bs := by
  constructor
  · intro h
    unfold quoted at h
    split at h
    · cases h
    · next text rest' hc =>
      split at h
      · next hs =>
        cases h
        obtain ⟨t', e, g⟩ := string_iff.mp hs
        rw [List.append_nil] at e
        subst e
        exact ⟨cut_divides hc, g⟩
      · cases h
  · rintro ⟨e, g⟩
    obtain ⟨u, rfl, all⟩ := string_cut g
    obtain rfl : inside = u ++ rest := (List.cons.inj e).2
    have reads : string? ('"' :: u) = some (bs, []) := string_iff.mpr ⟨'"' :: u, (List.append_nil _).symm, g⟩
    simp only [quoted, (all rest).1, reads]

/-- The same of any sequence in front. -/
theorem clear_pieces {s t rest : List Char} (h : Pieces s) : Clear (s ++ t) rest ↔ Clear s (t ++ rest) ∧ Clear t rest := by
  obtain ⟨ps, each, rfl⟩ := h
  induction ps with
  | nil => simp [clear_nil]
  | cons p ps ih =>
    have piece := each p (by simp)
    have ih := ih fun q hq => each q (by simp [hq])
    rw [List.flatten_cons, List.append_assoc, clear_append piece, ih, clear_append piece, List.append_assoc, and_assoc]

/-- What `run` says of a sequence besides its characters: the bytes, where it is one string and nothing else. -/
def Alone (t : List Char) (alone : Option (List Byte)) : Prop := ∀ bs, alone = some bs ↔ Spec.Tstring t bs

/-- No string has a piece in front of it or behind it. -/
theorem string_alone {t : List Char} {bs : List Byte} (g : Spec.Tstring t bs) {p q : List Char} (e : t = p ++ q) (hp : p ≠ []) (hq : q ≠ []) : ¬Piece p := by
  intro piece
  obtain ⟨u, rfl, all⟩ := string_cut g
  have first := (all []).1
  cases piece with
  | char h => cases e; exact (idchar_plain h).1 rfl
  | sign h => cases e; exact (sign_plain h).1 rfl
  | string g' =>
    obtain ⟨u', rfl, all'⟩ := string_cut g'
    obtain rfl : u = u' ++ q := (List.cons.inj e).2
    rw [List.append_nil, (all' q).1] at first
    have e : u' ++ q = u' := by simpa using first
    exact hq (List.append_right_eq_self.mp e)

/-- spec 016 FR2: where `run` answers, it has taken pieces without a comment that nothing goes on with, and it knows whether they are one string. -/
theorem run_sound {fuel : Nat} {acc : List Char} {alone : Option (List Byte)} {cs text : List Char} {alone' : Option (List Byte)} {rest : List Char} (enough : cs.length < fuel)
    (h : run fuel acc alone cs = .ok (text, alone', rest)) : ∃ t, text = t.reverse ++ acc ∧ cs = t ++ rest ∧ Pieces t ∧ Clear t rest ∧ Ends rest ∧ (t = [] → alone' = alone) ∧
      (t ≠ [] → (acc = [] → Alone t alone') ∧ (acc ≠ [] → alone' = none)) := by
  induction fuel generalizing acc alone cs with
  | zero => omega
  | succ n ih =>
    unfold run at h
    split at h
    · next inside =>
      split at h
      · next s bytes rest' hq =>
        obtain ⟨e, g⟩ := quoted_iff.mp hq
        obtain ⟨u, rfl, all⟩ := string_cut g
        have shorter : rest'.length < n := by have := congrArg List.length e; simp at this enough; omega
        obtain ⟨t, et, rfl, pieces, clear, ends, same, more⟩ := ih shorter h
        have piece : Piece ('"' :: u) := .string g
        have here : Clear ('"' :: u) (t ++ rest) := (clear_piece piece _).mpr fun e => by cases e
        refine ⟨'"' :: u ++ t, by rw [et]; simp [List.reverseAux_eq], by rw [e, List.append_assoc], .append (.one piece) pieces, (clear_append piece).mpr ⟨here, clear⟩, ends, by simp, fun _ => ⟨fun ea => ?_, fun ea => ?_⟩⟩
        · subst ea
          by_cases et : t = []
          · rw [same et, et, List.append_nil]
            intro bs
            constructor
            · rintro ⟨⟩; exact g
            · intro g'
              have := string_iff.mpr ⟨_, (List.append_nil _).symm, g⟩
              rw [string_iff.mpr ⟨_, (List.append_nil _).symm, g'⟩] at this
              cases this; rfl
          · rw [(more et).2 (by simp [List.reverseAux_eq])]
            exact fun bs => ⟨nofun, fun g' => absurd piece (string_alone g' rfl (by simp) et)⟩
        · by_cases et : t = []
          · rw [same et]; simp [ea]
          · exact (more et).2 (by simp [List.reverseAux_eq])
      · cases h
    · next c cs' quote =>
      have cond : (isIdchar c || (isSign c && !(c == ';' && (c :: cs').tail.head? == some ';'))) = goesOn c cs' := rfl
      rw [cond] at h
      by_cases on : goesOn c cs' = true
      · rw [ite_eq_left on] at h
        obtain ⟨t, rest', e, e', pieces, clear, stops⟩ := plainRun_spec acc (c :: cs')
        rw [e] at h
        have some_ : t ≠ [] := by rintro rfl; have := stops c cs' e'.symm; rw [on] at this; cases this
        have shorter : rest'.length < n := by
          have := congrArg List.length e'
          cases t with | nil => exact absurd rfl some_ | cons => simp at this enough; omega
        obtain ⟨t', et, rfl, pieces', clear', ends, same, more⟩ := ih shorter h
        have plain : ∀ bs, ¬Spec.Tstring (t ++ t') bs := by
          intro bs g
          obtain ⟨u, eu, _⟩ := string_cut g
          cases t with
          | nil => exact some_ rfl
          | cons d t => cases eu; cases e'; exact quote rfl
        refine ⟨t ++ t', by rw [et]; simp, by rw [e', List.append_assoc], pieces.append pieces', ?_, ends, fun e => absurd (List.append_eq_nil_iff.mp e).1 some_, fun _ => ?_⟩
        · exact (clear_pieces pieces).mpr ⟨clear, clear'⟩
        · have none_ : alone' = none := by
            by_cases et : t' = []
            · exact same et
            · exact (more et).2 (by simp [some_])
          exact ⟨fun _ bs => by rw [none_]; exact ⟨nofun, fun g => absurd g (plain bs)⟩, fun _ => none_⟩
      · rw [ite_eq_right on] at h
        cases h
        refine ⟨[], rfl, rfl, .nil, clear_nil _, ends_iff.mpr ⟨fun c' cs'' e => by cases e; simpa using on, fun t bs v g e => ?_⟩, fun _ => rfl, fun h => absurd rfl h⟩
        obtain ⟨u, rfl, _⟩ := string_cut g
        cases e; exact quote rfl
    · cases h
      refine ⟨[], rfl, rfl, .nil, clear_nil _, ends_iff.mpr ⟨nofun, fun t bs v g e => ?_⟩, fun _ => rfl, fun h => absurd rfl h⟩
      obtain ⟨u, rfl, _⟩ := string_cut g
      cases e

/-- Of two sequences of pieces with which a text begins, one begins with the other, and what it has more are pieces. -/
theorem Pieces.compare {a b x y : List Char} (ha : Pieces a) (hb : Pieces b) (e : a ++ x = b ++ y) : (∃ u, Pieces u ∧ a = b ++ u ∧ y = u ++ x) ∨ ∃ u, Pieces u ∧ b = a ++ u ∧ x = u ++ y := by
  obtain ⟨ps, each, rfl⟩ := ha
  induction ps generalizing b with
  | nil => exact .inr ⟨b, hb, rfl, e⟩
  | cons p ps ih =>
    obtain ⟨qs, each', rfl⟩ := hb
    cases qs with
    | nil => exact .inl ⟨(p :: ps).flatten, ⟨_, each, rfl⟩, rfl, e.symm⟩
    | cons q qs =>
      have hp := each p (by simp)
      have hq := each' q (by simp)
      have same : p = q := by
        simp only [List.flatten_cons, List.append_assoc] at e
        have one {c : Char} {r s t : List Char} (quote : c ≠ '"') (hr : Piece r) (e : [c] ++ s = r ++ t) : [c] = r := by
          cases hr with
          | char _ => cases e; rfl
          | sign _ => cases e; rfl
          | string g => obtain ⟨u, rfl, _⟩ := string_cut g; cases e; exact absurd rfl quote
        cases hp with
        | char h => exact one (idchar_plain h).1 hq e
        | sign h => exact one (sign_plain h).1 hq e
        | string g =>
          cases hq with
          | char h => exact (one (idchar_plain h).1 (.string g) e.symm).symm
          | sign h => exact (one (sign_plain h).1 (.string g) e.symm).symm
          | string g' =>
            obtain ⟨u, rfl, all⟩ := string_cut g
            obtain ⟨u', rfl, all'⟩ := string_cut g'
            have e : u ++ (ps.flatten ++ x) = u' ++ (qs.flatten ++ y) := (List.cons.inj e).2
            have first := (all (ps.flatten ++ x)).1
            rw [e, (all' _).1] at first
            exact (Prod.mk.inj (Option.some.inj first)).1.symm
      subst same
      have e : ps.flatten ++ x = qs.flatten ++ y := by simpa using e
      rcases ih ⟨qs, fun r hr => each' r (by simp [hr]), rfl⟩ (fun r hr => each r (by simp [hr])) e with ⟨u, hu, e, e'⟩ | ⟨u, hu, e, e'⟩
      · exact .inl ⟨u, hu, by rw [List.flatten_cons, e, List.flatten_cons, List.append_assoc], e'⟩
      · exact .inr ⟨u, hu, by rw [List.flatten_cons, e, List.flatten_cons, List.append_assoc], e'⟩

theorem Pieces.uncons {t : List Char} (h : Pieces t) (some_ : t ≠ []) : ∃ p u, Piece p ∧ Pieces u ∧ t = p ++ u := by
  obtain ⟨ps, each, rfl⟩ := h
  cases ps with
  | nil => exact absurd rfl some_
  | cons p ps => exact ⟨p, ps.flatten, each p (by simp), ⟨ps, fun q hq => each q (by simp [hq]), rfl⟩, rfl⟩

/-- Nothing follows where no piece does, and so no sequence of them. -/
theorem Ends.nothing {u v : List Char} (ends : Ends (u ++ v)) (pieces : Pieces u) (clear : Clear u v) : u = [] := by
  by_cases some_ : u = []
  · exact some_
  · obtain ⟨p, u, piece, _, rfl⟩ := pieces.uncons some_
    exact absurd ((clear_append piece).mp clear).1 (ends p (u ++ v) piece (List.append_assoc ..))

/-- spec 016 FR2: a run takes all of a sequence that nothing goes on with, and fails at none. -/
theorem run_complete {fuel : Nat} {acc : List Char} {alone : Option (List Byte)} {t rest : List Char} (enough : (t ++ rest).length < fuel) (pieces : Pieces t) (clear : Clear t rest) (ends : Ends rest)
    (quote : rest.head? ≠ some '"') : ∃ alone', run fuel acc alone (t ++ rest) = .ok (t.reverse ++ acc, alone', rest) := by
  induction fuel generalizing acc alone t with
  | zero => omega
  | succ n ih =>
    by_cases some_ : t = []
    · subst some_
      refine ⟨alone, ?_⟩
      show run (n + 1) acc alone rest = .ok (acc, alone, rest)
      unfold run
      cases rest with
      | nil => rfl
      | cons c rest =>
        have no : goesOn c rest = false := (ends_iff.mp ends).1 c rest rfl
        split
        · next e => cases e; exact absurd rfl quote
        · next c' cs' _ e =>
          cases e
          show (if goesOn c rest then _ else _) = _
          rw [no]; rfl
        · next e => cases e
    · obtain ⟨p, u, piece, pieces', rfl⟩ := pieces.uncons some_
      have here := (clear_append piece).mp clear
      have go {c : Char} (e : p = [c]) (piece : Piece [c]) : ∃ alone', run (n + 1) acc alone (p ++ u ++ rest) = .ok ((p ++ u).reverse ++ acc, alone', rest) := by
        subst e
        have on : goesOn c (u ++ rest) = true := goesOn_iff.mpr ⟨piece, here.1⟩
        have quote' : c ≠ '"' := by rintro rfl; cases piece with
          | char h => exact (idchar_plain h).1 rfl
          | sign h => exact (sign_plain h).1 rfl
          | string g => obtain ⟨w, e, all⟩ := string_cut g; cases e; exact absurd (all []).1 (by simp [cutString])
        obtain ⟨a, rest', e, e', taken, clear', stops⟩ := plainRun_spec acc (c :: (u ++ rest))
        have step : run (n + 1) acc alone (c :: (u ++ rest)) = run n (a.reverse ++ acc) none rest' := by
          rw [run]
          · show (if goesOn c (u ++ rest) then _ else _) = _
            rw [ite_eq_left on, e]
          · exact quote'
        show ∃ alone', run (n + 1) acc alone (c :: (u ++ rest)) = _
        rw [step]
        have a_some : a ≠ [] := by rintro rfl; have := stops c _ e'.symm; rw [on] at this; cases this
        have size := congrArg List.length e'
        have e'' : ([c] ++ u) ++ rest = a ++ rest' := by simpa using e'
        rcases Pieces.compare pieces taken e'' with ⟨w, hw, ew, er⟩ | ⟨w, hw, ew, er⟩
        · subst er
          rw [ew] at clear ⊢
          obtain ⟨alone', h⟩ := ih (acc := a.reverse ++ acc) (alone := none) (t := w) (by
            cases a with | nil => exact absurd rfl a_some | cons => simp at size enough ⊢; omega) hw ((clear_pieces taken).mp clear).2
          exact ⟨alone', by rw [h]; simp⟩
        · subst er
          rw [ew] at clear'
          obtain rfl := ends.nothing hw ((clear_pieces pieces).mp clear').2
          obtain ⟨alone', h⟩ := ih (acc := a.reverse ++ acc) (alone := none) (t := []) (by
            cases a with | nil => exact absurd rfl a_some | cons => simp at size enough ⊢; omega) .nil (clear_nil _)
          exact ⟨alone', by rw [List.append_nil] at ew; rw [← ew]; simpa using h⟩
      cases piece with
      | char h => exact go rfl (.char h)
      | sign h => exact go rfl (.sign h)
      | string g =>
        rename_i bs
        obtain ⟨w, rfl, _⟩ := string_cut g
        have read : quoted (w ++ (u ++ rest)) = .ok ('"' :: w, bs, u ++ rest) := quoted_iff.mpr ⟨rfl, g⟩
        obtain ⟨alone', h⟩ := ih (acc := ('"' :: w).reverseAux acc) (alone := if acc.isEmpty then some bs else none) (t := u) (by simp at enough ⊢; omega) pieces' here.2
        refine ⟨alone', ?_⟩
        show run (n + 1) acc alone ('"' :: (w ++ u ++ rest)) = _
        rw [List.append_assoc, run, read]
        show run n _ _ (u ++ rest) = _
        rw [h]; simp [List.reverseAux_eq]

/-! ## The next token -/

theorem clear_bracket {c : Char} (h : c = '(' ∨ c = ')') (rest : List Char) : Clear [c] rest := by
  unfold Clear
  rcases h with rfl | rfl <;> exact (comment_plain (cs := rest.take 1) (by decide) (by simp)).trans (comment_one rest)

/-- No piece begins with a bracket. -/
theorem piece_bracket {u : List Char} {c : Char} (h : c = '(' ∨ c = ')') : ¬Piece (c :: u) := by
  intro piece
  generalize e : c :: u = p at piece
  cases piece with
  | char g => cases e; rcases h with rfl | rfl <;> exact absurd g (by decide)
  | sign g => cases e; rcases h with rfl | rfl <;> exact absurd g (by decide)
  | string g => obtain ⟨w, rfl, _⟩ := string_cut g; cases e; rcases h with h | h <;> exact absurd h (by decide)

theorem pieces_bracket {u : List Char} {c : Char} (h : c = '(' ∨ c = ')') : ¬Pieces (c :: u) := by
  intro pieces
  obtain ⟨p, v, piece, _, e⟩ := pieces.uncons (by simp)
  cases p with
  | nil => exact piece.some rfl
  | cons d p => cases e; exact piece_bracket h piece

/-- spec 016 FR2: "the next token always consists of the longest possible sequence of characters that is recognized": a bracket by itself, or all pieces up to where none goes on. -/
theorem next_iff {inside : Bool} {t rest : List Char} : IsNext inside t rest ↔
    (t = ['('] ∧ rest.head? ≠ some ';' ∧ (rest.head? = some '@' → inside = true ∧ ∀ id v, Spec.Tannotid id → rest ≠ '@' :: (id ++ v))) ∨ t = [')'] ∨ t ≠ [] ∧ Pieces t ∧ Clear t rest ∧ Ends rest := by
  constructor
  · rintro ⟨⟨some_, token, clear, bracket⟩, longest⟩
    rcases (token_iff some_).mp token with rfl | rfl | pieces
    · exact .inl ⟨rfl, bracket rfl⟩
    · exact .inr (.inl rfl)
    · refine .inr (.inr ⟨some_, pieces, clear, fun p v piece e here => longest p v piece.some e ?_⟩)
      subst e
      have both : Pieces (t ++ p) := pieces.append (.one piece)
      refine ⟨by simp [some_], (token_iff (by simp [some_])).mpr (.inr (.inr both)), (clear_pieces pieces).mpr ⟨clear, here⟩, fun e => ?_⟩
      rw [e] at both; exact absurd both (pieces_bracket (.inl rfl))
  · rintro (⟨rfl, h⟩ | rfl | ⟨some_, pieces, clear, ends⟩)
    · refine ⟨⟨by simp, .mk, clear_bracket (.inl rfl) _, fun _ => h⟩, fun u v hu _ fits => ?_⟩
      rcases (token_iff fits.1).mp fits.2.1 with e | e | e
      · exact hu (List.cons.inj e).2
      · cases e
      · exact pieces_bracket (.inl rfl) e
    · refine ⟨⟨by simp, .mk_2, clear_bracket (.inr rfl) _, nofun⟩, fun u v hu _ fits => ?_⟩
      rcases (token_iff fits.1).mp fits.2.1 with e | e | e
      · cases e
      · exact hu (List.cons.inj e).2
      · exact pieces_bracket (.inr rfl) e
    · refine ⟨⟨some_, (token_iff some_).mpr (.inr (.inr pieces)), clear, fun e => by rw [e] at pieces; exact absurd pieces (pieces_bracket (.inl rfl))⟩, fun u v hu e fits => ?_⟩
      subst e
      rcases (token_iff fits.1).mp fits.2.1 with e | e | both
      · cases t with | nil => exact some_ rfl | cons c t => obtain rfl := (List.cons.inj e).1; exact pieces_bracket (.inl rfl) pieces
      · cases t with | nil => exact some_ rfl | cons c t => obtain rfl := (List.cons.inj e).1; exact pieces_bracket (.inr rfl) pieces
      · have here : Clear u v := ((clear_pieces pieces).mp fits.2.2.1).2
        rcases Pieces.compare (x := v) (y := u ++ v) both pieces (List.append_assoc ..) with ⟨w, hw, e, e'⟩ | ⟨w, hw, e, _⟩
        · obtain rfl : u = w := List.append_cancel_left e
          exact hu (ends.nothing hw here)
        · have := congrArg List.length e
          cases u with | nil => exact hu rfl | cons => simp at this

/-! ## Names and ids -/

/-- spec 016 FR2: the name that bytes spell is the one whose UTF-8 they are. -/
theorem nameOf_iff {bs : List Byte} {nm : Name} : nameOf bs = some nm ↔ bs = Spec.utf8 nm := by
  have bytes (cs : Name) : (⟨(Spec.utf8 cs).toArray⟩ : ByteArray) = cs.utf8Encode := by
    rw [← Binary.utf8_eq]; exact ByteArray.ext (Array.toList_inj.mp (Binary.toByteArray_data _).symm)
  have reads (cs : Name) : String.fromUTF8? cs.utf8Encode = some (String.ofList cs) := dite_eq_left ByteArray.isValidUTF8_utf8Encode
  unfold nameOf
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    have same : (⟨bs.toArray⟩ : ByteArray) = s.toByteArray := by
      unfold String.fromUTF8? at hs
      split at hs
      · cases hs; rfl
      · cases hs
    have own : s.toByteArray = s.toList.utf8Encode := by rw [← String.toByteArray_ofList, String.ofList_toList]
    rw [own, ← bytes] at same
    have := congrArg (fun a => a.data.toList) same
    simpa using this
  · rintro rfl
    rw [bytes, reads, Option.map_some, String.toList_ofList]

theorem name_iff {t : List Char} {nm : Name} : Spec.Tname t nm ↔ Spec.Tstring t (Spec.utf8 nm) := by
  constructor
  · rintro ⟨g, rfl⟩; exact g
  · exact fun g => .mk g rfl

/-- The id of an annotation: characters of identifiers, or a name that is not empty. -/
theorem annotid_iff {t : List Char} : Spec.Tannotid t ↔ (t ≠ [] ∧ ∀ c ∈ t, isIdchar c = true) ∨ ∃ nm, nm ≠ [] ∧ Spec.Tstring t (Spec.utf8 nm) := by
  constructor
  · intro h
    cases h with
    | idchar some_ same each =>
      rename_i bss cs
      obtain ⟨e, all⟩ := idchars same each
      refine .inl ⟨?_, by rw [e]; exact all⟩
      rw [e]; rintro rfl; exact some_ (List.length_eq_zero_iff.mp same)
    | name g some_ => exact .inr ⟨_, List.ne_nil_of_length_pos some_, name_iff.mp g⟩
  · rintro (⟨some_, all⟩ | ⟨nm, some_, g⟩)
    · have := Spec.Tannotid.idchar (bss := t.map fun c => [c]) (chars := t) (by simpa using some_) (by simp) (by
        intro bs c h
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
        simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at e
        exact idchar_iff.mpr ⟨by rw [← e.1, e.2], all c (by rw [← e.2]; exact List.getElem_mem _)⟩)
      rwa [flatten_chars] at this
    · exact .name (name_iff.mpr g) (by cases nm with | nil => exact absurd rfl some_ | cons => simp)

theorem takeWhile_split (p : Char → Bool) (cs : List Char) : (∀ c ∈ cs.takeWhile p, p c = true) ∧ ∀ c, (cs.dropWhile p).head? = some c → p c = false := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    cases h : p c with
    | true => simpa [h] using ih
    | false => simp [h]

/-- spec 016 FR2: an annotation's id is read exactly as its grammar has it, where one without quotation marks is as long as it can be. -/
theorem behindAnnotationId_iff {cs rest : List Char} : (∃ nm, behindAnnotationId cs = .ok (nm, rest)) ↔
    ∃ id, Spec.Tannotid id ∧ cs = id ++ rest ∧ (id.head? ≠ some '"' → ∀ c, rest.head? = some c → isIdchar c = false) := by
  constructor
  · rintro ⟨nm, h⟩
    unfold behindAnnotationId at h
    split at h
    · next inside =>
      split at h
      · next t bytes rest' hq =>
        obtain ⟨e, g⟩ := quoted_iff.mp hq
        split at h
        · cases h
        · cases h
        · next id some_ hn =>
          cases h
          rw [nameOf_iff.mp hn] at g
          obtain ⟨u, rfl, _⟩ := string_cut g
          exact ⟨_, annotid_iff.mpr (.inr ⟨nm, fun e => some_ (e ▸ rfl), g⟩), e, fun h => absurd rfl h⟩
      · cases h
    · split at h
      · next first =>
        cases h
        obtain ⟨all, stops⟩ := takeWhile_split isIdchar cs
        refine ⟨_, annotid_iff.mpr (.inl ⟨?_, all⟩), List.takeWhile_append_dropWhile.symm, fun _ => stops⟩
        cases cs with
        | nil => simp at first
        | cons c cs => have : isIdchar c = true := by simpa using first
                       simp [this]
      · cases h
  · rintro ⟨id, g, rfl, stops⟩
    rcases annotid_iff.mp g with ⟨some_, all⟩ | ⟨nm, some_, g⟩
    · cases id with
      | nil => exact absurd rfl some_
      | cons c id =>
        have first := all c (by simp)
        have quote := (idchar_plain first).1
        have stops := stops (by simpa using quote)
        have split_ : ((c :: id) ++ rest).takeWhile isIdchar = c :: id ∧ ((c :: id) ++ rest).dropWhile isIdchar = rest := by
          rw [List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all]
          cases rest with
          | nil => simp
          | cons d rest => simp [stops d rfl]
        refine ⟨c :: id, ?_⟩
        show behindAnnotationId (c :: (id ++ rest)) = _
        unfold behindAnnotationId
        split
        · next e => cases e; exact absurd rfl quote
        · rw [ite_eq_left (by simpa using first)]
          exact congrArg Except.ok (Prod.ext split_.1 split_.2)
    · obtain ⟨u, rfl, _⟩ := string_cut g
      refine ⟨nm, ?_⟩
      show behindAnnotationId ('"' :: (u ++ rest)) = _
      unfold behindAnnotationId
      have read : quoted (u ++ rest) = .ok ('"' :: u, Spec.utf8 nm, rest) := quoted_iff.mpr ⟨rfl, g⟩
      simp only [read, nameOf_iff.mpr rfl]

/-- Where the reader finds no id, none of the grammar stands, whatever follows it. -/
theorem no_annotation_id {cs : List Char} {why : Malformed} (h : behindAnnotationId cs = .error why) {id v : List Char} (g : Spec.Tannotid id) : cs ≠ id ++ v := by
  rintro rfl
  have found : ∃ nm rest, behindAnnotationId (id ++ v) = .ok (nm, rest) := by
    rcases annotid_iff.mp g with ⟨some_, all⟩ | ⟨nm, some_, g'⟩
    · -- All characters up to one of another kind.
      obtain ⟨all', stops⟩ := takeWhile_split isIdchar v
      obtain ⟨nm, h⟩ := behindAnnotationId_iff.mpr ⟨id ++ v.takeWhile isIdchar, annotid_iff.mpr (.inl ⟨by simp [some_], fun c hc => by
        rcases List.mem_append.mp hc with hc | hc
        · exact all c hc
        · exact all' c hc⟩), by rw [List.append_assoc, List.takeWhile_append_dropWhile], fun _ => stops⟩
      exact ⟨nm, _, h⟩
    · obtain ⟨u, rfl, _⟩ := string_cut g'
      obtain ⟨nm, h⟩ := behindAnnotationId_iff.mpr ⟨_, g, rfl, fun h => absurd rfl h⟩
      exact ⟨nm, _, h⟩
  obtain ⟨nm, rest, e⟩ := found
  rw [e] at h; cases h

/-! ## All tokens -/

/-- Brackets that close what is open, `d` of them: the rest of a well-nested sequence. -/
def Closing (d : Nat) (ts : List String) : Prop := ts.count "(" + d = ts.count ")" ∧ ∀ p, p <+: ts → p.count ")" ≤ p.count "(" + d

theorem balanced_iff {ts : List String} : Balanced ts ↔ Closing 0 ts := by simp [Balanced, Closing]

/-- What the reader has in front of it: in an annotation the rest of its tokens, its end, and then the same for the annotation around it; and outside of all of them the tokens that it gives. -/
def Rest : (inside : List Nat) → List Char → List String → Prop
  | [], cs, ts => Tokens false [] cs ts
  | d :: ds, cs, ts => ∃ body rest more, cs = body ++ ')' :: rest ∧ Tokens true (')' :: rest) body more ∧ Closing d more ∧ Rest ds rest ts

theorem closing_nil {d : Nat} : Closing d [] ↔ d = 0 := by simp [Closing]

theorem closing_open {d : Nat} {ts : List String} : Closing d ("(" :: ts) ↔ Closing (d + 1) ts := by
  unfold Closing
  constructor
  · rintro ⟨h, all⟩
    exact ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 d] using h, fun p hp => by simpa [Nat.add_assoc, Nat.add_comm 1 d] using all ("(" :: p) (by simpa using hp)⟩
  · rintro ⟨h, all⟩
    refine ⟨by simp; omega, fun p hp => ?_⟩
    cases p with
    | nil => simp
    | cons t p => obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp; have := all p hp'; simp; omega

theorem closing_close {d : Nat} {ts : List String} : Closing d (")" :: ts) ↔ ∃ e, d = e + 1 ∧ Closing e ts := by
  unfold Closing
  constructor
  · rintro ⟨h, all⟩
    have one := all [")"] (by simp)
    cases d with
    | zero => simp at one
    | succ e =>
      refine ⟨e, rfl, by simp at h; omega, fun p hp => ?_⟩
      have := all (")" :: p) (by simpa using hp); simp at this; omega
  · rintro ⟨e, rfl, h, all⟩
    refine ⟨by simp; omega, fun p hp => ?_⟩
    cases p with
    | nil => simp
    | cons t p => obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp; have := all p hp'; simp; omega

theorem closing_other {d : Nat} {t : String} {ts : List String} (h : t ≠ "(" ∧ t ≠ ")") : Closing d (t :: ts) ↔ Closing d ts := by
  unfold Closing
  constructor
  · rintro ⟨e, all⟩
    exact ⟨by simpa [h.1, h.2] using e, fun p hp => by simpa [h.1, h.2] using all (t :: p) (by simpa using hp)⟩
  · rintro ⟨e, all⟩
    refine ⟨by simpa [h.1, h.2] using e, fun p hp => ?_⟩
    cases p with
    | nil => simp
    | cons u p => obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp; simpa [h.1, h.2] using all p hp'

/-- White space in front of anything that the reader has still to read. -/
theorem rest_blank {inside : List Nat} {s cs : List Char} {ts : List String} (h : Blank s cs) : Rest inside cs ts → Rest inside (s ++ cs) ts := by
  cases inside with
  | nil => exact fun g => .blank (by rwa [List.append_nil]) g
  | cons d ds =>
    rintro ⟨body, rest, more, rfl, g, closing, outer⟩
    exact ⟨s ++ body, rest, more, by simp, .blank h g, closing, outer⟩

/-- A token outside of annotations. -/
theorem rest_token {t cs : List Char} {ts : List String} (h : IsNext false t cs) (g : Rest [] cs ts) : Rest [] (t ++ cs) (String.ofList t :: ts) := .token (by rwa [List.append_nil]) g

/-- A token in an annotation that is no bracket. -/
theorem rest_inside {d : Nat} {ds : List Nat} {t cs : List Char} {ts : List String} (h : IsNext true t cs) (plain : t ≠ ['('] ∧ t ≠ [')']) : Rest (d :: ds) cs ts → Rest (d :: ds) (t ++ cs) ts := by
  rintro ⟨body, rest, more, rfl, g, closing, outer⟩
  have ne (c : Char) (h : t ≠ [c]) : String.ofList t ≠ String.ofList [c] := fun e => h (by simpa using congrArg String.toList e)
  exact ⟨t ++ body, rest, _, by simp, .token h g, (closing_other ⟨ne '(' plain.1, ne ')' plain.2⟩).mpr closing, outer⟩

/-- A bracket that opens in an annotation. -/
theorem rest_open {d : Nat} {ds : List Nat} {cs : List Char} {ts : List String} (h : IsNext true ['('] cs) : Rest ((d + 1) :: ds) cs ts → Rest (d :: ds) ('(' :: cs) ts := by
  rintro ⟨body, rest, more, rfl, g, closing, outer⟩
  exact ⟨'(' :: body, rest, _, rfl, .token (t := ['(']) h g, closing_open.mpr closing, outer⟩

/-- A bracket that closes one in an annotation. -/
theorem rest_close {d : Nat} {ds : List Nat} {cs : List Char} {ts : List String} : Rest (d :: ds) cs ts → Rest ((d + 1) :: ds) (')' :: cs) ts := by
  rintro ⟨body, rest, more, rfl, g, closing, outer⟩
  exact ⟨')' :: body, rest, _, rfl, .token (t := [')']) (next_iff.mpr (.inr (.inl rfl))) g, closing_close.mpr ⟨d, rfl, closing⟩, outer⟩

/-- The end of an annotation. -/
theorem rest_end {ds : List Nat} {cs : List Char} {ts : List String} (h : Rest ds cs ts) : Rest (0 :: ds) (')' :: cs) ts := ⟨[], cs, [], rfl, .nil, closing_nil.mpr rfl, h⟩

/-- An annotation is white space for whoever reads on behind it. -/
theorem rest_annotation {ds : List Nat} {id cs : List Char} {ts : List String} (h : Spec.Tannotid id) (long : id.head? ≠ some '"' → ∀ c, cs.head? = some c → isIdchar c = false) :
    Rest (0 :: ds) cs ts → Rest ds ('(' :: '@' :: (id ++ cs)) ts := by
  rintro ⟨body, rest, more, rfl, g, closing, outer⟩
  have long : id.head? ≠ some '"' → ∀ c, body.head? = some c → isIdchar c = false := fun q c hc => long q c (by cases body with | nil => cases hc | cons => exact hc)
  have blank : Blank ("(@".toList ++ id ++ body ++ [')']) rest := .annotation h long g (balanced_iff.mpr closing)
  simpa using rest_blank blank outer

/-- What each token is, by its characters alone. -/
def Token.Ok (t : Token) : Prop :=
  match t.kind with
  | .opening => t.text = "("
  | .closing => t.text = ")"
  | .id nm => Spec.Tid t.text.toList nm
  | .string bs => Spec.Tstring t.text.toList bs
  | .annotation _ => False
  | .word => t.text ≠ "(" ∧ t.text ≠ ")" ∧ (∀ nm, ¬Spec.Tid t.text.toList nm) ∧ ∀ bs, ¬Spec.Tstring t.text.toList bs

theorem id_iff {t : List Char} {nm : Name} : Spec.Tid t nm ↔ nm ≠ [] ∧ (t = '$' :: nm ∧ (∀ c ∈ nm, isIdchar c = true) ∨ ∃ u, t = '$' :: u ∧ Spec.Tstring u (Spec.utf8 nm)) := by
  constructor
  · intro h
    cases h with
    | idchar some_ same each =>
      obtain ⟨e, all⟩ := idchars same.symm fun bs c h => each c bs (by
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
        simp only [List.getElem_zip, Prod.mk.injEq] at e
        exact List.mem_iff_getElem.mpr ⟨i, by simpa [Nat.min_comm] using hi, by simp [e.1, e.2]⟩)
      exact ⟨some_, .inl ⟨by rw [e]; rfl, all⟩⟩
    | name g some_ => exact ⟨List.ne_nil_of_length_pos some_, .inr ⟨_, rfl, name_iff.mp g⟩⟩
  · rintro ⟨some_, ⟨rfl, all⟩ | ⟨u, rfl, g⟩⟩
    · have := Spec.Tid.idchar (cs := nm) (bss := nm.map fun c => [c]) some_ (by simp) (by
        intro c bs h
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
        simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at e
        exact idchar_iff.mpr ⟨by rw [← e.2, e.1], all c (by rw [← e.1]; exact List.getElem_mem _)⟩)
      rw [flatten_chars] at this; exact this
    · exact .name (name_iff.mpr g) (List.length_pos_iff.mpr some_)

/-- spec 016 FR2: the kind of a sequence is what the grammars of identifiers and strings say of it. -/
theorem kindOf_ok {t source : List Char} {alone : Option (List Byte)} (pieces : Pieces t) (ha : Alone t alone) : Token.Ok ⟨String.ofList t, kindOf t alone, source⟩ := by
  have brackets : String.ofList t ≠ "(" ∧ String.ofList t ≠ ")" := by
    constructor <;> intro e <;> have e := congrArg String.toList e <;> rw [String.toList_ofList] at e <;> subst e
    · exact pieces_bracket (.inl rfl) pieces
    · exact pieces_bracket (.inr rfl) pieces
  cases alone with
  | some bs => show Spec.Tstring (String.ofList t).toList bs; rw [String.toList_ofList]; exact (ha bs).mp rfl
  | none =>
    have no : ∀ bs, ¬Spec.Tstring t bs := fun bs g => by cases (ha bs).mpr g
    have word (none_ : ∀ nm, ¬Spec.Tid t nm) : Token.Ok ⟨String.ofList t, .word, source⟩ :=
      ⟨brackets.1, brackets.2, by rw [String.toList_ofList]; exact none_, by rw [String.toList_ofList]; exact no⟩
    have id {nm : Name} (g : Spec.Tid t nm) : Token.Ok ⟨String.ofList t, .id nm, source⟩ := by show Spec.Tid (String.ofList t).toList nm; rw [String.toList_ofList]; exact g
    simp only [kindOf]
    split
    · next cs =>
      split
      · next h =>
        obtain ⟨some_, all⟩ := Bool.and_eq_true_iff.mp h
        have some_ : cs ≠ [] := by simpa using some_
        exact id (id_iff.mpr ⟨some_, .inl ⟨rfl, by simpa using all⟩⟩)
      · next h =>
        have chars : ∀ nm, nm ≠ [] → '$' :: cs = '$' :: nm → ¬∀ c ∈ nm, isIdchar c = true := by
          intro nm some_ e all
          obtain rfl := (List.cons.inj e).2
          exact h (Bool.and_eq_true_iff.mpr ⟨by simpa using some_, by simpa using all⟩)
        have strings {nm : Name} (g : Spec.Tid ('$' :: cs) nm) : nm ≠ [] ∧ string? cs = some (Spec.utf8 nm, []) := by
          obtain ⟨some_, ⟨e, all⟩ | ⟨u, e, g⟩⟩ := id_iff.mp g
          · exact absurd all (chars nm some_ e)
          · cases e; exact ⟨some_, string_iff.mpr ⟨_, (List.append_nil _).symm, g⟩⟩
        split
        · next bytes hs =>
          obtain ⟨u, e, g⟩ := string_iff.mp hs
          rw [List.append_nil] at e
          subst e
          split
          · next c name hn => exact id (id_iff.mpr ⟨by simp, .inr ⟨_, rfl, nameOf_iff.mp hn ▸ g⟩⟩)
          · next none_ =>
            refine word fun nm g' => ?_
            obtain ⟨some_, e⟩ := strings g'
            rw [hs] at e
            obtain rfl : bytes = Spec.utf8 nm := (Prod.mk.inj (Option.some.inj e)).1
            cases nm with
            | nil => exact some_ rfl
            | cons c nm => exact none_ c nm (nameOf_iff.mpr rfl)
        · next none_ => exact word fun nm g => none_ _ (strings g).2
    · next not =>
      refine word fun nm g => ?_
      obtain ⟨_, ⟨rfl, _⟩ | ⟨u, rfl, _⟩⟩ := id_iff.mp g <;> exact not _ rfl

theorem behindBlock_shorter {s rest : List Char} (h : behindBlock 0 s = some rest) : rest.length ≤ s.length := by
  obtain ⟨t, rfl, _⟩ := behindBlock_iff.mp h; simp

theorem bracket_next {inside : Bool} {cs : List Char} (semi : cs.head? ≠ some ';') (at_ : cs.head? ≠ some '@') : IsNext inside ['('] cs := next_iff.mpr (.inl ⟨rfl, semi, fun h => absurd h at_⟩)

theorem close_next {inside : Bool} {cs : List Char} : IsNext inside [')'] cs := next_iff.mpr (.inr (.inl rfl))

/-- spec 016 FR2: what the reader answers are the tokens of the text, by the relation: with what it had before, and each with its kind. -/
theorem tokensFrom_sound {fuel : Nat} {inside : List Nat} {acc out : List Token} {cs : List Char} (enough : cs.length < fuel) (h : tokensFrom false fuel inside acc cs = .ok out) :
    ∃ ts, out = acc.reverse ++ ts ∧ Rest inside cs (ts.map (·.text)) ∧ ∀ t ∈ ts, t.Ok := by
  induction fuel generalizing inside acc cs with
  | zero => cases h
  | succ n ih =>
    have ih {inside : List Nat} {acc : List Token} {cs' : List Char} (shorter : cs'.length < cs.length) (h : tokensFrom false n inside acc cs' = .ok out) :
        ∃ ts, out = acc.reverse ++ ts ∧ Rest inside cs' (ts.map (·.text)) ∧ ∀ t ∈ ts, t.Ok := ih (by omega) h
    -- What an annotation drops, and what stays outside of it.
    have shown_ (d : Nat) (ds : List Nat) : shown false (d :: ds) = false := by cases ds <;> rfl
    unfold tokensFrom at h
    split at h
    · split at h
      · cases h; exact ⟨[], by simp, .nil, by simp⟩
      · cases h
    · next rest =>
      split at h
      · next rest' hb =>
        obtain ⟨ts, e, g, ok⟩ := ih (by have := behindBlock_shorter hb; simp; omega) h
        obtain ⟨t, rfl, g'⟩ := behindBlock_iff.mp hb
        exact ⟨ts, e, by simpa using rest_blank (.block g') g, ok⟩
      · cases h
    · next rest =>
      split at h
      · next id rest' hi =>
        obtain ⟨t, g', rfl, long⟩ := behindAnnotationId_iff.mp ⟨_, hi⟩
        have h : tokensFrom false n (0 :: inside) acc rest' = .ok out := by simpa using h
        obtain ⟨ts, e, g, ok⟩ := ih (by simp; omega) h
        exact ⟨ts, e, rest_annotation g' long g, ok⟩
      · next why hi =>
        split at h
        · cases h
        · next d ds =>
          have h : tokensFrom false n ((d + 1) :: ds) acc ('@' :: rest) = .ok out := by simpa [shown_] using h
          obtain ⟨ts, e, g, ok⟩ := ih (by simp) h
          exact ⟨ts, e, rest_open (next_iff.mpr (.inl ⟨rfl, by simp, fun _ => ⟨rfl, fun id v g' e => no_annotation_id hi g' (List.cons.inj e).2⟩⟩)) g, ok⟩
    · next rest =>
      obtain ⟨t, e', line⟩ := behindLine_iff.mp (rfl : behindLine rest = behindLine rest)
      obtain ⟨ts, e, g, ok⟩ := ih (by have := congrArg List.length e'; simp at this ⊢; omega) h
      refine ⟨ts, e, ?_, ok⟩
      rw [e']
      exact rest_blank (s := ';' :: ';' :: t) (.line line) g
    · next rest semi at_ =>
      have next_ {inside : Bool} : IsNext inside ['('] rest := bracket_next
        (fun e => by cases rest with | nil => cases e | cons c r => cases e; exact semi r rfl) (fun e => by cases rest with | nil => cases e | cons c r => cases e; exact at_ r rfl)
      split at h
      · obtain ⟨ts, e, g, ok⟩ := ih (by simp) h
        refine ⟨⟨"(", .opening, '(' :: rest⟩ :: ts, by rw [e]; simp, rest_token next_ g, ?_⟩
        rintro t (_ | ⟨_, ht⟩)
        · rfl
        · exact ok t ht
      · next d ds =>
        have h : tokensFrom false n ((d + 1) :: ds) acc rest = .ok out := by simpa [shown_] using h
        obtain ⟨ts, e, g, ok⟩ := ih (by simp) h
        exact ⟨ts, e, rest_open next_ g, ok⟩
    · next rest =>
      split at h
      · obtain ⟨ts, e, g, ok⟩ := ih (by simp) h
        refine ⟨⟨")", .closing, ')' :: rest⟩ :: ts, by rw [e]; simp, rest_token close_next g, ?_⟩
        rintro t (_ | ⟨_, ht⟩)
        · rfl
        · exact ok t ht
      · next ds =>
        have h : tokensFrom false n ds acc rest = .ok out := by simpa [shown_] using h
        obtain ⟨ts, e, g, ok⟩ := ih (by simp) h
        exact ⟨ts, e, rest_end g, ok⟩
      · next d ds =>
        have h : tokensFrom false n (d :: ds) acc rest = .ok out := by simpa [shown_] using h
        obtain ⟨ts, e, g, ok⟩ := ih (by simp) h
        exact ⟨ts, e, rest_close g, ok⟩
    · next c rest _ _ _ open_ close =>
      split at h
      · next white =>
        obtain ⟨ts, e, g, ok⟩ := ih (by simp) h
        refine ⟨ts, e, rest_blank (s := [c]) ?_ g, ok⟩
        rcases white with rfl | rfl | rfl | rfl
        · exact .space
        · exact .format (.newline .mk)
        · exact .format .mk
        · exact .format (.newline .mk_2)
      · split at h
        · cases h
        · cases h
        · next text alone rest' some_ hr =>
          obtain ⟨t, rfl, e, pieces, clear, ends, _, more⟩ := run_sound enough hr
          have some_ : t ≠ [] := by rintro rfl; exact some_ rfl
          have next_ {inside : Bool} : IsNext inside t rest' := next_iff.mpr (.inr (.inr ⟨some_, pieces, clear, ends⟩))
          have shorter : rest'.length < (c :: rest).length := by
            have := congrArg List.length e
            cases t with
            | nil => exact absurd rfl some_
            | cons => simp only [List.length_append, List.length_cons] at this ⊢; omega
          have back : (t.reverse ++ []).reverse = t := by simp
          rw [back] at h
          rw [e]
          cases inside with
          | nil =>
            obtain ⟨ts, e', g, ok⟩ := ih shorter h
            refine ⟨⟨String.ofList t, kindOf t alone, c :: rest⟩ :: ts, by rw [e', ite_eq_left (show shown false [] = true from rfl)]; simp, rest_token next_ g, ?_⟩
            rintro u (_ | ⟨_, hu⟩)
            · exact kindOf_ok pieces ((more some_).1 rfl)
            · exact ok u hu
          | cons d ds =>
            have h : tokensFrom false n (d :: ds) acc rest' = .ok out := by simpa [shown_] using h
            obtain ⟨ts, e', g, ok⟩ := ih shorter h
            exact ⟨ts, e', rest_inside next_ ⟨by rintro rfl; exact pieces_bracket (.inl rfl) pieces, by rintro rfl; exact pieces_bracket (.inr rfl) pieces⟩ g, ok⟩

/-- spec 016 FR2: what the reader answers for a text. -/
theorem tokens_sound {source : List Char} {ts : List Token} (h : tokens source = .ok ts) : Tokens false [] source (ts.map (·.text)) ∧ ∀ t ∈ ts, t.Ok := by
  obtain ⟨ts', e, g, ok⟩ := tokensFrom_sound (Nat.lt_succ_self _) h
  obtain rfl : ts = ts' := by simpa using e
  exact ⟨g, ok⟩

/-! ### Every derivation is found -/

/-- That a reader answers with these words. More steps than it needs don't change an answer. -/
def Gives (inside : List Nat) (cs : List Char) (words : List String) : Prop :=
  ∀ fuel acc, cs.length < fuel → ∃ ts, tokensFrom false fuel inside acc cs = .ok (acc.reverse ++ ts) ∧ ts.map (·.text) = words

theorem shown_inside (d : Nat) (ds : List Nat) : shown false (d :: ds) = false := by cases ds <;> rfl

theorem gives_nil : Gives [] [] [] := by
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n => exact ⟨[], by simp [tokensFrom], rfl⟩

theorem gives_space {inside : List Nat} {cs : List Char} {ws : List String} {c : Char} (h : c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\r') (g : Gives inside cs ws) : Gives inside (c :: cs) ws := by
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n acc (by simp at enough; omega)
    refine ⟨ts, ?_, e'⟩
    rw [← e]
    rcases h with rfl | rfl | rfl | rfl <;> simp [tokensFrom]

theorem gives_block {inside : List Nat} {s cs : List Char} {ws : List String} (h : Spec.Tblockcomment s) (g : Gives inside cs ws) : Gives inside (s ++ cs) ws := by
  obtain ⟨u, hu, rfl⟩ := blockcomment_iff.mp h
  have found : behindBlock 0 ((u ++ [';', ')']) ++ cs) = some cs := behindBlock_iff.mpr ⟨_, rfl, h⟩
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n acc (by simp at enough; omega)
    refine ⟨ts, ?_, e'⟩
    show tokensFrom false (n + 1) inside acc ('(' :: ';' :: ((u ++ [';', ')']) ++ cs)) = _
    rw [tokensFrom, found]; exact e

theorem gives_line {inside : List Nat} {t cs : List Char} {ws : List String} (h : IsLine t cs) (g : Gives inside cs ws) : Gives inside (';' :: ';' :: (t ++ cs)) ws := by
  have found : behindLine (t ++ cs) = cs := behindLine_iff.mpr ⟨t, rfl, h⟩
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n acc (by simp at enough; omega)
    exact ⟨ts, by rw [tokensFrom, found]; exact e, e'⟩

theorem gives_annotation {inside : List Nat} {id cs : List Char} {ws : List String} (h : Spec.Tannotid id) (long : id.head? ≠ some '"' → ∀ c, cs.head? = some c → isIdchar c = false)
    (g : Gives (0 :: inside) cs ws) : Gives inside ('(' :: '@' :: (id ++ cs)) ws := by
  obtain ⟨nm, found⟩ := behindAnnotationId_iff.mpr ⟨id, h, rfl, long⟩
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n acc (by simp at enough; omega)
    exact ⟨ts, by rw [tokensFrom, found]; simpa using e, e'⟩

theorem not_bracket {cs : List Char} {c : Char} (h : cs.head? ≠ some c) (r : List Char) : cs ≠ c :: r := by rintro rfl; exact h rfl

/-- What the reader does at an opening bracket that begins no comment and no annotation. -/
theorem open_step {n : Nat} {inside : List Nat} {acc : List Token} {cs : List Char} (semi : cs.head? ≠ some ';') (at_ : cs.head? ≠ some '@') : tokensFrom false (n + 1) inside acc ('(' :: cs) = match inside with
    | [] => tokensFrom false n [] (⟨"(", .opening, '(' :: cs⟩ :: acc) cs
    | d :: ds => tokensFrom false n ((d + 1) :: ds) acc cs := by
  generalize same : tokensFrom false (n + 1) inside acc ('(' :: cs) = answer
  unfold tokensFrom at same
  rw [← same]
  clear same
  split
  · next e => cases e
  · next r e => cases e; exact absurd rfl semi
  · next r e => cases e; exact absurd rfl at_
  · next e => cases e
  · next r _ _ e =>
    cases e
    cases inside with
    | nil => rfl
    | cons d ds => simp [shown_inside]
  · next e => cases e
  · next _ _ _ _ _ no _ e => cases e; exact (no rfl).elim

theorem gives_open {cs : List Char} {ws : List String} (semi : cs.head? ≠ some ';') (at_ : cs.head? ≠ some '@') (g : Gives [] cs ws) : Gives [] ('(' :: cs) ("(" :: ws) := by
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n (⟨"(", .opening, '(' :: cs⟩ :: acc) (by simp at enough; omega)
    exact ⟨⟨"(", .opening, '(' :: cs⟩ :: ts, by rw [open_step semi at_]; simpa using e, by simp [e']⟩

/-- A bracket in an annotation. Where `@` follows it, no id does. -/
theorem gives_open_inside {d : Nat} {ds : List Nat} {cs : List Char} {ws : List String} (h : IsNext true ['('] cs) (g : Gives ((d + 1) :: ds) cs ws) : Gives (d :: ds) ('(' :: cs) ws := by
  have h : cs.head? ≠ some ';' ∧ (cs.head? = some '@' → ∀ id v, Spec.Tannotid id → cs ≠ '@' :: (id ++ v)) := by
    rcases next_iff.mp h with ⟨_, semi, no⟩ | h | ⟨_, pieces, _⟩
    · exact ⟨semi, fun e => (no e).2⟩
    · cases h
    · exact absurd pieces (pieces_bracket (.inl rfl))
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n acc (by simp at enough; omega)
    refine ⟨ts, ?_, e'⟩
    by_cases at_ : cs.head? = some '@'
    · obtain ⟨r, rfl⟩ : ∃ r, cs = '@' :: r := by cases cs with | nil => cases at_ | cons c r => cases at_; exact ⟨r, rfl⟩
      cases found : behindAnnotationId r with
      | error why => rw [tokensFrom, found]; simpa [shown_inside] using e
      | ok p =>
        obtain ⟨id, g', e, _⟩ := behindAnnotationId_iff.mp ⟨p.1, found⟩
        exact absurd (by rw [e]) (h.2 rfl id p.2 g')
    · rw [open_step h.1 at_]; exact e

theorem gives_close {cs : List Char} {ws : List String} (g : Gives [] cs ws) : Gives [] (')' :: cs) (")" :: ws) := by
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n (⟨")", .closing, ')' :: cs⟩ :: acc) (by simp at enough; omega)
    exact ⟨⟨")", .closing, ')' :: cs⟩ :: ts, by rw [tokensFrom]; simpa using e, by simp [e']⟩

theorem gives_close_inside {d : Nat} {ds : List Nat} {cs : List Char} {ws : List String} (g : Gives (d :: ds) cs ws) : Gives ((d + 1) :: ds) (')' :: cs) ws := by
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n acc (by simp at enough; omega)
    exact ⟨ts, by rw [tokensFrom]; simpa [shown_inside] using e, e'⟩

theorem gives_end {ds : List Nat} {cs : List Char} {ws : List String} (g : Gives ds cs ws) : Gives (0 :: ds) (')' :: cs) ws := by
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨ts, e, e'⟩ := g n acc (by simp at enough; omega)
    exact ⟨ts, by rw [tokensFrom]; simpa [shown_inside] using e, e'⟩

/-- What a run of pieces begins with is none of what the reader looks at before it. -/
theorem run_step {n : Nat} {inside : List Nat} {acc : List Token} {t cs : List Char} (enough : (t ++ cs).length < n + 1) (some_ : t ≠ []) (pieces : Pieces t) (clear : Clear t cs) (ends : Ends cs) :
    cs.head? ≠ some '"' → ∃ kind, tokensFrom false (n + 1) inside acc (t ++ cs) = tokensFrom false n inside (if shown false inside then ⟨String.ofList t, kind, t ++ cs⟩ :: acc else acc) cs := by
  · intro quote
    obtain ⟨alone, h⟩ := run_complete (acc := []) (alone := none) enough pieces clear ends quote
    obtain ⟨p, u, piece, pieces', rfl⟩ := pieces.uncons some_
    cases p with
    | nil => exact absurd rfl piece.some
    | cons c p =>
      have here := (clear_append piece).mp clear
      have open_ : c ≠ '(' := by rintro rfl; exact piece_bracket (.inl rfl) piece
      have close : c ≠ ')' := by rintro rfl; exact piece_bracket (.inr rfl) piece
      have white : ¬(c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\r') := by
        have sign_ {c : Char} (h : isIdchar c = true ∨ isSign c = true) : ¬(c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\r') := by
          rintro (rfl | rfl | rfl | rfl) <;> revert h <;> decide
        generalize e : c :: p = q at piece
        cases piece with
        | char on => cases e; exact sign_ (.inl on)
        | sign on => cases e; exact sign_ (.inr on)
        | string g => obtain ⟨_, rfl, _⟩ := string_cut g; cases e; decide
      have semi : ∀ r, c = ';' → p ++ u ++ cs = ';' :: r → False := by
        rintro r rfl e
        have single : p = [] := by
          generalize e : ';' :: p = q at piece
          cases piece with
          | char h => cases e; rfl
          | sign h => cases e; rfl
          | string g => obtain ⟨_, rfl, _⟩ := string_cut g; cases e
        subst single
        have := (clear_piece piece _).mp here.1 rfl
        rw [show u ++ cs = ';' :: r from e] at this
        exact this rfl
      refine ⟨kindOf ((c :: p) ++ u) alone, ?_⟩
      have h : run (n + 1) [] none (c :: (p ++ u ++ cs)) = .ok (((c :: p) ++ u).reverse ++ [], alone, cs) := by simpa using h
      show tokensFrom false (n + 1) inside acc (c :: (p ++ u ++ cs)) = _
      generalize same : tokensFrom false (n + 1) inside acc (c :: (p ++ u ++ cs)) = answer
      unfold tokensFrom at same
      rw [← same]
      clear same
      split
      · next e => cases e
      · next e => exact absurd (List.cons.inj e).1 open_
      · next e => exact absurd (List.cons.inj e).1 open_
      · next r e => exact (semi r (List.cons.inj e).1 (List.cons.inj e).2).elim
      · next e => cases e; exact absurd rfl open_
      · next e => cases e; exact absurd rfl close
      · next e =>
        cases e
        rw [ite_eq_right white, h]
        have back : (((c :: p) ++ u).reverse ++ []).reverse = (c :: p) ++ u := by simp
        split
        · next e => cases e
        · next e =>
          have e : ((c :: p) ++ u).reverse ++ [] = [] := by injection e with e; exact (Prod.mk.inj e).1
          simp at e
        · next e => cases e; rw [back]; simp

/-- What begins with a quotation mark and is white space or tokens begins with a string. -/
theorem quote_first {inside : Bool} {behind cs : List Char} {ts : List String} (h : Tokens inside behind cs ts) (quote : cs.head? = some '"') : ∃ t bs v, Spec.Tstring t bs ∧ cs = t ++ v := by
  cases h with
  | nil => cases quote
  | blank blank _ =>
    cases blank with
    | space => cases quote
    | format g => cases g with | newline g => cases g <;> cases quote | mk => cases quote
    | line _ => cases quote
    | block g => obtain ⟨_, _, rfl⟩ := blockcomment_iff.mp g; cases quote
    | annotation _ _ _ _ => cases quote
  | token next_ _ =>
    rename_i t rest ts _
    rcases next_iff.mp next_ with ⟨rfl, _⟩ | rfl | ⟨some_, pieces, _⟩
    · cases quote
    · cases quote
    · obtain ⟨p, u, piece, _, rfl⟩ := pieces.uncons some_
      have first : p.head? = some '"' := by cases p with | nil => exact absurd rfl piece.some | cons => exact quote
      cases piece with
      | char h => cases first; exact absurd h (by decide)
      | sign h => cases first; exact absurd h (by decide)
      | string g => exact ⟨_, _, u ++ rest, g, by simp⟩

theorem gives_run {inside : List Nat} {t cs : List Char} {ws : List String} (next_ : t ≠ [] ∧ Pieces t ∧ Clear t cs ∧ Ends cs) (quote : cs.head? ≠ some '"') (g : Gives inside cs ws) :
    Gives inside (t ++ cs) (if inside = [] then String.ofList t :: ws else ws) := by
  obtain ⟨some_, pieces, clear, ends⟩ := next_
  intro fuel acc enough
  cases fuel with
  | zero => simp at enough
  | succ n =>
    obtain ⟨kind, step⟩ := run_step (inside := inside) (acc := acc) enough some_ pieces clear ends quote
    have shorter : cs.length < n := by cases t with | nil => exact absurd rfl some_ | cons => simp at enough; omega
    cases inside with
    | nil =>
      obtain ⟨ts, e, e'⟩ := g n (⟨String.ofList t, kind, t ++ cs⟩ :: acc) shorter
      exact ⟨⟨String.ofList t, kind, t ++ cs⟩ :: ts, by rw [step]; simpa [shown] using e, by simp [e']⟩
    | cons d ds =>
      obtain ⟨ts, e, e'⟩ := g n acc shorter
      exact ⟨ts, by rw [step]; simpa [shown_inside] using e, by simpa using e'⟩

mutual
/-- White space is passed over. -/
theorem blank_passed {s rest : List Char} : Blank s rest → ∀ {inside : List Nat} {ws : List String}, Gives inside rest ws → Gives inside (s ++ rest) ws
  | .space => fun g => gives_space (.inl rfl) g
  | .format h => fun g => by
    cases h with
    | mk => exact gives_space (.inr (.inr (.inl rfl))) g
    | newline h =>
      cases h with
      | mk => exact gives_space (.inr (.inl rfl)) g
      | mk_2 => exact gives_space (.inr (.inr (.inr rfl))) g
      | mk_3 => exact gives_space (.inr (.inr (.inr rfl))) (gives_space (.inr (.inl rfl)) g)
  | .line h => fun g => gives_line h g
  | .block h => fun g => gives_block h g
  | .annotation (id := id) (body := body) (rest := rest) h long tokens balanced => fun g => by
    have inner := annotated tokens rfl rfl (balanced_iff.mp balanced) (gives_end g)
    have long : id.head? ≠ some '"' → ∀ c, (body ++ ')' :: rest).head? = some c → isIdchar c = false := by
      intro q c hc
      cases body with
      | nil => cases hc; decide
      | cons d body => exact long q c hc
    simpa using gives_annotation h long inner
/-- What is in an annotation is passed over, with its brackets, up to the one that closes it. -/
theorem annotated {inside : Bool} {behind cs : List Char} {ts : List String} : Tokens inside behind cs ts → ∀ {rest : List Char} {d : Nat} {ds : List Nat} {ws : List String}, inside = true → behind = ')' :: rest →
    Closing d ts → Gives (0 :: ds) behind ws → Gives (d :: ds) (cs ++ behind) ws
  | .nil => fun _ _ closing g => by obtain rfl := closing_nil.mp closing; exact g
  | .blank blank tokens => fun yes end_ closing g => by
    rw [List.append_assoc]
    exact blank_passed blank (annotated tokens yes end_ closing g)
  | .token (t := t) (rest := cs) (ts := more) next_ tokens => fun yes end_ closing g => by
    have more_ {d : Nat} {ds : List Nat} {ws : List String} := @annotated _ _ _ _ tokens _ d ds ws yes end_
    have first_ := quote_first tokens
    clear tokens
    rename_i behind rest d ds ws
    subst yes end_
    rw [List.append_assoc]
    rcases next_iff.mp next_ with ⟨rfl, h⟩ | rfl | h
    · exact gives_open_inside (next_iff.mpr (.inl ⟨rfl, h⟩)) (more_ (closing_open.mp closing) g)
    · obtain ⟨e, rfl, closing'⟩ := closing_close.mp closing
      exact gives_close_inside (more_ closing' g)
    · have ne (c : Char) (b : c = '(' ∨ c = ')') : String.ofList t ≠ String.ofList [c] := fun e => by
        have e : t = [c] := by simpa using congrArg String.toList e
        rw [e] at h; exact pieces_bracket b h.2.1
      have quote : (cs ++ ')' :: rest).head? ≠ some '"' := by
        intro first
        have first : cs.head? = some '"' := by cases cs with | nil => cases first | cons => exact first
        obtain ⟨s, bs, v, g, e⟩ := first_ first
        exact (ends_iff.mp h.2.2.2).2 s bs (v ++ ')' :: rest) g (by rw [e, List.append_assoc])
      have := gives_run (inside := d :: ds) h quote (more_ ((closing_other ⟨ne '(' (.inl rfl), ne ')' (.inr rfl)⟩).mp closing) g)
      simpa using this
end

/-- What is outside of annotations is given. -/
theorem outside {inside : Bool} {behind cs : List Char} {ts : List String} : Tokens inside behind cs ts → inside = false → behind = [] → Gives [] cs ts
  | .nil => fun _ _ => gives_nil
  | .blank blank tokens => fun no end_ => by
    have more_ := outside tokens no end_
    clear tokens
    subst no end_
    rw [List.append_nil] at blank
    exact blank_passed blank more_
  | .token (t := t) (rest := cs) next_ tokens => fun no end_ => by
    have more_ := outside tokens no end_
    have first_ := quote_first tokens
    clear tokens
    subst no end_
    rw [List.append_nil] at next_
    rcases next_iff.mp next_ with ⟨rfl, semi, at_⟩ | rfl | h
    · exact gives_open semi (fun e => by cases (at_ e).1) more_
    · exact gives_close more_
    · have quote : cs.head? ≠ some '"' := fun first => by
        obtain ⟨s, bs, v, g, e⟩ := first_ first
        exact (ends_iff.mp h.2.2.2).2 s bs v g e
      simpa using gives_run (inside := []) h quote more_

/-- spec 016 FR2: the tokens of a text are those that the relation has for it: "divided, from left to right, into a sequence of *tokens*", each the longest that is possible, with what stands between them left out. So a text
has one sequence of tokens at most, and where the reader refuses it there is none. -/
theorem tokens_spec {source : List Char} {words : List String} : Tokens false [] source words ↔ ∃ ts, tokens source = .ok ts ∧ ts.map (·.text) = words ∧ ∀ t ∈ ts, t.Ok := by
  constructor
  · intro h
    obtain ⟨ts, e, e'⟩ := outside h rfl rfl (source.length + 1) [] (Nat.lt_succ_self _)
    have e : tokens source = .ok ts := by simpa [tokens] using e
    exact ⟨ts, e, e', (tokens_sound e).2⟩
  · rintro ⟨ts, e, rfl, _⟩
    exact (tokens_sound e).1

end Wasm.Text
