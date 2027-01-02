import Unicode.Casing.Data
import Unicode.Normalization.Equivalence

/-!
# Laws of case

Of every text and every version: folding a folded text changes nothing, no case conversion changes what a text is folded to
but for one letter, and texts that are canonically equivalent match without regard to case.
-/

namespace Unicode.Database

variable {db : Database}

/-! ## Folding is idempotent -/

theorem folding_of_mem (h : db ∈ editions) {c d : Nat} (hd : d ∈ db.caseFolding c) : db.caseFolding d = [d] := by
  have hr := case_is_right db h
  simp only [caseIsRight, Bool.and_eq_true] at hr
  rcases Table.isMapping_spec hr.1.1.1.1 c with he | hp
  · have : db.caseFolding c = [c] := he
    rw [this, List.mem_singleton] at hd
    rw [hd, this]
  · have := List.all_eq_true.1 hp d hd
    rw [withNumber_eq] at this
    exact beq_iff_eq.1 this

theorem mem_of_lookup {all : List (Nat × List Nat)} {c : Nat} {text : List Nat} (h : all.lookup c = some text) :
    (c, text) ∈ all := by
  induction all with
  | nil => cases h
  | cons x rest ih =>
    obtain ⟨a, b⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · next he => cases h; rw [beq_iff_eq.1 he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The foldings of Turkic languages are for characters that all others fold, and what they have is folded by both rules. -/
theorem lookup_turkic (h : db ∈ editions) {c : Nat} {text : List Nat} (hl : db.turkicFoldings.lookup c = some text) :
    db.caseFolding c ≠ [c] ∧ ∀ d ∈ text, db.caseFolding d = [d] ∧ db.turkicFoldings.lookup d = none := by
  have hr := List.all_eq_true.1 (turkic_is_right db h)
  have hm := mem_of_lookup hl
  have ht := hr _ hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Option.isNone_iff_eq_none, isFolded] at ht
  exact ⟨fun he => by rw [he, beq_self_eq_true] at ht; exact absurd ht.1 (by decide), fun d hd =>
    ⟨beq_iff_eq.1 (ht.2 d hd).1, (ht.2 d hd).2⟩⟩

/-- What a character is folded to is folded. -/
theorem folding_of_mem_folding (h : db ∈ editions) (isTurkic : Bool) {c d : Nat} (hd : d ∈ db.folding isTurkic c) :
    db.folding isTurkic d = [d] := by
  -- No folded character has a rule of its own in Turkic languages.
  have hf : db.caseFolding d = [d] → db.folding isTurkic d = [d] := fun he => by
    unfold folding
    split
    · next text hl => exact absurd he (lookup_turkic h hl).1
    · exact he
  unfold folding at hd
  split at hd
  · next text hl => exact hf ((lookup_turkic h hl).2 d hd).1
  · exact hf (folding_of_mem h hd)

theorem flatMap_eq_self {f : Nat → List Nat} {text : List Nat} (h : ∀ d ∈ text, f d = [d]) : text.flatMap f = text := by
  induction text with
  | nil => rfl
  | cons d rest ih =>
    rw [List.flatMap_cons, h d List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

/-- spec 061 FR8, FR20: folding a text again changes nothing (§3.13.3, R4). -/
theorem toCasefold_idempotent (h : db ∈ editions) (isTurkic : Bool) (text : List Nat) :
    db.toCasefold (db.toCasefold text isTurkic) isTurkic = db.toCasefold text isTurkic := by
  refine flatMap_eq_self fun d hd => ?_
  obtain ⟨c, _, hd⟩ := List.mem_flatMap.1 hd
  exact folding_of_mem_folding h isTurkic hd

/-- spec 061 FR8, FR20: the same of simple folding. -/
theorem simpleFolding_idempotent (h : db ∈ editions) (c : Nat) : db.simpleFolding (db.simpleFolding c) = db.simpleFolding c := by
  have hr := case_is_right db h
  simp only [caseIsRight, Bool.and_eq_true] at hr
  have hs : ∀ d ∈ db.simpleCaseFolding c, db.simpleCaseFolding d = [d] := fun d hd => by
    rcases Table.isMapping_spec hr.1.1.1.2 c with he | hp
    · have : db.simpleCaseFolding c = [c] := he
      rw [this, List.mem_singleton] at hd
      rw [hd, this]
    · have := List.all_eq_true.1 hp d hd
      rw [withNumber_eq] at this
      exact beq_iff_eq.1 this
  unfold simpleFolding
  cases hc : db.simpleCaseFolding c with
  | nil => simp [hc]
  | cons d rest =>
    have := hs d (hc ▸ List.mem_cons_self)
    simp [this]

/-! ## Conversions keep what a text is folded to -/

/-- Whether a conversion maps a character to something else than its other cases: U+0131, a small letter I without a dot. -/
def isExceptional (to : LetterCase) (c : Nat) : Prop := to ≠ .lower ∧ c = dotlessI

theorem folding_mapped (h : db ∈ editions) {to : LetterCase} {c : Nat} (hc : ¬isExceptional to c) (before after : List Nat) :
    (db.mapped to none before c after).flatMap db.caseFolding = db.caseFolding c := by
  unfold mapped
  split
  · next s hs =>
    have hm := List.mem_of_find?_eq_some hs
    have hp := List.find?_some hs
    simp only [Bool.and_eq_true] at hp
    have hl : s.language = none := by
      cases hl : s.language with
      | none => rfl
      | some l => simp [hl] at hp
    have hr := List.all_eq_true.1 (contexts_are_right db h) s hm
    simp only [hl, Option.isSome_none, Bool.false_or, Bool.and_eq_true, foldsLike] at hr
    have hpoint : s.point = c := Nat.eq_of_beq_eq_true hp.1.1
    rw [← hpoint]
    cases to with
    | upper => exact beq_iff_eq.1 hr.1.2
    | lower => exact beq_iff_eq.1 hr.1.1.2
    | title => exact beq_iff_eq.1 hr.2
  · have hr := case_is_right db h
    simp only [caseIsRight, Bool.and_eq_true] at hr
    have key {t : Table} {p : Nat → List Nat → Bool} (ht : t.isMapping p = true)
        (hp : ∀ text, p c text = true → text.flatMap db.caseFolding = db.caseFolding c) :
        ((t.sequence Gen.sequences c).getD [c]).flatMap db.caseFolding = db.caseFolding c := by
      rcases Table.isMapping_spec ht c with he | hc
      · rw [he]; simp
      · exact hp _ hc
    have hx : to ≠ .lower → ∀ text, (withNumber c fun c => Nat.beq c dotlessI || db.foldsLike c text) = true →
        text.flatMap db.caseFolding = db.caseFolding c := fun ht text hp => by
      rw [withNumber_eq, Bool.or_eq_true] at hp
      exact hp.elim (fun he => absurd ⟨ht, Nat.eq_of_beq_eq_true he⟩ hc) fun he => beq_iff_eq.1 he
    cases to with
    | upper => exact key hr.1.2 (hx nofun)
    | lower => exact key hr.1.1.2 fun text hp => by rw [withNumber_eq] at hp; exact beq_iff_eq.1 hp
    | title => exact key hr.2 (hx nofun)

theorem folding_false : db.folding false = db.caseFolding := by
  funext c; unfold folding; split <;> simp_all

theorem toCasefold_cons (c : Nat) (text : List Nat) : db.toCasefold (c :: text) = db.caseFolding c ++ db.toCasefold text := by
  simp only [toCasefold, folding_false, List.flatMap_cons]

theorem toCasefold_append (a b : List Nat) : db.toCasefold (a ++ b) = db.toCasefold a ++ db.toCasefold b := by
  simp only [toCasefold, List.flatMap_append]

theorem toCasefold_convertAfter (h : db ∈ editions) {to : LetterCase} {text : List Nat} (hc : ∀ c ∈ text, ¬isExceptional to c)
    (before : List Nat) : db.toCasefold (db.convertAfter to none before text) = db.toCasefold text := by
  induction text generalizing before with
  | nil => rfl
  | cons c rest ih =>
    rw [convertAfter, toCasefold_append, ih fun d hd => hc d (List.mem_cons_of_mem _ hd), toCasefold_cons]
    congr 1
    rw [toCasefold, folding_false]
    exact folding_mapped h (hc c List.mem_cons_self) before rest

/-- spec 061 FR8, FR20: upper case changes nothing that folding keeps, but for a U+0131 (§3.13.3 says it of every text). [Unicode Standard: 3.13.3/prose-2] -/
theorem toCasefold_toUppercase (h : db ∈ editions) {text : List Nat} (hi : dotlessI ∉ text) :
    db.toCasefold (db.toUppercase text) = db.toCasefold text :=
  toCasefold_convertAfter h (fun _ hc he => hi (he.2 ▸ hc)) []

/-- spec 061 FR8, FR20: lower case changes nothing that folding keeps. [Unicode Standard: 3.13.3/prose-2] -/
theorem toCasefold_toLowercase (h : db ∈ editions) (text : List Nat) :
    db.toCasefold (db.toLowercase text) = db.toCasefold text :=
  toCasefold_convertAfter h (fun _ _ he => he.1 rfl) []

theorem toCasefold_titlecaseAfter (h : db ∈ editions) {text : List Nat} (hi : dotlessI ∉ text) (isFound : Bool) (before : List Nat)
    (starts : List Bool) : db.toCasefold (db.titlecaseAfter none isFound before starts text) = db.toCasefold text := by
  induction text generalizing isFound before starts with
  | nil => rfl
  | cons c rest ih =>
    have hc : c ≠ dotlessI := fun he => hi (he ▸ List.mem_cons_self)
    rw [titlecaseAfter, toCasefold_append, ih fun hm => hi (List.mem_cons_of_mem _ hm), toCasefold_cons]
    congr 1
    rw [toCasefold, folding_false]
    split
    · exact folding_mapped h (fun he => hc he.2) ..
    · exact folding_mapped h (fun he => hc he.2) ..
    · simp

/-- spec 061 FR8, FR20: and neither does title case, but for a U+0131, however the text is divided into words. [Unicode Standard: 3.13.3/prose-2] -/
theorem toCasefold_titlecaseWords (h : db ∈ editions) {words : List (List Nat)} (hi : dotlessI ∉ words.flatten) :
    db.toCasefold (db.titlecaseWords words) = db.toCasefold words.flatten :=
  toCasefold_titlecaseAfter h hi ..

/-! ## Caseless matching -/

/-- spec 061 FR8: texts match exactly when they have the same key, so matching is an equivalence of each kind. -/
theorem isCaselessMatch_iff {matching : CaselessMatching} {a b : List Nat} {isTurkic : Bool} :
    db.isCaselessMatch matching a b isTurkic = true ↔ db.caselessKey matching a isTurkic = db.caselessKey matching b isTurkic :=
  beq_iff_eq

/-- spec 061 FR8: canonically equivalent texts match by D145, D146 and D147, and not always by D144 alone. -/
theorem isCaselessMatch_of_areEquivalent (h : db ∈ editions) {matching : CaselessMatching} (hm : matching ≠ .default)
    {a b : List Nat} (he : db.areEquivalent false a b = true) (isTurkic : Bool) :
    db.isCaselessMatch matching a b isTurkic = true := by
  have hn : db.normalize .nfd a = db.normalize .nfd b := (areEquivalent_iff h .nfd a b).1 he
  rw [isCaselessMatch_iff]
  cases matching with
  | default => exact absurd rfl hm
  | canonical => simp only [caselessKey, hn]
  | compatibility => simp only [caselessKey, hn]
  | identifier => simp only [caselessKey, hn]

end Unicode.Database
