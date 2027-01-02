import Unicode.Database
import Unicode.Normalization.Data

/-!
# Unicode of Lean's characters and strings

The library is about code points and lists of them, as numbers, for JavaScript has texts with surrogates, and no `Char` is one.
Here is the same for a `String`, by the newest version of Unicode unless another one is given:

```
open Unicode
#eval "é".normalize .nfd
#eval reference.generalCategory 'é'
```

`open Unicode` makes both work: Lean finds `Unicode.String.normalize` for a string then, and takes a character for its number.
-/

namespace Unicode

/-- A character where a code point is asked for. -/
scoped instance : Coe Char Nat := ⟨Char.toNat⟩

/-- The code points of a string. [Unicode Standard: 3.4/prose-34] -/
def String.codePoints (s : String) : List Nat := s.toList.map Char.toNat

/-- The string with some code points. A number that is no character, as a surrogate, is U+0000 there. -/
def ofCodePoints (points : List Nat) : String := .ofList (points.map Char.ofNat)

/-- A normalization form of a string. -/
def String.normalize (s : String) (form : Form) (db : Database := reference) : String :=
  ofCodePoints (db.normalize form (codePoints s))

/-- Whether a string is in a form. -/
def String.isNormalized (s : String) (form : Form) (db : Database := reference) : Bool := db.isNormalized form (codePoints s)

/-- Whether two strings are canonically equivalent: "é" as one character and as two. -/
def String.isEquivalentTo (s t : String) (db : Database := reference) : Bool :=
  db.areEquivalent false (codePoints s) (codePoints t)

/-- Whether two strings are equivalent when characters that stand for others count as these: "ﬁ" and "fi". -/
def String.isCompatibleWith (s t : String) (db : Database := reference) : Bool :=
  db.areEquivalent true (codePoints s) (codePoints t)

/-! ## A form of characters has only characters -/

namespace Database

/-- Whether a code point is a character of Lean's: no surrogate, and not beyond the last code point. -/
def isChar (c : Nat) : Bool := Nat.blt c 0xD800 || (Nat.blt 0xDFFF c && Nat.blt c 0x110000)

theorem isChar_iff {c : Nat} : isChar c = true ↔ c.isValidChar := by
  simp only [isChar, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.isValidChar]

/-- What is checked of the mappings and the composites of a version. -/
def hasChars (db : Database) : Bool :=
  Nat.blt 0 db.decompositionMappingTable.digits &&
    db.decompositionMappingTable.root.hasLeaves db.decompositionMappingTable.digits
        (Nat.mul 2 db.decompositionMappingTable.half) &&
    db.decompositionMappingTable.check (fun _ number => (textOf number).all isChar) &&
    db.composites.isOrdered 0 codePoints && db.composites.toList.all fun (_, p) => isChar p

set_option maxRecDepth 4000 in
theorem editions_have_chars : ∀ db ∈ editions, db.hasChars = true := of_editions (by decide +kernel) (by decide +kernel)

variable {db : Database}

theorem isChar_mapping (h : db.hasChars = true) {isCompatible : Bool} {c : Nat} {text : List Nat}
    (hm : db.mapping? isCompatible c = some text) : ∀ d ∈ text, isChar d = true := by
  simp only [hasChars, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hd, hl⟩, hc⟩, _⟩, _⟩ := h
  intro d hm'
  unfold mapping? at hm
  split at hm
  · next text' ht =>
    cases hm
    obtain ⟨i, _, hi, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := Hangul.mapping?_iff.1 ht <;>
      rcases of_mem_pair hm' with rfl | rfl <;> rw [isChar_iff] <;> unfold Nat.isValidChar <;> omega
  · by_cases h0 : db.decompositionMappingTable.get c = 0
    · rw [sequence_eq_none h0] at hm; cases hm
    · rw [sequence_eq h0] at hm
      dsimp only at hm
      split at hm
      · cases hm; exact List.all_eq_true.1 (Table.check_spec hd hl hc h0) d hm'
      · cases hm

theorem isChar_composite (h : db.hasChars = true) {l c p : Nat} (hc : db.composite? l c = some p) : isChar p = true := by
  simp only [hasChars, Bool.and_eq_true] at h
  obtain ⟨⟨_, ho⟩, hp⟩ := h
  unfold composite? at hc
  split at hc
  · next s hs =>
    cases hc
    obtain ⟨i, rfl, hi, _⟩ := Hangul.mapping?_iff.1 (Hangul.compose_iff.1 hs)
    rw [isChar_iff]; unfold Nat.isValidChar; omega
  · split at hc
    · cases hc
    · next n hn =>
      cases hc
      exact List.all_eq_true.1 hp _ ((Strings.find_iff ho _ hn).1 rfl)

theorem isChar_decomposeWith (h : db.hasChars = true) {isCompatible : Bool} {depth c : Nat} (hc : isChar c = true) :
    ∀ d ∈ db.decomposeWith isCompatible depth c, isChar d = true := by
  induction depth generalizing c with
  | zero => intro d hd; rw [decomposeWith, List.mem_singleton] at hd; exact hd ▸ hc
  | succ depth ih =>
    intro d hd
    rw [decomposeWith] at hd
    split at hd
    · exact List.mem_singleton.1 hd ▸ hc
    · next text hm =>
      obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hd
      exact ih (isChar_mapping h hm e he) d hd

theorem isChar_composeAfter (h : db.hasChars = true) {rest : List Nat} (hr : ∀ c ∈ rest, isChar c = true) :
    ∀ {l : Nat} {between : List Nat}, isChar l = true → (∀ c ∈ between, isChar c = true) →
      ∀ d ∈ db.composeAfter l between rest, isChar d = true := by
  induction rest with
  | nil =>
    intro l between hl hb d hd
    rw [composeAfter, List.mem_cons, List.mem_reverse] at hd
    exact hd.elim (· ▸ hl) (hb d)
  | cons c rest ih =>
    have ih := @ih fun c hc => hr c (List.mem_cons_of_mem _ hc)
    have hc := hr c List.mem_cons_self
    intro l between hl hb d hd
    rw [composeAfter] at hd
    split at hd
    · next p _ hp => exact ih (isChar_composite h hp) hb d hd
    · split at hd
      · rw [List.mem_cons, List.mem_append, List.mem_reverse] at hd
        rcases hd with rfl | hd | hd
        · exact hl
        · exact hb d hd
        · exact ih hc (List.forall_mem_nil _) d hd
      · refine ih hl (fun e he => ?_) d hd
        exact (List.mem_cons.1 he).elim (· ▸ hc) (hb e)

theorem isChar_compose (h : db.hasChars = true) {text : List Nat} (ht : ∀ c ∈ text, isChar c = true) :
    ∀ d ∈ db.compose text, isChar d = true := by
  induction text with
  | nil => exact List.forall_mem_nil _
  | cons c rest ih =>
    have hr : ∀ c ∈ rest, isChar c = true := fun c hc => ht c (List.mem_cons_of_mem _ hc)
    have hc := ht c List.mem_cons_self
    intro d hd
    rw [compose] at hd
    split at hd
    · exact isChar_composeAfter h hr hc (List.forall_mem_nil _) d hd
    · exact (List.mem_cons.1 hd).elim (· ▸ hc) (ih hr d)

/-- No form of characters has a surrogate, or anything else that is no character. -/
theorem isChar_normalize (h : db ∈ editions) (form : Form) {text : List Nat} (ht : ∀ c ∈ text, isChar c = true) :
    ∀ d ∈ db.normalize form text, isChar d = true := by
  have hc := editions_have_chars db h
  have hd : ∀ d ∈ db.decomposition form.isCompatible text, isChar d = true := by
    intro d hd
    rw [decomposition, mem_order] at hd
    obtain ⟨c, hm, hd⟩ := List.mem_flatMap.1 hd
    exact isChar_decomposeWith hc (ht c hm) d hd
  unfold normalize
  cases form.isComposed with
  | true => exact isChar_compose hc hd
  | false => exact hd

end Database

/-! ## The laws, for strings -/

variable {db : Database}

theorem isChar_codePoints (s : String) : ∀ c ∈ String.codePoints s, Database.isChar c = true := by
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
  exact Database.isChar_iff.2 a.valid

theorem codePoints_ofCodePoints {points : List Nat} (h : ∀ c ∈ points, Database.isChar c = true) :
    String.codePoints (ofCodePoints points) = points := by
  rw [String.codePoints, ofCodePoints, String.toList_ofList, List.map_map]
  refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
  have hv := Database.isChar_iff.1 (h c hc)
  show (Char.ofNat c).toNat = c
  rw [Char.ofNat, dite_eq_left hv]
  rfl

theorem ofCodePoints_codePoints (s : String) : ofCodePoints (String.codePoints s) = s := by
  rw [String.codePoints, ofCodePoints, List.map_map]
  have : (Char.ofNat ∘ Char.toNat) = id := funext fun c => Char.ofNat_toNat c
  rw [this, List.map_id, String.ofList_toList]

/-- spec 061 FR20: the code points of a form of a string are the form of its code points: nothing is lost on the way through
characters. -/
theorem codePoints_normalize (h : db ∈ editions) (s : String) (form : Form) :
    String.codePoints (String.normalize s form db) = db.normalize form (String.codePoints s) :=
  codePoints_ofCodePoints (Database.isChar_normalize h form (isChar_codePoints s))

/-- spec 061 FR2, FR20: a form of a string in that form is the string (UAX #15 §7, goal 1.3). -/
theorem normalize_normalize (h : db ∈ editions) (s : String) (form : Form) :
    String.normalize (String.normalize s form db) form db = String.normalize s form db := by
  rw [String.normalize, codePoints_normalize h, Database.normalize_idempotent h]
  rfl

/-- spec 061 FR2: a string is in a form exactly when the form does not change it. -/
theorem isNormalized_iff (h : db ∈ editions) (s : String) (form : Form) :
    String.isNormalized s form db = true ↔ String.normalize s form db = s := by
  rw [String.isNormalized, Database.isNormalized, beq_iff_eq, ← codePoints_normalize h]
  exact ⟨fun e => by rw [← ofCodePoints_codePoints (String.normalize s form db), e, ofCodePoints_codePoints], congrArg _⟩

theorem normalize_inj (h : db ∈ editions) {s t : String} {form : Form} :
    db.normalize form (String.codePoints s) = db.normalize form (String.codePoints t) ↔
      String.normalize s form db = String.normalize t form db := by
  rw [← codePoints_normalize h, ← codePoints_normalize h]
  exact ⟨fun e => by rw [← ofCodePoints_codePoints (String.normalize s form db), e, ofCodePoints_codePoints], congrArg _⟩

/-- spec 061 FR2, FR20: two strings are canonically equivalent exactly when their NFC is the same, and so is their NFD (UAX #15
§7, goal 1.1). -/
theorem isEquivalentTo_iff (h : db ∈ editions) (s t : String) (form : Form) (hf : form.isCompatible = false) :
    String.isEquivalentTo s t db = true ↔ String.normalize s form db = String.normalize t form db := by
  rw [← normalize_inj h, ← Database.areEquivalent_iff h, hf]
  rfl

/-- spec 061 FR2, FR20: and compatibility equivalent exactly when their NFKC is, or their NFKD (goal 1.2). -/
theorem isCompatibleWith_iff (h : db ∈ editions) (s t : String) (form : Form) (hf : form.isCompatible = true) :
    String.isCompatibleWith s t db = true ↔ String.normalize s form db = String.normalize t form db := by
  rw [← normalize_inj h, ← Database.areEquivalent_iff h, hf]
  rfl

theorem reference_mem : reference ∈ editions := by simp [editions, reference]
theorem ofProfiles_mem : ofProfiles ∈ editions := by simp [editions, ofProfiles]

end Unicode
