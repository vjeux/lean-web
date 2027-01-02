import Wasm.Gen.Plain
import Wasm.Text.Recursive

/-!
# Plain instructions are read as the grammar has them

The reader takes each operand that it finds, and the grammar says nothing of what follows an instruction. So the two agree where no further operand stands behind it, `Stops`, as it is in front of every other instruction and at every end
(spec 016 FR2).
-/

namespace Wasm.Text

/-! ## What the reader knows -/

/-- The names of what an index counts. -/
def Space.names (J : IdCtxt) : Space → List (Option Name)
  | .typeidx => J.TYPES | .tagidx => J.TAGS | .globalidx => J.GLOBALS | .memidx => J.MEMS | .tableidx => J.TABLES
  | .funcidx => J.FUNCS | .dataidx => J.DATAS | .elemidx => J.ELEMS | .localidx => J.LOCALS | .labelidx => J.LABELS

/-- The reader of instructions knows the names and the types of this context. -/
structure Around.Fits (I : Around) (J : IdCtxt) : Prop where
  types : I.scope.types = J.TYPES
  tags : I.scope.tags = J.TAGS
  globals : I.scope.globals = J.GLOBALS
  mems : I.scope.mems = J.MEMS
  tables : I.scope.tables = J.TABLES
  funcs : I.scope.funcs = J.FUNCS
  datas : I.scope.datas = J.DATAS
  elems : I.scope.elems = J.ELEMS
  locals : I.locals = J.LOCALS
  labels : I.labels = J.LABELS
  fields : I.scope.fields = J.FIELDS
  defs : I.scope.defs.toList = J.TYPEDEFS
  whole : I.scope.Whole
  ok : Spec.Idctxt_ok J

variable {I : Around} {J : IdCtxt} {ns ms rest : List Node} {s : Space} {x : Idx}

theorem Around.Fits.once (f : I.Fits J) (s : Space) : Once (s.names J) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, _, _⟩ := f.ok
  cases s <;> exact once_iff.mp (by assumption)

theorem Around.Fits.onceFields (f : I.Fits J) {names : List (Option Name)} (h : names ∈ J.FIELDS) : Once names := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, each, rfl⟩ := f.ok
  exact once_iff.mp (each _ h)

theorem Around.Fits.knows (f : I.Fits J) : Knows I.scope J := ⟨f.types, f.once .typeidx, f.defs, f.whole⟩

theorem indexed_iff {us : List String} : Indexed J s us x ↔ Spec.Tidx_ (s.names J) us x := by cases s <;> exact ⟨fun ⟨g⟩ => g, .mk⟩

theorem aroundIndex_iff (f : I.Fits J) (ok : OkAll ns) : Reads (I.index s ns) (x, rest) ↔ ∃ t, ns = .atom t :: rest ∧ Indexed J s [t.text] x := by
  have h (what : String) := index_iff (what := what) ok (f.once s) (x := x) (rest := rest)
  simp only [indexed_iff]
  cases s <;> simp only [Around.index, Scope.index, f.types, f.tags, f.globals, f.mems, f.tables, f.funcs, f.datas, f.elems, f.locals, f.labels] <;> exact h _

theorem orZero_sound (f : I.Fits J) (ok : OkAll ns) (h : Reads (I.orZero s ns) (x, rest)) : (∃ t, ns = .atom t :: rest ∧ Indexed J s [t.text] x) ∨ ns = rest ∧ x = 0 := by
  unfold Around.orZero at h
  split at h
  · exact .inl ((aroundIndex_iff f ok).mp h)
  · cases reads_pure.mp h; exact .inr ⟨rfl, rfl⟩

theorem orZero_some (f : I.Fits J) {t : Token} (ok : OkAll (.atom t :: rest)) (g : Indexed J s [t.text] x) : Reads (I.orZero s (.atom t :: rest)) (x, rest) := by
  unfold Around.orZero
  rw [ite_eq_left (index_first ok.1.1 (indexed_iff.mp g) rest)]
  exact (aroundIndex_iff f ok).mpr ⟨t, rfl, g⟩

theorem orZero_none (h : isIndex ns = false) : Reads (I.orZero s ns) (0, ns) := by
  unfold Around.orZero; rw [ite_eq_right (by rw [h]; decide)]; exact reads_pure.mpr rfl

/-! ## Numbers -/

theorem literal_iff {α : Type} {read : List Char → Option (Option α)} {c : α} : Reads (literal read ns) (c, rest) ↔ ∃ t, ns = .atom t :: rest ∧ t.kind = .word ∧ read t.text.toList = some (some c) := by
  constructor
  · intro h
    unfold literal at h
    split at h
    · next text source more =>
      split at h
      · next found => cases reads_pure.mp h; exact ⟨_, rfl, rfl, found⟩
      · exact absurd h reads_fail
      · exact absurd h reads_fail
    · exact absurd h reads_unexpected
  · rintro ⟨⟨text, kind, source⟩, rfl, rfl, found⟩
    unfold literal; simp only [found]; exact reads_pure.mpr rfl

/-- Whether the magnitude of a floating-point number is one doesn't depend on its type. -/
theorem magnitude_any {N M : Nat} {cs : List Char} (h : (floatMagnitude? N cs).isSome = true) : (floatMagnitude? M cs).isSome = true := by
  by_cases inf : cs = ['i', 'n', 'f']
  · subst inf; rfl
  by_cases nan : cs = ['n', 'a', 'n']
  · subst nan; rfl
  by_cases payload : ∃ ds, cs = 'n' :: 'a' :: 'n' :: ':' :: '0' :: 'x' :: ds
  · obtain ⟨ds, rfl⟩ := payload
    simpa [floatMagnitude?] using h
  · have payload : ∀ ds, cs ≠ 'n' :: 'a' :: 'n' :: ':' :: '0' :: 'x' :: ds := fun ds e => payload ⟨ds, e⟩
    rw [magnitude_digits inf nan payload, Option.isSome_map] at h ⊢
    exact h

theorem number_first_sign {s : List Char} (h : isNumber s = true) : ∃ c cs, s = c :: cs ∧ c ≠ '$' ∧ c ≠ '"' ∧ c ≠ '(' ∧ c ≠ ')' := by
  have of {cs : List Char} (h : (nat? cs).isSome = true ∨ (floatMagnitude? 64 cs).isSome = true) : ∃ c more, cs = c :: more ∧ c ≠ '$' ∧ c ≠ '"' ∧ c ≠ '(' ∧ c ≠ ')' := by
    rcases h with h | h
    · obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp h
      rcases nat_iff.mp h with g | ⟨ds, rfl, _⟩
      · obtain ⟨c, more, d, rfl, hc⟩ := number_head (num_iff.mpr g)
        exact ⟨c, more, rfl, digit_plain (by rw [hc]; rfl)⟩
      · exact ⟨'0', _, rfl, by decide⟩
    · by_cases inf : cs = ['i', 'n', 'f']
      · subst inf; exact ⟨_, _, rfl, by decide⟩
      by_cases nan : cs = ['n', 'a', 'n']
      · subst nan; exact ⟨_, _, rfl, by decide⟩
      by_cases payload : ∃ ds, cs = 'n' :: 'a' :: 'n' :: ':' :: '0' :: 'x' :: ds
      · obtain ⟨ds, rfl⟩ := payload; exact ⟨_, _, rfl, by decide⟩
      · rw [magnitude_digits inf nan (fun ds e => payload ⟨ds, e⟩), Option.isSome_map] at h
        obtain ⟨q, h⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨c, more, d, rfl, hc⟩ := digits_head h
        exact ⟨c, more, rfl, digit_plain (by rw [hc]; rfl)⟩
  unfold isNumber at h
  simp only [Bool.or_eq_true] at h
  cases s with
  | nil => exact absurd h (by decide)
  | cons c cs =>
    by_cases plus : c = '+'
    · subst plus; exact ⟨_, _, rfl, by decide⟩
    by_cases minus : c = '-'
    · subst minus; exact ⟨_, _, rfl, by decide⟩
    rw [sign_none (by simp [plus, minus])] at h
    exact of h

theorem number_kind {t : Token} (ok : t.Ok) (h : isNumber t.text.toList = true) : t.kind = .word := by
  obtain ⟨c, cs, e, a, b, d, e'⟩ := number_first_sign h
  exact word_kind ok e a b d e'

theorem integer_number {N : Nat} {s : List Char} {c : iN N} (h : integer? N s = some (some c)) : isNumber s = true := by
  obtain ⟨n, h, _⟩ := Option.map_eq_some_iff.mp (show (nat? (sign s).2.2).map _ = some (some c) from h)
  show ((nat? (sign s).2.2).isSome || (floatMagnitude? 64 (sign s).2.2).isSome) = true
  rw [h]; rfl

theorem float_number {N : Nat} {s : List Char} {c : fN N} (h : float? N s = some (some c)) : isNumber s = true := by
  obtain ⟨n, h, _⟩ := Option.map_eq_some_iff.mp (show (floatMagnitude? N (sign s).2.2).map _ = some (some c) from h)
  show ((nat? (sign s).2.2).isSome || (floatMagnitude? 64 (sign s).2.2).isSome) = true
  rw [magnitude_any (N := N) (M := 64) (by rw [h]; rfl), Bool.or_true]

/-! ## The place in a memory -/

/-- No operand that the reader could still take stands here. -/
structure Stops (rest : List Node) : Prop where
  index : isIndex rest = false
  literal : isLiteral rest = false
  place : isPlace rest = false
  type : group? "type" rest = none
  param : group? "param" rest = none
  result : group? "result" rest = none

theorem behind_iff {pre text : String} {ds : List Char} : behind? pre text = some ds ↔ text.toList = pre.toList ++ ds := by
  unfold behind?
  split
  · next h =>
    obtain ⟨more, e⟩ := h
    rw [← e, List.drop_left]
    exact ⟨fun h => by cases h; rfl, fun h => by rw [List.append_cancel_left h]⟩
  · next h => exact ⟨nofun, fun e => absurd ⟨ds, e.symm⟩ h⟩

theorem behind_none {pre text : String} : behind? pre text = none ↔ ∀ ds, text.toList ≠ pre.toList ++ ds := by
  constructor
  · intro h ds e; rw [behind_iff.mpr e] at h; cases h
  · intro h
    cases e : behind? pre text with
    | none => rfl
    | some ds => exact absurd (behind_iff.mp e) (h ds)

/-- What the reader makes of a word with a number behind a prefix. -/
theorem prefixed {t : Token} (ok : t.Ok) {pre : String} {ds : List Char} {c : Char} {cs : List Char} (e : t.text.toList = pre.toList ++ ds) (first : pre.toList = c :: cs) (plain : c ≠ '$' ∧ c ≠ '"' ∧ c ≠ '(' ∧ c ≠ ')') : t.kind = .word :=
  word_kind ok (by rw [e, first]; rfl) plain.1 plain.2.1 plain.2.2.1 plain.2.2.2

theorem offset_iff (ok : OkAll ns) {m : U64} : Reads (offsetOf ns) (m, rest) ↔ (∃ t ds, ns = .atom t :: rest ∧ t.text.toList = "offset=".toList ++ ds ∧ Spec.TuN 64 ds m) ∨ ns = rest ∧ m = 0 ∧ placeOf "offset=" ns = false := by
  constructor
  · intro h
    unfold offsetOf at h
    split at h
    · next text source more =>
      split at h
      · next ds found =>
        split at h
        · next n number => cases reads_pure.mp h; exact .inl ⟨_, ds, rfl, behind_iff.mp found, unsigned_iff.mp number⟩
        · exact absurd h reads_fail
        · exact absurd h reads_fail
      · next none_ => cases reads_pure.mp h; exact .inr ⟨rfl, rfl, by unfold placeOf; simp only [none_]; rfl⟩
    · next other =>
      cases reads_pure.mp h
      refine .inr ⟨rfl, rfl, ?_⟩
      unfold placeOf; split
      · next text source more => exact absurd rfl (other _ _ _)
      · rfl
  · rintro (⟨⟨text, kind, source⟩, ds, rfl, e, g⟩ | ⟨rfl, rfl, no⟩)
    · obtain rfl := prefixed ok.1.1 e rfl (by decide)
      unfold offsetOf; simp only [behind_iff.mpr e, unsigned_iff.mpr g]; exact reads_pure.mpr rfl
    · unfold offsetOf; split
      · next text source more =>
        have : behind? "offset=" text = none := by simpa [placeOf] using no
        simp only [this]; exact reads_pure.mpr rfl
      · exact reads_pure.mpr rfl

theorem align_iff (ok : OkAll ns) {k a : Nat} : Reads (alignOf k ns) (a, rest) ↔ (∃ t ds, ∃ n : U64, ns = .atom t :: rest ∧ t.text.toList = "align=".toList ++ ds ∧ Spec.TuN 64 ds n ∧ n.toNat = 2 ^ a) ∨ ns = rest ∧ a = k.log2 ∧ placeOf "align=" ns = false := by
  constructor
  · intro h
    unfold alignOf at h
    split at h
    · next text source more =>
      split at h
      · next ds found =>
        split at h
        · next n number =>
          split at h
          · next power => cases reads_pure.mp h; exact .inl ⟨_, ds, n, rfl, behind_iff.mp found, unsigned_iff.mp number, power.2.symm⟩
          · exact absurd h reads_fail
        · exact absurd h reads_fail
        · exact absurd h reads_fail
      · next none_ => cases reads_pure.mp h; exact .inr ⟨rfl, rfl, by unfold placeOf; simp only [none_]; rfl⟩
    · next other =>
      cases reads_pure.mp h
      refine .inr ⟨rfl, rfl, ?_⟩
      unfold placeOf; split
      · next text source more => exact absurd rfl (other _ _ _)
      · rfl
  · rintro (⟨⟨text, kind, source⟩, ds, n, rfl, e, g, power⟩ | ⟨rfl, rfl, no⟩)
    · obtain rfl := prefixed ok.1.1 e rfl (by decide)
      unfold alignOf; simp only [behind_iff.mpr e, unsigned_iff.mpr g]
      have l : n.toNat.log2 = a := by rw [power, Nat.log2_two_pow]
      rw [ite_eq_left ⟨by rintro rfl; have := Nat.two_pow_pos a; simp at power; omega, by rw [l, power]⟩, l]
      exact reads_pure.mpr rfl
    · unfold alignOf; split
      · next text source more =>
        have : behind? "align=" text = none := by simpa [placeOf] using no
        simp only [this]; exact reads_pure.mpr rfl
      · exact reads_pure.mpr rfl

theorem align_lexeme {k a : Nat} {us : List String} (small : a < 2 ^ 32) (g : Lexeme (Spec.Talign_ k) us (BitVec.ofNat 32 a)) : (∃ w ds, ∃ n : U64, us = [w] ∧ w.toList = "align=".toList ++ ds ∧ Spec.TuN 64 ds n ∧ n.toNat = 2 ^ a) ∨ us = [] ∧ k = 2 ^ a := by
  have same {n : Nat} (e : uN.mk? 32 n = some (BitVec.ofNat 32 a)) : n = a := by
    have := uN.mk?_eq_some.mp e; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this; exact this.symm
  cases g with
  | nothing g =>
    generalize e : ([] : List Char) = s at g
    cases g with
    | u64 => cases e
    | mk p e' => exact .inr ⟨rfl, by rw [p, same e']⟩
  | @token w _ _ g =>
    generalize e : w.toList = s at g
    cases g with
    | u64 g p e' => cases g with | mk g => exact .inl ⟨w, _, _, rfl, e, g, by rw [p, same e']⟩
    | mk p e' => exact .inr ⟨absurd (String.toList_inj.mp (show w.toList = "".toList from e)) (by assumption), by rw [p, same e']⟩

theorem offset_lexeme {m : U64} {us : List String} (g : Lexeme Spec.Toffset us m) : (∃ w ds, us = [w] ∧ w.toList = "offset=".toList ++ ds ∧ Spec.TuN 64 ds m) ∨ us = [] ∧ m = 0 := by
  cases g with
  | nothing g =>
    generalize e : ([] : List Char) = s at g
    cases g with
    | u64 => cases e
    | mk => exact .inr ⟨rfl, rfl⟩
  | @token w _ ne g =>
    generalize e : w.toList = s at g
    cases g with
    | @u64 _ bs g => obtain ⟨g⟩ := g; exact .inl ⟨w, bs, rfl, e, g⟩
    | mk => exact absurd (String.toList_inj.mp (show w.toList = "".toList from e)) ne

theorem words_cons {w : String} {more : List String} (ok : OkAll ms) (h : w ≠ "(") (e : wordsOf ms = w :: more) : ∃ t ms', ms = .atom t :: ms' ∧ t.text = w ∧ wordsOf ms' = more := by
  cases ms with
  | nil => cases e
  | cons n ms =>
    have e : n.words ++ wordsOf ms = w :: more := e
    cases n with
    | atom t =>
      have e : t.text :: wordsOf ms = w :: more := e
      obtain ⟨e₁, e₂⟩ := List.cons.inj e
      exact ⟨t, ms, rfl, e₁, e₂⟩
    | list source inside => exact absurd (List.cons.inj e).1.symm h

theorem place_none (h : isPlace rest = false) : placeOf "offset=" rest = false ∧ placeOf "align=" rest = false := by
  unfold isPlace at h; simpa using h

theorem place_word {t : Token} (ok : t.Ok) {pre : String} {ds : List Char} (h : pre = "offset=" ∨ pre = "align=") (e : t.text.toList = pre.toList ++ ds) (rest : List Node) : placeOf pre (.atom t :: rest) = true := by
  obtain ⟨text, kind, source⟩ := t
  have hk : kind = .word := by rcases h with rfl | rfl <;> exact prefixed ok e rfl (by decide)
  subst hk
  unfold placeOf; simp only [behind_iff.mpr e]; rfl

theorem align_no_offset {t : Token} {ds : List Char} (e : t.text.toList = "align=".toList ++ ds) (rest : List Node) : placeOf "offset=" (.atom t :: rest) = false := by
  unfold placeOf; split
  · next text source more h =>
    cases h
    have : behind? "offset=" text = none := behind_none.mpr fun ds' e' => by rw [e] at e'; cases e'
    rw [this]; rfl
  · rfl

theorem memarg_eq {k : Nat} : memarg k ns = offsetOf ns >>= fun p => alignOf k p.2 >>= fun q => pure (⟨BitVec.ofNat 32 q.1, p.1⟩, q.2) := rfl

theorem memarg_sound {k : Nat} (even : 2 ^ k.log2 = k) (small : k.log2 < 2 ^ 32) (ok : OkAll ns) {ao : MemArg} (h : Reads (memarg k ns) (ao, rest)) : ∃ ms, ns = ms ++ rest ∧ Spec.Tmemarg_ k (wordsOf ms) ao := by
  rw [memarg_eq] at h
  obtain ⟨⟨m, rest₁⟩, h₁, h⟩ := reads_bind.mp h
  obtain ⟨⟨a, rest₂⟩, h₂, h⟩ := reads_bind.mp h
  cases reads_pure.mp h
  have some_ {t : Token} {pre : String} {ds : List Char} {c : Char} {cs : List Char} (e : t.text.toList = pre.toList ++ ds) (first : pre.toList = c :: cs) : t.text ≠ "" := by
    intro e'; rw [e', first] at e; cases e
  have first : ∃ ms, ns = ms ++ rest₁ ∧ Lexeme Spec.Toffset (wordsOf ms) m := by
    rcases (offset_iff ok).mp h₁ with ⟨t, ds, rfl, e, g⟩ | ⟨rfl, rfl, _⟩
    · exact ⟨[.atom t], rfl, .token (some_ e rfl) (by rw [e]; exact .u64 (.mk g))⟩
    · exact ⟨[], rfl, .nothing .mk⟩
  obtain ⟨ms, rfl, g⟩ := first
  have second : ∃ ms', rest₁ = ms' ++ rest₂ ∧ Lexeme (Spec.Talign_ k) (wordsOf ms') (BitVec.ofNat 32 a) := by
    rcases (align_iff (okAll_append.mp ok).2).mp h₂ with ⟨t, ds, n, rfl, e, g, power⟩ | ⟨rfl, rfl, _⟩
    · have : a < 2 ^ 32 := by
        have : 2 ^ a < 2 ^ 64 := by rw [← power]; exact n.isLt
        have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp this
        omega
      exact ⟨[.atom t], rfl, .token (some_ e rfl) (by rw [e]; exact .u64 (.mk g) power (by simp [uN.mk?, this]))⟩
    · exact ⟨[], rfl, .nothing (.mk even.symm (by simp [uN.mk?, small]))⟩
  obtain ⟨ms', rfl, g'⟩ := second
  exact ⟨ms ++ ms', by simp, by rw [wordsOf_append]; exact .mk g g'⟩

theorem memarg_complete {k : Nat} (ok : OkAll (ms ++ rest)) {ao : MemArg} (g : Spec.Tmemarg_ k (wordsOf ms) ao) (stops : isPlace rest = false) :
    Reads (memarg k (ms ++ rest)) (ao, rest) ∧ isIndex (ms ++ rest) = (if ms = [] then isIndex rest else false) ∧ (ms ≠ [] → isPlace (ms ++ rest) = true) := by
  generalize e : wordsOf ms = us at g
  obtain ⟨g, g'⟩ := g
  rename_i c m bs bs_1
  obtain ⟨no, no'⟩ := place_none stops
  have small := c.isLt
  have g' : Lexeme (Spec.Talign_ k) bs_1 (BitVec.ofNat 32 c.toNat) := by simpa using g'
  have hc : BitVec.ofNat 32 c.toNat = c := by simp
  have number {t : Token} {pre : String} {ds : List Char} {ch : Char} {cs : List Char} (ok : t.Ok) (e : t.text.toList = pre.toList ++ ds) (first : pre.toList = ch :: cs) (no : digit? ch = none ∧ ch ≠ '$') (rest : List Node) : isIndex (.atom t :: rest) = false := by
    unfold isIndex; split
    · next name source more h =>
      cases h
      obtain ⟨_, ⟨e', _⟩ | ⟨_, e', _⟩⟩ := id_iff.mp (show Spec.Tid _ name from ok) <;> (rw [e, first] at e'; exact absurd (List.cons.inj e').1 no.2)
    · next text source more h =>
      cases h
      cases hn : nat? text.toList with
      | none => rfl
      | some n =>
        rcases nat_iff.mp hn with g | ⟨ds', e', _⟩
        · obtain ⟨c', more', d, e', hd⟩ := number_head (num_iff.mpr g)
          rw [e, first] at e'; rw [← (List.cons.inj e').1, no.1] at hd; cases hd
        · rw [e, first] at e'
          have := (List.cons.inj e').1 ▸ no.1
          exact absurd this (by decide)
    · rfl
  rw [memarg_eq]
  -- The alignment behind the offset, if there is one.
  have second {ms' : List Node} (ok : OkAll (ms' ++ rest)) (e : wordsOf ms' = bs_1) : Reads (alignOf k (ms' ++ rest)) (c.toNat, rest) ∧ (ms' = [] ∨ ∃ t ds ms'', ms' = .atom t :: ms'' ∧ t.Ok ∧ t.text.toList = "align=".toList ++ ds) := by
    rcases align_lexeme small g' with ⟨w, ds, n, rfl, hw, gn, power⟩ | ⟨rfl, hk⟩
    · obtain ⟨t, ms'', rfl, rfl, e'⟩ := words_cons (okAll_append.mp ok).1 (by rintro rfl; cases hw) e
      obtain rfl := no_words e'
      exact ⟨(align_iff ok).mpr (.inl ⟨t, ds, n, rfl, hw, gn, power⟩), .inr ⟨t, ds, [], rfl, ok.1.1, hw⟩⟩
    · obtain rfl := no_words e
      exact ⟨(align_iff ok).mpr (.inr ⟨rfl, by rw [hk, Nat.log2_two_pow], no'⟩), .inl rfl⟩
  rcases offset_lexeme g with ⟨w, ds, rfl, hw, gm⟩ | ⟨rfl, rfl⟩
  · obtain ⟨t, ms', rfl, rfl, e'⟩ := words_cons (okAll_append.mp ok).1 (by rintro rfl; cases hw) e
    have h₁ := (offset_iff (rest := ms' ++ rest) ok).mpr (.inl ⟨t, ds, rfl, hw, gm⟩)
    obtain ⟨h₂, _⟩ := second ok.2 e'
    refine ⟨reads_bind.mpr ⟨_, h₁, reads_bind.mpr ⟨_, h₂, reads_pure.mpr (by rw [hc])⟩⟩, ?_, fun _ => ?_⟩
    · rw [ite_eq_right (by simp)]; exact number ok.1.1 hw rfl (by decide) _
    · unfold isPlace; rw [show placeOf "offset=" (.atom t :: ms' ++ rest) = true from place_word ok.1.1 (.inl rfl) hw _]; rfl
  · obtain ⟨h₂, h₃⟩ := second ok e
    have no : placeOf "offset=" (ms ++ rest) = false := by
      rcases h₃ with rfl | ⟨t, ds, ms'', rfl, _, hw⟩
      · exact no
      · exact align_no_offset hw _
    refine ⟨reads_bind.mpr ⟨_, (offset_iff ok).mpr (.inr ⟨rfl, rfl, no⟩), reads_bind.mpr ⟨_, h₂, reads_pure.mpr (by rw [hc])⟩⟩, ?_, fun ne => ?_⟩
    · rcases h₃ with rfl | ⟨t, ds, ms'', rfl, okt, hw⟩
      · rfl
      · rw [ite_eq_right (by simp)]; exact number okt hw rfl (by decide) _
    · rcases h₃ with rfl | ⟨t, ds, ms'', rfl, okt, hw⟩
      · exact absurd rfl ne
      · unfold isPlace; rw [show placeOf "align=" (.atom t :: ms'' ++ rest) = true from place_word okt (.inr rfl) hw _, Bool.or_true]

/-! ## The rows -/

theorem memarg_balanced {k : Nat} {ao : MemArg} {us : List String} (g : Spec.Tmemarg_ k us ao) : Balanced us := by
  have one {β : Type} {G : List Char → β → Prop} {us : List String} {b : β} (no : ∀ {b}, ¬G ['('] b ∧ ¬G [')'] b) (g : Lexeme G us b) : Balanced us := by
    cases g with
    | nothing _ => exact balanced_nil
    | token _ g => exact balanced_word ⟨by rintro rfl; exact no.1 g, by rintro rfl; exact no.2 g⟩
  obtain ⟨g, g'⟩ := g
  refine (one (fun {b} => ⟨?_, ?_⟩) g).append (one (fun {b} => ⟨?_, ?_⟩) g') <;> (intro h; generalize e : [_] = s at h; cases h <;> cases e)

theorem lane_no_place {t : Token} {i : LaneIdx} (ok : t.Ok) (g : Spec.TuN 8 t.text.toList i) (rest : List Node) : isPlace (.atom t :: rest) = false := by
  obtain ⟨d, cs, hw, hd⟩ := uN_head g
  obtain ⟨text, kind, source⟩ := t
  have no (pre : String) (c : Char) (more : List Char) (e : pre.toList = c :: more) (hc : digit? c = none) : placeOf pre (.atom ⟨text, kind, source⟩ :: rest) = false := by
    unfold placeOf; split
    · next text source more' h =>
      cases h
      have : behind? pre text = none := behind_none.mpr fun ds e' => by rw [hw, e] at e'; rw [(List.cons.inj e').1, hc] at hd; cases hd
      rw [this]; rfl
    · rfl
  unfold isPlace
  rw [no "offset=" 'o' _ rfl (by decide), no "align=" 'a' _ rfl (by decide)]; rfl

/-- An index as one token. -/
theorem indexed_node (ok : OkAll (ms ++ rest)) {us : List String} (e : wordsOf ms = us) (g : Indexed J s us x) : ∃ t, ms = [.atom t] ∧ Indexed J s [t.text] x ∧ t.Ok := by
  obtain ⟨w, rfl, h, _⟩ := g.word
  obtain ⟨t, ms', rfl, rfl, e'⟩ := words_cons (okAll_append.mp ok).1 h e
  obtain rfl := no_words e'
  exact ⟨t, rfl, g, ok.1.1⟩

theorem lane_node (ok : OkAll (ms ++ rest)) {us : List String} (e : wordsOf ms = us) {i : LaneIdx} (g : Spec.Tlaneidx us i) : ∃ t, ms = [.atom t] ∧ t.Ok ∧ Spec.TuN 8 t.text.toList i := by
  obtain ⟨g⟩ := g
  cases g with
  | nothing g => obtain ⟨g⟩ := g; obtain ⟨_, _, e, _⟩ := uN_head g; cases e
  | @token w _ _ g =>
    obtain ⟨g⟩ := g
    obtain ⟨d, cs, hw, hd⟩ := uN_head g
    have plain := digit_plain hd
    obtain ⟨t, ms', rfl, rfl, e'⟩ := words_cons (okAll_append.mp ok).1 (by rintro rfl; cases hw; exact plain.2.2.1 rfl) e
    obtain rfl := no_words e'
    exact ⟨t, rfl, ok.1.1, g⟩

theorem natural_lane (ok : OkAll ns) {i : LaneIdx} : Reads (natural 8 ns) (i, rest) ↔ ∃ t, ns = .atom t :: rest ∧ Spec.TuN 8 t.text.toList i := by
  rw [natural_iff ok]
  exact ⟨fun ⟨t, _, e, g⟩ => ⟨t, e, g⟩, fun ⟨t, e, g⟩ => ⟨t, by rw [e]; rfl, e, g⟩⟩

theorem lane_word {t : Token} {i : LaneIdx} (g : Spec.TuN 8 t.text.toList i) : Spec.Tlaneidx [t.text] i := by
  obtain ⟨d, cs, hw, _⟩ := uN_head g
  exact .mk (.token (by intro e; rw [e] at hw; cases hw) (.mk g))

theorem number_index {N : Nat} {t : Token} {c : uN N} (ok : t.Ok) (g : Spec.TuN N t.text.toList c) (rest : List Node) : isIndex (.atom t :: rest) = true := by
  obtain ⟨d, cs, hw, hd⟩ := uN_head g
  have plain := digit_plain hd
  obtain ⟨text, kind, source⟩ := t
  obtain rfl : kind = .word := word_kind ok hw plain.1 plain.2.1 plain.2.2.1 plain.2.2.2
  show (nat? text.toList).isSome = true
  rw [uN_iff.mp g]; rfl

/-- The alignment of an access is that of a power of two. -/
def Row.Aligned : Row → Prop
  | .memory k _ | .memoryLane k _ => 2 ^ k.log2 = k ∧ k.log2 < 2 ^ 32
  | _ => True

theorem fields_of (f : I.Fits J) : ((I.scope.fields[x.toNat]?).getD []) = (J.FIELDS[x.toNat]?).getD [] := by rw [f.fields]

theorem field_iff {i : FieldIdx} {us : List String} : Spec.Tfieldidx__ J x us i ↔ Spec.Tidx_ ((J.FIELDS[x.toNat]?).getD []) us i := by
  constructor
  · rintro (⟨h, g⟩ | ⟨g, h⟩)
    · rw [h]; exact g
    · rw [List.getElem?_eq_none h]; exact .u32 g
  · intro g
    cases h : J.FIELDS[x.toNat]? with
    | some names => rw [h] at g; exact .idx h g
    | none =>
      rw [h] at g
      cases g with
      | u32 g => exact .u32 g (List.getElem?_eq_none_iff.mp h)
      | id _ h => cases h

theorem onceOf (f : I.Fits J) : Once ((J.FIELDS[x.toNat]?).getD []) := by
  cases h : J.FIELDS[x.toNat]? with
  | none => intro i j nm e; cases e
  | some names => exact f.onceFields (List.mem_of_getElem? h)

theorem byRow_indices {s_1 s_2 : Space} {g : Idx → Idx → Instr} : byRow I ns (.indices s_1 s_2 g) = if s_1.isOptional = true ∧ s_2 = s_1 ∧ isIndex ns = false then pure (g 0 0, ns)
    else if s_1.isOptional = true ∧ s_2 ≠ s_1 ∧ isIndex (ns.drop 1) = false then I.index s_2 ns >>= fun p => pure (g 0 p.1, p.2) else I.both s_1 s_2 g ns := rfl

/-- spec 016 FR2: what the reader makes of a row, the grammar has. -/
theorem byRow_sound (f : I.Fits J) (ok : OkAll ns) {row : Row} (aligned : row.Aligned) {v : Instr} (h : Reads (byRow I ns row) (v, rest)) : ∃ ms, ns = ms ++ rest ∧ row.Derives J (wordsOf ms) v := by
  cases row with
  | alone i => cases reads_pure.mp h; exact ⟨[], rfl, .alone⟩
  | index s g =>
    have h : Reads (I.operand s ns >>= fun p => pure (g p.1, p.2)) (v, rest) := h
    obtain ⟨⟨x, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    unfold Around.operand at h₁
    split at h₁
    · next optional =>
      rcases orZero_sound f ok h₁ with ⟨t, rfl, d⟩ | ⟨rfl, rfl⟩
      · exact ⟨[.atom t], rfl, .index d⟩
      · exact ⟨[], rfl, .noIndex optional⟩
    · obtain ⟨t, rfl, d⟩ := (aroundIndex_iff f ok).mp h₁
      exact ⟨[.atom t], rfl, .index d⟩
  | indices s_1 s_2 g =>
    have both (h : Reads (I.both s_1 s_2 g ns) (v, rest)) : ∃ ms, ns = ms ++ rest ∧ Row.Derives J (.indices s_1 s_2 g) (wordsOf ms) v := by
      have h : Reads (I.index s_1 ns >>= fun p => I.index s_2 p.2 >>= fun q => pure (g p.1 q.1, q.2)) (v, rest) := h
      obtain ⟨⟨x, rest₁⟩, h₁, h⟩ := reads_bind.mp h
      obtain ⟨⟨y, rest₂⟩, h₂, h⟩ := reads_bind.mp h
      cases reads_pure.mp h
      obtain ⟨t, rfl, d⟩ := (aroundIndex_iff f ok).mp h₁
      obtain ⟨u, rfl, d'⟩ := (aroundIndex_iff f ok.2).mp h₂
      exact ⟨[.atom t, .atom u], rfl, .indices d d'⟩
    rw [byRow_indices] at h
    split at h
    · next c => cases reads_pure.mp h; obtain ⟨optional, rfl, _⟩ := c; exact ⟨[], rfl, .noIndices optional⟩
    · split at h
      · next c =>
        obtain ⟨⟨y, rest₁⟩, h₁, h⟩ := reads_bind.mp h
        cases reads_pure.mp h
        obtain ⟨t, rfl, d⟩ := (aroundIndex_iff f ok).mp h₁
        exact ⟨[.atom t], rfl, .second c.1 c.2.1 d⟩
      · exact both h
  | field g =>
    have h : Reads (I.index .typeidx ns >>= fun p => index "field" ((I.scope.fields[p.1.toNat]?).getD []) p.2 >>= fun q => pure (g p.1 q.1, q.2)) (v, rest) := h
    obtain ⟨⟨x, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨⟨i, rest₂⟩, h₂, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨t, rfl, d⟩ := (aroundIndex_iff f ok).mp h₁
    dsimp only at h₂
    rw [fields_of f] at h₂
    obtain ⟨u, rfl, d'⟩ := (index_iff ok.2 (onceOf f)).mp h₂
    exact ⟨[.atom t, .atom u], rfl, .field (us := [t.text]) (vs := [u.text]) d (field_iff.mpr d')⟩
  | lane g =>
    have h : Reads (natural 8 ns >>= fun p => pure (g p.1, p.2)) (v, rest) := h
    obtain ⟨⟨i, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨t, rfl, d⟩ := (natural_lane ok).mp h₁
    exact ⟨[.atom t], rfl, .lane (lane_word d)⟩
  | memory k g =>
    have h : Reads (I.orZero .memidx ns >>= fun p => memarg k p.2 >>= fun q => pure (g p.1 q.1, q.2)) (v, rest) := h
    obtain ⟨⟨x, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨⟨ao, rest₂⟩, h₂, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    rcases orZero_sound f ok h₁ with ⟨t, rfl, d⟩ | ⟨rfl, rfl⟩
    · obtain ⟨ms, rfl, d'⟩ := memarg_sound aligned.1 aligned.2 ok.2 h₂
      exact ⟨.atom t :: ms, rfl, .memory (us := [t.text]) d d'⟩
    · obtain ⟨ms, rfl, d'⟩ := memarg_sound aligned.1 aligned.2 ok h₂
      exact ⟨ms, rfl, .noMemory d'⟩
  | memoryLane k g =>
    have h : Reads (I.memoryBeforeLane ns >>= fun p => memarg k p.2 >>= fun q => natural 8 q.2 >>= fun r => pure (g p.1 q.1 r.1, r.2)) (v, rest) := h
    obtain ⟨⟨x, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨⟨ao, rest₂⟩, h₂, h⟩ := reads_bind.mp h
    obtain ⟨⟨i, rest₃⟩, h₃, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    unfold Around.memoryBeforeLane at h₁
    split at h₁
    · obtain ⟨t, rfl, d⟩ := (aroundIndex_iff f ok).mp h₁
      obtain ⟨ms, rfl, d'⟩ := memarg_sound aligned.1 aligned.2 ok.2 h₂
      obtain ⟨u, rfl, d''⟩ := (natural_lane (okAll_append.mp ok.2).2).mp h₃
      refine ⟨.atom t :: (ms ++ [.atom u]), by simp, ?_⟩
      have := Row.Derives.memoryLane (f := g) (us := [t.text]) d d' (lane_word d'')
      simpa [wordsOf, Node.words, wordsOf_append] using this
    · cases reads_pure.mp h₁
      obtain ⟨ms, rfl, d'⟩ := memarg_sound aligned.1 aligned.2 ok h₂
      obtain ⟨u, rfl, d''⟩ := (natural_lane (okAll_append.mp ok).2).mp h₃
      refine ⟨ms ++ [.atom u], by simp, ?_⟩
      have := Row.Derives.noMemoryLane (I := J) (f := g) d' (lane_word d'')
      simpa [wordsOf, Node.words, wordsOf_append] using this

/-- spec 016 FR2: and what the grammar has behind a keyword with a row, the reader reads, where no further operand follows. -/
theorem byRow_complete (f : I.Fits J) (ok : OkAll (ms ++ rest)) {row : Row} {v : Instr} (d : row.Derives J (wordsOf ms) v) (stops : Stops rest) : Reads (byRow I (ms ++ rest) row) (v, rest) := by
  generalize e : wordsOf ms = us at d
  have optional_index {s : Space} {t : Token} {rest : List Node} {x : Idx} (ok : OkAll (.atom t :: rest)) (d : Indexed J s [t.text] x) : Reads (I.operand s (.atom t :: rest)) (x, rest) := by
    unfold Around.operand; split
    · exact orZero_some f ok d
    · exact (aroundIndex_iff f ok).mpr ⟨t, rfl, d⟩
  cases d with
  | alone => obtain rfl := no_words e; exact reads_pure.mpr rfl
  | index d =>
    obtain ⟨t, rfl, d, _⟩ := indexed_node ok e d
    exact reads_bind.mpr ⟨_, optional_index ok d, reads_pure.mpr rfl⟩
  | noIndex optional =>
    obtain rfl := no_words e
    exact reads_bind.mpr ⟨(0, rest), by unfold Around.operand; rw [ite_eq_left optional]; exact orZero_none stops.index, reads_pure.mpr rfl⟩
  | @indices s_1 s_2 g us vs x y d d' =>
    obtain ⟨ms₁, ms₂, rfl, e₁, e₂⟩ := nodes_cut (okAll_append.mp ok).1 (by obtain ⟨_, rfl, h⟩ := d.word; exact balanced_word h) e
    rw [List.append_assoc] at ok ⊢
    obtain ⟨t, rfl, d, okt⟩ := indexed_node ok e₁ d
    obtain ⟨u, rfl, d', oku⟩ := indexed_node (okAll_append.mp ok).2 e₂ d'
    have i₁ : isIndex (.atom t :: .atom u :: rest) = true := index_first okt (indexed_iff.mp d) _
    have i₂ : isIndex (.atom u :: rest) = true := index_first oku (indexed_iff.mp d') _
    rw [byRow_indices, ite_eq_right (fun h => by cases i₁.symm.trans h.2.2), ite_eq_right (fun h => by cases i₂.symm.trans h.2.2)]
    exact reads_bind.mpr ⟨_, (aroundIndex_iff f ok).mpr ⟨t, rfl, d⟩, reads_bind.mpr ⟨_, (aroundIndex_iff f ok.2).mpr ⟨u, rfl, d'⟩, reads_pure.mpr rfl⟩⟩
  | @second s_1 s_2 g us y optional ne d =>
    obtain ⟨t, rfl, d, okt⟩ := indexed_node ok e d
    rw [byRow_indices, ite_eq_right (fun h => ne h.2.1), ite_eq_left ⟨optional, ne, stops.index⟩]
    exact reads_bind.mpr ⟨_, (aroundIndex_iff f ok).mpr ⟨t, rfl, d⟩, reads_pure.mpr rfl⟩
  | noIndices optional =>
    obtain rfl := no_words e
    rw [byRow_indices, ite_eq_left ⟨optional, rfl, stops.index⟩]; exact reads_pure.mpr rfl
  | @field g us vs x i d d' =>
    have d : Indexed J .typeidx us x := d
    obtain ⟨ms₁, ms₂, rfl, e₁, e₂⟩ := nodes_cut (okAll_append.mp ok).1 (by obtain ⟨_, rfl, h⟩ := d.word; exact balanced_word h) e
    rw [List.append_assoc] at ok ⊢
    obtain ⟨t, rfl, d, _⟩ := indexed_node ok e₁ d
    have d' := field_iff.mp d'
    obtain ⟨w, rfl, hw, _⟩ := index_words d'
    obtain ⟨u, ms', rfl, rfl, e'⟩ := words_cons (okAll_append.mp (okAll_append.mp ok).2).1 hw e₂
    obtain rfl := no_words e'
    refine reads_bind.mpr ⟨_, (aroundIndex_iff f ok).mpr ⟨t, rfl, d⟩, reads_bind.mpr ⟨(i, rest), ?_, reads_pure.mpr rfl⟩⟩
    rw [fields_of f]
    exact (index_iff ok.2 (onceOf f)).mpr ⟨u, rfl, d'⟩
  | lane d =>
    obtain ⟨t, rfl, _, d⟩ := lane_node ok e d
    exact reads_bind.mpr ⟨_, (natural_lane ok).mpr ⟨t, rfl, d⟩, reads_pure.mpr rfl⟩
  | @memory k g us vs x ao d d' =>
    have d : Indexed J .memidx us x := d
    obtain ⟨ms₁, ms₂, rfl, e₁, rfl⟩ := nodes_cut (okAll_append.mp ok).1 (by obtain ⟨_, rfl, h⟩ := d.word; exact balanced_word h) e
    rw [List.append_assoc] at ok ⊢
    obtain ⟨t, rfl, d, _⟩ := indexed_node ok e₁ d
    exact reads_bind.mpr ⟨_, orZero_some f ok d, reads_bind.mpr ⟨_, (memarg_complete (okAll_append.mp ok).2 d' stops.place).1, reads_pure.mpr rfl⟩⟩
  | @noMemory k g us ao d =>
    subst e
    obtain ⟨h, no, _⟩ := memarg_complete ok d stops.place
    exact reads_bind.mpr ⟨_, orZero_none (by rw [no]; split; exact stops.index; rfl), reads_bind.mpr ⟨_, h, reads_pure.mpr rfl⟩⟩
  | @memoryLane k g us vs ws x ao i d d' d'' =>
    have d : Indexed J .memidx us x := d
    rw [List.append_assoc] at e
    obtain ⟨ms₁, more, rfl, e₁, e₂⟩ := nodes_cut (okAll_append.mp ok).1 (by obtain ⟨_, rfl, h⟩ := d.word; exact balanced_word h) e
    obtain ⟨ms₂, ms₃, rfl, rfl, e₃⟩ := nodes_cut (okAll_append.mp (okAll_append.mp ok).1).2 (memarg_balanced d') e₂
    have shape : ms₁ ++ (ms₂ ++ ms₃) ++ rest = ms₁ ++ (ms₂ ++ (ms₃ ++ rest)) := by simp
    rw [shape] at ok ⊢
    obtain ⟨t, rfl, d, okt⟩ := indexed_node ok e₁ d
    have ok₂ := (okAll_append.mp ok).2
    obtain ⟨u, rfl, oku, d''⟩ := lane_node (okAll_append.mp ok₂).2 e₃ d''
    have lane : isPlace ([Node.atom u] ++ rest) = false := lane_no_place oku d'' rest
    obtain ⟨h, no, place⟩ := memarg_complete ok₂ d' lane
    refine reads_bind.mpr ⟨(x, ms₂ ++ ([.atom u] ++ rest)), ?_, reads_bind.mpr ⟨_, h, reads_bind.mpr ⟨(i, rest), (natural_lane (okAll_append.mp ok₂).2).mpr ⟨u, rfl, d''⟩, reads_pure.mpr rfl⟩⟩⟩
    unfold Around.memoryBeforeLane
    rw [ite_eq_left ⟨index_first okt (indexed_iff.mp d) _, by
      show isIndex (ms₂ ++ ([.atom u] ++ rest)) = true ∨ isPlace (ms₂ ++ ([.atom u] ++ rest)) = true
      by_cases empty : ms₂ = []
      · subst empty; exact .inl (number_index oku d'' rest)
      · exact .inr (place empty)⟩]
    exact (aroundIndex_iff f ok).mpr ⟨t, rfl, d⟩
  | @noMemoryLane k g us vs ao i d d' =>
    obtain ⟨ms₂, ms₃, rfl, rfl, e₃⟩ := nodes_cut (okAll_append.mp ok).1 (memarg_balanced d) e
    rw [List.append_assoc] at ok ⊢
    obtain ⟨u, rfl, oku, d'⟩ := lane_node (okAll_append.mp ok).2 e₃ d'
    have lane : isPlace ([Node.atom u] ++ rest) = false := lane_no_place oku d' rest
    obtain ⟨h, no, place⟩ := memarg_complete ok d lane
    refine reads_bind.mpr ⟨(0, ms₂ ++ ([.atom u] ++ rest)), ?_, reads_bind.mpr ⟨_, h, reads_bind.mpr ⟨(i, rest), (natural_lane (okAll_append.mp ok).2).mpr ⟨u, rfl, d'⟩, reads_pure.mpr rfl⟩⟩⟩
    unfold Around.memoryBeforeLane
    rw [ite_eq_right ?_]
    · exact reads_pure.mpr rfl
    · rintro ⟨first, second⟩
      by_cases empty : ms₂ = []
      · subst empty
        have second : isIndex rest = true ∨ isPlace rest = true := second
        rw [stops.index, stops.place] at second; rcases second with h | h <;> cases h
      · rw [no, ite_eq_right empty] at first; cases first

/-! ## The instructions that are read by hand -/

section
variable {us : List String} {i : Instr}

/-- What has this keyword is one of these constructors. -/
local macro "of_keyword" w:str : tactic => `(tactic| (intro d; generalize ew : ($w : String) = word at d; cases d <;> (first | (exact absurd ew (by decide)) | clear ew)))

theorem hand_i32 : ByHand J "i32.const" us i ↔ ∃ c, Lexeme Spec.Ti32 us c ∧ i = .CONST .I32 c := ⟨by of_keyword "i32.const"; rename_i c g; exact ⟨c, g, rfl⟩, fun ⟨_, g, e⟩ => e ▸ .i32 g⟩
theorem hand_i64 : ByHand J "i64.const" us i ↔ ∃ c, Lexeme Spec.Ti64 us c ∧ i = .CONST .I64 c := ⟨by of_keyword "i64.const"; rename_i c g; exact ⟨c, g, rfl⟩, fun ⟨_, g, e⟩ => e ▸ .i64 g⟩
theorem hand_f32 : ByHand J "f32.const" us i ↔ ∃ c, Lexeme Spec.Tf32 us c ∧ i = .CONST .F32 c := ⟨by of_keyword "f32.const"; rename_i c g; exact ⟨c, g, rfl⟩, fun ⟨_, g, e⟩ => e ▸ .f32 g⟩
theorem hand_f64 : ByHand J "f64.const" us i ↔ ∃ c, Lexeme Spec.Tf64 us c ∧ i = .CONST .F64 c := ⟨by of_keyword "f64.const"; rename_i c g; exact ⟨c, g, rfl⟩, fun ⟨_, g, e⟩ => e ▸ .f64 g⟩
theorem hand_test : ByHand J "ref.test" us i ↔ ∃ rt, Spec.Treftype_ J us rt ∧ i = .REF_TEST rt := ⟨by of_keyword "ref.test"; rename_i c g; exact ⟨c, g, rfl⟩, fun ⟨_, g, e⟩ => e ▸ .test g⟩
theorem hand_cast : ByHand J "ref.cast" us i ↔ ∃ rt, Spec.Treftype_ J us rt ∧ i = .REF_CAST rt := ⟨by of_keyword "ref.cast"; rename_i c g; exact ⟨c, g, rfl⟩, fun ⟨_, g, e⟩ => e ▸ .cast g⟩
theorem hand_null : ByHand J "ref.null" us i ↔ ∃ ht, Spec.Theaptype_ J us ht ∧ i = .REF_NULL ht := ⟨by of_keyword "ref.null"; rename_i c g; exact ⟨c, g, rfl⟩, fun ⟨_, g, e⟩ => e ▸ .null g⟩
theorem hand_new_fixed : ByHand J "array.new_fixed" us i ↔ ∃ us₁ us₂ x n, us = us₁ ++ us₂ ∧ Indexed J .typeidx us₁ x ∧ Lexeme Spec.Tu32 us₂ n ∧ i = .ARRAY_NEW_FIXED x n :=
  ⟨by of_keyword "array.new_fixed"; rename_i us vs x n g g'; exact ⟨us, vs, x, n, rfl, g, g', rfl⟩, fun ⟨_, _, _, _, e, g, g', e'⟩ => e ▸ e' ▸ .new_fixed g g'⟩
theorem hand_on_cast : ByHand J "br_on_cast" us i ↔ ∃ us₁ us₂ us₃ l rt_1 rt_2, us = us₁ ++ us₂ ++ us₃ ∧ Spec.Tlabelidx_ J us₁ l ∧ Spec.Treftype_ J us₂ rt_1 ∧ Spec.Treftype_ J us₃ rt_2 ∧ i = .BR_ON_CAST l rt_1 rt_2 :=
  ⟨by of_keyword "br_on_cast"; rename_i g g' g''; exact ⟨_, _, _, _, _, _, rfl, g, g', g'', rfl⟩, fun ⟨_, _, _, _, _, _, e, g, g', g'', e'⟩ => e ▸ e' ▸ .br_on_cast g g' g''⟩
theorem hand_on_cast_fail : ByHand J "br_on_cast_fail" us i ↔ ∃ us₁ us₂ us₃ l rt_1 rt_2, us = us₁ ++ us₂ ++ us₃ ∧ Spec.Tlabelidx_ J us₁ l ∧ Spec.Treftype_ J us₂ rt_1 ∧ Spec.Treftype_ J us₃ rt_2 ∧ i = .BR_ON_CAST_FAIL l rt_1 rt_2 :=
  ⟨by of_keyword "br_on_cast_fail"; rename_i g g' g''; exact ⟨_, _, _, _, _, _, rfl, g, g', g'', rfl⟩, fun ⟨_, _, _, _, _, _, e, g, g', g'', e'⟩ => e ▸ e' ▸ .br_on_cast_fail g g' g''⟩
theorem hand_select : ByHand J "select" us i ↔ us = [] ∧ i = .SELECT none ∨ us ≠ [] ∧ ∃ ts, Spec.Tresult_.many J us ts ∧ i = .SELECT (some ts) :=
  ⟨by of_keyword "select"; exact .inl ⟨rfl, rfl⟩; rename_i ts ne g; exact .inr ⟨ne, ts, g, rfl⟩, by rintro (⟨rfl, rfl⟩ | ⟨ne, _, g, rfl⟩); exact .select; exact .selectTypes ne g⟩
theorem hand_br_table : ByHand J "br_table" us i ↔ ∃ uss ls us₂ l, us = uss.flatten ++ us₂ ∧ ls.length = uss.length ∧ (∀ l vs, (l, vs) ∈ List.zip ls uss → Spec.Tlabelidx_ J vs l) ∧ Spec.Tlabelidx_ J us₂ l ∧ i = .BR_TABLE ls l :=
  ⟨by of_keyword "br_table"; rename_i same each g; exact ⟨_, _, _, _, rfl, same, each, g, rfl⟩, fun ⟨_, _, _, _, e, same, each, g, e'⟩ => e ▸ e' ▸ .br_table same each g⟩
theorem hand_call : ByHand J "call_indirect" us i ↔ ∃ us₁ us₂ x y names, us = us₁ ++ us₂ ∧ (Indexed J .tableidx us₁ x ∨ us₁ = [] ∧ x = 0) ∧ Spec.Ttypeuse_ J us₂ (y, withLocals names) ∧ (∀ name ∈ names, name = none) ∧ i = .CALL_INDIRECT x (.IDX y) :=
  ⟨by of_keyword "call_indirect"; rename_i g g' no; exact ⟨_, _, _, _, _, rfl, g, g', no, rfl⟩, fun ⟨_, _, _, _, _, e, g, g', no, e'⟩ => e ▸ e' ▸ .call_indirect g g' no⟩
theorem hand_return_call : ByHand J "return_call_indirect" us i ↔ ∃ us₁ us₂ x y names, us = us₁ ++ us₂ ∧ (Indexed J .tableidx us₁ x ∨ us₁ = [] ∧ x = 0) ∧ Spec.Ttypeuse_ J us₂ (y, withLocals names) ∧ (∀ name ∈ names, name = none) ∧ i = .RETURN_CALL_INDIRECT x (.IDX y) :=
  ⟨by of_keyword "return_call_indirect"; rename_i g g' no; exact ⟨_, _, _, _, _, rfl, g, g', no, rfl⟩, fun ⟨_, _, _, _, _, e, g, g', no, e'⟩ => e ▸ e' ▸ .return_call_indirect g g' no⟩
theorem hand_shuffle : ByHand J "i8x16.shuffle" us i ↔ ∃ uss is, ∃ h : Instr.VSHUFFLE_ok ⟨.X .I8 ⟨16, by decide⟩ (by decide), by decide⟩ is, us = uss.flatten ∧ is.length = 16 ∧ is.length = uss.length ∧ (∀ i us, (i, us) ∈ List.zip is uss → Spec.Tlaneidx us i) ∧ i = .VSHUFFLE _ is h :=
  ⟨by of_keyword "i8x16.shuffle"; rename_i h many same each; exact ⟨_, _, h, rfl, many, same, each, rfl⟩, fun ⟨_, _, h, e, many, same, each, e'⟩ => e ▸ e' ▸ .shuffle h many same each⟩
end

/-- What behind one of the 16 keywords the reader reads, the grammar has, and the other way round where no further operand follows. -/
def HandRight (w : String) : Prop := ∀ {I : Around} {J : IdCtxt} {source : List Char}, I.Fits J →
  (∀ {ns rest : List Node} {v : Instr}, OkAll ns → Reads (byHand I w source ns) (v, rest) → ∃ ms, ns = ms ++ rest ∧ ByHand J w (wordsOf ms) v) ∧
  ∀ {ms rest : List Node} {v : Instr}, OkAll (ms ++ rest) → ByHand J w (wordsOf ms) v → Stops rest → Reads (byHand I w source (ms ++ rest)) (v, rest)

/-- A number as one token. -/
theorem literal_right {α : Type} {read : List Char → Option (Option α)} {G : List Char → α → Prop} (is : ∀ {s c}, read s = some (some c) ↔ G s c) (number : ∀ {s c}, read s = some (some c) → isNumber s = true) {c : α} :
    (∀ {ns rest : List Node}, Reads (literal read ns) (c, rest) → ∃ t, ns = .atom t :: rest ∧ Lexeme G [t.text] c) ∧
    ∀ {ms rest : List Node} {us : List String}, OkAll (ms ++ rest) → wordsOf ms = us → Lexeme G us c → ∃ t, ms = [.atom t] ∧ isLiteral (.atom t :: rest) = true ∧ Reads (literal read (.atom t :: rest)) (c, rest) := by
  constructor
  · intro ns rest h
    obtain ⟨t, rfl, _, found⟩ := literal_iff.mp h
    refine ⟨t, rfl, .token ?_ (is.mp found)⟩
    intro e
    obtain ⟨_, _, e', _⟩ := number_first_sign (number found)
    rw [e] at e'; cases e'
  · intro ms rest us ok e g
    cases g with
    | nothing g => obtain ⟨_, _, e', _⟩ := number_first_sign (number (is.mpr g)); cases e'
    | @token w _ _ g =>
      have n := number (is.mpr g)
      obtain ⟨c', cs, hw, plain⟩ := number_first_sign n
      obtain ⟨t, ms', rfl, rfl, e'⟩ := words_cons (okAll_append.mp ok).1 (by rintro rfl; cases hw; exact plain.2.2.1 rfl) e
      obtain rfl := no_words e'
      have hk := number_kind ok.1.1 n
      refine ⟨t, rfl, ?_, literal_iff.mpr ⟨t, rfl, hk, is.mpr g⟩⟩
      obtain ⟨text, kind, source⟩ := t
      obtain rfl : kind = .word := hk
      exact n

theorem const_right {α : Type} {w : String} {read : List Char → Option (Option α)} {G : List Char → α → Prop} {v : α → Instr} (is : ∀ {s c}, read s = some (some c) ↔ G s c) (number : ∀ {s c}, read s = some (some c) → isNumber s = true)
    (reader : ∀ {I source ns}, byHand I w source ns = literal read ns >>= fun p => pure (v p.1, p.2)) (grammar : ∀ {J us i}, ByHand J w us i ↔ ∃ c, Lexeme G us c ∧ i = v c) : HandRight w := by
  intro I J source f
  constructor
  · intro ns rest i ok h
    rw [reader] at h
    obtain ⟨⟨c, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨t, rfl, g⟩ := (literal_right is number).1 h₁
    exact ⟨[.atom t], rfl, grammar.mpr ⟨c, g, rfl⟩⟩
  · intro ms rest i ok d _
    obtain ⟨c, g, rfl⟩ := grammar.mp d
    obtain ⟨t, rfl, _, h⟩ := (literal_right is number).2 ok rfl g
    rw [reader]
    exact reads_bind.mpr ⟨_, h, reads_pure.mpr rfl⟩

theorem number_32 {s : List Char} {c : U32} : integer? 32 s = some (some c) ↔ Spec.Ti32 s c := (integer_iff (by decide)).trans ⟨.mk, fun ⟨g⟩ => g⟩
theorem number_64 {s : List Char} {c : U64} : integer? 64 s = some (some c) ↔ Spec.Ti64 s c := (integer_iff (by decide)).trans ⟨.mk, fun ⟨g⟩ => g⟩
theorem float_32 {s : List Char} {c : F32} : float? 32 s = some (some c) ↔ Spec.Tf32 s c := float_iff.trans ⟨.mk, fun ⟨g⟩ => g⟩
theorem float_64 {s : List Char} {c : F64} : float? 64 s = some (some c) ↔ Spec.Tf64 s c := float_iff.trans ⟨.mk, fun ⟨g⟩ => g⟩

theorem right_i32 : HandRight "i32.const" := const_right number_32 integer_number rfl hand_i32
theorem right_i64 : HandRight "i64.const" := const_right number_64 integer_number rfl hand_i64
theorem right_f32 : HandRight "f32.const" := const_right float_32 float_number rfl hand_f32
theorem right_f64 : HandRight "f64.const" := const_right float_64 float_number rfl hand_f64

/-- A reference type as one node. -/
theorem reference_node (ok : OkAll (ms ++ rest)) {us : List String} (e : wordsOf ms = us) {rt : RefType} (g : Spec.Treftype_ J us rt) : ∃ n, ms = [n] ∧ Spec.Treftype_ J n.words rt := by
  obtain ⟨_, _, one⟩ := ref_one g
  obtain ⟨n, rfl⟩ := one ms (okAll_append.mp ok).1 e
  exact ⟨n, rfl, by rw [show n.words = us by rw [← e]; simp [wordsOf]]; exact g⟩

theorem one_right {α : Type} {w : String} {read : Around → List Node → P (α × List Node)} {G : IdCtxt → List String → α → Prop} {v : α → Instr}
    (reads : ∀ {I J ns rest c}, I.Fits J → OkAll ns → (Reads (read I ns) (c, rest) ↔ ∃ n, ns = n :: rest ∧ G J n.words c)) (one : ∀ {J us c ms}, G J us c → OkAll ms → wordsOf ms = us → ∃ n, ms = [n])
    (reader : ∀ {I source ns}, byHand I w source ns = read I ns >>= fun p => pure (v p.1, p.2)) (grammar : ∀ {J us i}, ByHand J w us i ↔ ∃ c, G J us c ∧ i = v c) : HandRight w := by
  intro I J source f
  constructor
  · intro ns rest i ok h
    rw [reader] at h
    obtain ⟨⟨c, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨n, rfl, g⟩ := (reads f ok).mp h₁
    exact ⟨[n], rfl, grammar.mpr ⟨c, by rw [show wordsOf [n] = n.words by simp [wordsOf]]; exact g, rfl⟩⟩
  · intro ms rest i ok d _
    obtain ⟨c, g, rfl⟩ := grammar.mp d
    obtain ⟨n, rfl⟩ := one g (okAll_append.mp ok).1 rfl
    rw [reader]
    exact reads_bind.mpr ⟨_, (reads f ok).mpr ⟨n, rfl, by rw [← show wordsOf [n] = n.words by simp [wordsOf]]; exact g⟩, reads_pure.mpr rfl⟩

theorem right_test : HandRight "ref.test" := one_right (read := fun I => reftype I.scope) (G := Spec.Treftype_) (fun f ok => reftype_iff f.types (f.once .typeidx) ok) (fun g ok e => (ref_one g).2.2 _ ok e) rfl hand_test
theorem right_cast : HandRight "ref.cast" := one_right (read := fun I => reftype I.scope) (G := Spec.Treftype_) (fun f ok => reftype_iff f.types (f.once .typeidx) ok) (fun g ok e => (ref_one g).2.2 _ ok e) rfl hand_cast

theorem heap_one {us : List String} {ht : HeapType} (g : Spec.Theaptype_ J us ht) (e : wordsOf ms = us) : ∃ n, ms = [n] := by
  obtain ⟨t, rfl⟩ := heaptype_one g; exact one_token e

theorem right_null : HandRight "ref.null" := one_right (read := fun I => heaptype I.scope) (G := Spec.Theaptype_)
  (fun {I J ns rest c} f ok => by
    rw [heaptype_iff f.types (f.once .typeidx) ok]
    constructor
    · rintro ⟨t, rfl, g⟩; exact ⟨.atom t, rfl, g⟩
    · rintro ⟨n, rfl, g⟩
      obtain ⟨w, hw⟩ := heaptype_one g
      cases n with
      | atom t => exact ⟨t, rfl, g⟩
      | list source inside => simp [Node.words] at hw)
  (fun g _ e => heap_one g e) rfl hand_null

theorem right_new_fixed : HandRight "array.new_fixed" := by
  intro I J source f
  constructor
  · intro ns rest i ok h
    have h : Reads (I.index .typeidx ns >>= fun p => natural 32 p.2 >>= fun q => pure (.ARRAY_NEW_FIXED p.1 q.1, q.2)) (i, rest) := h
    obtain ⟨⟨x, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨⟨n, rest₂⟩, h₂, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨t, rfl, d⟩ := (aroundIndex_iff f ok).mp h₁
    obtain ⟨u, _, rfl, g⟩ := (natural_iff ok.2).mp h₂
    obtain ⟨_, _, hw, _⟩ := uN_head g
    exact ⟨[.atom t, .atom u], rfl, .new_fixed (us := [t.text]) (vs := [u.text]) d (.token (by intro e; rw [e] at hw; cases hw) (.mk g))⟩
  · intro ms rest i ok d _
    obtain ⟨us, vs, x, n, e, d', g, rfl⟩ := hand_new_fixed.mp d
    replace d := d'
    · obtain ⟨ms₁, ms₂, rfl, e₁, e₂⟩ := nodes_cut (okAll_append.mp ok).1 (by obtain ⟨_, rfl, h⟩ := d.word; exact balanced_word h) e
      rw [List.append_assoc] at ok ⊢
      obtain ⟨t, rfl, d, _⟩ := indexed_node ok e₁ d
      cases g with
      | nothing g => obtain ⟨g⟩ := g; obtain ⟨_, _, e, _⟩ := uN_head g; cases e
      | @token w _ _ g =>
        obtain ⟨g⟩ := g
        obtain ⟨c, cs, hw, hd⟩ := uN_head g
        have ok₂ := (okAll_append.mp ok).2
        obtain ⟨u, ms', rfl, rfl, e'⟩ := words_cons (okAll_append.mp ok₂).1 (by rintro rfl; cases hw; exact (digit_plain hd).2.2.1 rfl) e₂
        obtain rfl := no_words e'
        exact reads_bind.mpr ⟨_, (aroundIndex_iff f ok).mpr ⟨t, rfl, d⟩, reads_bind.mpr ⟨(n, rest), (natural_iff ok₂).mpr ⟨u, rfl, rfl, g⟩, reads_pure.mpr rfl⟩⟩

theorem cast_right {w : String} {v : LabelIdx → RefType → RefType → Instr} (reader : ∀ {I source ns}, byHand I w source ns = I.cast v ns)
    (grammar : ∀ {J us i}, ByHand J w us i ↔ ∃ us₁ us₂ us₃ l rt_1 rt_2, us = us₁ ++ us₂ ++ us₃ ∧ Spec.Tlabelidx_ J us₁ l ∧ Spec.Treftype_ J us₂ rt_1 ∧ Spec.Treftype_ J us₃ rt_2 ∧ i = v l rt_1 rt_2) : HandRight w := by
  intro I J source f
  have types {ns rest : List Node} {rt : RefType} (ok : OkAll ns) := reftype_iff f.types (f.once .typeidx) ok (rest := rest) (rt := rt)
  constructor
  · intro ns rest i ok h
    rw [reader] at h
    have h : Reads (I.index .labelidx ns >>= fun p => reftype I.scope p.2 >>= fun q => reftype I.scope q.2 >>= fun r => pure (v p.1 q.1 r.1, r.2)) (i, rest) := h
    obtain ⟨⟨l, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨⟨rt_1, rest₂⟩, h₂, h⟩ := reads_bind.mp h
    obtain ⟨⟨rt_2, rest₃⟩, h₃, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨t, rfl, d⟩ := (aroundIndex_iff f ok).mp h₁
    obtain ⟨n, rfl, g⟩ := (types ok.2).mp h₂
    obtain ⟨m, rfl, g'⟩ := (types ok.2.2).mp h₃
    exact ⟨[.atom t, n, m], rfl, grammar.mpr ⟨[t.text], n.words, m.words, l, rt_1, rt_2, by simp [wordsOf, Node.words], d, g, g', rfl⟩⟩
  · intro ms rest i ok d _
    obtain ⟨us₁, us₂, us₃, l, rt_1, rt_2, e, d₀, g, g', rfl⟩ := grammar.mp d
    replace d : Indexed J .labelidx us₁ l := d₀
    rw [List.append_assoc] at e
    obtain ⟨ms₁, more, rfl, e₁, e₂⟩ := nodes_cut (okAll_append.mp ok).1 (by obtain ⟨_, rfl, h⟩ := d.word; exact balanced_word h) e
    obtain ⟨ms₂, ms₃, rfl, e₂, e₃⟩ := nodes_cut (okAll_append.mp (okAll_append.mp ok).1).2 (ref_one g).1 e₂
    have shape : ms₁ ++ (ms₂ ++ ms₃) ++ rest = ms₁ ++ (ms₂ ++ (ms₃ ++ rest)) := by simp
    rw [shape] at ok ⊢
    obtain ⟨t, rfl, d, _⟩ := indexed_node ok e₁ d
    have ok₂ := (okAll_append.mp ok).2
    obtain ⟨n, rfl, g⟩ := reference_node ok₂ e₂ g
    have ok₃ := (okAll_append.mp ok₂).2
    obtain ⟨m, rfl, g'⟩ := reference_node ok₃ e₃ g'
    rw [reader]
    exact reads_bind.mpr ⟨_, (aroundIndex_iff f ok).mpr ⟨t, rfl, d⟩, reads_bind.mpr ⟨_, (types ok₂).mpr ⟨n, rfl, g⟩, reads_bind.mpr ⟨(rt_2, rest), (types ok₃).mpr ⟨m, rfl, g'⟩, reads_pure.mpr rfl⟩⟩⟩

theorem right_br_on_cast : HandRight "br_on_cast" := cast_right (v := .BR_ON_CAST) rfl hand_on_cast
theorem right_br_on_cast_fail : HandRight "br_on_cast_fail" := cast_right (v := .BR_ON_CAST_FAIL) rfl hand_on_cast_fail

/-! ### `select` -/

theorem group_there {word : String} {n : Node} {ms rest : List Node} (ok : OkAll (n :: ms ++ rest)) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) {more : List String} (e : wordsOf (n :: ms) = "(" :: word :: more) : (group? word (n :: ms ++ rest)).isSome = true := by
  cases h : group? word (n :: ms ++ rest) with
  | some _ => rfl
  | none =>
    refine absurd ?_ ((group_none ok letter).mp h)
    rw [wordsOf_append, e]; exact ⟨more ++ wordsOf rest, rfl⟩

theorem grouped_first {β : Type} {word : String} {G : List String → β → Prop} {us : List String} {ps : List (β × Option Name)} (h : Grouped word G us ps) : us = [] ∧ ps = [] ∨ ∃ more, us = "(" :: word :: more := by
  rcases grouped_cases h with h | ⟨_, _, _, _, rfl, _⟩
  · exact .inl h
  · exact .inr ⟨_, rfl⟩

theorem unnamed {β : Type} {ps : List (β × Option Name)} (h : ps.any (·.2.isSome) = false) : ps = (ps.map (·.1)).map (·, none) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨b, nm⟩ := p
    obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.mp (show ((nm.isSome) || ps.any (·.2.isSome)) = false from h)
    cases nm with
    | some _ => cases h₁
    | none => exact congrArg _ (ih h₂)

theorem right_select : HandRight "select" := by
  intro I J source f
  have results {ns rest : List Node} {ps : List (ValType × Option Name)} (ok : OkAll ns) := values_iff (word := "result") (by decide) f.types (f.once .typeidx) ok (ps := ps) (rest := rest)
  have reader {ns : List Node} : byHand I "select" source ns = groups "result" (valtype I.scope) ns.length [] ns >>= fun p =>
      if p.1.any (·.2.isSome) then unexpected ns else pure (.SELECT (if (group? "result" ns).isSome then some (p.1.map (·.1)) else none), p.2) := rfl
  constructor
  · intro ns rest i ok h
    rw [reader] at h
    obtain ⟨⟨ps, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    split at h
    · exact absurd h reads_unexpected
    · next no =>
      cases reads_pure.mp h
      have no := unnamed (Bool.eq_false_iff.mpr no)
      obtain ⟨ms, rfl, g, stop⟩ := (results ok).mp h₁
      refine ⟨ms, rfl, hand_select.mpr ?_⟩
      cases ms with
      | nil =>
        rw [show group? "result" ([] ++ _) = none from stop]
        exact .inl ⟨rfl, rfl⟩
      | cons n ms =>
        rcases grouped_first g with ⟨e, _⟩ | ⟨more, e⟩
        · cases no_words e
        · rw [group_there ok (by decide) e]
          refine .inr ⟨by rw [e]; nofun, _, (result_grouped (f.once .typeidx)).mpr ?_, rfl⟩
          rw [← no]; exact g
  · intro ms rest i ok d stops
    rw [reader]
    rcases hand_select.mp d with ⟨e, rfl⟩ | ⟨ne, ts, g, rfl⟩
    · obtain rfl := no_words e
      refine reads_bind.mpr ⟨([], rest), (results ok).mpr ⟨[], rfl, .nil, stops.result⟩, ?_⟩
      rw [ite_eq_right nofun, show group? "result" ([] ++ rest) = none from stops.result]
      exact reads_pure.mpr rfl
    · have g := (result_grouped (f.once .typeidx)).mp g
      refine reads_bind.mpr ⟨(ts.map (·, none), rest), (results ok).mpr ⟨ms, rfl, g, stops.result⟩, ?_⟩
      rw [ite_eq_right (by simp)]
      cases ms with
      | nil => exact absurd rfl ne
      | cons n ms =>
        rcases grouped_first g with ⟨e, _⟩ | ⟨more, e⟩
        · cases no_words e
        · rw [group_there ok (by decide) e]
          exact reads_pure.mpr (by simp [Function.comp_def])

/-! ### `br_table` -/

theorem labels_step {fuel : Nat} {acc : List Idx} : labelList I (fuel + 1) acc ns = if isIndex ns then I.index .labelidx ns >>= fun p => labelList I fuel (p.1 :: acc) p.2 else pure (acc, ns) := rfl

theorem labels_sound (f : I.Fits J) {fuel : Nat} {acc ls : List Idx} (ok : OkAll ns) (enough : ns.length ≤ fuel) (h : Reads (labelList I fuel acc ns) (ls, rest)) : ∃ ts more, ns = ts.map .atom ++ rest ∧ ls = more.reverse ++ acc ∧ more.length = ts.length ∧ (∀ l (t : Token), (l, t) ∈ List.zip more ts → Indexed J .labelidx [t.text] l) ∧ isIndex rest = false := by
  induction fuel generalizing ns acc with
  | zero =>
    obtain rfl : ns = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp enough)
    cases reads_pure.mp h
    exact ⟨[], [], rfl, rfl, rfl, nofun, rfl⟩
  | succ fuel ih =>
    rw [labels_step] at h
    split at h
    · obtain ⟨⟨l, rest₁⟩, h₁, h₂⟩ := reads_bind.mp h
      obtain ⟨t, rfl, d⟩ := (aroundIndex_iff f ok).mp h₁
      have h₂ : Reads (labelList I fuel (l :: acc) rest₁) (ls, rest) := h₂
      obtain ⟨ts, more, rfl, rfl, same, each, stop⟩ := ih ok.2 (Nat.le_of_succ_le_succ enough) h₂
      refine ⟨t :: ts, l :: more, rfl, by simp, by simp [same], ?_, stop⟩
      intro l' t' hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact d
      · exact each l' t' hm
    · next no => cases reads_pure.mp h; exact ⟨[], [], rfl, rfl, rfl, nofun, Bool.eq_false_iff.mpr no⟩

theorem labels_complete (f : I.Fits J) {fuel : Nat} {acc more : List Idx} {ts : List Token} (ok : OkAll (ts.map .atom ++ rest)) (enough : ts.length < fuel) (same : more.length = ts.length) (each : ∀ l (t : Token), (l, t) ∈ List.zip more ts → Indexed J .labelidx [t.text] l) (stop : isIndex rest = false) :
    Reads (labelList I fuel acc (ts.map .atom ++ rest)) (more.reverse ++ acc, rest) := by
  induction ts generalizing fuel acc more with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp same
    cases fuel with
    | zero => cases enough
    | succ fuel => rw [labels_step]; rw [ite_eq_right (by rw [show List.map Node.atom [] ++ rest = rest from rfl, stop]; decide)]; exact reads_pure.mpr rfl
  | cons t ts ih =>
    cases more with
    | nil => cases same
    | cons l more =>
      cases fuel with
      | zero => cases enough
      | succ fuel =>
        have d := each l t (List.mem_cons_self ..)
        have ok : OkAll (.atom t :: (ts.map .atom ++ rest)) := ok
        show Reads (labelList I (fuel + 1) acc (.atom t :: (ts.map .atom ++ rest))) _
        rw [labels_step, ite_eq_left (index_first ok.1.1 (indexed_iff.mp d) _)]
        refine reads_bind.mpr ⟨(l, ts.map .atom ++ rest), (aroundIndex_iff f ok).mpr ⟨t, rfl, d⟩, ?_⟩
        have := ih (acc := l :: acc) ok.2 (Nat.lt_of_succ_lt_succ enough) (Nat.succ.inj same) (fun l' t' hm => each l' t' (List.mem_cons_of_mem _ hm))
        simpa using this

/-- Indices one behind the other are as many tokens. -/
theorem labels_tokens {uss : List (List String)} {ls : List LabelIdx} (ok : OkAll ms) (e : wordsOf ms = uss.flatten) (same : ls.length = uss.length) (each : ∀ l vs, (l, vs) ∈ List.zip ls uss → Indexed J .labelidx vs l) :
    ∃ ts : List Token, ms = ts.map .atom ∧ ls.length = ts.length ∧ ∀ l (t : Token), (l, t) ∈ List.zip ls ts → Indexed J .labelidx [t.text] l := by
  induction uss generalizing ms ls with
  | nil => obtain rfl := List.length_eq_zero_iff.mp same; exact ⟨[], no_words e, rfl, nofun⟩
  | cons us uss ih =>
    cases ls with
    | nil => cases same
    | cons l ls =>
      have d := each l us (List.mem_cons_self ..)
      obtain ⟨w, rfl, h, _⟩ := d.word
      obtain ⟨t, ms', rfl, rfl, e'⟩ := words_cons ok h e
      obtain ⟨ts, rfl, same', each'⟩ := ih ok.2 e' (Nat.succ.inj same) (fun l' vs hm => each l' vs (List.mem_cons_of_mem _ hm))
      refine ⟨t :: ts, rfl, by simp [same'], ?_⟩
      intro l' t' hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact d
      · exact each' l' t' hm

theorem words_texts (ts : List Token) : wordsOf (ts.map .atom) = ts.map (·.text) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (t.text :: ·) ih

theorem words_tokens (ts : List Token) : wordsOf (ts.map .atom) = (ts.map fun t => [t.text]).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (t.text :: ·) ih

theorem right_br_table : HandRight "br_table" := by
  intro I J source f
  have reader {ns : List Node} : byHand I "br_table" source ns = labelList I (ns.length + 1) [] ns >>= fun p => match p.1 with | [] => unexpected ns | l :: ls => pure (.BR_TABLE ls.reverse l, p.2) := rfl
  constructor
  · intro ns rest i ok h
    rw [reader] at h
    obtain ⟨⟨ls, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨ts, more, rfl, rfl, same, each, _⟩ := labels_sound f ok (Nat.le_succ _) h₁
    cases hr : more.reverse with
    | nil => simp only [hr, List.nil_append] at h; exact absurd h reads_unexpected
    | cons l ls =>
      simp only [hr, List.append_nil] at h
      cases reads_pure.mp h
      obtain rfl : more = ls.reverse ++ [l] := by rw [← List.reverse_reverse more, hr]; simp
      -- The last token is the label for every other number.
      obtain ⟨t, ts', hts⟩ : ∃ t ts', ts.reverse = t :: ts' := by
        cases h : ts.reverse with
        | nil => rw [← List.length_reverse (as := ts), h] at same; simp at same
        | cons t ts' => exact ⟨t, ts', rfl⟩
      obtain rfl : ts = ts'.reverse ++ [t] := by rw [← List.reverse_reverse ts, hts]; simp
      have same' : ls.reverse.length = ts'.reverse.length := by simpa using same
      rw [List.zip_append same'] at each
      refine ⟨_, rfl, hand_br_table.mpr ⟨ts'.reverse.map fun t => [t.text], ls.reverse, [t.text], l, ?_, by simpa using same', ?_, ?_, rfl⟩⟩
      · rw [List.map_append, wordsOf_append, words_tokens]; rfl
      · intro l' vs hm
        rw [List.zip_map_right] at hm
        obtain ⟨⟨l'', t''⟩, hm', e⟩ := List.mem_map.mp hm
        cases e
        exact each l'' t'' (List.mem_append_left _ hm')
      · exact each l t (List.mem_append_right _ (List.mem_cons_self ..))
  · intro ms rest i ok d stops
    obtain ⟨uss, ls, us, l, e, same, each, g, rfl⟩ := hand_br_table.mp d
    have g : Indexed J .labelidx us l := g
    have all : ∀ l' vs, (l', vs) ∈ List.zip (ls ++ [l]) (uss ++ [us]) → Indexed J .labelidx vs l' := by
      intro l' vs hm
      rw [List.zip_append same] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact each l' vs hm
      · cases List.mem_singleton.mp hm; exact g
    obtain ⟨ts, rfl, same', each'⟩ := labels_tokens (okAll_append.mp ok).1 (uss := uss ++ [us]) (by rw [e]; simp) (by simp [same]) all
    rw [reader]
    refine reads_bind.mpr ⟨((ls ++ [l]).reverse ++ [], rest), ?_, ?_⟩
    · exact labels_complete f ok (by simp only [List.length_append, List.length_map]; omega) same' each' stops.index
    · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil, List.reverse_reverse]
      exact reads_pure.mpr rfl

/-! ### `call_indirect` -/

theorem unnamed_reads {s : Scope} {x : Idx} : Reads (typeuseUnnamed s ns) (x, rest) ↔ ∃ names, Reads (typeuse s ns) (x, names, rest) ∧ ∀ name ∈ names, name = none := by
  have e : typeuseUnnamed s ns = typeuse s ns >>= fun p => if p.2.1.any Option.isSome then unexpected ns else pure (p.1, p.2.2) := rfl
  rw [e, reads_bind]
  constructor
  · rintro ⟨⟨x', names, rest'⟩, h, h'⟩
    split at h'
    · exact absurd h' reads_unexpected
    · next no =>
      cases reads_pure.mp h'
      refine ⟨names, h, fun name hm => ?_⟩
      cases name with
      | none => rfl
      | some nm => exact absurd (List.any_eq_true.mpr ⟨some nm, hm, rfl⟩) no
  · rintro ⟨names, h, all⟩
    refine ⟨(x, names, rest), h, ?_⟩
    rw [ite_eq_right ?_]
    · exact reads_pure.mpr rfl
    · intro h
      obtain ⟨name, hm, hs⟩ := List.any_eq_true.mp h
      rw [all name hm] at hs; cases hs

/-- A type use doesn't begin with an index. -/
theorem use_no_index {u : TypeIdx × IdCtxt} (ok : OkAll (ms ++ rest)) (g : Spec.Ttypeuse_ J (wordsOf ms) u) (stop : isIndex rest = false) : isIndex (ms ++ rest) = false := by
  cases ms with
  | nil => exact stop
  | cons n ms =>
    cases n with
    | atom t =>
      rcases use_first g with h | h
      · cases h
      · exact absurd (Option.some.inj h) ok.1.2.1
    | list _ _ => rfl

theorem call_right {w : String} {v : Idx → Idx → Instr} (reader : ∀ {I source ns}, byHand I w source ns = I.orZero .tableidx ns >>= fun p => typeuseUnnamed I.scope p.2 >>= fun q => pure (v p.1 q.1, q.2))
    (grammar : ∀ {J us i}, ByHand J w us i ↔ ∃ us₁ us₂ x y names, us = us₁ ++ us₂ ∧ (Indexed J .tableidx us₁ x ∨ us₁ = [] ∧ x = 0) ∧ Spec.Ttypeuse_ J us₂ (y, withLocals names) ∧ (∀ name ∈ names, name = none) ∧ i = v x y) : HandRight w := by
  intro I J source f
  constructor
  · intro ns rest i ok h
    rw [reader] at h
    obtain ⟨⟨x, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨⟨y, rest₂⟩, h₂, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨names, h₂, all⟩ := unnamed_reads.mp h₂
    rcases orZero_sound f ok h₁ with ⟨t, rfl, d⟩ | ⟨rfl, rfl⟩
    · obtain ⟨ms, rfl, g, _⟩ := (typeuse_spec f.knows ok.2).mp h₂
      exact ⟨.atom t :: ms, rfl, grammar.mpr ⟨[t.text], wordsOf ms, x, y, names, rfl, .inl d, g, all, rfl⟩⟩
    · obtain ⟨ms, rfl, g, _⟩ := (typeuse_spec f.knows ok).mp h₂
      exact ⟨ms, rfl, grammar.mpr ⟨[], wordsOf ms, 0, y, names, rfl, .inr ⟨rfl, rfl⟩, g, all, rfl⟩⟩
  · intro ms rest i ok d stops
    obtain ⟨us₁, us₂, x, y, names, e, first, g, all, rfl⟩ := grammar.mp d
    clear d
    rw [reader]
    have use {ms : List Node} (ok : OkAll (ms ++ rest)) (g : Spec.Ttypeuse_ J (wordsOf ms) (y, withLocals names)) : Reads (typeuseUnnamed I.scope (ms ++ rest)) (y, rest) :=
      unnamed_reads.mpr ⟨names, (typeuse_spec f.knows ok).mpr ⟨ms, rfl, g, stops.param, stops.result, fun _ => stops.type⟩, all⟩
    rcases first with d | ⟨rfl, rfl⟩
    · obtain ⟨ms₁, ms₂, rfl, e₁, rfl⟩ := nodes_cut (okAll_append.mp ok).1 (by obtain ⟨_, rfl, h⟩ := d.word; exact balanced_word h) e
      rw [List.append_assoc] at ok ⊢
      obtain ⟨t, rfl, d, _⟩ := indexed_node ok e₁ d
      exact reads_bind.mpr ⟨_, orZero_some f ok d, reads_bind.mpr ⟨(y, rest), use (okAll_append.mp ok).2 g, reads_pure.mpr rfl⟩⟩
    · have e : wordsOf ms = us₂ := e
      subst e
      exact reads_bind.mpr ⟨_, orZero_none (use_no_index ok g stops.index), reads_bind.mpr ⟨(y, rest), use ok g, reads_pure.mpr rfl⟩⟩

theorem right_call : HandRight "call_indirect" := call_right (v := fun x y => .CALL_INDIRECT x (.IDX y)) rfl hand_call
theorem right_return_call : HandRight "return_call_indirect" := call_right (v := fun x y => .RETURN_CALL_INDIRECT x (.IDX y)) rfl hand_return_call

/-! ### Lanes -/

theorem natural_number {N : Nat} {s : List Char} {c : uN N} (g : Spec.TuN N s c) : isNumber s = true := by
  have h := uN_iff.mp g
  have no := nat_head h
  unfold isNumber
  rw [sign_none no]
  show ((nat? s).isSome || _) = true
  rw [h]; rfl

theorem natural_literal {N : Nat} {t : Token} {c : uN N} (ok : t.Ok) (g : Spec.TuN N t.text.toList c) (rest : List Node) : isLiteral (.atom t :: rest) = true := by
  have hk := number_kind ok (natural_number g)
  obtain ⟨text, kind, source⟩ := t
  obtain rfl : kind = .word := hk
  exact natural_number g

theorem lane_balanced {us : List String} {i : LaneIdx} (g : Spec.Tlaneidx us i) : Balanced us := by
  obtain ⟨g⟩ := g
  cases g with
  | nothing g => obtain ⟨g⟩ := g; obtain ⟨_, _, e, _⟩ := uN_head g; cases e
  | @token w _ _ g =>
    obtain ⟨g⟩ := g
    obtain ⟨d, cs, hw, hd⟩ := uN_head g
    have plain := digit_plain hd
    exact balanced_word ⟨by rintro rfl; cases hw; exact plain.2.2.1 rfl, by rintro rfl; cases hw; exact plain.2.2.2 rfl⟩

/-- Numbers one behind the other are as many tokens. -/
theorem lanes_tokens {α : Type} {G : List String → α → Prop} {H : List Char → α → Prop} (one : ∀ {ms : List Node} {us : List String} {c : α}, OkAll ms → wordsOf ms = us → G us c → ∃ t, ms = [.atom t] ∧ H t.text.toList c)
    (balanced : ∀ {us : List String} {c : α}, G us c → Balanced us) {uss : List (List String)} {cs : List α} (ok : OkAll ms) (e : wordsOf ms = uss.flatten) (same : cs.length = uss.length) (each : ∀ c us, (c, us) ∈ List.zip cs uss → G us c) :
    ∃ ts : List Token, ms = ts.map .atom ∧ cs.length = ts.length ∧ ∀ c (t : Token), (c, t) ∈ List.zip cs ts → H t.text.toList c := by
  induction uss generalizing ms cs with
  | nil => obtain rfl := List.length_eq_zero_iff.mp same; exact ⟨[], no_words e, rfl, nofun⟩
  | cons us uss ih =>
    cases cs with
    | nil => cases same
    | cons c cs =>
      have g := each c us (List.mem_cons_self ..)
      obtain ⟨m₀, m₁, rfl, e₀, e₁⟩ := nodes_cut ok (balanced g) e
      obtain ⟨t, rfl, h⟩ := one (okAll_append.mp ok).1 e₀ g
      obtain ⟨ts, rfl, same', each'⟩ := ih (okAll_append.mp ok).2 e₁ (Nat.succ.inj same) (fun c' vs hm => each c' vs (List.mem_cons_of_mem _ hm))
      refine ⟨t :: ts, rfl, by simp [same'], ?_⟩
      intro c' t' hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact h
      · exact each' c' t' hm

theorem shuffle_sound {n : Nat} {acc is : List LaneIdx} (ok : OkAll ns) (h : Reads (shuffleLanes n acc ns) (is, rest)) : ∃ ts more, ns = ts.map .atom ++ rest ∧ is = acc.reverse ++ more ∧ more.length = n ∧ ts.length = n ∧ ∀ i (t : Token), (i, t) ∈ List.zip more ts → Spec.TuN 8 t.text.toList i := by
  induction n generalizing ns acc with
  | zero => cases reads_pure.mp h; exact ⟨[], [], rfl, by simp, rfl, rfl, nofun⟩
  | succ n ih =>
    have e : shuffleLanes (n + 1) acc ns = if isLiteral ns then natural 8 ns >>= fun p => shuffleLanes n (p.1 :: acc) p.2 else fail .laneIndices ((ns.head?.map Node.source).getD []) := rfl
    rw [e] at h
    split at h
    · obtain ⟨⟨i, rest₁⟩, h₁, h₂⟩ := reads_bind.mp h
      obtain ⟨t, rfl, g⟩ := (natural_lane ok).mp h₁
      have h₂ : Reads (shuffleLanes n (i :: acc) rest₁) (is, rest) := h₂
      obtain ⟨ts, more, rfl, rfl, l, l', each⟩ := ih ok.2 h₂
      refine ⟨t :: ts, i :: more, rfl, by simp, by simp [l], by simp [l'], ?_⟩
      intro i' t' hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact g
      · exact each i' t' hm
    · exact absurd h reads_fail

theorem shuffle_complete {n : Nat} {acc more : List LaneIdx} {ts : List Token} (ok : OkAll (ts.map .atom ++ rest)) (l : more.length = n) (l' : ts.length = n) (each : ∀ i (t : Token), (i, t) ∈ List.zip more ts → Spec.TuN 8 t.text.toList i) :
    Reads (shuffleLanes n acc (ts.map .atom ++ rest)) (acc.reverse ++ more, rest) := by
  induction n generalizing acc more ts with
  | zero => obtain rfl := List.length_eq_zero_iff.mp l; obtain rfl := List.length_eq_zero_iff.mp l'; exact reads_pure.mpr (by simp)
  | succ n ih =>
    cases more with
    | nil => cases l
    | cons i more =>
      cases ts with
      | nil => cases l'
      | cons t ts =>
        have g := each i t (List.mem_cons_self ..)
        have ok : OkAll (.atom t :: (ts.map .atom ++ rest)) := ok
        have e : shuffleLanes (n + 1) acc (.atom t :: (ts.map .atom ++ rest)) = if isLiteral (.atom t :: (ts.map .atom ++ rest)) then natural 8 (.atom t :: (ts.map .atom ++ rest)) >>= fun p => shuffleLanes n (p.1 :: acc) p.2 else fail .laneIndices _ := rfl
        show Reads (shuffleLanes (n + 1) acc (.atom t :: (ts.map .atom ++ rest))) _
        rw [e, ite_eq_left (natural_literal ok.1.1 g _)]
        refine reads_bind.mpr ⟨(i, ts.map .atom ++ rest), (natural_lane ok).mpr ⟨t, rfl, g⟩, ?_⟩
        have := ih (acc := i :: acc) ok.2 (Nat.succ.inj l) (Nat.succ.inj l') (fun i' t' hm => each i' t' (List.mem_cons_of_mem _ hm))
        simpa using this

theorem right_shuffle : HandRight "i8x16.shuffle" := by
  intro I J source f
  have reader {ns : List Node} : byHand I "i8x16.shuffle" source ns = shuffleLanes 16 [] ns >>= fun p =>
      if isIndex p.2 then fail .laneIndices ((p.2.head?.map Node.source).getD [])
      else if h : Instr.VSHUFFLE_ok ⟨.X .I8 ⟨16, by decide⟩ (by decide), by decide⟩ p.1 then pure (.VSHUFFLE _ p.1 h, p.2) else fail .laneIndices source := rfl
  constructor
  · intro ns rest i ok h
    rw [reader] at h
    obtain ⟨⟨is, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    split at h
    · exact absurd h reads_fail
    · split at h
      · next good =>
        cases reads_pure.mp h
        obtain ⟨ts, more, rfl, rfl, l, l', each⟩ := shuffle_sound ok h₁
        refine ⟨_, rfl, hand_shuffle.mpr ⟨ts.map fun t => [t.text], _, good, words_tokens ts, l, by rw [List.length_map, l']; exact l, ?_, rfl⟩⟩
        intro i' us hm
        rw [List.zip_map_right] at hm
        obtain ⟨⟨i'', t''⟩, hm', e⟩ := List.mem_map.mp hm
        cases e
        exact lane_word (each i'' t'' hm')
      · exact absurd h reads_fail
  · intro ms rest i ok d stops
    obtain ⟨uss, is, good, e, l, same, each, rfl⟩ := hand_shuffle.mp d
    obtain ⟨ts, rfl, same', each'⟩ := lanes_tokens (G := fun us i => Spec.Tlaneidx us i) (H := fun s i => Spec.TuN 8 s i) (fun ok e g => by
      obtain ⟨t, rfl, _, h⟩ := lane_node (rest := []) (by simpa using ok) e g; exact ⟨t, rfl, h⟩) (fun g => lane_balanced g) (okAll_append.mp ok).1 e same each
    rw [reader]
    refine reads_bind.mpr ⟨(is, rest), by simpa using shuffle_complete (acc := []) ok l (by omega) each', ?_⟩
    rw [ite_eq_right (by rw [stops.index]; decide), dite_eq_left good]
    exact reads_pure.mpr rfl

/-! ### `v128.const` -/

theorem mem_zip_swap {α β : Type} {as : List α} {bs : List β} {a : α} {b : β} (h : (a, b) ∈ List.zip as bs) : (b, a) ∈ List.zip bs as := by
  induction as generalizing bs with
  | nil => cases h
  | cons a' as ih =>
    cases bs with
    | nil => cases h
    | cons b' bs =>
      rcases List.mem_cons.mp h with e | h
      · cases e; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

theorem literal_head (node : Node) (rest : List Node) : isLiteral (node :: rest) = isLiteral [node] := by
  cases node with
  | atom t => obtain ⟨text, kind, source⟩ := t; cases kind <;> rfl
  | list _ _ => rfl

theorem literals_stop : isLiteral (ns.dropWhile fun node => isLiteral [node]) = false := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih
    · next no => rw [literal_head]; exact Bool.eq_false_iff.mpr no

theorem lanes_eq {read : List Char → Option (Option (List Byte))} {n : Nat} : lanes read n ns = if (ns.takeWhile fun node => isLiteral [node]).length = n then
    (ns.takeWhile fun node => isLiteral [node]).mapM (fun node => literal read [node] >>= fun p => pure p.1) >>= fun all => pure (all, ns.drop n)
    else fail .laneLiterals ((ns.head?.map Node.source).getD []) := rfl

theorem one_literal {read : List Char → Option (Option (List Byte))} {node : Node} {b : List Byte} : Reads (literal read [node] >>= fun p => pure p.1) b ↔ ∃ t, node = .atom t ∧ t.kind = .word ∧ read t.text.toList = some (some b) := by
  constructor
  · intro h
    obtain ⟨⟨b', rest⟩, h₁, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨t, e, hk, found⟩ := literal_iff.mp h₁
    cases e; exact ⟨t, rfl, hk, found⟩
  · rintro ⟨t, rfl, hk, found⟩
    exact reads_bind.mpr ⟨(b, []), literal_iff.mpr ⟨t, rfl, hk, found⟩, reads_pure.mpr rfl⟩

/-- Exactly `n` numbers, and no further one. -/
theorem lanes_iff {read : List Char → Option (Option (List Byte))} (number : ∀ {s b}, read s = some (some b) → isNumber s = true) {n : Nat} {bs : List (List Byte)} :
    Reads (lanes read n ns) (bs, rest) ↔ ∃ ts : List Token, ns = ts.map .atom ++ rest ∧ ts.length = n ∧ bs.length = n ∧ (∀ (t : Token) b, (t, b) ∈ List.zip ts bs → t.kind = .word ∧ read t.text.toList = some (some b)) ∧ isLiteral rest = false := by
  rw [lanes_eq]
  constructor
  · intro h
    split at h
    · next many =>
      obtain ⟨all, h₁, h⟩ := reads_bind.mp h
      obtain ⟨rfl, rfl⟩ : all = bs ∧ ns.drop n = rest := by simpa using reads_pure.mp h
      obtain ⟨same, each⟩ := reads_mapM.mp h₁
      have tokens {there : List Node} {bs : List (List Byte)} (same : there.length = bs.length) (each : ∀ node b, (node, b) ∈ List.zip there bs → Reads (literal read [node] >>= fun p => pure p.1) b) :
          ∃ ts : List Token, there = ts.map .atom ∧ ∀ (t : Token) b, (t, b) ∈ List.zip ts bs → t.kind = .word ∧ read t.text.toList = some (some b) := by
        induction there generalizing bs with
        | nil => exact ⟨[], rfl, nofun⟩
        | cons node there ih =>
          cases bs with
          | nil => cases same
          | cons b bs =>
            obtain ⟨t, rfl, found⟩ := one_literal.mp (each node b (List.mem_cons_self ..))
            obtain ⟨ts, rfl, each'⟩ := ih (Nat.succ.inj same) (fun node b hm => each node b (List.mem_cons_of_mem _ hm))
            refine ⟨t :: ts, rfl, fun t' b' hm => ?_⟩
            rcases List.mem_cons.mp hm with e | hm
            · cases e; exact found
            · exact each' t' b' hm
      obtain ⟨ts, e, each⟩ := tokens same each
      have whole := List.takeWhile_append_dropWhile (p := fun node => isLiteral [node]) (l := ns)
      have behind : ns.drop n = ns.dropWhile fun node => isLiteral [node] := by
        have := congrArg (List.drop n) whole
        rw [← many, List.drop_left] at this; rw [← many]; exact this.symm
      refine ⟨ts, ?_, by rw [← many, e, List.length_map], by rw [← same, many], each, by rw [behind]; exact literals_stop⟩
      rw [behind, ← e]; exact whole.symm
    · exact absurd h reads_fail
  · rintro ⟨ts, rfl, l, l', each, stop⟩
    have taken : ((ts.map Node.atom ++ rest).takeWhile fun node => isLiteral [node]) = ts.map .atom := by
      rw [List.takeWhile_append_of_pos]
      · cases rest with
        | nil => simp
        | cons node rest =>
          rw [List.takeWhile_cons, ite_eq_right (by rw [← literal_head node rest, stop]; decide), List.append_nil]
      · intro node hm
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
        obtain ⟨hk, found⟩ := each ts[i] (bs[i]'(by omega)) (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩)
        generalize ts[i] = t at hk found
        obtain ⟨text, kind, source⟩ := t
        obtain rfl : kind = .word := hk
        exact number found
    rw [taken, ite_eq_left (by rw [List.length_map]; exact l)]
    refine reads_bind.mpr ⟨bs, reads_mapM.mpr ⟨by rw [List.length_map]; omega, fun node b hm => ?_⟩, reads_pure.mpr ?_⟩
    · rw [List.zip_map_left] at hm
      obtain ⟨⟨t, b'⟩, hm', e⟩ := List.mem_map.mp hm
      cases e
      exact one_literal.mpr ⟨t, rfl, each t _ hm'⟩
    · rw [List.drop_append_of_le_length (by rw [List.length_map]; omega), List.drop_of_length_le (by rw [List.length_map]; omega)]; rfl

theorem mapM_cons_some {α β : Type} {f : α → Option β} {x : α} {xs : List α} {ys : List β} : (x :: xs).mapM f = some ys ↔ ∃ y ys', f x = some y ∧ xs.mapM f = some ys' ∧ ys = y :: ys' := by
  rw [List.mapM_cons]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨y, h, ys', h', e⟩ => ⟨y, ys', h, h', e.symm⟩, fun ⟨y, ys', h, h', e⟩ => ⟨y, h, ys', h', e.symm⟩⟩

/-- Lanes of a grammar with their bytes are words that the reader reads. -/
theorem lanes_words {α : Type} {G : List Char → α → Prop} {bytes : α → Option (List Byte)} {read : List Char → Option (Option (List Byte))} (is : ∀ {s b}, read s = some (some b) ↔ ∃ c, G s c ∧ bytes c = some b) (number : ∀ {s c}, G s c → isNumber s = true)
    {n : Nat} {us : List String} {bytess : List (List Byte)} :
    (∃ cs : List α, cs.length = n ∧ Lanes G us cs ∧ cs.mapM bytes = some bytess) ↔ us.length = n ∧ bytess.length = n ∧ ∀ (w : String) (b : List Byte), (w, b) ∈ List.zip us bytess → read w.toList = some (some b) := by
  have word {vs : List String} {c : α} (g : Lexeme G vs c) : ∃ w, vs = [w] ∧ G w.toList c := by
    cases g with
    | nothing g => obtain ⟨_, _, e, _⟩ := number_first_sign (number g); cases e
    | token _ g => exact ⟨_, rfl, g⟩
  constructor
  · rintro ⟨cs, l, ⟨uss, rfl, same, each⟩, h⟩
    subst l
    induction cs generalizing uss bytess with
    | nil =>
      obtain rfl := List.length_eq_zero_iff.mp same.symm
      cases h; exact ⟨rfl, rfl, fun _ _ hm => by cases hm⟩
    | cons c cs ih =>
      cases uss with
      | nil => cases same
      | cons vs uss =>
        obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some.mp h
        obtain ⟨w, rfl, g⟩ := word (each c vs (List.mem_cons_self ..))
        obtain ⟨l, l', each'⟩ := ih (bytess := bs) (uss := uss) (same := Nat.succ.inj same) (each := fun c vs hm => each c vs (List.mem_cons_of_mem _ hm)) (h := hbs)
        refine ⟨by simpa using l, by simpa using l', fun w' b' hm => ?_⟩
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact is.mpr ⟨c, g, hb⟩
        · exact each' w' b' hm
  · rintro ⟨l, l', each⟩
    subst l
    induction us generalizing bytess with
    | nil => obtain rfl := List.length_eq_zero_iff.mp l'; exact ⟨[], rfl, ⟨[], rfl, rfl, nofun⟩, rfl⟩
    | cons w us ih =>
      cases bytess with
      | nil => cases l'
      | cons b bytess =>
        obtain ⟨c, g, hb⟩ := is.mp (each w b (List.mem_cons_self ..))
        obtain ⟨cs, l, ⟨uss, e, same, each'⟩, h⟩ := ih (bytess := bytess) (l' := Nat.succ.inj l') (each := fun w b hm => each w b (List.mem_cons_of_mem _ hm))
        have some_ : w ≠ "" := by rintro rfl; obtain ⟨_, _, e, _⟩ := number_first_sign (number g); cases e
        refine ⟨c :: cs, by simp [l], ⟨[w] :: uss, by rw [e]; rfl, by simp [same], fun c' vs hm => ?_⟩, mapM_cons_some.mpr ⟨b, bytess, hb, h, rfl⟩⟩
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact .token some_ g
        · exact each' c' vs hm

theorem bytes_of {α : Type} {o : Option (Option α)} {f : α → Option (List Byte)} {b : List Byte} : o.map (·.bind f) = some (some b) ↔ ∃ c, o = some (some c) ∧ f c = some b := by
  cases o with
  | none => exact ⟨nofun, fun ⟨_, h, _⟩ => by cases h⟩
  | some o => cases o with
    | none => exact ⟨nofun, fun ⟨_, h, _⟩ => by cases h⟩
    | some c => exact ⟨fun h => ⟨c, rfl, Option.some.inj h⟩, fun ⟨_, h, h'⟩ => by cases h; exact congrArg some h'⟩

theorem integer_bytes {N : Nat} {G : List Char → iN N → Prop} (is : ∀ {s c}, integer? N s = some (some c) ↔ G s c) {s : List Char} {b : List Byte} : integerBytes? N s = some (some b) ↔ ∃ c, G s c ∧ Spec.ibytes_ N c = some b := by
  simp only [← is]; exact bytes_of
theorem float_bytes {N : Nat} {G : List Char → fN N → Prop} (is : ∀ {s c}, float? N s = some (some c) ↔ G s c) {s : List Char} {b : List Byte} : floatBytes? N s = some (some b) ↔ ∃ c, G s c ∧ Spec.fbytes_ N c = some b := by
  simp only [← is]; exact bytes_of

theorem number_8 {s : List Char} {c : U8} : integer? 8 s = some (some c) ↔ Spec.Ti8 s c := (integer_iff (by decide)).trans ⟨.mk, fun ⟨g⟩ => g⟩
theorem number_16 {s : List Char} {c : U16} : integer? 16 s = some (some c) ↔ Spec.Ti16 s c := (integer_iff (by decide)).trans ⟨.mk, fun ⟨g⟩ => g⟩

theorem lanes_i8 {n : Nat} {us : List String} {bytess : List (List Byte)} : (∃ cs : List U8, cs.length = n ∧ Lanes Spec.Ti8 us cs ∧ (cs.mapM fun c => Spec.ibytes_ 8 c) = some bytess) ↔
    us.length = n ∧ bytess.length = n ∧ ∀ (w : String) b, (w, b) ∈ List.zip us bytess → integerBytes? 8 w.toList = some (some b) := lanes_words (integer_bytes number_8) fun g => integer_number (number_8.mpr g)
theorem lanes_i16 {n : Nat} {us : List String} {bytess : List (List Byte)} : (∃ cs : List U16, cs.length = n ∧ Lanes Spec.Ti16 us cs ∧ (cs.mapM fun c => Spec.ibytes_ 16 c) = some bytess) ↔
    us.length = n ∧ bytess.length = n ∧ ∀ (w : String) b, (w, b) ∈ List.zip us bytess → integerBytes? 16 w.toList = some (some b) := lanes_words (integer_bytes number_16) fun g => integer_number (number_16.mpr g)
theorem lanes_i32 {n : Nat} {us : List String} {bytess : List (List Byte)} : (∃ cs : List U32, cs.length = n ∧ Lanes Spec.Ti32 us cs ∧ (cs.mapM fun c => Spec.ibytes_ 32 c) = some bytess) ↔
    us.length = n ∧ bytess.length = n ∧ ∀ (w : String) b, (w, b) ∈ List.zip us bytess → integerBytes? 32 w.toList = some (some b) := lanes_words (integer_bytes number_32) fun g => integer_number (number_32.mpr g)
theorem lanes_i64 {n : Nat} {us : List String} {bytess : List (List Byte)} : (∃ cs : List U64, cs.length = n ∧ Lanes Spec.Ti64 us cs ∧ (cs.mapM fun c => Spec.ibytes_ 64 c) = some bytess) ↔
    us.length = n ∧ bytess.length = n ∧ ∀ (w : String) b, (w, b) ∈ List.zip us bytess → integerBytes? 64 w.toList = some (some b) := lanes_words (integer_bytes number_64) fun g => integer_number (number_64.mpr g)
theorem lanes_f32 {n : Nat} {us : List String} {bytess : List (List Byte)} : (∃ cs : List F32, cs.length = n ∧ Lanes Spec.Tf32 us cs ∧ (cs.mapM fun c => Spec.fbytes_ 32 c) = some bytess) ↔
    us.length = n ∧ bytess.length = n ∧ ∀ (w : String) b, (w, b) ∈ List.zip us bytess → floatBytes? 32 w.toList = some (some b) := lanes_words (float_bytes float_32) fun g => float_number (float_32.mpr g)
theorem lanes_f64 {n : Nat} {us : List String} {bytess : List (List Byte)} : (∃ cs : List F64, cs.length = n ∧ Lanes Spec.Tf64 us cs ∧ (cs.mapM fun c => Spec.fbytes_ 64 c) = some bytess) ↔
    us.length = n ∧ bytess.length = n ∧ ∀ (w : String) b, (w, b) ∈ List.zip us bytess → floatBytes? 64 w.toList = some (some b) := lanes_words (float_bytes float_64) fun g => float_number (float_64.mpr g)

/-- `ByHand` has one constructor for each shape: here they are one, with what reads a lane. -/
theorem hand_vector {us : List String} {i : Instr} : ByHand J "v128.const" us i ↔ ∃ shape n read, lanesOf? shape = some (n, read) ∧
    ∃ ts : List String, us = shape :: ts ∧ ∃ bytess : List (List Byte), (ts.length = n ∧ bytess.length = n ∧ ∀ (w : String) b, (w, b) ∈ List.zip ts bytess → read w.toList = some (some b)) ∧ ∃ c, Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some c ∧ i = .VCONST .V128 c := by
  constructor
  · intro d
    generalize ew : "v128.const" = word at d
    cases d with
    | i8x16 many all b is => exact ⟨"i8x16", _, _, rfl, _, rfl, _, lanes_i8.mp ⟨_, many, all, b⟩, _, is, rfl⟩
    | i16x8 many all b is => exact ⟨"i16x8", _, _, rfl, _, rfl, _, lanes_i16.mp ⟨_, many, all, b⟩, _, is, rfl⟩
    | i32x4 many all b is => exact ⟨"i32x4", _, _, rfl, _, rfl, _, lanes_i32.mp ⟨_, many, all, b⟩, _, is, rfl⟩
    | i64x2 many all b is => exact ⟨"i64x2", _, _, rfl, _, rfl, _, lanes_i64.mp ⟨_, many, all, b⟩, _, is, rfl⟩
    | f32x4 many all b is => exact ⟨"f32x4", _, _, rfl, _, rfl, _, lanes_f32.mp ⟨_, many, all, b⟩, _, is, rfl⟩
    | f64x2 many all b is => exact ⟨"f64x2", _, _, rfl, _, rfl, _, lanes_f64.mp ⟨_, many, all, b⟩, _, is, rfl⟩
    | _ => exact absurd ew (by decide)
  · rintro ⟨shape, n, read, h, ts, rfl, bytess, all, c, is, rfl⟩
    unfold lanesOf? at h
    split at h <;> cases h
    · obtain ⟨_, many, all, b⟩ := lanes_i8.mpr all; exact .i8x16 many all b is
    · obtain ⟨_, many, all, b⟩ := lanes_i16.mpr all; exact .i16x8 many all b is
    · obtain ⟨_, many, all, b⟩ := lanes_i32.mpr all; exact .i32x4 many all b is
    · obtain ⟨_, many, all, b⟩ := lanes_i64.mpr all; exact .i64x2 many all b is
    · obtain ⟨_, many, all, b⟩ := lanes_f32.mpr all; exact .f32x4 many all b is
    · obtain ⟨_, many, all, b⟩ := lanes_f64.mpr all; exact .f64x2 many all b is

theorem right_vector : HandRight "v128.const" := by
  intro I J source f
  have reader {t : Token} {ns : List Node} (hk : t.kind = .word) {n : Nat} {read : List Char → Option (Option (List Byte))} (h : lanesOf? t.text = some (n, read)) : byHand I "v128.const" source (.atom t :: ns) = lanes read n ns >>= fun p =>
      match vectorOf (Spec.concat_ p.1) with | some c => pure (.VCONST .V128 c, p.2) | none => unexpected ns := by
    obtain ⟨text, kind, src⟩ := t
    obtain rfl : kind = .word := hk
    have h : lanesOf? text = some (n, read) := h
    have : byHand I "v128.const" source (.atom ⟨text, .word, src⟩ :: ns) = vector (.atom ⟨text, .word, src⟩ :: ns) := rfl
    rw [this]; unfold vector; simp only [h]; rfl
  have number {shape : String} {n : Nat} {read : List Char → Option (Option (List Byte))} (h : lanesOf? shape = some (n, read)) {s : List Char} {b : List Byte} (hs : read s = some (some b)) : isNumber s = true := by
    unfold lanesOf? at h
    split at h <;> cases h
    · obtain ⟨_, g, _⟩ := (integer_bytes number_8).mp hs; exact integer_number (number_8.mpr g)
    · obtain ⟨_, g, _⟩ := (integer_bytes number_16).mp hs; exact integer_number (number_16.mpr g)
    · obtain ⟨_, g, _⟩ := (integer_bytes number_32).mp hs; exact integer_number (number_32.mpr g)
    · obtain ⟨_, g, _⟩ := (integer_bytes number_64).mp hs; exact integer_number (number_64.mpr g)
    · obtain ⟨_, g, _⟩ := (float_bytes float_32).mp hs; exact float_number (float_32.mpr g)
    · obtain ⟨_, g, _⟩ := (float_bytes float_64).mp hs; exact float_number (float_64.mpr g)
  constructor
  · intro ns rest i ok h
    have none_ (h' : Reads (unexpected ns : P (Instr × List Node)) (i, rest)) : False := reads_unexpected h'
    obtain ⟨t, more, rfl, hk, n, read, hs⟩ : ∃ t more, ns = .atom t :: more ∧ t.kind = .word ∧ ∃ n read, lanesOf? t.text = some (n, read) := by
      have h : Reads (vector ns) (i, rest) := h
      unfold vector at h
      split at h
      · next text src more =>
        split at h
        · next n read hs => exact ⟨_, _, rfl, rfl, n, read, hs⟩
        · exact absurd h reads_unexpected
      · exact absurd h reads_unexpected
    rw [reader hk hs] at h
    obtain ⟨⟨bytess, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    obtain ⟨ts, rfl, l, l', each, _⟩ := (lanes_iff (number hs)).mp h₁
    split at h
    · next c is =>
      cases reads_pure.mp h
      refine ⟨.atom t :: ts.map .atom, rfl, hand_vector.mpr ⟨t.text, n, read, hs, ts.map (·.text), ?_, bytess, ⟨by rw [List.length_map]; exact l, l', ?_⟩, c, is, rfl⟩⟩
      · exact congrArg (t.text :: ·) (words_texts ts)
      · intro w b hm
        rw [List.zip_map_left] at hm
        obtain ⟨⟨t', b'⟩, hm', e⟩ := List.mem_map.mp hm
        cases e
        exact (each t' _ hm').2
    · exact absurd h reads_unexpected
  · intro ms rest i ok d stops
    obtain ⟨shape, n, read, hs, ts, e, bytess, ⟨l, l', each⟩, c, is, rfl⟩ := hand_vector.mp d
    have plain : shape ≠ "(" := by rintro rfl; unfold lanesOf? at hs; simp at hs
    obtain ⟨t, ms', rfl, rfl, e'⟩ := words_cons (okAll_append.mp ok).1 plain e
    have hk : t.kind = .word := by
      unfold lanesOf? at hs
      split at hs <;> first | (cases hs; done) | skip
      all_goals (next e => exact word_kind ok.1.1 (by rw [e]; rfl) (by decide) (by decide) (by decide) (by decide))
    -- The words behind the shape are numbers, each one token.
    have tokens {ms : List Node} {ts : List String} {bs : List (List Byte)} (ok : OkAll ms) (e : wordsOf ms = ts) (same : ts.length = bs.length) (each : ∀ (w : String) b, (w, b) ∈ List.zip ts bs → read w.toList = some (some b)) :
        ∃ us : List Token, ms = us.map .atom ∧ us.length = ts.length ∧ ∀ (t : Token) b, (t, b) ∈ List.zip us bs → t.kind = .word ∧ read t.text.toList = some (some b) := by
      induction ts generalizing ms bs with
      | nil => exact ⟨[], no_words e, rfl, nofun⟩
      | cons w ts ih =>
        cases bs with
        | nil => cases same
        | cons b bs =>
          have found := each w b (List.mem_cons_self ..)
          have isNum := number hs found
          obtain ⟨c', cs, hw, plain⟩ := number_first_sign isNum
          obtain ⟨u, ms₁, rfl, rfl, e₁⟩ := words_cons ok (by rintro rfl; cases hw; exact plain.2.2.1 rfl) e
          obtain ⟨us, rfl, len, each'⟩ := ih ok.2 e₁ (Nat.succ.inj same) (fun w b hm => each w b (List.mem_cons_of_mem _ hm))
          refine ⟨u :: us, rfl, by simp [len], fun t' b' hm => ?_⟩
          rcases List.mem_cons.mp hm with e | hm
          · cases e; exact ⟨number_kind ok.1.1 isNum, found⟩
          · exact each' t' b' hm
    obtain ⟨us, rfl, len, each'⟩ := tokens (okAll_append.mp ok).1.2 e' (by omega) each
    show Reads (byHand I _ source (.atom t :: (us.map .atom ++ rest))) _
    rw [reader hk hs]
    refine reads_bind.mpr ⟨(bytess, rest), (lanes_iff (number hs)).mpr ⟨us, rfl, by omega, l', each', stops.literal⟩, ?_⟩
    simp only [show vectorOf (Spec.concat_ bytess) = some c from is]; exact reads_pure.mpr rfl

/-! ## All of them -/

/-- The reader of plain instructions is right for each of the 16 keywords without a row. -/
theorem hand_right {w : String} (h : w ∈ keywordsByHand) : HandRight w := by
  simp only [keywordsByHand, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact right_select | exact right_br_table | exact right_br_on_cast | exact right_br_on_cast_fail | exact right_call | exact right_return_call | exact right_null | exact right_test | exact right_cast | exact right_new_fixed
    | exact right_i32 | exact right_i64 | exact right_f32 | exact right_f64 | exact right_vector | exact right_shuffle

def Row.aligned : Row → Bool
  | .memory k _ | .memoryLane k _ => 2 ^ k.log2 == k && decide (k.log2 < 2 ^ 32)
  | _ => true

theorem Row.aligned_iff {row : Row} (h : row.aligned = true) : row.Aligned := by
  cases row <;> first | trivial | (simp only [Row.aligned, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; exact h)

/-- Every row's access has a power of two for its alignment. -/
theorem rows_aligned : ∀ p ∈ plainRows, p.2.Aligned := by
  have all : ∀ rows, rows = plainRows → (rows.all fun p => p.2.aligned) = true := by rintro _ rfl; decide +kernel
  generalize e : plainRows = rows
  have := all rows e.symm
  clear all e
  intro p hp
  exact Row.aligned_iff (List.all_eq_true.mp this p hp)

/-- What the reader looks up is a row of the list, or there is none. -/
theorem row_mem {w : String} {row : Row} (h : rowOf[w]? = some row) : (w, row) ∈ plainRows := by
  cases hc : (plainRows.map Prod.fst).contains w with
  | false =>
    have : rowOf[w]? = none := Std.HashMap.getElem?_ofList_of_contains_eq_false hc
    rw [h] at this; cases this
  | true =>
    obtain ⟨⟨w', row'⟩, hm, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    have := row_of hm
    rw [h] at this; cases this; exact hm

/-- spec 016 FR2: a plain instruction that the reader reads is one of the grammar. -/
theorem plain_sound (f : I.Fits J) {w : String} {source : List Char} (ok : OkAll ns) {v : Instr} (h : Reads (plain I w source ns) (v, rest)) : ∃ ms, ns = ms ++ rest ∧ Found J (w :: wordsOf ms) v := by
  unfold plain at h
  split at h
  · next row found =>
    obtain ⟨ms, e, d⟩ := byRow_sound f ok (rows_aligned _ (row_mem found)) h
    exact ⟨ms, e, .row found d⟩
  · next none_ =>
    by_cases hw : w ∈ keywordsByHand
    · obtain ⟨ms, e, d⟩ := (hand_right hw f).1 ok h
      exact ⟨ms, e, .hand d⟩
    · refine absurd h ?_
      unfold byHand
      split <;> first | exact absurd (by decide) hw | exact reads_fail

/-- spec 016 FR2: and every plain instruction of the grammar is read, where no further operand follows. -/
theorem plain_complete (f : I.Fits J) {w : String} {source : List Char} (ok : OkAll (ms ++ rest)) {v : Instr} (d : Found J (w :: wordsOf ms) v) (stops : Stops rest) : Reads (plain I w source (ms ++ rest)) (v, rest) := by
  unfold plain
  cases h : rowOf[w]? with
  | some row => exact byRow_complete f ok (d.of_row h) stops
  | none =>
    generalize e : w :: wordsOf ms = us at d
    cases d with
    | row r _ => cases e; rw [h] at r; cases r
    | hand d => cases e; exact (hand_right d.keyword f).2 ok d stops

/-! ## The grammar -/

theorem flat {α : Type} {G : List Char → α → Prop} {us : List String} {cs : List α} (h : Lanes G us cs) : ∃ uss, us = uss.flatten ∧ cs.length = uss.length ∧ ∀ c vs, (c, vs) ∈ List.zip cs uss → Lexeme G vs c := h

/-- What is read by hand, the grammar has. -/
theorem hand_plain {w : String} {us : List String} {v : Instr} (h : ByHand J w us v) : Spec.Tplaininstr_ J (w :: us) v := by
  have call {x : TableIdx} {y : TypeIdx} {names : List (Option Name)} {us vs : List String} {w : String} {v : Idx → Instr} (first : Spec.Ttableidx_ J us x ∨ us = [] ∧ x = 0) (g : Spec.Ttypeuse_ J vs (y, withLocals names))
      (long : ∀ {us x}, Spec.Ttableidx_ J us x → Spec.Tplaininstr_ J ([w] ++ us ++ vs) (v x)) (short : Spec.Ttypeuse_ J vs (y, withLocals names) → Spec.Tplaininstr_ J ([w, "0"] ++ vs) (v 0) → Spec.Tplaininstr_ J ([w] ++ vs) (v 0)) : Spec.Tplaininstr_ J (w :: (us ++ vs)) (v x) := by
    rcases first with h | ⟨rfl, rfl⟩
    · exact long h
    · exact short g (long (zero_read .tableidx))
  cases h with
  | select => exact .SELECT
  | selectTypes ne g => exact .SELECT_2 g (by intro h; generalize e : ["select"] ++ _ = us at h; cases h; exact ne (List.cons.inj e).2)
  | br_table same each g => exact .BR_TABLE same each g
  | br_on_cast g g' g'' => simpa using Spec.Tplaininstr_.BR_ON_CAST g g' g''
  | br_on_cast_fail g g' g'' => simpa using Spec.Tplaininstr_.BR_ON_CAST_FAIL g g' g''
  | call_indirect g g' no => exact call (v := fun x => .CALL_INDIRECT x _) g g' (fun h => .CALL_INDIRECT_IDX h g' rfl no) (fun g h => .abbrev_call_indirect g h)
  | return_call_indirect g g' no => exact call (v := fun x => .RETURN_CALL_INDIRECT x _) g g' (fun h => .RETURN_CALL_INDIRECT_IDX h g' rfl no) (fun g h => .abbrev_return_call_indirect g h)
  | null g => exact .REF_NULL g
  | test g => exact .REF_TEST g
  | cast g => exact .REF_CAST g
  | new_fixed g g' => exact .ARRAY_NEW_FIXED g g'
  | i32 g => exact .CONST_I32 g
  | i64 g => exact .CONST_I64 g
  | f32 g => exact .CONST_F32 g
  | f64 g => exact .CONST_F64 g
  | i8x16 many all b is => obtain ⟨uss, rfl, same, each⟩ := all; exact .VCONST_V128 many same each b is
  | i16x8 many all b is => obtain ⟨uss, rfl, same, each⟩ := all; exact .VCONST_V128_2 many same each b is
  | i32x4 many all b is => obtain ⟨uss, rfl, same, each⟩ := all; exact .VCONST_V128_3 many same each b is
  | i64x2 many all b is => obtain ⟨uss, rfl, same, each⟩ := all; exact .VCONST_V128_4 many same each b is
  | f32x4 many all b is => obtain ⟨uss, rfl, same, each⟩ := all; exact .VCONST_V128_5 many same each b is
  | f64x2 many all b is => obtain ⟨uss, rfl, same, each⟩ := all; exact .VCONST_V128_6 many same each b is
  | shuffle h many same each => exact .VSHUFFLE_X_I8_16 _ _ _ h many same each

/-- spec 016 FR2: the plain instructions of the grammar are what the rows and the 16 other keywords have, and no others. -/
theorem plain_words {us : List String} {v : Instr} : Spec.Tplaininstr_ J us v ↔ Found J us v := by
  constructor
  · exact plain_found
  · rintro (⟨r, d⟩ | d)
    · exact rows_sound _ (row_mem r) _ _ d
    · exact hand_plain d

/-- spec 016 FR2: a plain instruction is read exactly as the grammar has it, up to where no operand follows. -/
theorem plain_spec (f : I.Fits J) {w : String} {source : List Char} (ok : OkAll ns) (stops : Stops rest) {v : Instr} :
    Reads (plain I w source ns) (v, rest) ↔ ∃ ms, ns = ms ++ rest ∧ Spec.Tplaininstr_ J (w :: wordsOf ms) v := by
  simp only [plain_words]
  exact ⟨plain_sound f ok, by rintro ⟨ms, rfl, d⟩; exact plain_complete f ok d stops⟩

end Wasm.Text
