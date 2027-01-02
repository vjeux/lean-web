import Wasm.Text.Nesting

/-!
# Indices and types are read as the grammars have them

What a reader of nodes answers is what the grammar derives from their words (spec 016 FR2). A reader takes what stands first and leaves the rest, and a grammar says nothing of a rest, so each statement has both: the words that
were taken, and the nodes that are left.
-/

namespace Wasm.Text

variable {α : Type}

/-- That a reader answers with this, whatever types are there, and adds none. -/
def Reads (p : P α) (a : α) : Prop := ∀ s, p.run s = .ok a s

theorem reads_pure {a b : α} : Reads (pure a) b ↔ a = b := by
  constructor
  · intro h; have := h {}; exact (EStateM.Result.ok.inj this).1
  · rintro rfl s; rfl

theorem reads_fail {why : Malformed} {source : List Char} {a : α} : ¬Reads (fail why source) a := fun h => by cases h {}

theorem reads_unexpected {nodes : List Node} {a : α} : ¬Reads (unexpected nodes) a := by
  intro h
  unfold unexpected at h
  split at h <;> exact reads_fail h

/-- What a word is that begins with no dollar sign and no quotation mark, and is no bracket. -/
theorem word_kind {t : Token} (ok : t.Ok) {c : Char} {cs : List Char} (e : t.text.toList = c :: cs) (dollar : c ≠ '$') (quote : c ≠ '"') (open_ : c ≠ '(') (close : c ≠ ')') : t.kind = .word := by
  have chars {s : String} (h : t.text = s) : c :: cs = s.toList := by rw [← e, h]
  cases hk : t.kind with
  | word => rfl
  | opening => simp only [Token.Ok, hk] at ok; cases chars ok; exact absurd rfl open_
  | closing => simp only [Token.Ok, hk] at ok; cases chars ok; exact absurd rfl close
  | annotation => simp [Token.Ok, hk] at ok
  | string bs =>
    simp only [Token.Ok, hk] at ok
    obtain ⟨u, e', _⟩ := string_cut ok
    rw [e] at e'; cases e'; exact absurd rfl quote
  | id nm =>
    simp only [Token.Ok, hk] at ok
    obtain ⟨_, ⟨e', _⟩ | ⟨u, e', _⟩⟩ := id_iff.mp ok <;> rw [e] at e' <;> cases e' <;> exact absurd rfl dollar

/-- An identifier has one name, and no string is one. -/
theorem id_unique {t : List Char} {a b : Name} (ha : Spec.Tid t a) (hb : Spec.Tid t b) : a = b := by
  obtain ⟨_, ha⟩ := id_iff.mp ha
  obtain ⟨_, hb⟩ := id_iff.mp hb
  have no {cs : Name} (all : ∀ c ∈ cs, isIdchar c = true) {bs : List Byte} (g : Spec.Tstring cs bs) : False := by
    obtain ⟨u, rfl, _⟩ := string_cut g
    exact absurd (all '"' (by simp)) (by decide)
  rcases ha with ⟨rfl, all⟩ | ⟨u, rfl, g⟩ <;> rcases hb with ⟨e, all'⟩ | ⟨u', e, g'⟩
  · exact (List.cons.inj e).2
  · obtain rfl := (List.cons.inj e).2; exact (no all g').elim
  · obtain rfl := (List.cons.inj e).2; exact (no all' g).elim
  · obtain rfl := (List.cons.inj e).2
    have := (string_iff.mpr ⟨_, (List.append_nil _).symm, g⟩).symm.trans (string_iff.mpr ⟨_, (List.append_nil _).symm, g'⟩)
    have same : Spec.utf8 a = Spec.utf8 b := (Prod.mk.inj (Option.some.inj this)).1
    exact Option.some.inj ((nameOf_iff.mpr same).symm.trans (nameOf_iff.mpr rfl)).symm

/-- A token that is an identifier by the grammar is one by its kind. -/
theorem id_kind {t : Token} (ok : t.Ok) {nm : Name} (g : Spec.Tid t.text.toList nm) : t.kind = .id nm := by
  obtain ⟨_, first⟩ := id_iff.mp g
  have first : ∃ u, t.text.toList = '$' :: u := by rcases first with ⟨e, _⟩ | ⟨u, e, _⟩ <;> exact ⟨_, e⟩
  obtain ⟨u, e⟩ := first
  cases hk : t.kind with
  | word => simp only [Token.Ok, hk] at ok; exact absurd g (ok.2.2.1 nm)
  | opening => simp only [Token.Ok, hk] at ok; rw [ok] at e; cases e
  | closing => simp only [Token.Ok, hk] at ok; rw [ok] at e; cases e
  | annotation => simp [Token.Ok, hk] at ok
  | string bs => simp only [Token.Ok, hk] at ok; obtain ⟨u', e', _⟩ := string_cut ok; rw [e] at e'; cases e'
  | id nm' => simp only [Token.Ok, hk] at ok; rw [id_unique ok g]

theorem uN_head {N : Nat} {t : List Char} {c : uN N} (g : Spec.TuN N t c) : ∃ d cs, t = d :: cs ∧ (digit? d).isSome := by
  rcases nat_iff.mp (uN_iff.mp g) with h | ⟨cs, rfl, _⟩
  · obtain ⟨d, cs, n, rfl, hd⟩ := number_head (num_iff.mpr h); exact ⟨d, cs, rfl, by simp [hd]⟩
  · exact ⟨_, _, rfl, by decide⟩

theorem digit_plain {c : Char} (h : (digit? c).isSome) : c ≠ '$' ∧ c ≠ '"' ∧ c ≠ '(' ∧ c ≠ ')' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide

/-- spec 016 FR2: an unsigned number. -/
theorem natural_iff {N : Nat} {ns rest : List Node} (ok : OkAll ns) {c : uN N} : Reads (natural N ns) (c, rest) ↔ ∃ t, wordsOf ns = t.text :: wordsOf rest ∧ ns = .atom t :: rest ∧ Spec.TuN N t.text.toList c := by
  constructor
  · intro h
    unfold natural at h
    split at h
    · next text source more =>
      split at h
      · next n hn => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reads_pure.mp h); exact ⟨_, rfl, rfl, unsigned_iff.mp hn⟩
      · exact absurd h reads_fail
      · exact absurd h reads_fail
    · exact absurd h reads_unexpected
  · rintro ⟨t, _, rfl, g⟩
    obtain ⟨d, cs, e, digit⟩ := uN_head g
    have plain := digit_plain digit
    have hk := word_kind ok.1.1 e plain.1 plain.2.1 plain.2.2.1 plain.2.2.2
    obtain ⟨text, kind, source⟩ := t
    obtain rfl : kind = .word := hk
    have g : unsigned? N text.toList = some (some c) := unsigned_iff.mpr g
    show Reads (natural N (.atom ⟨text, .word, source⟩ :: rest)) (c, rest)
    simp only [natural, g]
    exact reads_pure.mpr rfl

/-- Names of which none is there twice: each stands at one place. -/
def Once (names : List (Option Name)) : Prop := ∀ (i j : Nat) (x : Name), names[i]? = some (some x) → names[j]? = some (some x) → i = j

theorem concatopt_cons (x : Option Name) (xs : List (Option Name)) : Spec.concatopt_ (x :: xs) = x.toList ++ Spec.concatopt_ xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    show x.toList ++ Spec.concat_ _ = x.toList ++ (y.toList ++ Spec.concat_ _)
    rw [Numbers.concat_eq, Numbers.concat_eq]; simp

theorem mem_concatopt {x : Name} {xs : List (Option Name)} : x ∈ Spec.concatopt_ xs ↔ some x ∈ xs := by
  induction xs with
  | nil => simp [Spec.concatopt_]
  | cons y xs ih => rw [concatopt_cons, List.mem_append, ih]; cases y <;> simp [eq_comm]

theorem disjoint_cons {X : Type} [DecidableEq X] {x : X} {xs : List X} : Spec.disjoint_ (x :: xs) = true ↔ x ∉ xs ∧ Spec.disjoint_ xs = true := by
  rw [Spec.disjoint_, decide_eq_true_eq]

theorem once_iff {names : List (Option Name)} : Spec.disjoint_ (Spec.concatopt_ names) = true ↔ Once names := by
  induction names with
  | nil => simp [Spec.concatopt_, Spec.disjoint_, Once]
  | cons y names ih =>
    have tail : Once (y :: names) → Once names := fun h i j x hi hj => by have := h (i + 1) (j + 1) x (by simpa using hi) (by simpa using hj); omega
    cases y with
    | none =>
      rw [concatopt_cons]
      show Spec.disjoint_ (Spec.concatopt_ names) = true ↔ _
      rw [ih]
      refine ⟨fun h i j x hi hj => ?_, tail⟩
      cases i with
      | zero => cases hi
      | succ i => cases j with | zero => cases hj | succ j => have := h i j x (by simpa using hi) (by simpa using hj); omega
    | some y =>
      rw [concatopt_cons]
      refine (disjoint_cons (x := y) (xs := Spec.concatopt_ names)).trans ?_
      rw [ih, mem_concatopt]
      constructor
      · rintro ⟨no, h⟩ i j x hi hj
        have absent {k : Nat} (hk : names[k]? = some (some x)) (e : y = x) : False := no (e ▸ List.mem_of_getElem? hk)
        cases i with
        | zero => cases j with
          | zero => rfl
          | succ j => cases hi; exact (absent (by simpa using hj) rfl).elim
        | succ i => cases j with
          | zero => cases hj; exact (absent (by simpa using hi) rfl).elim
          | succ j => have := h i j x (by simpa using hi) (by simpa using hj); omega
      · intro h
        refine ⟨fun m => ?_, tail h⟩
        obtain ⟨k, hk⟩ := List.getElem?_of_mem m
        have := h 0 (k + 1) y rfl (by simpa using hk)
        omega

theorem find_name {names : List (Option Name)} (once : Once names) {nm : Name} {i : Nat} : names.findIdx? (· == some nm) = some i ↔ names[i]? = some (some nm) := by
  rw [List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨h, e, _⟩; rw [List.getElem?_eq_getElem h]; simpa using e
  · intro h
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨hi, by simp [e], fun j hj => ?_⟩
    have lt : j < names.length := by omega
    intro e'
    have := once j i nm (by rw [List.getElem?_eq_getElem lt]; simpa using e') h
    omega

/-- spec 016 FR2: an index is read as its grammar has it: a number, or an identifier that stands among the names. -/
theorem index_iff {what : String} {names : List (Option Name)} {ns rest : List Node} (ok : OkAll ns) (once : Once names) {x : Idx} :
    Reads (index what names ns) (x, rest) ↔ ∃ t, ns = .atom t :: rest ∧ Spec.Tidx_ names [t.text] x := by
  have some_ {t : Token} {u : List Char} {c : Char} (e : t.text.toList = c :: u) : t.text ≠ "" := by intro e'; rw [e'] at e; cases e
  constructor
  · intro h
    unfold index at h
    split at h
    · next text nm source more =>
      split at h
      · next i hi =>
        by_cases small : i < 2 ^ 32
        case neg => rw [ite_eq_right small] at h; exact absurd h reads_fail
        rw [ite_eq_left small] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reads_pure.mp h)
        refine ⟨_, rfl, ?_⟩
        have g : Spec.Tid text.toList nm := ok.1.1
        have place := (find_name once).mp hi
        refine .id (.token ?_ g) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; exact place)
        rintro rfl
        obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> cases e
      · exact absurd h reads_fail
    · obtain ⟨t, _, rfl, g⟩ := (natural_iff ok).mp h
      obtain ⟨d, cs, e, _⟩ := uN_head g
      exact ⟨t, rfl, .u32 (.token (some_ e) (.mk g))⟩
  · rintro ⟨t, rfl, g⟩
    cases g with
    | u32 g =>
      cases g with
      | token _ g =>
        obtain ⟨g⟩ := g
        have h := (natural_iff (N := 32) ok).mpr ⟨t, rfl, rfl, g⟩
        obtain ⟨d, cs, e, digit⟩ := uN_head g
        have plain := digit_plain digit
        have hk := word_kind ok.1.1 e plain.1 plain.2.1 plain.2.2.1 plain.2.2.2
        obtain ⟨text, kind, source⟩ := t
        obtain rfl : kind = .word := hk
        exact h
    | id g place =>
      cases g with
      | token _ g =>
        have hk := id_kind ok.1.1 g
        obtain ⟨text, kind, source⟩ := t
        obtain rfl := hk
        have found := (find_name once).mpr place
        have small : x.toNat < 2 ^ 32 := x.isLt
        simp only [index, found]
        rw [ite_eq_left small]
        exact reads_pure.mpr (by simp)

/-! ## Readers that are put together -/

/-- An answer together with the types that are there. -/
def answered (s : Types) : Except Fault α → EStateM.Result Fault Types α
  | .ok a => .ok a s
  | .error e => .error e s

/-- That a reader answers the same whatever types are there, and leaves these as they are. That is so of each but those of type uses. -/
def Steady (p : P α) : Prop := ∃ r : Except Fault α, ∀ s, p.run s = answered s r

theorem steady_pure {a : α} : Steady (pure a) := ⟨.ok a, fun _ => rfl⟩
theorem steady_fail {why : Malformed} {source : List Char} : Steady (fail why source : P α) := ⟨.error ⟨why, source⟩, fun _ => rfl⟩
theorem steady_unexpected {nodes : List Node} : Steady (unexpected nodes : P α) := by unfold unexpected; split <;> exact steady_fail

theorem bind_ok {β : Type} {p : P α} {f : α → P β} {a : α} {s : Types} (h : p.run s = .ok a s) : (p >>= f).run s = (f a).run s := by
  show EStateM.bind p f s = _
  unfold EStateM.bind
  rw [show p s = _ from h]; rfl

theorem bind_error {β : Type} {p : P α} {f : α → P β} {e : Fault} {s : Types} (h : p.run s = .error e s) : (p >>= f).run s = .error e s := by
  show EStateM.bind p f s = _
  unfold EStateM.bind
  rw [show p s = _ from h]

theorem Steady.bind {β : Type} {p : P α} {f : α → P β} (hp : Steady p) (hf : ∀ a, Steady (f a)) : Steady (p >>= f) := by
  obtain ⟨r, hr⟩ := hp
  cases r with
  | error e => exact ⟨.error e, fun s => bind_error (hr s)⟩
  | ok a => obtain ⟨r', h'⟩ := hf a; exact ⟨r', fun s => (bind_ok (hr s)).trans (h' s)⟩

theorem reads_bind {β : Type} {p : P α} {f : α → P β} {b : β} (hp : Steady p) : Reads (p >>= f) b ↔ ∃ a, Reads p a ∧ Reads (f a) b := by
  obtain ⟨r, hr⟩ := hp
  constructor
  · intro h
    cases r with
    | error e => have := (bind_error (f := f) (hr {})).symm.trans (h {}); cases this
    | ok a => exact ⟨a, hr, fun s => (bind_ok (hr s)).symm.trans (h s)⟩
  · rintro ⟨a, ha, h⟩ s
    exact (bind_ok (ha s)).trans (h s)

theorem steady_natural {N : Nat} {ns : List Node} : Steady (natural N ns) := by
  unfold natural
  split
  · split
    · exact steady_pure
    · exact steady_fail
    · exact steady_fail
  · exact steady_unexpected

theorem steady_index {what : String} {names : List (Option Name)} {ns : List Node} : Steady (index what names ns) := by
  unfold index
  split
  · split
    · split
      · exact steady_pure
      · exact steady_fail
    · exact steady_fail
  · exact steady_natural

/-! ## Heap types and reference types -/

/-- A token that begins with a small letter is a word. -/
theorem letter_kind {t : Token} (ok : t.Ok) (h : (t.text.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : t.kind = .word := by
  cases e : t.text.toList with
  | nil => rw [e] at h; cases h
  | cons c cs =>
    rw [e] at h
    have h : ('a' ≤ c && c ≤ 'z') = true := h
    refine word_kind ok e ?_ ?_ ?_ ?_ <;> rintro rfl <;> revert h <;> decide

theorem absheaptype_iff {t : String} {ht : HeapType} : absheaptype? t = some ht ↔ Spec.Tabsheaptype [t] ht := by
  constructor
  · intro h
    unfold absheaptype? at h
    split at h <;> cases h <;> constructor
  · rintro ⟨⟩ <;> rfl

theorem absheaptype_letter {t : String} {ht : HeapType} (g : Spec.Tabsheaptype [t] ht) : (t.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true := by
  cases g <;> decide

/-- No index begins with a letter. -/
theorem index_no_letter {names : List (Option Name)} {t : String} {x : Idx} (g : Spec.Tidx_ names [t] x) : (t.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = false := by
  cases g with
  | u32 g =>
    cases g with
    | token _ g =>
      obtain ⟨g⟩ := g
      obtain ⟨d, cs, e, digit⟩ := uN_head g
      rw [e]
      show ('a' ≤ d && d ≤ 'z') = false
      cases low : ('a' ≤ d && d ≤ 'z') with
      | false => rfl
      | true =>
        have a : 97 ≤ d.toNat := by have := (Bool.and_eq_true_iff.mp low).1; rw [decide_eq_true_eq, Char.le_def] at this; exact this
        unfold digit? at digit
        split at digit
        · omega
        · cases digit
  | id g _ =>
    cases g with
    | token _ g => obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> rw [e] <;> rfl

/-- spec 016 FR2: heap types. -/
theorem heaptype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {ht : HeapType} :
    Reads (heaptype s ns) (ht, rest) ↔ ∃ t, ns = .atom t :: rest ∧ Spec.Theaptype_ I [t.text] ht := by
  have byIndex : Reads (do let (x, rest) ← index "type" s.types ns; pure (HeapType.IDX x, rest)) (ht, rest) ↔ ∃ t x, ns = .atom t :: rest ∧ ht = .IDX x ∧ Spec.Tidx_ I.TYPES [t.text] x := by
    rw [reads_bind steady_index]
    constructor
    · rintro ⟨⟨x, rest'⟩, hx, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reads_pure.mp h)
      obtain ⟨t, e, g⟩ := (index_iff ok (same ▸ once)).mp hx
      exact ⟨t, x, e, rfl, same ▸ g⟩
    · rintro ⟨t, x, e, rfl, g⟩
      exact ⟨(x, rest), (index_iff ok (same ▸ once)).mpr ⟨t, e, same ▸ g⟩, reads_pure.mpr rfl⟩
  have whole : Reads (do let (x, rest) ← index "type" s.types ns; pure (HeapType.IDX x, rest)) (ht, rest) → ∃ t, ns = .atom t :: rest ∧ Spec.Theaptype_ I [t.text] ht := by
    rw [byIndex]; rintro ⟨t, x, e, rfl, g⟩; exact ⟨t, e, .IDX (.mk g)⟩
  constructor
  · intro h
    unfold heaptype at h
    split at h
    · next text source more =>
      split at h
      · next ht' ha => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reads_pure.mp h); exact ⟨_, rfl, .absheaptype (absheaptype_iff.mp ha)⟩
      · exact whole h
    · exact whole h
  · rintro ⟨t, rfl, g⟩
    cases g with
    | absheaptype g =>
      have hk := letter_kind ok.1.1 (absheaptype_letter g)
      obtain ⟨text, kind, source⟩ := t
      obtain rfl : kind = .word := hk
      simp only [heaptype, absheaptype_iff.mpr g]
      exact reads_pure.mpr rfl
    | IDX g =>
      obtain ⟨g⟩ := g
      have h := byIndex.mpr ⟨t, _, rfl, rfl, g⟩
      unfold heaptype
      split
      · next e =>
        cases e
        split
        · next ha => have := absheaptype_letter (absheaptype_iff.mp ha); rw [index_no_letter g] at this; cases this
        · exact h
      · exact h

theorem reads_done {ns : List Node} {u : Unit} : Reads (done ns) u ↔ ns = [] := by
  constructor
  · intro h
    unfold done at h
    split at h
    · rfl
    · exact absurd h reads_unexpected
  · rintro rfl; exact reads_pure.mpr rfl

theorem steady_done {ns : List Node} : Steady (done ns) := by
  unfold done
  split
  · exact steady_pure
  · exact steady_unexpected

theorem steady_heaptype {s : Scope} {ns : List Node} : Steady (heaptype s ns) := by
  unfold heaptype
  split
  · split
    · exact steady_pure
    · exact steady_index.bind fun _ => steady_pure
  · exact steady_index.bind fun _ => steady_pure

/-- The words of a node in brackets that begin with a word: so its first node is that word. -/
theorem list_head {inside : List Node} {w : String} {more : List String} (ok : OkAll inside) (letter : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (e : wordsOf inside = w :: more) :
    ∃ src rest, inside = .atom ⟨w, .word, src⟩ :: rest ∧ wordsOf rest = more := by
  cases inside with
  | nil => cases e
  | cons n rest =>
    cases n with
    | atom t =>
      obtain ⟨rfl, e'⟩ : t.text = w ∧ wordsOf rest = more := by simpa [wordsOf, Node.words] using e
      have hk := letter_kind ok.1.1 letter
      obtain ⟨text, kind, src⟩ := t
      obtain rfl : kind = .word := hk
      exact ⟨src, rest, rfl, e'⟩
    | list source ns =>
      have : "(" = w := by have := congrArg List.head? e; simpa [wordsOf, Node.words] using this
      subst this; exact absurd letter (by decide)

/-- A phrase in brackets is one node, whose first word is that of the phrase. -/
theorem group_node {ms : List Node} (ok : OkAll ms) {w : String} {inner : List String} (letter : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (balanced : Balanced inner)
    (e : wordsOf ms = "(" :: w :: (inner ++ [")"])) : ∃ source src rest, ms = [.list source (.atom ⟨w, .word, src⟩ :: rest)] ∧ wordsOf rest = inner := by
  cases ms with
  | nil => cases e
  | cons n ms =>
    have whole : Balanced ("(" :: ((w :: inner) ++ [")"])) := by
      refine balanced_group ((balanced_word (t := w) ?_).append balanced)
      constructor <;> rintro rfl <;> exact absurd letter (by decide)
    cases n with
    | atom t => have : t.text = "(" := by have := congrArg List.head? e; simpa [wordsOf, Node.words] using this
                exact absurd this ok.1.2.1
    | list source ns =>
      have e : wordsOf ns ++ ([")"] ++ wordsOf ms) = (w :: inner) ++ [")"] := by simpa [wordsOf, Node.words] using e
      -- The brackets of the node are those of the phrase.
      have b := balanced_all ns ok.1
      have b' : Balanced (w :: inner) := (balanced_word (t := w) (by constructor <;> rintro rfl <;> exact absurd letter (by decide))).append balanced
      have same : wordsOf ns = w :: inner ∧ wordsOf ms = [] := by
        rcases List.append_eq_append_iff.mp e with ⟨c, e₁, e₂⟩ | ⟨c, e₁, e₂⟩
        · cases c with
          | nil => exact ⟨by simpa using e₁.symm, by simpa using e₂⟩
          | cons x c =>
            obtain rfl : x = ")" := (List.cons.inj e₂).1.symm
            have := b'.2 (wordsOf ns ++ [")"]) ⟨c, by rw [e₁]; simp⟩
            have := b.1
            simp at *; omega
        · cases c with
          | nil => exact ⟨by simpa using e₁, by simpa using e₂.symm⟩
          | cons x c =>
            obtain rfl : x = ")" := (List.cons.inj e₂).1.symm
            have := b.2 (w :: inner ++ [")"]) ⟨c, by rw [e₁]; simp⟩
            have := b'.1
            simp at *
            try omega
      obtain ⟨e₁, e₂⟩ := same
      have empty : ms = [] := by
        cases ms with
        | nil => rfl
        | cons m ms => cases m <;> simp [wordsOf, Node.words] at e₂
      subst empty
      obtain ⟨src, rest, rfl, e'⟩ := list_head ok.1 letter e₁
      exact ⟨source, src, rest, rfl, e'⟩

/-- A heap type is one token. -/
theorem heaptype_one {I : IdCtxt} {us : List String} {ht : HeapType} (g : Spec.Theaptype_ I us ht) : ∃ t, us = [t] := by
  cases g with
  | absheaptype g => cases g <;> exact ⟨_, rfl⟩
  | IDX g =>
    obtain ⟨g⟩ := g
    cases g with
    | u32 g => cases g with | token _ _ => exact ⟨_, rfl⟩ | nothing g => obtain ⟨g⟩ := g; obtain ⟨_, _, e, _⟩ := uN_head g; cases e
    | id g _ => cases g with | token _ _ => exact ⟨_, rfl⟩ | nothing g => obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> cases e

/-- The heap type that a word stands for is the only one: no word is an index, too. -/
theorem heaptype_word {I : IdCtxt} {t : String} {a b : HeapType} (word : Spec.Tabsheaptype [t] a) (g : Spec.Theaptype_ I [t] b) : b = a := by
  cases g with
  | absheaptype g => exact Option.some.inj ((absheaptype_iff.mpr g).symm.trans (absheaptype_iff.mpr word))
  | IDX g => obtain ⟨g⟩ := g; have := absheaptype_letter word; rw [index_no_letter g] at this; cases this

/-- A reference type in brackets: `(ref null? ht)`. -/
theorem reftype_long {I : IdCtxt} {more : List String} {rt : RefType} (g : Spec.Treftype_ I ("(" :: more) rt) :
    ∃ null? ht t, rt = .REF null? ht ∧ more = "ref" :: ((if null? = none then [] else ["null"]) ++ [t, ")"]) ∧ Spec.Theaptype_ I [t] ht := by
  generalize e : "(" :: more = us at g
  cases g with
  | mk same each g =>
    rename_i null? ht bs? bs
    obtain ⟨t, rfl⟩ := heaptype_one g
    refine ⟨null?, ht, t, rfl, ?_, g⟩
    cases null? with
    | none => cases bs? with
      | none => cases e; rfl
      | some => cases same
    | some n => cases bs? with
      | none => cases same
      | some b => cases each n b rfl; cases e; rfl
  | _ => simp at e

/-- spec 016 FR2: the short forms of reference types, by the type that each stands for. -/
theorem short_iff {I : IdCtxt} {t : String} {rt : RefType} : shortRef? t = some rt ↔ Spec.Treftype_ I [t] rt := by
  have long {t : String} {ht : HeapType} (g : Spec.Tabsheaptype [t] ht) {rt : RefType} (e : rt = .REF (some .NULL) ht) : Spec.Treftype_ I ["(", "ref", "null", t, ")"] rt := by
    subst e
    exact .mk (null? := some .NULL) (bs? := some ["null"]) (bs_1 := [t]) rfl (by rintro _ _ h; cases h; exact .mk) (.absheaptype g)
  have back {t : String} {ht : HeapType} (word : Spec.Tabsheaptype [t] ht) {rt : RefType} (g : Spec.Treftype_ I ["(", "ref", "null", t, ")"] rt) : rt = .REF (some .NULL) ht := by
    obtain ⟨null?, ht', t', rfl, e, g⟩ := reftype_long g
    cases null? with
    | none => simp at e
    | some n => cases n; obtain rfl : t = t' := by simpa using e
                rw [heaptype_word word g]
  constructor
  · intro h
    unfold shortRef? at h
    split at h <;> cases h
    · exact .abbrev_anyref (long .ANY rfl)
    · exact .abbrev_eqref (long .EQ rfl)
    · exact .abbrev_i31ref (long .I31 rfl)
    · exact .abbrev_structref (long .STRUCT rfl)
    · exact .abbrev_arrayref (long .ARRAY rfl)
    · exact .abbrev_nullref (long .NONE rfl)
    · exact .abbrev_funcref (long .FUNC rfl)
    · exact .abbrev_nullfuncref (long .NOFUNC rfl)
    · exact .abbrev_exnref (long .EXN rfl)
    · exact .abbrev_nullexnref (long .NOEXN rfl)
    · exact .abbrev_externref (long .EXTERN rfl)
    · exact .abbrev_nullexternref (long .NOEXTERN rfl)
  · intro g
    generalize e : [t] = us at g
    cases g with
    | mk _ _ _ => have := congrArg List.length e; simp at this
    | abbrev_anyref g => cases e; rw [back .ANY g]; rfl
    | abbrev_eqref g => cases e; rw [back .EQ g]; rfl
    | abbrev_i31ref g => cases e; rw [back .I31 g]; rfl
    | abbrev_structref g => cases e; rw [back .STRUCT g]; rfl
    | abbrev_arrayref g => cases e; rw [back .ARRAY g]; rfl
    | abbrev_nullref g => cases e; rw [back .NONE g]; rfl
    | abbrev_funcref g => cases e; rw [back .FUNC g]; rfl
    | abbrev_nullfuncref g => cases e; rw [back .NOFUNC g]; rfl
    | abbrev_exnref g => cases e; rw [back .EXN g]; rfl
    | abbrev_nullexnref g => cases e; rw [back .NOEXN g]; rfl
    | abbrev_externref g => cases e; rw [back .EXTERN g]; rfl
    | abbrev_nullexternref g => cases e; rw [back .NOEXTERN g]; rfl

theorem short_letter {I : IdCtxt} {t : String} {rt : RefType} (g : Spec.Treftype_ I [t] rt) : (t.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true := by
  have h := short_iff.mpr g
  unfold shortRef? at h
  split at h <;> first | (cases h; done) | decide

theorem balanced_one {I : IdCtxt} {t : String} {ht : HeapType} (g : Spec.Theaptype_ I [t] ht) : Balanced [t] := by
  have no (c : Char) (b : c = '(' ∨ c = ')') : t ≠ String.ofList [c] := by
    rintro rfl
    cases g with
    | absheaptype g => have := absheaptype_letter g; rcases b with rfl | rfl <;> exact absurd this (by decide)
    | IDX g =>
      obtain ⟨g⟩ := g
      cases g with
      | u32 g => cases g with | token _ g => obtain ⟨g⟩ := g; obtain ⟨d, _, e, h⟩ := uN_head g; simp at e; obtain ⟨rfl, _⟩ := e; rcases b with rfl | rfl <;> exact absurd h (by decide)
      | id g _ => cases g with | token _ g => obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp g <;> simp at e <;> obtain ⟨rfl, _⟩ := e <;> rcases b with h | h <;> cases h
  exact balanced_word ⟨no '(' (.inl rfl), no ')' (.inr rfl)⟩

/-- Whether `null` stands there, and what is behind it. -/
def nullFirst : List Node → Option Null × List Node
  | .atom ⟨"null", .word, _⟩ :: inside => (some .NULL, inside)
  | inside => (none, inside)

theorem long_eq {s : Scope} {source src : List Char} {inside more : List Node} : reftype? s (.list source (.atom ⟨"ref", .word, src⟩ :: inside) :: more) =
    (heaptype s (nullFirst inside).2 >>= fun p => done p.2 >>= fun _ => pure (some (.REF (nullFirst inside).1 p.1, more))) := rfl

theorem null_no_type {I : IdCtxt} {ht : HeapType} : ¬Spec.Theaptype_ I ["null"] ht := by
  intro g
  cases g with
  | absheaptype g => have := absheaptype_iff.mpr g; cases this
  | IDX g => obtain ⟨g⟩ := g; exact absurd (index_no_letter g) (by decide)

/-- spec 016 FR2: a reference type in brackets is read as the grammar has it. -/
theorem long_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {source src : List Char} {inside more rest : List Node} (ok : OkAll inside) {rt : RefType} :
    Reads (reftype? s (.list source (.atom ⟨"ref", .word, src⟩ :: inside) :: more)) (some (rt, rest)) ↔ more = rest ∧ Spec.Treftype_ I ("(" :: "ref" :: (wordsOf inside ++ [")"])) rt := by
  have ok' : OkAll (nullFirst inside).2 := by unfold nullFirst; split <;> first | exact ok.2 | exact ok
  have words : wordsOf inside = (if (nullFirst inside).1 = none then [] else ["null"]) ++ wordsOf (nullFirst inside).2 := by unfold nullFirst; split <;> rfl
  rw [long_eq, reads_bind steady_heaptype]
  constructor
  · rintro ⟨⟨ht, left⟩, h, h'⟩
    obtain ⟨_, h_1, h_2⟩ := (reads_bind steady_done).mp h'
    obtain rfl : left = [] := reads_done.mp h_1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (reads_pure.mp h_2))
    obtain ⟨t, e, g⟩ := (heaptype_iff same once ok').mp h
    refine ⟨rfl, ?_⟩
    rw [words, e]
    cases (nullFirst inside).1 with
    | none => exact .mk (null? := none) (bs? := none) (bs_1 := [t.text]) rfl nofun g
    | some n => cases n; exact .mk (null? := some .NULL) (bs? := some ["null"]) (bs_1 := [t.text]) rfl (by rintro _ _ h; cases h; exact .mk) g
  · rintro ⟨rfl, g⟩
    obtain ⟨null?, ht, t, rfl, e, g⟩ := reftype_long g
    have e : wordsOf inside = (if null? = none then [] else ["null"]) ++ [t] := by
      have : wordsOf inside ++ [")"] = ((if null? = none then [] else ["null"]) ++ [t]) ++ [")"] := by simpa using e
      exact List.append_cancel_right this
    -- What the reader finds after `null`, or without it.
    have found : (nullFirst inside).1 = null? ∧ wordsOf (nullFirst inside).2 = [t] := by
      cases null? with
      | none =>
        have e : wordsOf inside = [t] := e
        rw [e] at words
        cases hn : (nullFirst inside).1 with
        | none => rw [hn] at words; exact ⟨rfl, words.symm⟩
        | some n =>
          rw [hn] at words
          obtain ⟨rfl, _⟩ : t = "null" ∧ [] = wordsOf (nullFirst inside).2 := by simpa using words
          exact absurd g null_no_type
      | some n =>
        cases n
        obtain ⟨src', rest', rfl, e'⟩ := list_head (w := "null") (more := [t]) ok (by decide) e
        exact ⟨rfl, e'⟩
    obtain ⟨e₁, e₂⟩ := found
    obtain ⟨node, e₃⟩ : ∃ tok, (nullFirst inside).2 = [.atom tok] ∧ tok.text = t := by
      cases hm : (nullFirst inside).2 with
      | nil => rw [hm] at e₂; cases e₂
      | cons n ns =>
        rw [hm] at e₂
        cases n with
        | atom tok =>
          obtain ⟨rfl, e₄⟩ : tok.text = t ∧ wordsOf ns = [] := by simpa [wordsOf, Node.words] using e₂
          cases ns with
          | nil => exact ⟨tok, rfl, rfl⟩
          | cons m ms => cases m <;> simp [wordsOf, Node.words] at e₄
        | list _ inner => have := congrArg List.length e₂; simp [wordsOf, Node.words] at this
    obtain ⟨e₃, rfl⟩ := e₃
    refine ⟨(ht, []), (heaptype_iff same once ok').mpr ⟨node, e₃, g⟩, (reads_bind steady_done).mpr ⟨(), reads_done.mpr rfl, ?_⟩⟩
    rw [e₁]; exact reads_pure.mpr rfl

/-- spec 016 FR2: a reference type, where one stands. -/
theorem reftype?_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {rt : RefType} :
    Reads (reftype? s ns) (some (rt, rest)) ↔ ∃ n, ns = n :: rest ∧ Spec.Treftype_ I n.words rt := by
  constructor
  · intro h
    unfold reftype? at h
    split at h
    · next text source more =>
      obtain ⟨rt', hs, e⟩ := Option.map_eq_some_iff.mp (reads_pure.mp h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨_, rfl, short_iff.mp hs⟩
    · next source src inside more =>
      obtain ⟨rfl, g⟩ := (long_iff (source := source) (src := src) same once ok.1.2).mp h
      exact ⟨_, rfl, by simpa [Node.words, wordsOf] using g⟩
    · cases reads_pure.mp h
  · rintro ⟨n, rfl, g⟩
    cases n with
    | atom t =>
      have g : Spec.Treftype_ I [t.text] rt := g
      have hk := letter_kind ok.1.1 (short_letter g)
      obtain ⟨text, kind, source⟩ := t
      obtain rfl : kind = .word := hk
      exact reads_pure.mpr (by rw [short_iff.mpr g]; rfl)
    | list source inside =>
      have g : Spec.Treftype_ I ("(" :: (wordsOf inside ++ [")"])) rt := g
      obtain ⟨null?, ht, t, _, e, _⟩ := reftype_long g
      have e : wordsOf inside = "ref" :: ((if null? = none then [] else ["null"]) ++ [t]) := by
        have : wordsOf inside ++ [")"] = ("ref" :: ((if null? = none then [] else ["null"]) ++ [t])) ++ [")"] := by simpa using e
        exact List.append_cancel_right this
      obtain ⟨src, inner, rfl, _⟩ := list_head ok.1 (by decide) e
      exact (long_iff same once ok.1.2).mpr ⟨rfl, by simpa [wordsOf, Node.words] using g⟩

theorem steady_reftype? {s : Scope} {ns : List Node} : Steady (reftype? s ns) := by
  unfold reftype?
  split
  · exact steady_pure
  · exact steady_heaptype.bind fun _ => steady_done.bind fun _ => steady_pure
  · exact steady_pure

theorem steady_reftype {s : Scope} {ns : List Node} : Steady (reftype s ns) := steady_reftype?.bind fun o => by
  cases o with
  | none => exact steady_unexpected
  | some _ => exact steady_pure

/-- What a reader that says whether something stands there answers, as one that fails where nothing does. -/
theorem reads_some {p : P (Option (α × List Node))} {f : Option (α × List Node) → P (α × List Node)} {ns : List Node} (steady : Steady p) (found : ∀ out, f (some out) = pure out) (none_ : f none = unexpected ns) {a : α} {rest : List Node} :
    Reads (p >>= f) (a, rest) ↔ Reads p (some (a, rest)) := by
  rw [reads_bind steady]
  constructor
  · rintro ⟨o, h, h'⟩
    cases o with
    | none => rw [none_] at h'; exact absurd h' reads_unexpected
    | some out => rw [found] at h'; obtain rfl : out = (a, rest) := reads_pure.mp h'; exact h
  · exact fun h => ⟨_, h, by rw [found]; exact reads_pure.mpr rfl⟩

/-- spec 016 FR2: a reference type, in brackets or by its short form. -/
theorem reftype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {rt : RefType} :
    Reads (reftype s ns) (rt, rest) ↔ ∃ n, ns = n :: rest ∧ Spec.Treftype_ I n.words rt := by
  rw [← reftype?_iff same once ok]
  exact reads_some steady_reftype? (fun _ => rfl) rfl

/-- The types of values that are no references, by their words. -/
def plainType? : String → Option ValType
  | "i32" => some .I32 | "i64" => some .I64 | "f32" => some .F32 | "f64" => some .F64 | "v128" => some .V128
  | _ => none

theorem plainType_iff {us : List String} {t : ValType} : (∃ w, us = [w] ∧ plainType? w = some t) ↔ (∃ nt, Spec.Tnumtype us nt ∧ t = nt.toValType) ∨ ∃ vt, Spec.Tvectype us vt ∧ t = vt.toValType := by
  constructor
  · rintro ⟨w, rfl, h⟩
    unfold plainType? at h
    split at h <;> cases h
    · exact .inl ⟨_, .I32, rfl⟩
    · exact .inl ⟨_, .I64, rfl⟩
    · exact .inl ⟨_, .F32, rfl⟩
    · exact .inl ⟨_, .F64, rfl⟩
    · exact .inr ⟨_, .mk, rfl⟩
  · rintro (⟨nt, g, rfl⟩ | ⟨vt, g, rfl⟩) <;> cases g <;> exact ⟨_, rfl, rfl⟩

theorem valtype_split {I : IdCtxt} {us : List String} {t : ValType} : Spec.Tvaltype_ I us t ↔ (∃ w, us = [w] ∧ plainType? w = some t) ∨ ∃ rt, Spec.Treftype_ I us rt ∧ t = rt.toValType := by
  rw [plainType_iff]
  constructor
  · intro g
    cases g with
    | numtype g => exact .inl (.inl ⟨_, g, rfl⟩)
    | vectype g => exact .inl (.inr ⟨_, g, rfl⟩)
    | reftype g => exact .inr ⟨_, g, rfl⟩
  · rintro ((⟨_, g, rfl⟩ | ⟨_, g, rfl⟩) | ⟨_, g, rfl⟩)
    · exact .numtype g
    · exact .vectype g
    · exact .reftype g

/-- A reference type as a value type. -/
def refAsVal (s : Scope) (ns : List Node) : P (Option (ValType × List Node)) := reftype? s ns >>= fun o => pure (o.map fun p => (p.1.toValType, p.2))

/-- `valtype?`, with its words by a function. -/
theorem valtype?_eq {s : Scope} {ns : List Node} : valtype? s ns = match ns with
    | .atom ⟨text, .word, source⟩ :: rest => match plainType? text with
      | some t => pure (some (t, rest))
      | none => refAsVal s (.atom ⟨text, .word, source⟩ :: rest)
    | ns => refAsVal s ns := by
  unfold valtype?
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · next n_1 n_2 n_3 n_4 n_5 =>
    split
    · next text source rest =>
      have none_ : plainType? text = none := by
        unfold plainType?
        split <;> first | rfl | (exfalso; first | exact n_1 _ _ rfl | exact n_2 _ _ rfl | exact n_3 _ _ rfl | exact n_4 _ _ rfl | exact n_5 _ _ rfl)
      rw [none_]
      exact congrArg _ (funext fun o => by cases o <;> rfl)
    · exact congrArg _ (funext fun o => by cases o <;> rfl)

/-- spec 016 FR2: a value type, where one stands. -/
theorem valtype?_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {t : ValType} :
    Reads (valtype? s ns) (some (t, rest)) ↔ ∃ n, ns = n :: rest ∧ Spec.Tvaltype_ I n.words t := by
  have ref : Reads (refAsVal s ns) (some (t, rest)) ↔ ∃ n, ns = n :: rest ∧ ∃ rt, Spec.Treftype_ I n.words rt ∧ t = rt.toValType := by
    unfold refAsVal
    rw [reads_bind steady_reftype?]
    constructor
    · rintro ⟨o, h, h'⟩
      obtain ⟨⟨rt, rest'⟩, rfl, e⟩ := Option.map_eq_some_iff.mp (reads_pure.mp h')
      cases e
      obtain ⟨n, e, g⟩ := (reftype?_iff same once ok).mp h
      exact ⟨n, e, rt, g, rfl⟩
    · rintro ⟨n, e, rt, g, rfl⟩
      exact ⟨_, (reftype?_iff same once ok).mpr ⟨n, e, g⟩, reads_pure.mpr rfl⟩
  rw [valtype?_eq]
  constructor
  · intro h
    split at h
    · next text source more =>
      split at h
      · next t' ht =>
        cases reads_pure.mp h
        exact ⟨_, rfl, valtype_split.mpr (.inl ⟨_, rfl, ht⟩)⟩
      · obtain ⟨n, e, g⟩ := ref.mp h; exact ⟨n, e, valtype_split.mpr (.inr g)⟩
    · obtain ⟨n, e, g⟩ := ref.mp h; exact ⟨n, e, valtype_split.mpr (.inr g)⟩
  · rintro ⟨n, rfl, g⟩
    rcases valtype_split.mp g with ⟨w, e, h⟩ | g'
    · cases n with
      | list _ inner => have := congrArg List.length e; simp [Node.words] at this
      | atom tok =>
        obtain rfl : tok.text = w := by simpa [Node.words] using e
        have letter : (tok.text.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true := by
          have h := h
          unfold plainType? at h
          split at h <;> first | (cases h; done) | (next e => rw [e]; decide)
        have hk := letter_kind ok.1.1 letter
        obtain ⟨text, kind, source⟩ := tok
        obtain rfl : kind = .word := hk
        simp only [h]
        exact reads_pure.mpr rfl
    · have h := ref.mpr ⟨n, rfl, g'⟩
      split
      · next text source more e =>
        cases e
        split
        · next t' ht =>
          -- No word is both: the short forms end with `ref`.
          obtain ⟨rt, g', _⟩ := g'
          have short := short_iff.mpr (show Spec.Treftype_ I [text] rt from g')
          unfold plainType? at ht
          split at ht <;> first | (cases ht; done) | cases short
        · exact h
      · exact h

theorem steady_refAsVal {s : Scope} {ns : List Node} : Steady (refAsVal s ns) := steady_reftype?.bind fun _ => steady_pure

theorem steady_valtype? {s : Scope} {ns : List Node} : Steady (valtype? s ns) := by
  rw [valtype?_eq]
  split
  · split
    · exact steady_pure
    · exact steady_refAsVal
  · exact steady_refAsVal

/-- spec 016 FR2: a value type. -/
theorem valtype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {t : ValType} :
    Reads (valtype s ns) (t, rest) ↔ ∃ n, ns = n :: rest ∧ Spec.Tvaltype_ I n.words t := by
  rw [← valtype?_iff same once ok]
  exact reads_some steady_valtype? (fun _ => rfl) rfl

/-! ## Storage types, and what can be changed -/

/-- The types of a field that are no value types. -/
def packed? : String → Option StorageType
  | "i8" => some .I8 | "i16" => some .I16
  | _ => none

theorem packed_iff {us : List String} {zt : StorageType} : (∃ w, us = [w] ∧ packed? w = some zt) ↔ ∃ pt, Spec.Tpacktype us pt ∧ zt = pt.toStorageType := by
  constructor
  · rintro ⟨w, rfl, h⟩
    unfold packed? at h
    split at h <;> cases h
    · exact ⟨_, .I8, rfl⟩
    · exact ⟨_, .I16, rfl⟩
  · rintro ⟨pt, g, rfl⟩; cases g <;> exact ⟨_, rfl, rfl⟩

theorem storagetype_eq {s : Scope} {ns : List Node} : storagetype s ns = match ns with
    | .atom ⟨text, .word, source⟩ :: rest => match packed? text with
      | some t => pure (t, rest)
      | none => valtype s (.atom ⟨text, .word, source⟩ :: rest) >>= fun p => pure (p.1.toStorageType, p.2)
    | ns => valtype s ns >>= fun p => pure (p.1.toStorageType, p.2) := by
  unfold storagetype
  split
  · rfl
  · rfl
  · next n_1 n_2 =>
    split
    · next text source rest =>
      have none_ : packed? text = none := by unfold packed?; split <;> first | rfl | (exfalso; first | exact n_1 _ _ rfl | exact n_2 _ _ rfl)
      rw [none_]
      exact congrArg _ (funext fun p => by obtain ⟨t, r⟩ := p; cases t <;> rfl)
    · exact congrArg _ (funext fun p => by obtain ⟨t, r⟩ := p; cases t <;> rfl)

theorem steady_valtype {s : Scope} {ns : List Node} : Steady (valtype s ns) := steady_valtype?.bind fun o => by
  cases o with
  | none => exact steady_unexpected
  | some _ => exact steady_pure

/-- No value type is a packed one. -/
theorem packed_no_value {I : IdCtxt} {w : String} {zt : StorageType} {t : ValType} (h : packed? w = some zt) : ¬Spec.Tvaltype_ I [w] t := by
  intro g
  rcases valtype_split.mp g with ⟨w', e, h'⟩ | ⟨rt, g, _⟩
  · obtain rfl : w = w' := by simpa using e
    unfold packed? at h
    split at h <;> first | (cases h; done) | cases h'
  · have short := short_iff.mpr g
    unfold packed? at h
    split at h <;> first | (cases h; done) | cases short

/-- spec 016 FR2: a storage type. -/
theorem storagetype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {zt : StorageType} :
    Reads (storagetype s ns) (zt, rest) ↔ ∃ n, ns = n :: rest ∧ Spec.Tstoragetype_ I n.words zt := by
  have value : Reads (valtype s ns >>= fun p => pure (p.1.toStorageType, p.2)) (zt, rest) ↔ ∃ n, ns = n :: rest ∧ ∃ t, Spec.Tvaltype_ I n.words t ∧ zt = t.toStorageType := by
    rw [reads_bind steady_valtype]
    constructor
    · rintro ⟨⟨t, rest'⟩, h, h'⟩
      cases reads_pure.mp h'
      obtain ⟨n, e, g⟩ := (valtype_iff same once ok).mp h
      exact ⟨n, e, t, g, rfl⟩
    · rintro ⟨n, e, t, g, rfl⟩; exact ⟨(t, rest), (valtype_iff same once ok).mpr ⟨n, e, g⟩, reads_pure.mpr rfl⟩
  have asValue : (∃ n, ns = n :: rest ∧ ∃ t, Spec.Tvaltype_ I n.words t ∧ zt = t.toStorageType) → ∃ n, ns = n :: rest ∧ Spec.Tstoragetype_ I n.words zt := by
    rintro ⟨n, e, t, g, rfl⟩; exact ⟨n, e, .valtype g⟩
  rw [storagetype_eq]
  constructor
  · intro h
    split at h
    · next text source more =>
      split at h
      · next t' ht =>
        cases reads_pure.mp h
        obtain ⟨pt, g, rfl⟩ := packed_iff.mp ⟨text, rfl, ht⟩
        exact ⟨_, rfl, .packtype g⟩
      · exact asValue (value.mp h)
    · exact asValue (value.mp h)
  · rintro ⟨n, rfl, g⟩
    cases g with
    | packtype g =>
      obtain ⟨w, e, h⟩ := packed_iff.mpr ⟨_, g, rfl⟩
      cases n with
      | list _ inner => have := congrArg List.length e; simp [Node.words] at this
      | atom tok =>
        obtain rfl : tok.text = w := by simpa [Node.words] using e
        have letter : (tok.text.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true := by
          have h := h
          unfold packed? at h
          split at h <;> first | (cases h; done) | (next e => rw [e]; decide)
        have hk := letter_kind ok.1.1 letter
        obtain ⟨text, kind, source⟩ := tok
        obtain rfl : kind = .word := hk
        simp only [h]
        exact reads_pure.mpr rfl
    | valtype g =>
      have h := value.mpr ⟨n, rfl, _, g, rfl⟩
      split
      · next text source more e =>
        cases e
        split
        · next t' ht => exact absurd g (packed_no_value ht)
        · exact h
      · exact h

theorem steady_storagetype {s : Scope} {ns : List Node} : Steady (storagetype s ns) := by
  rw [storagetype_eq]
  split
  · split
    · exact steady_pure
    · exact steady_valtype.bind fun _ => steady_pure
  · exact steady_valtype.bind fun _ => steady_pure

/-- Whether the first node is in brackets and begins with this word. -/
theorem group_some {word : String} {ns inside rest : List Node} (h : group? word ns = some (inside, rest)) : ∃ n, ns = n :: rest ∧ n.words = "(" :: word :: (wordsOf inside ++ [")"]) ∧ (OkAll ns → OkAll inside ∧ OkAll rest) := by
  unfold group? at h
  split at h
  · split at h
    · next source t inner more e =>
      cases h; subst e
      exact ⟨_, rfl, by simp [Node.words, wordsOf], fun ok => ⟨ok.1.2, ok.2⟩⟩
    · cases h
  · cases h

/-- And each such phrase is found. -/
theorem group_found {word : String} {ms rest : List Node} {inner : List String} (ok : OkAll ms) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (balanced : Balanced inner)
    (e : wordsOf ms = "(" :: word :: (inner ++ [")"])) : ∃ inside, group? word (ms ++ rest) = some (inside, rest) ∧ wordsOf inside = inner ∧ OkAll inside := by
  obtain ⟨source, src, inside, rfl, e'⟩ := group_node ok letter balanced e
  exact ⟨inside, by simp [group?], e', ok.1.2⟩

theorem reads_mutable {β : Type} {read : List Node → P (β × List Node)} (steady : ∀ ns, Steady (read ns)) {ns rest : List Node} {m : Option Mut} {b : β} : Reads (mutable read ns) (m, b, rest) ↔
    (∃ inside, group? "mut" ns = some (inside, rest) ∧ Reads (read inside) (b, []) ∧ m = some .MUT) ∨ group? "mut" ns = none ∧ Reads (read ns) (b, rest) ∧ m = none := by
  have unfolded : mutable read ns = match group? "mut" ns with
      | some (inside, rest) => read inside >>= fun p => done p.2 >>= fun _ => pure (some .MUT, p.1, rest)
      | none => read ns >>= fun p => pure (none, p.1, p.2) := rfl
  rw [unfolded]
  cases h : group? "mut" ns with
  | none =>
    simp only [reads_bind (steady ns)]
    constructor
    · rintro ⟨⟨b', r⟩, g, h'⟩; cases reads_pure.mp h'; exact .inr ⟨trivial, g, rfl⟩
    · rintro (⟨_, g, _⟩ | ⟨_, g, rfl⟩)
      · cases g
      · exact ⟨(b, rest), g, reads_pure.mpr rfl⟩
  | some p =>
    obtain ⟨inside, rest'⟩ := p
    simp only [reads_bind (steady inside), reads_bind steady_done]
    constructor
    · rintro ⟨⟨b', r⟩, g, _, h', h''⟩
      obtain rfl : r = [] := reads_done.mp h'
      cases reads_pure.mp h''
      exact .inl ⟨inside, rfl, g, rfl⟩
    · rintro (⟨_, g, h', rfl⟩ | ⟨g, _⟩)
      · cases g; exact ⟨(b, []), h', (), reads_done.mpr rfl, reads_pure.mpr rfl⟩
      · cases g

theorem steady_mutable {β : Type} {read : List Node → P (β × List Node)} (steady : ∀ ns, Steady (read ns)) {ns : List Node} : Steady (mutable read ns) := by
  unfold mutable
  split
  · exact (steady _).bind fun _ => steady_done.bind fun _ => steady_pure
  · exact (steady _).bind fun _ => steady_pure

/-- Words in brackets that begin a value type begin with `ref`. -/
theorem value_bracket {I : IdCtxt} {w : String} {more : List String} {t : ValType} (g : Spec.Tvaltype_ I ("(" :: w :: more) t) : w = "ref" := by
  rcases valtype_split.mp g with ⟨_, e, _⟩ | ⟨rt, g, _⟩
  · cases e
  · obtain ⟨_, _, _, _, e, _⟩ := reftype_long g; exact (List.cons.inj e).1

theorem storage_bracket {I : IdCtxt} {w : String} {more : List String} {t : StorageType} (g : Spec.Tstoragetype_ I ("(" :: w :: more) t) : w = "ref" := by
  generalize e : "(" :: w :: more = us at g
  cases g with
  | valtype g => subst e; exact value_bracket g
  | packtype g => cases g <;> simp at e

/-- That a grammar derives what one node has the words of, whoever wrote them. -/
def OneNode {β : Type} (G : List String → β → Prop) : Prop := ∀ {us : List String} {b : β}, G us b → Balanced us ∧ us ≠ [] ∧ ∀ ms : List Node, OkAll ms → wordsOf ms = us → ∃ n, ms = [n]

theorem no_words {ms : List Node} (e : wordsOf ms = []) : ms = [] := by
  cases ms with
  | nil => rfl
  | cons m ms => cases m <;> simp [wordsOf, Node.words] at e

theorem one_token {t : String} {ms : List Node} (e : wordsOf ms = [t]) : ∃ n, ms = [n] := by
  cases ms with
  | nil => cases e
  | cons n ms =>
    cases n with
    | atom tok => obtain ⟨_, e⟩ : tok.text = t ∧ wordsOf ms = [] := by simpa [wordsOf, Node.words] using e
                  rw [no_words e]; exact ⟨_, rfl⟩
    | list _ inner => have := congrArg List.length e; simp [wordsOf, Node.words] at this

theorem ref_one {I : IdCtxt} : OneNode (Spec.Treftype_ I) := by
  intro us rt g
  cases us with
  | nil => generalize e : ([] : List String) = us at g; cases g <;> simp at e
  | cons w more =>
    by_cases h : w = "("
    · subst h
      obtain ⟨null?, ht, t, _, rfl, g'⟩ := reftype_long g
      have b : Balanced ((if null? = none then [] else ["null"]) ++ [t]) := by
        refine Balanced.append ?_ (balanced_one g')
        split
        · exact balanced_nil
        · exact balanced_word (by decide)
      refine ⟨?_, by simp, fun ms ok e => ?_⟩
      · have := balanced_group ((balanced_word (t := "ref") (by decide)).append b); simpa using this
      · obtain ⟨source, src, inside, rfl, _⟩ := group_node (w := "ref") ok (by decide) b (by simpa using e)
        exact ⟨_, rfl⟩
    · have single : more = [] := by
        generalize e : w :: more = us at g
        cases g with
        | mk _ _ _ => exact absurd (List.cons.inj e).1 h
        | _ => exact (List.cons.inj e).2
      subst single
      have letter := short_letter g
      refine ⟨balanced_word ⟨h, by rintro rfl; exact absurd letter (by decide)⟩, by simp, fun ms _ e => one_token e⟩

/-- What can stand in `(mut …)`: one node of a type, and where there is no `mut`, its words are not in such brackets. -/
theorem mutable_iff {β : Type} {read : List Node → P (β × List Node)} {G : List String → β → Prop} (steady : ∀ ns, Steady (read ns)) (reads : ∀ {ns rest : List Node} {b : β}, OkAll ns → (Reads (read ns) (b, rest) ↔ ∃ n, ns = n :: rest ∧ G n.words b))
    (other : ∀ {more : List String} {b : β}, ¬G ("(" :: "mut" :: more) b) (one : OneNode G) {ns rest : List Node} (ok : OkAll ns) {m : Option Mut} {b : β} :
    Reads (mutable read ns) (m, b, rest) ↔ ∃ n, ns = n :: rest ∧ (m = none ∧ G n.words b ∨ ∃ us, m = some .MUT ∧ n.words = "(" :: "mut" :: (us ++ [")"]) ∧ G us b) := by
  rw [reads_mutable steady]
  constructor
  · rintro (⟨inside, h, g, rfl⟩ | ⟨_, g, rfl⟩)
    · obtain ⟨n, rfl, words, ok'⟩ := group_some h
      obtain ⟨n', e, g'⟩ := (reads (ok' ok).1).mp g
      subst e
      exact ⟨n, rfl, .inr ⟨_, rfl, words, by simpa [wordsOf] using g'⟩⟩
    · obtain ⟨n, rfl, g'⟩ := (reads ok).mp g; exact ⟨n, rfl, .inl ⟨rfl, g'⟩⟩
  · rintro ⟨n, rfl, ⟨rfl, g⟩ | ⟨us, rfl, words, g⟩⟩
    · refine .inr ⟨?_, (reads ok).mpr ⟨n, rfl, g⟩, rfl⟩
      cases h : group? "mut" (n :: rest) with
      | none => rfl
      | some p =>
        obtain ⟨n', e, words, _⟩ := group_some h
        cases e
        rw [words] at g; exact absurd g other
    · obtain ⟨balanced, _, single⟩ := one g
      obtain ⟨inside, h, e, ok'⟩ := group_found (word := "mut") (ms := [n]) (rest := rest) ⟨ok.1, trivial⟩ (by decide) balanced (by simpa [wordsOf] using words)
      obtain ⟨n', rfl⟩ := single inside ok' e
      exact .inl ⟨_, h, (reads ok').mpr ⟨n', rfl, by simpa [wordsOf, ← e] using g⟩, rfl⟩

theorem word_one {t : String} (h : t ≠ "(" ∧ t ≠ ")") : Balanced [t] ∧ [t] ≠ [] ∧ ∀ ms : List Node, OkAll ms → wordsOf ms = [t] → ∃ n, ms = [n] :=
  ⟨balanced_word h, by simp, fun _ _ e => one_token e⟩

theorem value_one {I : IdCtxt} : OneNode (Spec.Tvaltype_ I) := by
  intro us t g
  rcases valtype_split.mp g with ⟨w, rfl, h⟩ | ⟨rt, g, _⟩
  · exact word_one (by unfold plainType? at h; split at h <;> first | (cases h; done) | decide)
  · exact ref_one g

theorem storage_one {I : IdCtxt} : OneNode (Spec.Tstoragetype_ I) := by
  intro us t g
  cases g with
  | valtype g => exact value_one g
  | packtype g => cases g <;> exact word_one (by decide)

/-- spec 016 FR2: the type of a field. -/
theorem fieldtype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {ft : FieldType} :
    Reads (fieldtype s ns) (ft, rest) ↔ ∃ n, ns = n :: rest ∧ Spec.Tfieldtype_ I n.words ft := by
  have unfolded : fieldtype s ns = mutable (storagetype s) ns >>= fun p => pure (.mk p.1 p.2.1, p.2.2) := rfl
  rw [unfolded, reads_bind (steady_mutable fun _ => steady_storagetype)]
  have parts {m : Option Mut} {zt : StorageType} {rest : List Node} := mutable_iff (read := storagetype s) (G := Spec.Tstoragetype_ I) (fun _ => steady_storagetype) (fun ok => storagetype_iff same once ok)
    (fun g => absurd (storage_bracket g) (by decide)) storage_one ok (m := m) (b := zt) (rest := rest)
  constructor
  · rintro ⟨⟨m, zt, rest'⟩, h, h'⟩
    cases reads_pure.mp h'
    obtain ⟨n, e, ⟨rfl, g⟩ | ⟨us, rfl, words, g⟩⟩ := parts.mp h
    · exact ⟨n, e, .storagetype g⟩
    · exact ⟨n, e, by rw [words]; exact .MUT g⟩
  · rintro ⟨n, e, g⟩
    generalize words : n.words = us at g
    cases g with
    | storagetype g => exact ⟨(none, _, rest), parts.mpr ⟨n, e, .inl ⟨rfl, by rw [words]; exact g⟩⟩, reads_pure.mpr rfl⟩
    | MUT g => exact ⟨(some .MUT, _, rest), parts.mpr ⟨n, e, .inr ⟨_, rfl, by rw [words]; simp, g⟩⟩, reads_pure.mpr rfl⟩

/-- spec 016 FR2: the type of a global. -/
theorem globaltype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {gt : GlobalType} :
    Reads (globaltype s ns) (gt, rest) ↔ ∃ n, ns = n :: rest ∧ Spec.Tglobaltype_ I n.words gt := by
  have unfolded : globaltype s ns = mutable (valtype s) ns >>= fun p => pure (.mk p.1 p.2.1, p.2.2) := rfl
  rw [unfolded, reads_bind (steady_mutable fun _ => steady_valtype)]
  have parts {m : Option Mut} {t : ValType} {rest : List Node} := mutable_iff (read := valtype s) (G := Spec.Tvaltype_ I) (fun _ => steady_valtype) (fun ok => valtype_iff same once ok)
    (fun g => absurd (value_bracket g) (by decide)) value_one ok (m := m) (b := t) (rest := rest)
  constructor
  · rintro ⟨⟨m, t, rest'⟩, h, h'⟩
    cases reads_pure.mp h'
    obtain ⟨n, e, ⟨rfl, g⟩ | ⟨us, rfl, words, g⟩⟩ := parts.mp h
    · exact ⟨n, e, .valtype g⟩
    · exact ⟨n, e, by rw [words]; exact .MUT g⟩
  · rintro ⟨n, e, g⟩
    generalize words : n.words = us at g
    cases g with
    | valtype g => exact ⟨(none, _, rest), parts.mpr ⟨n, e, .inl ⟨rfl, by rw [words]; exact g⟩⟩, reads_pure.mpr rfl⟩
    | MUT g => exact ⟨(some .MUT, _, rest), parts.mpr ⟨n, e, .inr ⟨_, rfl, by rw [words]; simp, g⟩⟩, reads_pure.mpr rfl⟩

/-! ## Address types and limits -/

/-- A phrase of one token is one token of the text. -/
theorem atom_of {ms : List Node} (ok : OkAll ms) {w : String} (e : wordsOf ms = [w]) : ∃ t, ms = [.atom t] ∧ t.text = w ∧ t.Ok := by
  obtain ⟨n, rfl⟩ := one_token e
  cases n with
  | atom t => exact ⟨t, rfl, by simpa [wordsOf, Node.words] using e, ok.1.1⟩
  | list _ inner => have := congrArg List.length e; simp [wordsOf, Node.words] at this

theorem number_word {N : Nat} {w : String} {c : uN N} (g : Spec.TuN N w.toList c) : w ≠ "" ∧ Balanced [w] := by
  obtain ⟨d, cs, e, digit⟩ := uN_head g
  have plain := digit_plain digit
  refine ⟨?_, balanced_word ⟨?_, ?_⟩⟩
  · rintro rfl; cases e
  · rintro rfl; cases e; exact plain.2.2.1 rfl
  · rintro rfl; cases e; exact plain.2.2.2 rfl

theorem u64_iff {us : List String} {c : U64} : Lexeme Spec.Tu64 us c ↔ ∃ w, us = [w] ∧ Spec.TuN 64 w.toList c := by
  constructor
  · intro g
    cases g with
    | nothing g => obtain ⟨g⟩ := g; obtain ⟨_, _, e, _⟩ := uN_head g; cases e
    | token _ g => obtain ⟨g⟩ := g; exact ⟨_, rfl, g⟩
  · rintro ⟨w, rfl, g⟩; exact .token (number_word g).1 (.mk g)

/-- Whether a number stands first. -/
def numberFirst : List Node → Bool
  | .atom ⟨text, .word, _⟩ :: _ => (nat? text.toList).isSome
  | _ => false

theorem number_first {N : Nat} {t : Token} (ok : t.Ok) {c : uN N} (g : Spec.TuN N t.text.toList c) (rest : List Node) : numberFirst (.atom t :: rest) = true := by
  obtain ⟨d, cs, e, digit⟩ := uN_head g
  have plain := digit_plain digit
  have hk := word_kind ok e plain.1 plain.2.1 plain.2.2.1 plain.2.2.2
  obtain ⟨text, kind, source⟩ := t
  obtain rfl : kind = .word := hk
  show (nat? text.toList).isSome = true
  rw [uN_iff.mp g]; rfl

theorem limits_eq {ns : List Node} : limits ns = natural 64 ns >>= fun p => if numberFirst p.2 then natural 64 p.2 >>= fun q => pure (⟨p.1, some q.1⟩, q.2) else pure (⟨p.1, none⟩, p.2) := by
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨n, rest⟩ := p
  cases rest with
  | nil => rfl
  | cons m rest =>
    cases m with
    | list _ _ => rfl
    | atom t => obtain ⟨text, kind, source⟩ := t; cases kind <;> rfl

theorem steady_limits {ns : List Node} : Steady (limits ns) := by
  rw [limits_eq]
  refine steady_natural.bind fun p => ?_
  split
  · exact steady_natural.bind fun _ => steady_pure
  · exact steady_pure

/-- spec 016 FR2: limits: one number or two, where a second one that stands there is taken. -/
theorem limits_iff {ns rest : List Node} (ok : OkAll ns) {lim : Limits} : Reads (limits ns) (lim, rest) ↔ ∃ ms, ns = ms ++ rest ∧ Spec.Tlimits (wordsOf ms) lim ∧ (ms.length = 1 → numberFirst rest = false) := by
  rw [limits_eq, reads_bind steady_natural]
  constructor
  · rintro ⟨⟨n, r⟩, h, h'⟩
    obtain ⟨t, _, rfl, g⟩ := (natural_iff ok).mp h
    split at h'
    · obtain ⟨⟨m, r'⟩, h, h'⟩ := (reads_bind steady_natural).mp h'
      cases reads_pure.mp h'
      obtain ⟨t', _, e, g'⟩ := (natural_iff ok.2).mp h
      have e : r = .atom t' :: r' := e
      subst e
      exact ⟨[.atom t, .atom t'], rfl, .u64_2 (u64_iff.mpr ⟨_, rfl, g⟩) (u64_iff.mpr ⟨_, rfl, g'⟩), by simp⟩
    · next no =>
      cases reads_pure.mp h'
      exact ⟨[.atom t], rfl, .u64 (u64_iff.mpr ⟨_, rfl, g⟩), fun _ => by simpa using no⟩
  · rintro ⟨ms, rfl, g, no⟩
    obtain ⟨okm, okr⟩ := okAll_append.mp ok
    generalize e : wordsOf ms = us at g
    cases g with
    | u64 g =>
      obtain ⟨w, rfl, h⟩ := u64_iff.mp g
      obtain ⟨t, rfl, rfl, okt⟩ := atom_of okm e
      exact ⟨(_, rest), (natural_iff ok).mpr ⟨t, rfl, rfl, h⟩, by rw [no rfl]; exact reads_pure.mpr rfl⟩
    | u64_2 g g' =>
      obtain ⟨w, rfl, h⟩ := u64_iff.mp g
      obtain ⟨w', rfl, h'⟩ := u64_iff.mp g'
      obtain ⟨ms₁, ms₂, rfl, e₁, e₂⟩ := nodes_cut okm (number_word h).2 e
      obtain ⟨ok₁, ok₂⟩ := okAll_append.mp okm
      obtain ⟨t, rfl, rfl, okt⟩ := atom_of ok₁ e₁
      obtain ⟨t', rfl, rfl, okt'⟩ := atom_of ok₂ e₂
      refine ⟨(_, .atom t' :: rest), (natural_iff ok).mpr ⟨t, rfl, rfl, h⟩, ?_⟩
      show Reads (if numberFirst (.atom t' :: rest) then _ else _) _
      rw [number_first okt' h' rest]
      exact (reads_bind steady_natural).mpr ⟨(_, rest), (natural_iff ok.2).mpr ⟨t', rfl, rfl, h'⟩, reads_pure.mpr rfl⟩

theorem addrtype_words {us : List String} {a : AddrType} : Spec.Taddrtype us a ↔ us = ["i32"] ∧ a = .I32 ∨ us = ["i64"] ∧ a = .I64 ∨ us = [] ∧ a = .I32 := by
  have i32 {a : AddrType} (g : Spec.Taddrtype ["i32"] a) : a = .I32 := by
    generalize e : ["i32"] = us at g
    cases g with
    | I32 => rfl
    | I64 => simp at e
    | «abbrev» _ => cases e
  constructor
  · intro g
    cases g with
    | I32 => exact .inl ⟨rfl, rfl⟩
    | I64 => exact .inr (.inl ⟨rfl, rfl⟩)
    | «abbrev» g => exact .inr (.inr ⟨rfl, i32 g⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .I32
    · exact .I64
    · exact .«abbrev» .I32

/-- Whether an address type stands first. -/
def addressFirst : List Node → Bool
  | .atom ⟨text, .word, _⟩ :: _ => text == "i32" || text == "i64"
  | _ => false

/-- spec 016 FR2: an address type, which is `i32` where none stands. -/
theorem addrtype_iff {ns rest : List Node} (ok : OkAll ns) {a : AddrType} : addrtype ns = (a, rest) ↔ ∃ ms, ns = ms ++ rest ∧ Spec.Taddrtype (wordsOf ms) a ∧ (ms = [] → addressFirst rest = false) := by
  constructor
  · intro h
    unfold addrtype at h
    split at h
    · cases h; exact ⟨[_], rfl, .I32, by simp⟩
    · cases h; exact ⟨[_], rfl, .I64, by simp⟩
    · next n_1 n_2 =>
      cases h
      refine ⟨[], rfl, .«abbrev» .I32, fun _ => ?_⟩
      unfold addressFirst
      split
      · next text source more =>
        cases h : (text == "i32" || text == "i64") with
        | false => rfl
        | true =>
          rcases Bool.or_eq_true_iff.mp h with h | h
          · obtain rfl := eq_of_beq h; exact (n_1 _ _ rfl).elim
          · obtain rfl := eq_of_beq h; exact (n_2 _ _ rfl).elim
      · rfl
  · rintro ⟨ms, rfl, g, no⟩
    obtain ⟨okm, _⟩ := okAll_append.mp ok
    rcases addrtype_words.mp g with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨t, rfl, ht, okt⟩ := atom_of okm e
      have hk := letter_kind okt (by rw [ht]; decide)
      obtain ⟨text, kind, source⟩ := t
      obtain rfl : kind = .word := hk
      obtain rfl : text = "i32" := ht
      rfl
    · obtain ⟨t, rfl, ht, okt⟩ := atom_of okm e
      have hk := letter_kind okt (by rw [ht]; decide)
      obtain ⟨text, kind, source⟩ := t
      obtain rfl : kind = .word := hk
      obtain rfl : text = "i64" := ht
      rfl
    · obtain rfl := no_words e
      have no := no rfl
      show addrtype rest = _
      unfold addrtype
      split
      · exact absurd no (by simp [addressFirst])
      · exact absurd no (by simp [addressFirst])
      · rfl

/-! ## Memory types and table types -/

/-- What stands behind limits that were taken: no further number. -/
theorem limits_least {us : List String} {lim : Limits} (g : Spec.Tlimits us lim) : ∃ w, (∃ n : U64, Spec.TuN 64 w.toList n) ∧ us.head? = some w := by
  cases g with
  | u64 g => obtain ⟨w, rfl, h⟩ := u64_iff.mp g; exact ⟨w, ⟨_, h⟩, rfl⟩
  | u64_2 g _ => obtain ⟨w, rfl, h⟩ := u64_iff.mp g; exact ⟨w, ⟨_, h⟩, rfl⟩

theorem limits_balanced {us : List String} {lim : Limits} (g : Spec.Tlimits us lim) : Balanced us := by
  cases g with
  | u64 g => obtain ⟨w, rfl, h⟩ := u64_iff.mp g; exact (number_word h).2
  | u64_2 g g' => obtain ⟨w, rfl, h⟩ := u64_iff.mp g; obtain ⟨w', rfl, h'⟩ := u64_iff.mp g'; exact (number_word h).2.append (number_word h').2

theorem address_balanced {us : List String} {a : AddrType} (g : Spec.Taddrtype us a) : Balanced us := by
  rcases addrtype_words.mp g with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact balanced_word (by decide)
  · exact balanced_word (by decide)
  · exact balanced_nil

/-- What begins with a number begins with no address type. -/
theorem number_no_address {ms rest : List Node} (ok : OkAll ms) {w : String} {n : U64} (g : Spec.TuN 64 w.toList n) (e : (wordsOf ms).head? = some w) : addressFirst (ms ++ rest) = false := by
  cases ms with
  | nil => cases e
  | cons m ms =>
    cases m with
    | list _ _ => rfl
    | atom t =>
      obtain rfl : t.text = w := by simpa [wordsOf, Node.words] using e
      obtain ⟨d, cs, e, digit⟩ := uN_head g
      obtain ⟨text, kind, source⟩ := t
      cases kind with
      | word =>
        show (text == "i32" || text == "i64") = false
        cases h : (text == "i32" || text == "i64") with
        | false => rfl
        | true =>
          have e : text.toList = d :: cs := e
          rcases Bool.or_eq_true_iff.mp h with h | h <;> obtain rfl := eq_of_beq h <;> cases e <;> exact absurd digit (by decide)
      | _ => rfl

/-- spec 016 FR2: an address type and limits, which memories and tables have in common: where no further number follows them, they are read to their end. -/
theorem sized_iff {ns rest : List Node} (ok : OkAll ns) {a : AddrType} {lim : Limits} (behind : numberFirst rest = false) :
    Reads (limits (addrtype ns).2) (lim, rest) ∧ (addrtype ns).1 = a ↔ ∃ ms us vs, ns = ms ++ rest ∧ wordsOf ms = us ++ vs ∧ Spec.Taddrtype us a ∧ Spec.Tlimits vs lim := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨ms, e, g, _⟩ := (addrtype_iff ok (a := (addrtype ns).1) (rest := (addrtype ns).2)).mp rfl
    have ok' : OkAll (addrtype ns).2 := by rw [e] at ok; exact (okAll_append.mp ok).2
    obtain ⟨ms', e', g', _⟩ := (limits_iff ok').mp h
    exact ⟨ms ++ ms', _, _, by rw [e, e', List.append_assoc], wordsOf_append .., g, g'⟩
  · rintro ⟨ms, us, vs, rfl, e, g, g'⟩
    obtain ⟨okm, okr⟩ := okAll_append.mp ok
    obtain ⟨ms₁, ms₂, rfl, rfl, rfl⟩ := nodes_cut okm (address_balanced g) e
    obtain ⟨ok₁, ok₂⟩ := okAll_append.mp okm
    obtain ⟨w, ⟨n, hw⟩, first⟩ := limits_least g'
    have h := (addrtype_iff ok (a := a) (rest := ms₂ ++ rest)).mpr ⟨ms₁, by rw [List.append_assoc], g, fun _ => number_no_address ok₂ hw first⟩
    rw [h]
    exact ⟨(limits_iff (okAll_append.mpr ⟨ok₂, okr⟩)).mpr ⟨ms₂, rfl, g', fun _ => behind⟩, rfl⟩

/-- spec 016 FR2: the type of a memory, up to the end of its brackets. -/
theorem memtype_iff {I : IdCtxt} {ns : List Node} (ok : OkAll ns) {mt : MemType} : Reads (memtype ns) (mt, []) ↔ Spec.Tmemtype_ I (wordsOf ns) mt := by
  have unfolded : memtype ns = limits (addrtype ns).2 >>= fun p => match p.2 with
      | .atom ⟨"shared", .word, _⟩ :: rest => pure (.PAGE (addrtype ns).1 p.1 (some .SHARED), rest)
      | _ => pure (.PAGE (addrtype ns).1 p.1 none, p.2) := rfl
  rw [unfolded, reads_bind steady_limits]
  constructor
  · rintro ⟨⟨lim, rest⟩, h, h'⟩
    have h' : Reads (match rest with
      | .atom ⟨"shared", .word, _⟩ :: rest => pure (.PAGE (addrtype ns).1 lim (some .SHARED), rest)
      | _ => pure (.PAGE (addrtype ns).1 lim none, rest)) (mt, []) := h'
    split at h'
    · next source rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reads_pure.mp h')
      obtain ⟨ms, us, vs, rfl, e, g, g'⟩ := (sized_iff ok rfl).mp ⟨h, rfl⟩
      rw [wordsOf_append, e]
      exact .PAGE_SHARED g g'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reads_pure.mp h')
      obtain ⟨ms, us, vs, e', e, g, g'⟩ := (sized_iff ok rfl).mp ⟨h, rfl⟩
      obtain rfl : ns = ms := by simpa using e'
      rw [e]
      exact .PAGE g g'
  · intro g
    generalize e : wordsOf ns = us at g
    cases g with
    | PAGE g g' =>
      obtain ⟨h, rfl⟩ := (sized_iff ok (rest := []) rfl).mpr ⟨ns, _, _, by simp, e, g, g'⟩
      exact ⟨(_, []), h, reads_pure.mpr rfl⟩
    | PAGE_SHARED g g' =>
      obtain ⟨ms, r, rfl, e₁, e₂⟩ := nodes_cut ok ((address_balanced g).append (limits_balanced g')) e
      obtain ⟨_, okr⟩ := okAll_append.mp ok
      obtain ⟨t, rfl, ht, okt⟩ := atom_of okr e₂
      have hk := letter_kind okt (by rw [ht]; decide)
      obtain ⟨text, kind, source⟩ := t
      obtain rfl : kind = .word := hk
      obtain rfl : text = "shared" := ht
      obtain ⟨h, rfl⟩ := (sized_iff ok (rest := [.atom ⟨"shared", .word, source⟩]) rfl).mpr ⟨ms, _, _, rfl, e₁, g, g'⟩
      exact ⟨(_, [.atom ⟨"shared", .word, source⟩]), h, reads_pure.mpr rfl⟩

/-- No number begins a reference type. -/
theorem reference_no_number {I : IdCtxt} {n : Node} {rt : RefType} (g : Spec.Treftype_ I n.words rt) (rest : List Node) : numberFirst (n :: rest) = false := by
  cases n with
  | list _ _ => rfl
  | atom t =>
    have letter := short_letter (show Spec.Treftype_ I [t.text] rt from g)
    obtain ⟨text, kind, source⟩ := t
    cases kind with
    | word =>
      show (nat? text.toList).isSome = false
      cases h : nat? text.toList with
      | none => rfl
      | some k =>
        obtain ⟨d, cs, e, digit⟩ : ∃ d cs, text.toList = d :: cs ∧ (digit? d).isSome := by
          rcases nat_iff.mp h with h | ⟨cs, e, _⟩
          · obtain ⟨d, cs, n, e, hd⟩ := number_head (num_iff.mpr h); exact ⟨d, cs, e, by simp [hd]⟩
          · exact ⟨_, _, e, by decide⟩
        have letter : (text.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true := letter
        rw [e] at letter
        have low : 'a' ≤ d := by have := (Bool.and_eq_true_iff.mp (show ('a' ≤ d && d ≤ 'z') = true from letter)).1; exact of_decide_eq_true this
        have a : 97 ≤ d.toNat := by rw [Char.le_def] at low; exact low
        unfold digit? at digit
        split at digit
        · omega
        · cases digit
    | _ => rfl

/-- spec 016 FR2: the type of a table: its reference type ends it. -/
theorem tabletype_iff {s : Scope} {I : IdCtxt} (same : s.types = I.TYPES) (once : Once I.TYPES) {ns rest : List Node} (ok : OkAll ns) {tt : TableType} :
    Reads (tabletype s ns) (tt, rest) ↔ ∃ ms, ns = ms ++ rest ∧ Spec.Ttabletype_ I (wordsOf ms) tt := by
  have unfolded : tabletype s ns = limits (addrtype ns).2 >>= fun p => reftype s p.2 >>= fun q => pure (.mk (addrtype ns).1 p.1 q.1, q.2) := rfl
  rw [unfolded, reads_bind steady_limits]
  constructor
  · rintro ⟨⟨lim, r⟩, h, h'⟩
    obtain ⟨⟨rt, r'⟩, h'', h'⟩ := (reads_bind steady_reftype).mp h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reads_pure.mp h')
    have okr : OkAll r := by
      obtain ⟨ms, e, _⟩ := (limits_iff (by
        obtain ⟨ms, e, _⟩ := (addrtype_iff ok (a := (addrtype ns).1) (rest := (addrtype ns).2)).mp rfl
        rw [e] at ok; exact (okAll_append.mp ok).2)).mp h
      obtain ⟨ms', e', _⟩ := (addrtype_iff ok (a := (addrtype ns).1) (rest := (addrtype ns).2)).mp rfl
      rw [e', e] at ok; exact (okAll_append.mp (okAll_append.mp ok).2).2
    obtain ⟨n, rfl, g''⟩ := (reftype_iff same once okr).mp h''
    obtain ⟨ms, us, vs, rfl, e, g, g'⟩ := (sized_iff ok (reference_no_number g'' _)).mp ⟨h, rfl⟩
    refine ⟨ms ++ [n], by simp, ?_⟩
    rw [wordsOf_append, e, show wordsOf [n] = n.words from by simp [wordsOf]]
    exact .mk g g' g''
  · rintro ⟨ms, rfl, g⟩
    generalize e : wordsOf ms = us at g
    obtain ⟨okm, okr⟩ := okAll_append.mp ok
    cases g with
    | mk g g' g'' =>
      obtain ⟨ms₁, ms₂, rfl, e₁, e₂⟩ := nodes_cut okm ((address_balanced g).append (limits_balanced g')) e
      obtain ⟨_, ok₂⟩ := okAll_append.mp okm
      obtain ⟨n, rfl⟩ := (ref_one g'').2.2 ms₂ ok₂ e₂
      obtain rfl : n.words = _ := by simpa [wordsOf] using e₂
      obtain ⟨h, rfl⟩ := (sized_iff ok (rest := n :: rest) (reference_no_number g'' _)).mpr ⟨ms₁, _, _, by simp, e₁, g, g'⟩
      have okn : OkAll (n :: rest) := ⟨ok₂.1, okr⟩
      exact ⟨(_, n :: rest), h, (reads_bind steady_reftype).mpr ⟨(_, rest), (reftype_iff same once okn).mpr ⟨n, rfl, g''⟩, reads_pure.mpr rfl⟩⟩

end Wasm.Text
