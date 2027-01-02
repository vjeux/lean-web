import Wasm.Text.Ordered
import Wasm.Text.Parser
import Wasm.Text.Implicit

/-!
# The type uses without an index are found where the text has them

`Uses` says it of tokens, in the order in which abbreviations are expanded, and the reader walks over nodes (spec 016 FR2).
-/

namespace Wasm.Text

variable {ns ms rest : List Node} {ts us x y : List String} {w : String} {ps qs : List Place}

/-- A type use as the tokens have it. -/
def place (u : Use) : Place := (u.1, wordsOf u.2)

/-! ## Each text has one list of them -/

theorem optional_unique {G : String → Prop} (h : Optional G x ts) (h' : Optional G y us) (e : x ++ ts = y ++ us) : x = y ∧ ts = us := by
  rcases h with ⟨t, rfl, g⟩ | ⟨rfl, no⟩ <;> rcases h' with ⟨t', rfl, g'⟩ | ⟨rfl, no'⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact ⟨rfl, rfl⟩
  · exact absurd g (no' t ts e.symm)
  · exact absurd g' (no t' us e)
  · exact ⟨rfl, e⟩

theorem words_apart (h : w ∈ callWords) : w ∉ blockWords := by
  simp only [callWords, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

theorem beforeType_unique (h : BeforeType w x ts) (h' : BeforeType w y us) (e : x ++ ts = y ++ us) : ts = us := by
  rcases h with ⟨c, h⟩ | ⟨b, h⟩ <;> rcases h' with ⟨c', h'⟩ | ⟨b', h'⟩
  · exact (optional_unique h h' e).2
  · exact absurd b' (words_apart c)
  · exact absurd b (words_apart c')
  · exact (optional_unique h h' e).2

theorem asks_unique (h : Asks w ts ps) (h' : Asks w ts qs) : ps = qs := by
  have some_ {x ts : List String} (b : BeforeType w x ts) (c : w ∉ callWords) (d : w ∉ blockWords) : False := b.elim (fun h => c h.1) fun h => d h.1
  generalize e : ts = us at h'
  cases h with
  | other c b => cases h' with
    | other _ _ => rfl
    | index b' _ => exact (some_ b' c b).elim
    | use b' _ => exact (some_ b' c b).elim
  | index b t => cases h' with
    | other c b' => exact (some_ b c b').elim
    | index _ _ => rfl
    | use b' t' => rw [beforeType_unique b b' e] at t; exact absurd t t'
  | use b t => cases h' with
    | other c b' => exact (some_ b c b').elim
    | index b' t' => rw [beforeType_unique b b' e] at t; exact absurd t' t
    | use b' _ => rw [beforeType_unique b b' e]

theorem uses_balanced (h : Uses ts ps) : Balanced ts := by
  induction h with
  | nil => exact balanced_nil
  | word hw _ _ ih => exact (balanced_word hw).append ih
  | group _ _ _ ih ih' => have := (balanced_group ih).append ih'; simpa using this
  | @folded w ts rest us vs ws c _ _ _ ih ih' =>
    have hw : w ≠ "(" ∧ w ≠ ")" := by
      simp only [callWords, List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl <;> decide
    have := (balanced_group ((balanced_word hw).append ih)).append ih'; simpa using this
  | if_ _ _ _ _ _ _ ih ih' ih'' => have := (balanced_group ((balanced_word (t := "if") (by decide)).append (ih.append ih'))).append ih''; simpa using this

theorem then_unique {a b c d : List String} (ha : Balanced a) (hb : Balanced b) (na : NoThen a) (nb : NoThen b) (hc : c = [] ∨ ["(", "then"] <+: c) (hd : d = [] ∨ ["(", "then"] <+: d) (e : a ++ c = b ++ d) : a = b ∧ c = d := by
  have one {a b c d : List String} (ha : Balanced a) (hb : Balanced b) (nb : NoThen b) (hc : c = [] ∨ ["(", "then"] <+: c) {z : List String} (e₁ : b = a ++ z) (e₂ : c = z ++ d) : z = [] := by
    cases z with
    | nil => rfl
    | cons z₁ z =>
      rcases hc with rfl | ⟨more, h⟩
      · cases e₂
      · rw [← h] at e₂
        have e₃ := List.cons.inj e₂
        obtain rfl : "(" = z₁ := e₃.1
        have e₄ := e₃.2
        have bz : Balanced ("(" :: z) := balanced_cut (e₁ ▸ hb) ha
        cases z with
        | nil => have := bz.1; simp at this
        | cons z₂ z =>
          have e₅ := (List.cons.inj e₄).1
          subst e₅
          exact absurd ha (nb a z e₁)
  rcases List.append_eq_append_iff.mp e with ⟨z, e₁, e₂⟩ | ⟨z, e₁, e₂⟩
  · obtain rfl := one ha hb nb hc e₁ e₂
    exact ⟨by simpa using e₁.symm, by simpa using e₂⟩
  · obtain rfl := one hb ha na hd e₁ e₂
    exact ⟨by simpa using e₁, by simpa using e₂.symm⟩

theorem uses_unique (h : Uses ts ps) (h' : Uses ts qs) : ps = qs := by
  induction h generalizing qs with
  | nil => cases h'; rfl
  | @word w ts us vs hw a _ ih =>
    generalize e : w :: ts = zs at h'
    cases h' with
    | nil => cases e
    | word _ a' u' => obtain ⟨rfl, rfl⟩ := List.cons.inj e; rw [asks_unique a a', ih u']
    | group _ _ _ => exact absurd (List.cons.inj e).1 hw.1
    | folded _ _ _ _ => exact absurd (List.cons.inj e).1 hw.1
    | if_ _ _ _ _ _ _ => exact absurd (List.cons.inj e).1 hw.1
  | @group ts rest us vs no u u' ih ih' =>
    generalize e : "(" :: (ts ++ ")" :: rest) = zs at h'
    cases h' with
    | nil => cases e
    | word hw _ _ => exact absurd (List.cons.inj e).1.symm hw.1
    | group _ v v' =>
      obtain ⟨rfl, rfl⟩ := bracket_cut (uses_balanced u) (uses_balanced v) (List.cons.inj e).2
      rw [ih v, ih' v']
    | @folded w ts' rest' _ _ _ c _ v _ =>
      have hw : w ≠ "(" ∧ w ≠ ")" := by
        simp only [callWords, List.mem_cons, List.not_mem_nil, or_false] at c
        rcases c with rfl | rfl <;> decide
      obtain ⟨rfl, _⟩ := bracket_cut (b := w :: ts') (uses_balanced u) ((balanced_word hw).append (uses_balanced v)) (List.cons.inj e).2
      exact absurd c (no w ts' rfl).1
    | @if_ before after rest' _ _ _ _ _ _ _ v v' _ =>
      obtain ⟨rfl, _⟩ := bracket_cut (b := "if" :: (before ++ after)) (uses_balanced u) ((balanced_word (t := "if") (by decide)).append ((uses_balanced v).append (uses_balanced v'))) (y := rest') (by rw [(List.cons.inj e).2]; simp)
      exact absurd rfl (no "if" _ rfl).2
  | @folded w ts rest us vs ws c a u u' ih ih' =>
    have hw : w ≠ "(" ∧ w ≠ ")" := by
      simp only [callWords, List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl <;> decide
    generalize e : "(" :: w :: (ts ++ ")" :: rest) = zs at h'
    cases h' with
    | nil => cases e
    | word hw _ _ => exact absurd (List.cons.inj e).1.symm hw.1
    | group no v _ =>
      obtain ⟨rfl, _⟩ := bracket_cut (a := w :: ts) ((balanced_word hw).append (uses_balanced u)) (uses_balanced v) (List.cons.inj e).2
      exact absurd c (no w ts rfl).1
    | folded _ a' v v' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (List.cons.inj e).2
      obtain ⟨rfl, rfl⟩ := bracket_cut (uses_balanced u) (uses_balanced v) e₁
      rw [asks_unique a a', ih v, ih' v']
    | if_ _ _ _ _ _ _ =>
      obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj e).2
      exact absurd c (by decide)
  | @if_ before after rest us vs ws xs no hc a u u' u'' ih ih' ih'' =>
    have b : Balanced ("if" :: (before ++ after)) := (balanced_word (t := "if") (by decide)).append ((uses_balanced u).append (uses_balanced u'))
    generalize e : "(" :: "if" :: (before ++ (after ++ ")" :: rest)) = zs at h'
    cases h' with
    | nil => cases e
    | word hw _ _ => exact absurd (List.cons.inj e).1.symm hw.1
    | group no' v _ =>
      obtain ⟨rfl, _⟩ := bracket_cut (x := rest) b (uses_balanced v) (by rw [← (List.cons.inj e).2]; simp)
      exact absurd rfl (no' "if" _ rfl).2
    | folded c _ _ _ =>
      obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj e).2
      exact absurd c (by decide)
    | @if_ before' after' rest' _ _ _ _ no' hc' a' v v' v'' =>
      obtain ⟨e₁, rfl⟩ := bracket_cut (a := before ++ after) (b := before' ++ after') ((uses_balanced u).append (uses_balanced u')) ((uses_balanced v).append (uses_balanced v')) (by simpa using (List.cons.inj (List.cons.inj e).2).2)
      obtain ⟨rfl, rfl⟩ := then_unique (uses_balanced u) (uses_balanced v) no no' hc hc' e₁
      rw [asks_unique a a', ih v, ih' v', ih'' v'']

/-! ## The reader finds it -/

theorem isIndex_iff {t : Token} (ok : t.Ok) (rest : List Node) : isIndex (.atom t :: rest) = true ↔ IsIndex t.text := by
  obtain ⟨text, kind, source⟩ := t
  constructor
  · intro h
    cases kind with
    | id nm => exact .inl ⟨nm, ok⟩
    | word =>
      have h : (nat? text.toList).isSome = true := h
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
      refine .inr ⟨n + 1, BitVec.ofNat (n + 1) n, uN_iff.mpr ?_⟩
      rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))]
    | _ => cases h
  · rintro (⟨nm, h⟩ | ⟨N, n, h⟩)
    · have e : kind = .id nm := id_kind ok h
      subst e; rfl
    · obtain ⟨d, cs, e, hd⟩ := uN_head h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := digit_plain hd
      have e : kind = .word := word_kind ok e h₁ h₂ h₃ h₄
      subst e
      show (nat? text.toList).isSome = true
      rw [uN_iff.mp h]; rfl

/-- What the reader takes for an index or an identifier in front of a type, and what stands there. -/
theorem id_optional (ok : OkAll ns) : ∃ x, wordsOf ns = x ++ wordsOf (behindId ns) ∧ IdOrNone x (wordsOf (behindId ns)) ∧ OkAll (behindId ns) := by
  cases h : (id? ns).1 with
  | none =>
    have e : behindId ns = ns := by unfold behindId; rw [id_rest h]
    rw [e]
    refine ⟨[], rfl, .inr ⟨rfl, ?_⟩, ok⟩
    rintro t more e' ⟨nm, g⟩
    cases ns with
    | nil => cases e'
    | cons n ns =>
      cases n with
      | atom u =>
        obtain ⟨rfl, _⟩ := List.cons.inj (show u.text :: wordsOf ns = t :: more from e')
        have := (id_first ok).mpr ⟨u, rfl, g⟩
        rw [this] at h; cases h
      | list source inside =>
        obtain ⟨rfl, _⟩ := List.cons.inj ((words_list ..).symm.trans e')
        exact (id_word g).1 rfl
  | some nm =>
    obtain ⟨t, e, g⟩ := (id_first (rest := behindId ns) ok).mp (Prod.ext h rfl)
    have ok' : OkAll (.atom t :: behindId ns) := e ▸ ok
    exact ⟨[t.text], congrArg wordsOf e, .inl ⟨t.text, rfl, nm, g⟩, ok'.2⟩

theorem index_optional (ok : OkAll ns) : ∃ x, wordsOf ns = x ++ wordsOf (if isIndex ns then ns.drop 1 else ns) ∧ Optional IsIndex x (wordsOf (if isIndex ns then ns.drop 1 else ns)) ∧ OkAll (if isIndex ns then ns.drop 1 else ns) := by
  by_cases h : isIndex ns = true
  · rw [ite_eq_left h]
    cases ns with
    | nil => cases h
    | cons n ns =>
      cases n with
      | atom t => exact ⟨[t.text], rfl, .inl ⟨t.text, rfl, (isIndex_iff ok.1.1 ns).mp h⟩, ok.2⟩
      | list source inside => cases h
  · rw [ite_eq_right h]
    refine ⟨[], rfl, .inr ⟨rfl, ?_⟩, ok⟩
    intro t more e g
    cases ns with
    | nil => cases e
    | cons n ns =>
      cases n with
      | atom u =>
        obtain ⟨rfl, _⟩ := List.cons.inj (show u.text :: wordsOf ns = t :: more from e)
        exact h ((isIndex_iff ok.1.1 ns).mpr g)
      | list source inside =>
        obtain ⟨rfl, _⟩ := List.cons.inj ((words_list ..).symm.trans e)
        rcases g with ⟨nm, g⟩ | ⟨N, n, g⟩
        · exact (id_word g).1 rfl
        · exact (unsigned_word g).1 rfl

theorem type_there' {word : String} (ok : OkAll ns) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : (group? word ns).isSome = true ↔ ["(", word] <+: wordsOf ns := by
  have := group_none (word := word) ok letter
  constructor
  · intro h; exact Classical.byContradiction fun no => by rw [this.mpr no] at h; cases h
  · intro h
    cases hg : group? word ns with
    | some _ => rfl
    | none => exact absurd h (this.mp hg)

theorem type_there (ok : OkAll ns) : (group? "type" ns).isSome = true ↔ ["(", "type"] <+: wordsOf ns := type_there' ok (by decide)

/-- spec 016 FR2: an instruction has a type use without an index where the reader finds one. -/
theorem asks_found (ok : OkAll ns) : Asks w (wordsOf ns) ((useBehind w ns).toList.map place) := by
  have case_ {isBlock : Bool} {x : List String} {ms : List Node} (ok : OkAll ms) (e : wordsOf ns = x ++ wordsOf ms) (b : BeforeType w x (wordsOf ms)) (hb : decide (w ∈ blockWords) = isBlock) :
      Asks w (wordsOf ns) ((if (group? "type" ms).isSome then none else some (isBlock, ms) : Option Use).toList.map place) := by
    rw [e]
    by_cases h : (group? "type" ms).isSome = true
    · rw [ite_eq_left h]; exact .index b ((type_there ok).mp h)
    · rw [ite_eq_right h]; subst hb; exact .use b fun t => h ((type_there ok).mpr t)
  unfold useBehind
  by_cases c : w = "call_indirect" ∨ w = "return_call_indirect"
  · rw [ite_eq_left c]
    have c : w ∈ callWords := by simpa [callWords] using c
    obtain ⟨x, e, o, okm⟩ := index_optional ok
    exact case_ okm e (.inl ⟨c, o⟩) (decide_eq_false (words_apart c))
  · rw [ite_eq_right c]
    by_cases b : w = "block" ∨ w = "loop" ∨ w = "if" ∨ w = "try_table" ∨ w = "try"
    · rw [ite_eq_left b]
      have b : w ∈ blockWords := by simpa [blockWords] using b
      obtain ⟨x, e, o, okm⟩ := id_optional ok
      exact case_ okm e (.inr ⟨b, o⟩) (decide_eq_true b)
    · rw [ite_eq_right b]
      exact .other (by simpa [callWords] using c) (by simpa [blockWords] using b)

theorem noThen_nil : NoThen [] := fun a b e => by cases (List.append_eq_nil_iff.mp e.symm).2

theorem noThen_word {ts : List String} (hw : w ≠ "(" ∧ w ≠ ")") (h : NoThen ts) : NoThen (w :: ts) := by
  intro a b e ba
  cases a with
  | nil => exact hw.1 (List.cons.inj e).1
  | cons v a =>
    obtain ⟨rfl, e₁⟩ := List.cons.inj e
    exact h a b e₁ (balanced_cut (a := [w]) ba (balanced_word hw))

theorem noThen_group {inner ts : List String} (bi : Balanced inner) (no : ∀ more, inner ≠ "then" :: more) (h : NoThen ts) : NoThen ("(" :: (inner ++ ")" :: ts)) := by
  intro a b e ba
  cases a with
  | nil =>
    have e₁ : inner ++ ")" :: ts = "then" :: b := (List.cons.inj e).2
    cases inner with
    | nil => exact absurd (List.cons.inj e₁).1 (by decide)
    | cons v inner => exact no inner (by rw [(List.cons.inj e₁).1])
  | cons v a =>
    obtain ⟨rfl, e₁⟩ := List.cons.inj e
    -- What is balanced and begins with this bracket has all of it.
    obtain ⟨c, hc⟩ : ∃ c, "(" :: a = ("(" :: (inner ++ [")"])) ++ c := by
      obtain ⟨ns, ok, rfl⟩ := nodes_for bi
      exact node_whole (n := .list [] ns) ok (a := "(" :: a) (b := "(" :: "then" :: b) (rest := ts) ba (by simp) (by show _ = "(" :: (wordsOf ns ++ [")"]) ++ ts; rw [← e]; simp)
    have bc := balanced_cut (hc ▸ ba) (balanced_group bi)
    have e' : ("(" :: (inner ++ [")"])) ++ (c ++ "(" :: "then" :: b) = ("(" :: (inner ++ [")"])) ++ ts := by rw [← List.append_assoc, ← hc]; simpa using e.symm
    exact h c b (List.append_cancel_left e').symm bc

/-- What the reader has found, the last one first. -/
def places (us : List Use) : List Place := us.reverse.map place

theorem places_append (us vs : List Use) : places (us ++ vs) = places vs ++ places us := by simp [places]

theorem places_own (o : Option Use) : places o.toList = o.toList.map place := by cases o <;> rfl

/-- The uses of a node in brackets, in front of whatever follows it. -/
def InNode (n : Node) (us : List Use) : Prop := ∀ {rest : List String} {qs : List Place}, Uses rest qs → Uses (n.words ++ rest) (places us ++ qs)

theorem uses_atom {t : Token} (ok : OkAll (.atom t :: ns)) {us : List Use} (h : Uses (wordsOf ns) (places us)) : Uses (wordsOf (.atom t :: ns)) (places (us ++ (useBehind t.text ns).toList)) := by
  rw [places_append, places_own]; exact .word ok.1.2 (asks_found ok.2) h

theorem group_then {source : List Char} {inside : List Node} (ok : OkAll inside) : isNoThen (.list source inside) = false ↔ ∃ more, wordsOf inside = "then" :: more := by
  have h := type_there' (word := "then") (ns := [.list source inside]) ⟨ok, trivial⟩ (by decide)
  have e₀ : isNoThen (.list source inside) = false ↔ (group? "then" [.list source inside]).isSome = true := by unfold isNoThen; cases group? "then" [.list source inside] <;> simp
  rw [e₀, h, words_list]
  constructor
  · rintro ⟨more, e⟩
    have e₁ : "then" :: more = wordsOf inside ++ ")" :: wordsOf [] := (List.cons.inj e).2
    cases hw : wordsOf inside with
    | nil => rw [hw] at e₁; exact absurd (List.cons.inj e₁).1 (by decide)
    | cons w ws => rw [hw] at e₁; exact ⟨ws, by rw [(List.cons.inj e₁).1]⟩
  · rintro ⟨more, e⟩; rw [e]; exact ⟨more ++ ")" :: wordsOf [], rfl⟩

theorem before_then : (ns : List Node) → OkAll ns → NoThen (wordsOf (ns.takeWhile isNoThen))
  | [], _ => noThen_nil
  | .atom t :: ns, ok => noThen_word ok.1.2 (before_then ns ok.2)
  | .list source inside :: ns, ok => by
    rw [List.takeWhile_cons]
    by_cases h : isNoThen (.list source inside) = true
    · rw [ite_eq_left h]
      have := noThen_group (balanced_all _ ok.1) (fun more e => absurd h (by rw [(group_then (source := source) ok.1).mpr ⟨more, e⟩]; decide)) (before_then ns ok.2)
      simpa [wordsOf, Node.words] using this
    · rw [ite_eq_right h]; exact noThen_nil

theorem after_then : (ns : List Node) → OkAll ns → wordsOf (ns.dropWhile isNoThen) = [] ∨ ["(", "then"] <+: wordsOf (ns.dropWhile isNoThen)
  | [], _ => .inl rfl
  | .atom t :: ns, ok => after_then ns ok.2
  | .list source inside :: ns, ok => by
    rw [List.dropWhile_cons]
    by_cases h : isNoThen (.list source inside) = true
    · rw [ite_eq_left h]; exact after_then ns ok.2
    · rw [ite_eq_right h]
      obtain ⟨more, e⟩ := (group_then (source := source) ok.1).mp (by simpa using h)
      rw [words_list, e]; exact .inr ⟨more ++ ")" :: wordsOf ns, rfl⟩

mutual
theorem node_found : (n : Node) → n.Ok → (∀ t, n ≠ .atom t) → (acc : List Use) → ∃ us, n.uses acc = us ++ acc ∧ InNode n us
  | .atom t, _, no, _ => absurd rfl (no t)
  | .list source [], _, _, acc => ⟨[], by rw [Node.uses]; rfl, fun h => .group (us := []) (fun _ _ e => by cases e) .nil h⟩
  | .list source (.list source' inner :: rest), ok, _, acc => by
    obtain ⟨us, e, h⟩ := node_found (.list source' inner) ok.1 (fun t => by simp) acc
    obtain ⟨vs, e', h'⟩ := all_found rest ok.2 (us ++ acc)
    refine ⟨vs ++ us, by rw [Node.uses, e, e', List.append_assoc], fun {ws qs} hq => ?_⟩
    have inner_ : Uses (wordsOf (.list source' inner :: rest)) (places (vs ++ us)) := by rw [places_append]; exact h h'
    have := Uses.group (ts := wordsOf (.list source' inner :: rest)) (rest := ws) (fun w more e => by rw [words_list] at e; obtain ⟨rfl, _⟩ := List.cons.inj e; decide) inner_ hq
    simpa [Node.words] using this
  | .list source (.atom t :: rest), ok, _, acc => by
    have node (ws : List String) : (Node.list source (.atom t :: rest)).words ++ ws = "(" :: t.text :: (wordsOf rest ++ ")" :: ws) := by simp [Node.words, wordsOf]
    rw [Node.uses]
    by_cases c : t.text = "call_indirect" ∨ t.text = "return_call_indirect"
    · rw [ite_eq_left c]
      obtain ⟨us, e, h⟩ := all_found rest ok.2 acc
      refine ⟨(useBehind t.text rest).toList ++ us, by rw [e, List.append_assoc], fun {ws qs} hq => ?_⟩
      rw [node, places_append, places_own, List.append_assoc]
      exact .folded (by simpa [callWords] using c) (asks_found ok.2) h hq
    · rw [ite_eq_right c]
      by_cases i : t.text = "if"
      · rw [ite_eq_left i]
        have cut : rest.takeWhile isNoThen ++ rest.dropWhile isNoThen = rest := List.takeWhile_append_dropWhile
        obtain ⟨ok₁, ok₂⟩ := okAll_append.mp (cut.symm ▸ ok.2 : OkAll (rest.takeWhile isNoThen ++ rest.dropWhile isNoThen))
        obtain ⟨us, e, h₁⟩ := all_found (rest.takeWhile isNoThen) ok₁ acc
        obtain ⟨vs, e', h₂⟩ := all_found (rest.dropWhile isNoThen) ok₂ ((useBehind t.text rest).toList ++ (us ++ acc))
        have ew : wordsOf rest = wordsOf (rest.takeWhile isNoThen) ++ wordsOf (rest.dropWhile isNoThen) := by rw [← wordsOf_append, cut]
        refine ⟨vs ++ ((useBehind t.text rest).toList ++ us), by rw [e, e']; simp, fun {ws qs} hq => ?_⟩
        have own := asks_found (w := "if") ok.2
        rw [ew] at own
        have := Uses.if_ (before_then rest ok.2) (after_then rest ok.2) own h₁ h₂ hq
        rw [node, places_append, places_append, places_own, i, ew]
        simpa using this
      · rw [ite_eq_right i]
        obtain ⟨us, e, h⟩ := all_found rest ok.2 ((useBehind t.text rest).toList ++ acc)
        refine ⟨us ++ (useBehind t.text rest).toList, by rw [e, List.append_assoc], fun {ws qs} hq => ?_⟩
        rw [node]
        exact Uses.group (ts := t.text :: wordsOf rest) (fun w more e => by obtain ⟨rfl, _⟩ := List.cons.inj e; exact ⟨by simpa [callWords] using c, i⟩) (uses_atom ok h) hq
termination_by n => sizeOf n
decreasing_by
  all_goals simp_wf
  all_goals have h₁ := takeWhile_size isNoThen rest
  all_goals have h₂ := dropWhile_size isNoThen rest
  all_goals omega
/-- spec 016 FR2: the type uses without an index among instructions are found, in the order in which they are expanded. -/
theorem all_found : (ns : List Node) → OkAll ns → (acc : List Use) → ∃ us, usesAll acc ns = us ++ acc ∧ Uses (wordsOf ns) (places us)
  | [], _, acc => ⟨[], by rw [usesAll]; rfl, .nil⟩
  | .atom t :: ns, ok, acc => by
    obtain ⟨us, e, h⟩ := all_found ns ok.2 ((useBehind t.text ns).toList ++ acc)
    exact ⟨us ++ (useBehind t.text ns).toList, by rw [usesAll, e, List.append_assoc], uses_atom ok h⟩
  | .list source inside :: ns, ok, acc => by
    obtain ⟨us, e, h⟩ := node_found (.list source inside) ok.1 (fun t => by simp) acc
    obtain ⟨vs, e', h'⟩ := all_found ns ok.2 (us ++ acc)
    exact ⟨vs ++ us, by rw [usesAll, e, e', List.append_assoc], by rw [places_append]; exact h h'⟩
termination_by ns => sizeOf ns
end

/-! ## Those of declarations -/

theorem hasUse_found (ok : OkAll ns) : HasUse (wordsOf ns) ((useOf ns).map place) := by
  unfold useOf
  by_cases h : (group? "type" ns).isSome = true
  · rw [ite_eq_left h]; exact .inl ⟨(type_there ok).mp h, rfl⟩
  · rw [ite_eq_right h]; exact .inr ⟨fun t => h ((type_there ok).mpr t), rfl⟩

/-- The type use of an external type is found, where the words are those of one. -/
theorem externUse_found (ok : OkAll ns) {name : Option Name} {J : IdCtxt} {xt : ExternType} (g : ExternalIs J (wordsOf ns) name xt) : ExternUses (wordsOf ns) ((externUse ns).map place) := by
  have whole := externalIs_whole g
  obtain ⟨n, rfl, _⟩ := one_node ok whole rfl
  cases n with
  | atom t => exact absurd (externalIs_first g) (by rintro ⟨more, e⟩; exact ok.1.2.1 (List.cons.inj e).1)
  | list source inside =>
    generalize eu : wordsOf [Node.list source inside] = us at g
    cases g with
    | @mk k ids vs _ _ h g =>
      cases inside with
      | nil => rw [words_list] at eu; exact absurd (List.cons.inj (List.cons.inj eu).2).1.symm k.noBracket.2
      | cons n rest =>
        have oki : OkAll (n :: rest) := ok.1
        cases n with
        | list source' inner => rw [words_list, words_list] at eu; exact absurd (List.cons.inj (List.cons.inj eu).2).1.symm k.noBracket.1
        | atom t =>
          have eu' : "(" :: t.text :: (wordsOf rest ++ [")"]) = "(" :: k.word :: (ids ++ (vs ++ [")"])) := by rw [← eu, words_list, words_atom, words_nil]; rfl
          obtain ⟨ew, e⟩ := words_split eu'
          have shape : "(" :: k.word :: (ids ++ (vs ++ [")"])) = "(" :: t.text :: (wordsOf rest ++ [")"]) := eu'.symm
          rw [shape]
          show ExternUses _ (List.map place (if t.text = "func" ∨ t.text = "tag" then useOf (behindId rest) else []))
          by_cases f : t.text = "func" ∨ t.text = "tag"
          · rw [ite_eq_left f]
            obtain ⟨x, ex, hx, okx⟩ := id_optional oki.2
            rw [ex, List.append_assoc]
            exact .function (by simpa using f) hx (balanced_all _ okx) (hasUse_found okx)
          · rw [ite_eq_right f]
            refine .other ?_ (balanced_all _ oki.2)
            rw [ew] at f ⊢
            cases k <;> first | decide | exact absurd (by decide) f

theorem balanced_optional {G : String → Prop} (no : ∀ t, G t → t ≠ "(" ∧ t ≠ ")") (h : Optional G x ts) : Balanced x := by
  rcases h with ⟨t, rfl, g⟩ | ⟨rfl, _⟩
  · exact balanced_word (no t g)
  · exact balanced_nil

theorem id_optional_balanced (h : IdOrNone x ts) : Balanced x := balanced_optional (fun _ ⟨_, g⟩ => id_word g) h

theorem IsName.word {w : String} (h : IsName w) : w ≠ "(" ∧ w ≠ ")" := by obtain ⟨nm, h⟩ := h; exact name_word h

theorem externUses_shape (h : ExternUses ts ps) : Balanced ts ∧ ∃ w more, ts = "(" :: w :: more ∧ w ≠ "item" := by
  cases h with
  | @function w x ts us hw hx b _ =>
    have hw' : w ≠ "(" ∧ w ≠ ")" ∧ w ≠ "item" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
    have := group_part (word := w) ⟨hw'.1, hw'.2.1⟩ ((id_optional_balanced hx).append b)
    exact ⟨by simpa using this, w, _, rfl, hw'.2.2⟩
  | @other w ts hw b =>
    have hw' : w ≠ "(" ∧ w ≠ ")" ∧ w ≠ "item" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> decide
    exact ⟨group_part ⟨hw'.1, hw'.2.1⟩ b, w, _, rfl, hw'.2.2⟩

theorem hasUse_unique (h : HasUse ts ps) (h' : HasUse ts qs) : ps = qs := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rcases h' with ⟨t', rfl⟩ | ⟨t', rfl⟩
  · rfl
  · exact absurd t t'
  · exact absurd t' t
  · rfl

theorem externUses_unique (h : ExternUses ts ps) (h' : ExternUses ts qs) : ps = qs := by
  generalize e : ts = us at h'
  cases h with
  | @function w x ts _ hw hx _ hu =>
    cases h' with
    | @function w' x' ts' _ _ hx' _ hu' =>
      obtain ⟨_, e₁⟩ := words_split (w := w) (xs := x ++ ts) (v := w') (us := x') (vs := ts') (by simpa using e)
      obtain ⟨_, rfl⟩ := optional_unique hx hx' e₁
      exact hasUse_unique hu hu'
    | other hw' _ =>
      obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj e).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hw'
      rcases hw with rfl | rfl <;> simp at hw'
  | @other w ts hw _ =>
    cases h' with
    | function hw' _ _ _ =>
      obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj e).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hw'
      rcases hw' with rfl | rfl <;> simp at hw
    | other _ _ => rfl

theorem itemUses_balanced (h : ItemUses ts ps) : Balanced ts := by
  induction h with
  | nil => exact balanced_nil
  | cons hn hx _ ih => have := (group_part (word := "item") (by decide) ((balanced_word hn.word).append (externUses_shape hx).1)).append ih; simpa using this

theorem itemUses_unique (h : ItemUses ts ps) (h' : ItemUses ts qs) : ps = qs := by
  induction h generalizing qs with
  | nil => cases h'; rfl
  | @cons nm xt rest us vs _ hx _ ih =>
    generalize e : "(" :: "item" :: nm :: (xt ++ ")" :: rest) = zs at h'
    cases h' with
    | nil => cases e
    | @cons nm' xt' rest' _ _ _ hx' hr' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (List.cons.inj (List.cons.inj e).2).2
      obtain ⟨rfl, rfl⟩ := bracket_cut (externUses_shape hx).1 (externUses_shape hx').1 e₁
      rw [externUses_unique hx hx', ih hr']

theorem names_balanced (h : Names ts) : Balanced ts := by
  induction h with
  | nil => exact balanced_nil
  | cons hn _ ih => have := (group_part (word := "item") (by decide) (balanced_word hn.word)).append ih; simpa using this

theorem shared_unique {a b : List String} (h : Names a) (h' : Names b) (hx : ExternUses x ps) (hy : ExternUses y qs) (e : a ++ x = b ++ y) : x = y := by
  have no {nm : String} {more z : List String} {rs : List Place} (h : ExternUses z rs) : z ≠ "(" :: "item" :: nm :: ")" :: more := by
    obtain ⟨_, w, more', rfl, hw⟩ := externUses_shape h
    intro e; exact hw (List.cons.inj (List.cons.inj e).2).1
  induction h generalizing b with
  | nil => cases h' with
    | nil => exact e
    | cons _ _ => exact absurd e (no hx)
  | cons _ _ ih => cases h' with
    | nil => exact absurd e.symm (no hy)
    | cons _ h' => obtain ⟨rfl, e₁⟩ := List.cons.inj (List.cons.inj (List.cons.inj e).2).2; exact ih h' (List.cons.inj e₁).2

theorem items_not_shared {a b : List String} {rs : List Place} (h : ItemUses a rs) (h' : Names b) (hx : ExternUses x ps) (e : a = b ++ x) : False := by
  obtain ⟨_, w, more, rfl, hw⟩ := externUses_shape hx
  cases h' with
  | nil => cases h with
    | nil => cases e
    | cons _ _ _ => exact hw (List.cons.inj (List.cons.inj e).2).1.symm
  | cons hn _ => cases h with
    | nil => cases e
    | cons _ hx' _ =>
      obtain ⟨_, w', more', rfl, _⟩ := externUses_shape hx'
      exact absurd (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).2).1 (by decide)

theorem dots_unique (h : BehindDots ts us) (h' : BehindDots ts x) : us = x := by
  induction h generalizing x with
  | none a b => cases h' with
    | none _ _ => rfl
    | export_ _ _ => exact absurd ⟨_, rfl⟩ a
    | import_ _ _ => exact absurd ⟨_, rfl⟩ b
  | @export_ nm ts _ _ _ ih =>
    generalize e : "(" :: "export" :: nm :: ")" :: ts = zs at h'
    cases h' with
    | none a _ => exact absurd ⟨_, e⟩ a
    | export_ _ h' => obtain ⟨rfl, e₁⟩ := List.cons.inj (List.cons.inj (List.cons.inj e).2).2; obtain rfl := (List.cons.inj e₁).2; exact ih h'
    | import_ _ _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
  | @import_ nm_1 nm_2 ts _ _ =>
    generalize e : "(" :: "import" :: nm_1 :: nm_2 :: ")" :: ts = zs at h'
    cases h' with
    | none _ b => exact absurd ⟨_, e⟩ b
    | export_ _ _ => exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
    | import_ _ _ => exact (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).2).2).2

theorem dots_balanced (h : BehindDots ts us) (b : Balanced us) : Balanced ts := by
  induction h with
  | none _ _ => exact b
  | export_ hn _ ih => have := (group_part (word := "export") (by decide) (balanced_word hn.word)).append (ih b); simpa using this
  | import_ h₁ h₂ => have := (group_part (word := "import") (by decide) ((balanced_word h₁.word).append (balanced_word h₂.word))).append b; simpa using this

theorem declUses_whole (h : DeclUses ts ps) : Whole ts := by
  have make {w : String} {inner : List String} (hw : w ≠ "(" ∧ w ≠ ")") (b : Balanced inner) : Whole ("(" :: w :: (inner ++ [")"])) := .inr ⟨w :: inner, by simp, (balanced_word hw).append b⟩
  cases h with
  | none hw b => exact make (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> decide) b
  | import_ h₁ h₂ hx => exact make (inner := _ :: _ :: _) (by decide) ((balanced_word h₁.word).append ((balanced_word h₂.word).append (externUses_shape hx).1))
  | items h₁ hi => exact make (inner := _ :: _) (by decide) ((balanced_word h₁.word).append (itemUses_balanced hi))
  | shared h₁ hn hx => have := make (inner := _ :: (_ ++ _)) (w := "import") (by decide) ((balanced_word h₁.word).append ((names_balanced hn).append (externUses_shape hx).1)); simpa using this
  | @function w _ _ _ _ _ hw hx hd hu u =>
    have hw : w ≠ "(" ∧ w ≠ ")" := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
    have := make hw ((id_optional_balanced hx).append (dots_balanced hd (uses_balanced u)))
    simpa using this
  | other hw u => exact make (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide) (uses_balanced u)

theorem declUses_unique (h : DeclUses ts ps) (h' : DeclUses ts qs) : ps = qs := by
  generalize e : ts = us at h'
  have key {a b : List String} {w v : String} (e : "(" :: w :: a = "(" :: v :: b) : w = v ∧ a = b := List.cons.inj (List.cons.inj e).2
  cases h with
  | none hw _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    cases h' with
    | none _ _ => rfl
    | import_ _ _ _ => have := (key e).1; subst this; simp at hw
    | items _ _ => have := (key e).1; subst this; simp at hw
    | shared _ _ _ => have := (key e).1; subst this; simp at hw
    | function hw' _ _ _ _ => have := (key e).1; subst this; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'; rcases hw' with rfl | rfl <;> simp at hw
    | other hw' _ => have := (key e).1; subst this; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'; rcases hw' with rfl | rfl | rfl | rfl | rfl <;> simp at hw
  | @import_ nm_1 nm_2 xt _ h₁ h₂ hx =>
    cases h' with
    | none hw' _ => have := (key e).1; subst this; simp at hw'
    | import_ _ _ hx' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      obtain ⟨rfl, e₂⟩ := List.cons.inj e₁
      obtain rfl := List.append_cancel_right e₂
      exact externUses_unique hx hx'
    | @items _ its _ _ hi =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      cases hi with
      | nil => exact absurd (List.cons.inj e₁).1 h₂.word.2
      | cons _ _ _ => exact absurd (List.cons.inj e₁).1 h₂.word.1
    | @shared _ its xt' _ _ hn hx' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      cases hn with
      | nil => obtain ⟨_, w, more, rfl, _⟩ := externUses_shape hx'; exact absurd (List.cons.inj e₁).1 h₂.word.1
      | cons _ _ => exact absurd (List.cons.inj e₁).1 h₂.word.1
    | function hw' _ _ _ _ => have := (key e).1; subst this; simp at hw'
    | other hw' _ => have := (key e).1; subst this; simp at hw'
  | @items nm_1 its _ h₁ hi =>
    cases h' with
    | none hw' _ => have := (key e).1; subst this; simp at hw'
    | import_ _ h₂ _ =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      cases hi with
      | nil => exact absurd (List.cons.inj e₁).1.symm h₂.word.2
      | cons _ _ _ => exact absurd (List.cons.inj e₁).1.symm h₂.word.1
    | items _ hi' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      obtain rfl := List.append_cancel_right e₁
      exact itemUses_unique hi hi'
    | shared _ hn hx' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      exact (items_not_shared hi hn hx' (List.append_cancel_right (bs := [")"]) (by simpa using e₁))).elim
    | function hw' _ _ _ _ => have := (key e).1; subst this; simp at hw'
    | other hw' _ => have := (key e).1; subst this; simp at hw'
  | @shared nm_1 its xt _ h₁ hn hx =>
    cases h' with
    | none hw' _ => have := (key e).1; subst this; simp at hw'
    | import_ _ h₂ _ =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      cases hn with
      | nil => obtain ⟨_, w, more, rfl, _⟩ := externUses_shape hx; exact absurd (List.cons.inj e₁).1.symm h₂.word.1
      | cons _ _ => exact absurd (List.cons.inj e₁).1.symm h₂.word.1
    | items _ hi' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      exact (items_not_shared hi' hn hx (List.append_cancel_right (bs := [")"]) (by simpa using e₁.symm))).elim
    | shared _ hn' hx' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj (key e).2
      obtain rfl := shared_unique hn hn' hx hx' (List.append_cancel_right (bs := [")"]) (by simpa using e₁))
      exact externUses_unique hx hx'
    | function hw' _ _ _ _ => have := (key e).1; subst this; simp at hw'
    | other hw' _ => have := (key e).1; subst this; simp at hw'
  | @function w x ts behind _ _ hw hx hd hu u =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    cases h' with
    | none hw' _ => have := (key e).1; subst this; rcases hw with rfl | rfl <;> simp at hw'
    | import_ _ _ _ => have := (key e).1; subst this; simp at hw
    | items _ _ => have := (key e).1; subst this; simp at hw
    | shared _ _ _ => have := (key e).1; subst this; simp at hw
    | function _ hx' hd' hu' u' =>
      have := (key e).2
      obtain ⟨_, rfl⟩ := optional_unique hx hx' (List.append_cancel_right (bs := [")"]) (by simpa using this))
      obtain rfl := dots_unique hd hd'
      rw [hasUse_unique hu hu', uses_unique u u']
    | other hw' _ => have := (key e).1; subst this; rcases hw with rfl | rfl <;> simp at hw'
  | other hw u =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    cases h' with
    | none hw' _ => have := (key e).1; subst this; rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp at hw'
    | import_ _ _ _ => have := (key e).1; subst this; simp at hw
    | items _ _ => have := (key e).1; subst this; simp at hw
    | shared _ _ _ => have := (key e).1; subst this; simp at hw
    | function hw' _ _ _ _ => have := (key e).1; subst this; rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp at hw'
    | other _ u' => obtain rfl := List.append_cancel_right (key e).2; exact uses_unique u u'

/-- spec 016 FR2: a text has one list of type uses without an index. -/
theorem allUses_unique (h : AllUses ts ps) (h' : AllUses ts qs) : ps = qs := by
  induction h generalizing qs with
  | nil =>
    generalize e : ([] : List String) = us at h'
    cases h' with
    | nil => rfl
    | cons g _ => exact absurd (List.append_eq_nil_iff.mp e.symm).1 (declUses_whole g).some
  | @cons ts rest us vs g _ ih =>
    generalize e : ts ++ rest = zs at h'
    cases h' with
    | nil => exact absurd (List.append_eq_nil_iff.mp e).1 (declUses_whole g).some
    | cons g' h' =>
      obtain ⟨rfl, rfl⟩ := whole_cut (declUses_whole g) (declUses_whole g') e
      rw [declUses_unique g g', ih h']

end Wasm.Text
