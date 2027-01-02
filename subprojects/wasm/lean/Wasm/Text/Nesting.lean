import Wasm.Text.Lexing
import Wasm.Text.Parser

/-!
# Brackets are read as they are nested

`nodesOf` answers exactly where the tokens of a text are well nested, and with nodes that are made of these tokens (spec 016 FR2). A phrase of a grammar is well nested, too, so where a text begins with one, its nodes do:
that is what every reader of nodes is compared by.
-/

namespace Wasm.Text

mutual
/-- The tokens that a node is made of, by their characters. -/
def Node.words : Node → List String
  | .atom t => [t.text]
  | .list _ ns => "(" :: (wordsOf ns ++ [")"])
def wordsOf : List Node → List String
  | [] => []
  | n :: ns => n.words ++ wordsOf ns
end

mutual
/-- That each token is what its kind says, and none of them is a bracket. -/
def Node.Ok : Node → Prop
  | .atom t => t.Ok ∧ t.text ≠ "(" ∧ t.text ≠ ")"
  | .list _ ns => OkAll ns
def OkAll : List Node → Prop
  | [] => True
  | n :: ns => n.Ok ∧ OkAll ns
end

theorem wordsOf_append (a b : List Node) : wordsOf (a ++ b) = wordsOf a ++ wordsOf b := by
  induction a with
  | nil => rfl
  | cons n a ih => simp only [List.cons_append, wordsOf, ih, List.append_assoc]

theorem okAll_append {a b : List Node} : OkAll (a ++ b) ↔ OkAll a ∧ OkAll b := by
  induction a with
  | nil => simp [OkAll]
  | cons n a ih => simp only [List.cons_append, OkAll, ih, and_assoc]

/-- The tokens that stand before a place in the brackets that are open there. -/
def before : (open_ : List (List Char × List Node)) → (acc : List Node) → List String
  | [], acc => wordsOf acc.reverse
  | (_, b) :: open_, acc => before open_ b ++ "(" :: wordsOf acc.reverse

theorem before_cons (open_ : List (List Char × List Node)) (acc : List Node) (n : Node) : before open_ (n :: acc) = before open_ acc ++ n.words := by
  cases open_ with
  | nil => simp [before, wordsOf_append, wordsOf]
  | cons o open_ => simp [before, wordsOf_append, wordsOf]

/-- What a token is that is no bracket by its kind. -/
theorem plain_token {t : Token} (ok : t.Ok) (opening : t.kind ≠ .opening) (closing : t.kind ≠ .closing) : t.text ≠ "(" ∧ t.text ≠ ")" := by
  have chars {s : String} (e : t.text = s) : t.text.toList = s.toList := congrArg String.toList e
  cases hk : t.kind with
  | opening => exact absurd hk opening
  | closing => exact absurd hk closing
  | annotation => simp [Token.Ok, hk] at ok
  | word => simp only [Token.Ok, hk] at ok; exact ⟨ok.1, ok.2.1⟩
  | string bs =>
    simp only [Token.Ok, hk] at ok
    obtain ⟨u, e, _⟩ := string_cut ok
    constructor <;> intro e' <;> have := chars e' <;> rw [e] at this <;> cases this
  | id nm =>
    simp only [Token.Ok, hk] at ok
    obtain ⟨_, ⟨e, _⟩ | ⟨u, e, _⟩⟩ := id_iff.mp ok <;> constructor <;> intro e' <;> have := chars e' <;> rw [e] at this <;> cases this

theorem nodes_open {open_ : List (List Char × List Node)} {acc : List Node} {t : Token} {ts : List Token} (hk : t.kind = .opening) : nodesFrom open_ acc (t :: ts) = nodesFrom ((t.source, acc) :: open_) [] ts := by
  cases open_ <;> simp [nodesFrom, hk]

theorem nodes_close {open_ : List (List Char × List Node)} {acc : List Node} {t : Token} {ts : List Token} (hk : t.kind = .closing) : nodesFrom open_ acc (t :: ts) = match open_ with
    | [] => .error ⟨.unexpectedToken ")", t.source⟩
    | (source, before) :: open_ => nodesFrom open_ (.list source acc.reverse :: before) ts := by
  cases open_ <;> simp [nodesFrom, hk]

theorem nodes_atom {open_ : List (List Char × List Node)} {acc : List Node} {t : Token} {ts : List Token} (opening : t.kind ≠ .opening) (closing : t.kind ≠ .closing) :
    nodesFrom open_ acc (t :: ts) = nodesFrom open_ (.atom t :: acc) ts := by
  cases hk : t.kind <;> first | exact absurd hk opening | exact absurd hk closing | (cases open_ <;> simp [nodesFrom, hk])

theorem nodesFrom_sound {ts : List Token} {open_ : List (List Char × List Node)} {acc ns : List Node} (ok : ∀ t ∈ ts, t.Ok) (h : nodesFrom open_ acc ts = .ok ns) :
    Closing open_.length (ts.map (·.text)) ∧ wordsOf ns = before open_ acc ++ ts.map (·.text) ∧ ((∀ o ∈ open_, OkAll o.2) → OkAll acc → OkAll ns) := by
  have reversed {a : List Node} (h : OkAll a) : OkAll a.reverse := by
    induction a with
    | nil => exact h
    | cons n a ih => rw [List.reverse_cons, okAll_append]; exact ⟨ih h.2, h.1, trivial⟩
  induction ts generalizing open_ acc with
  | nil =>
    cases open_ with
    | nil => cases h; exact ⟨closing_nil.mpr rfl, by simp [before], fun _ a => reversed a⟩
    | cons o open_ => cases h
  | cons t ts ih =>
    have here := ok t (by simp)
    have ih := fun {open_ acc} => ih (open_ := open_) (acc := acc) fun u hu => ok u (by simp [hu])
    by_cases hk : t.kind = .opening
    · have e : t.text = "(" := by simpa [Token.Ok, hk] using here
      rw [nodes_open hk] at h
      obtain ⟨closing, words, ok'⟩ := ih h
      exact ⟨by rw [List.map_cons, e]; exact closing_open.mpr closing, by rw [words, List.map_cons, e]; simp [before, wordsOf], fun o a => ok' (fun o' h' => by rcases List.mem_cons.mp h' with rfl | h'; (· exact a); exact o o' h') trivial⟩
    by_cases hk' : t.kind = .closing
    · have e : t.text = ")" := by simpa [Token.Ok, hk'] using here
      rw [nodes_close hk'] at h
      cases open_ with
      | nil => cases h
      | cons o open_ =>
        obtain ⟨closing, words, ok'⟩ := ih h
        refine ⟨by rw [List.map_cons, e]; exact closing_close.mpr ⟨_, rfl, closing⟩, by rw [words, before_cons, List.map_cons, e]; simp [before, Node.words], fun o a => ok' (fun o' h' => o o' (by simp [h'])) ?_⟩
        exact ⟨reversed a, o _ (by simp)⟩
    · have plain := plain_token here hk hk'
      rw [nodes_atom hk hk'] at h
      obtain ⟨closing, words, ok'⟩ := ih h
      exact ⟨by rw [List.map_cons]; exact (closing_other plain).mpr closing, by rw [words, before_cons, List.map_cons]; simp [Node.words], fun o a => ok' o ⟨⟨here, plain⟩, a⟩⟩

theorem nodesFrom_complete {ts : List Token} {open_ : List (List Char × List Node)} {acc : List Node} (ok : ∀ t ∈ ts, t.Ok) (h : Closing open_.length (ts.map (·.text))) : ∃ ns, nodesFrom open_ acc ts = .ok ns := by
  induction ts generalizing open_ acc with
  | nil =>
    cases open_ with
    | nil => exact ⟨_, rfl⟩
    | cons o open_ => cases closing_nil.mp h
  | cons t ts ih =>
    have here := ok t (by simp)
    have ih := fun {open_ acc} => ih (open_ := open_) (acc := acc) fun u hu => ok u (by simp [hu])
    rw [List.map_cons] at h
    by_cases hk : t.kind = .opening
    · have e : t.text = "(" := by simpa [Token.Ok, hk] using here
      rw [e] at h
      rw [nodes_open hk]
      exact ih (closing_open.mp h)
    by_cases hk' : t.kind = .closing
    · have e : t.text = ")" := by simpa [Token.Ok, hk'] using here
      rw [e] at h
      rw [nodes_close hk']
      obtain ⟨d, size, h⟩ := closing_close.mp h
      cases open_ with
      | nil => cases size
      | cons o open_ => exact ih (by rwa [show open_.length = d from by simpa using size])
    · rw [nodes_atom hk hk']; exact ih ((closing_other (plain_token here hk hk')).mp h)

/-- Nodes that are read are made of the tokens of the text. -/
theorem nodes_read {source : List Char} {ns : List Node} (e : nodesOf source = .ok ns) : Tokens false [] source (wordsOf ns) ∧ Balanced (wordsOf ns) ∧ OkAll ns := by
  have unfolded : nodesOf source = (tokens source).bind (nodesFrom [] []) := rfl
  rw [unfolded] at e
  cases ht : tokens source with
  | error why => rw [ht] at e; cases e
  | ok ts =>
    rw [ht] at e
    obtain ⟨h, ok⟩ := tokens_sound ht
    obtain ⟨closing, same, ok'⟩ := nodesFrom_sound ok e
    have same : wordsOf ns = ts.map (·.text) := by simpa [before, wordsOf] using same
    rw [same]
    exact ⟨h, balanced_iff.mpr closing, ok' (by simp) trivial⟩

/-- spec 016 FR2: a text has nodes exactly where its tokens are well nested, and they are made of these tokens. -/
theorem nodes_spec {source : List Char} {words : List String} : Tokens false [] source words ∧ Balanced words ↔ ∃ ns, nodesOf source = .ok ns ∧ wordsOf ns = words ∧ OkAll ns := by
  have unfolded : nodesOf source = (tokens source).bind (nodesFrom [] []) := rfl
  constructor
  · rintro ⟨h, balanced⟩
    obtain ⟨ts, e, rfl, ok⟩ := tokens_spec.mp h
    obtain ⟨ns, e'⟩ := nodesFrom_complete (open_ := []) (acc := []) ok (balanced_iff.mp balanced)
    obtain ⟨_, same, ok'⟩ := nodesFrom_sound ok e'
    exact ⟨ns, by rw [unfolded, e]; exact e', by simpa [before, wordsOf] using same, ok' (by simp) trivial⟩
  · rintro ⟨ns, e, rfl, _⟩
    obtain ⟨h, balanced, _⟩ := nodes_read e
    exact ⟨h, balanced⟩

/-! ## Phrases are well nested -/

theorem Closing.append {d e : Nat} {a b : List String} (ha : Closing d a) (hb : Closing e b) : Closing (d + e) (a ++ b) := by
  refine ⟨by rw [List.count_append, List.count_append]; have := ha.1; have := hb.1; omega, fun p hp => ?_⟩
  have split_ : p <+: a ∨ ∃ q, p = a ++ q ∧ q <+: b := by
    obtain ⟨r, e⟩ := hp
    rcases List.append_eq_append_iff.mp e with ⟨q, rfl, _⟩ | ⟨q, rfl, e'⟩
    · exact .inl (List.prefix_append ..)
    · exact .inr ⟨q, rfl, r, e'.symm⟩
  rcases split_ with h | ⟨q, rfl, h⟩
  · have := ha.2 p h; omega
  · rw [List.count_append, List.count_append]; have := ha.1; have := hb.2 q h; omega

theorem balanced_nil : Balanced [] := balanced_iff.mpr (closing_nil.mpr rfl)
theorem Balanced.append {a b : List String} (ha : Balanced a) (hb : Balanced b) : Balanced (a ++ b) := balanced_iff.mpr (by simpa using (balanced_iff.mp ha).append (balanced_iff.mp hb))
theorem balanced_group {a : List String} (h : Balanced a) : Balanced ("(" :: (a ++ [")"])) :=
  balanced_iff.mpr (closing_open.mpr (by simpa using (balanced_iff.mp h).append (e := 1) (closing_close.mpr ⟨0, rfl, closing_nil.mpr rfl⟩)))
theorem balanced_word {t : String} (h : t ≠ "(" ∧ t ≠ ")") : Balanced [t] := balanced_iff.mpr ((closing_other h).mpr (closing_nil.mpr rfl))

mutual
theorem Node.balanced : (n : Node) → n.Ok → Balanced n.words
  | .atom _, ok => balanced_word ok.2
  | .list _ ns, ok => balanced_group (balanced_all ns ok)
theorem balanced_all : (ns : List Node) → OkAll ns → Balanced (wordsOf ns)
  | [], _ => balanced_nil
  | n :: ns, ok => (Node.balanced n ok.1).append (balanced_all ns ok.2)
end

/-- A sequence that closes a bracket more than it opens is no beginning of a well-nested one. -/
theorem balanced_cut {a b : List String} (h : Balanced (a ++ b)) (ha : Balanced a) : Balanced b := by
  refine ⟨by have := h.1; have := ha.1; rw [List.count_append, List.count_append] at *; omega, fun d hd => ?_⟩
  obtain ⟨r, rfl⟩ := hd
  have := h.2 (a ++ d) ⟨r, by simp⟩
  have := ha.1
  rw [List.count_append, List.count_append] at *; omega

/-- What begins with a node's words and is well nested up to there has the whole node, or nothing of it. -/
theorem node_whole {n : Node} (ok : n.Ok) {a b rest : List String} (ha : Balanced a) (some_ : a ≠ []) (e : a ++ b = n.words ++ rest) : ∃ c, a = n.words ++ c := by
  rcases List.append_eq_append_iff.mp e with ⟨c, e, _⟩ | ⟨c, e, _⟩
  · -- `a` is a beginning of the node: then it is all of it.
    cases n with
    | atom t =>
      cases a with
      | nil => exact absurd rfl some_
      | cons x a => cases a with
        | nil => cases e; exact ⟨[], rfl⟩
        | cons y a => cases e
    | list source ns =>
      cases a with
      | nil => exact absurd rfl some_
      | cons x a =>
        have e' : "(" = x ∧ wordsOf ns ++ [")"] = a ++ c := by simpa [Node.words] using e
        obtain ⟨rfl, e'⟩ := e'
        rcases List.eq_nil_or_concat c with rfl | ⟨c, y, rfl⟩
        · exact ⟨[], by simpa [Node.words] using e'.symm⟩
        · have e'' : wordsOf ns = a ++ c := by
            rw [List.concat_eq_append, ← List.append_assoc] at e'; exact (List.append_inj' e' rfl).1
          -- In what is in the bracket no more closes than opens, so the bracket of `a` is still open.
          have inner := (balanced_all ns ok).2 a ⟨c, e''.symm⟩
          have := ha.1
          simp at this; omega
  · exact ⟨c, e⟩

/-- spec 016 FR2: where a well-nested phrase begins the words of nodes, it is the words of the first of them. -/
theorem nodes_cut {ns : List Node} (ok : OkAll ns) {a b : List String} (ha : Balanced a) (e : wordsOf ns = a ++ b) : ∃ ms rest, ns = ms ++ rest ∧ wordsOf ms = a ∧ wordsOf rest = b := by
  induction ns generalizing a with
  | nil =>
    have e : a ++ b = [] := e.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons n ns ih =>
    by_cases some_ : a = []
    · subst some_; exact ⟨[], n :: ns, rfl, rfl, e⟩
    · obtain ⟨c, rfl⟩ := node_whole ok.1 ha some_ (show a ++ b = n.words ++ wordsOf ns from e.symm)
      have e : wordsOf ns = c ++ b := by
        have : n.words ++ wordsOf ns = n.words ++ (c ++ b) := by rw [← List.append_assoc]; exact e
        exact List.append_cancel_left this
      obtain ⟨ms, rest, rfl, e', e''⟩ := ih ok.2 (balanced_cut ha (Node.balanced n ok.1)) e
      exact ⟨n :: ms, rest, rfl, by simp [wordsOf, e'], e''⟩

end Wasm.Text
