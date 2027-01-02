import Rust.Syntax.Parse

/-!
# What a tree of the grammar is (spec 073 FR7, FR20)

`Matches` says what each form of the notation stands for, and `Valid` that every node of a tree is what its production says. No parser is in either. The parser gives a tree only after
`isValid` has gone over it, and what that takes is valid: so whatever is read as a program is one by the grammar of the Reference, and its tokens are those that were given.
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

/-- Whether a condition holds of what was matched (notation.grammar.syntax). -/
def holds (that : Condition) (these : List (Expr Name)) (trees : List Node) : Bool :=
  let (names, texts) := excludedAll these
  let isNone := trees.all fun tree => !isOneOf names tree && !(match tree with | .leaf word => texts.any word.hasText | _ => false)
  match that with
  | .except => isNone
  | .exceptOrEndsInBrace => isNone && !((leaves trees).getLast?.any (·.hasText "}"))
  | _ => false

section
variable (isOne : Name → Word → Bool)

/-- What the forms of the notation stand for: the trees that a part of a production can have for its own. -/
inductive Matches : Expr Name → List Node → Prop where
  | name {n parts} : isLexical n = false → Matches (.name n) [.node n parts]
  /-- "A token produced by the lexer". -/
  | lexical {n word} : isLexical n = true → isOne n word = true → Matches (.name n) [.leaf word]
  /-- "The exact character(s)". -/
  | text {signs word} : word.hasText signs = true → Matches (.text signs) [.leaf word]
  /-- "Sequence of rules in order". -/
  | nothing : Matches (.seq []) []
  | seq {part parts first rest} : Matches part first → Matches (.seq parts) rest → Matches (.seq (part :: parts)) (first ++ rest)
  /-- "Either one or another". -/
  | choice {ways way trees} : way ∈ ways → Matches way trees → Matches (.choice ways) trees
  /-- "0 or more of x", "1 or more of x", "An optional item". -/
  | never {what most} : Matches (.times what 0 most) []
  | again {what least most first rest} : most ≠ some 0 → Matches what first → Matches (.times what (least - 1) (most.map (· - 1))) rest → Matches (.times what least most) (first ++ rest)
  /-- "A modification to the previous rule". -/
  | such {what that these trees} : Matches what trees → holds that these trees = true → Matches (.such what that these) trees
  /-- "The rest of the sequence must match". -/
  | cut : Matches .cut []
  /-- "Without consuming any input". -/
  | isNext {what} : Matches (.isNext what) []
  | notNext {what} : Matches (.notNext what) []

/-- Every node is what its production says, or is the place of a fragment that a macro has matched. -/
inductive Valid (rule : Name → Expr Name) : Node → Prop where
  | leaf (word : Word) : Valid rule (.leaf word)
  | node {n parts} : Matches isOne (rule n) parts → (∀ part ∈ parts, Valid rule part) → Valid rule (.node n parts)
  | fragment {n is tree} : takes n is tree = true → Valid rule (.node n [.leaf (.fragment is tree)])

/-- As often as a step goes on, the longest first, and then what comes behind. -/
def repeats (step : List Node → (List Node → Bool) → Bool) (next : List Node → Bool) : (most : Nat) → List Node → Bool
  | 0, trees => next trees
  | most + 1, trees => step trees (fun rest => rest.length < trees.length && repeats step next most rest) || next trees

mutual
/-- Whether a part of a production matches the first of some trees, and what comes behind matches the others. -/
def matchesSome : Expr Name → List Node → (List Node → Bool) → Bool
  | .name n, tree :: rest, next =>
    (match tree with
      | .node m _ => m == n && !isLexical n
      | .leaf word => isLexical n && isOne n word) && next rest
  | .text signs, .leaf word :: rest, next => word.hasText signs && next rest
  | .seq parts, trees, next => matchesAll parts trees next
  | .choice ways, trees, next => matchesAny ways trees next
  | .times what 0 (some 1), trees, next => matchesSome what trees next || next trees
  | .times what 0 none, trees, next => repeats (matchesSome what) next trees.length trees
  | .times what 1 none, trees, next => matchesSome what trees (repeats (matchesSome what) next trees.length)
  | .such what that these, trees, next => matchesSome what trees fun rest => holds that these (trees.take (trees.length - rest.length)) && next rest
  | .cut, trees, next | .isNext _, trees, next | .notNext _, trees, next => next trees
  | _, _, _ => false

def matchesAll : List (Expr Name) → List Node → (List Node → Bool) → Bool
  | [], trees, next => next trees
  | part :: parts, trees, next => matchesSome part trees fun rest => matchesAll parts rest next

def matchesAny : List (Expr Name) → List Node → (List Node → Bool) → Bool
  | [], _, _ => false
  | way :: ways, trees, next => matchesSome way trees next || matchesAny ways trees next
end

mutual
/-- Whether every node is what its production says. -/
def isValid (rule : Name → Expr Name) : Node → Bool
  | .leaf _ => true
  | .node n parts =>
    (match parts with
      | [.leaf (.fragment is tree)] => takes n is tree || matchesSome isOne (rule n) parts List.isEmpty
      | parts => matchesSome isOne (rule n) parts List.isEmpty) && areValid rule parts

def areValid (rule : Name → Expr Name) : List Node → Bool
  | [] => true
  | part :: parts => isValid rule part && areValid rule parts
end

theorem repeats_sound {step : List Node → (List Node → Bool) → Bool} {what : Expr Name}
    (hs : ∀ trees next, step trees next = true → ∃ first rest, trees = first ++ rest ∧ Matches isOne what first ∧ next rest = true) {next : List Node → Bool} :
    ∀ (most : Nat) (trees : List Node), repeats step next most trees = true → ∃ first rest, trees = first ++ rest ∧ Matches isOne (.times what 0 none) first ∧ next rest = true
  | 0, trees, h => ⟨[], trees, rfl, .never, h⟩
  | most + 1, trees, h => by
    simp only [repeats, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨first, rest, he, hm, hr⟩ := hs _ _ h
      simp only [Bool.and_eq_true] at hr
      obtain ⟨more, rest', he', hm', hn⟩ := repeats_sound hs most rest hr.2
      exact ⟨first ++ more, rest', by rw [he, he', List.append_assoc], .again (by simp) hm (by simpa using hm'), hn⟩
    · exact ⟨[], trees, rfl, .never, h⟩

mutual
theorem matchesSome_sound (e : Expr Name) (trees : List Node) (next : List Node → Bool) (h : matchesSome isOne e trees next = true) :
    ∃ first rest, trees = first ++ rest ∧ Matches isOne e first ∧ next rest = true := by
  unfold matchesSome at h
  split at h
  · rename_i n tree rest
    simp only [Bool.and_eq_true] at h
    refine ⟨[tree], rest, rfl, ?_, h.2⟩
    have h1 := h.1
    split at h1
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
      obtain ⟨rfl, h1⟩ := h1
      exact .name h1
    · simp only [Bool.and_eq_true] at h1
      exact .lexical h1.1 h1.2
  · rename_i signs word rest
    simp only [Bool.and_eq_true] at h
    exact ⟨[.leaf word], rest, rfl, .text h.1, h.2⟩
  · rename_i parts
    exact matchesAll_sound parts trees next h
  · rename_i ways
    obtain ⟨way, hw, first, rest, he, hm, hn⟩ := matchesAny_sound ways trees next h
    exact ⟨first, rest, he, .choice hw hm, hn⟩
  · rename_i what
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨first, rest, he, hm, hn⟩ := matchesSome_sound what trees next h
      exact ⟨first ++ [], rest, by simpa using he, .again (by simp) hm .never, hn⟩
    · exact ⟨[], trees, rfl, .never, h⟩
  · rename_i what
    exact repeats_sound isOne (fun trees next => matchesSome_sound what trees next) _ _ h
  · rename_i what
    obtain ⟨first, rest, he, hm, hn⟩ := matchesSome_sound what trees _ h
    obtain ⟨more, rest', he', hm', hn'⟩ := repeats_sound isOne (fun trees next => matchesSome_sound what trees next) _ _ hn
    exact ⟨first ++ more, rest', by rw [he, he', List.append_assoc], .again (by simp) hm (by simpa using hm'), hn'⟩
  · rename_i what that these
    obtain ⟨first, rest, he, hm, hn⟩ := matchesSome_sound what trees _ h
    simp only [Bool.and_eq_true] at hn
    refine ⟨first, rest, he, .such hm ?_, hn.2⟩
    have : (trees.take (trees.length - rest.length)) = first := by subst he; simp
    rw [← this]; exact hn.1
  · exact ⟨[], _, rfl, .cut, h⟩
  · exact ⟨[], _, rfl, .isNext, h⟩
  · exact ⟨[], _, rfl, .notNext, h⟩
  · simp at h

theorem matchesAll_sound (parts : List (Expr Name)) (trees : List Node) (next : List Node → Bool) (h : matchesAll isOne parts trees next = true) :
    ∃ first rest, trees = first ++ rest ∧ Matches isOne (.seq parts) first ∧ next rest = true := by
  cases parts with
  | nil => exact ⟨[], trees, rfl, .nothing, by simpa [matchesAll] using h⟩
  | cons part parts =>
    simp only [matchesAll] at h
    obtain ⟨first, rest, he, hm, hn⟩ := matchesSome_sound part trees _ h
    obtain ⟨more, rest', he', hm', hn'⟩ := matchesAll_sound parts rest next hn
    exact ⟨first ++ more, rest', by rw [he, he', List.append_assoc], .seq hm hm', hn'⟩

theorem matchesAny_sound (ways : List (Expr Name)) (trees : List Node) (next : List Node → Bool) (h : matchesAny isOne ways trees next = true) :
    ∃ way ∈ ways, ∃ first rest, trees = first ++ rest ∧ Matches isOne way first ∧ next rest = true := by
  cases ways with
  | nil => simp [matchesAny] at h
  | cons way ways =>
    simp only [matchesAny, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨way, by simp, matchesSome_sound way trees next h⟩
    · obtain ⟨other, ho, hr⟩ := matchesAny_sound ways trees next h
      exact ⟨other, by simp [ho], hr⟩
end

mutual
/-- What `isValid` takes is a tree of the grammar. -/
theorem isValid_sound {rule : Name → Expr Name} : (tree : Node) → isValid isOne rule tree = true → Valid isOne rule tree
  | .leaf word, _ => .leaf word
  | .node n parts, h => by
    simp only [isValid, Bool.and_eq_true] at h
    have ha := areValid_sound parts h.2
    have whole (h : matchesSome isOne (rule n) parts List.isEmpty = true) : Valid isOne rule (.node n parts) := by
      obtain ⟨first, rest, he, hm, hn⟩ := matchesSome_sound isOne _ _ _ h
      obtain rfl : rest = [] := by simpa using hn
      simp only [List.append_nil] at he
      subst he
      exact .node hm ha
    have h1 := h.1
    split at h1
    · simp only [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact .fragment h1
      · exact whole h1
    · exact whole h1

theorem areValid_sound {rule : Name → Expr Name} : (parts : List Node) → areValid isOne rule parts = true → ∀ part ∈ parts, Valid isOne rule part
  | [], _ => by simp
  | part :: parts, h => by
    simp only [areValid, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨isValid_sound part h.1, areValid_sound parts h.2⟩
end
end

mutual
/-- The signs of a word, in the order of the program. -/
def Word.signs : Word → List Char
  | .token own _ _ => own.body.toList ++ own.suffix.toList
  | .fragment _ tree => signsOf tree

def signsOf : Node → List Char
  | .leaf word => word.signs
  | .node _ parts => signsOfAll parts

def signsOfAll : List Node → List Char
  | [] => []
  | part :: parts => signsOf part ++ signsOfAll parts
end

/-- Whether the signs of some words are those of others, however each are cut into words: a sign of two characters can stand for two, and an item that was matched has the attributes in front of it. `left` and
`right` are what the last word of each has beyond the other. -/
def spells : (most : Nat) → (left : List Char) → (leaves : List Word) → (right : List Char) → (words : List Word) → Bool
  | 0, _, _, _, _ => false
  | most + 1, left, leaves, right, words =>
    if left.isPrefixOf right then
      match leaves with
      | leaf :: leaves => spells most leaf.signs leaves (right.drop left.length) words
      | [] => (right.drop left.length).isEmpty && words.all (·.signs.isEmpty)
    else if right.isPrefixOf left then
      match words with
      | word :: words => spells most (left.drop right.length) leaves word.signs words
      | [] => false
    else false

theorem prefix_append_drop {own all : List Char} (h : own.isPrefixOf all = true) : own ++ all.drop own.length = all := by
  obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp h
  simp

theorem spells_sound : ∀ (most : Nat) (left : List Char) (leaves : List Word) (right : List Char) (words : List Word), spells most left leaves right words = true →
    left ++ leaves.flatMap Word.signs = right ++ words.flatMap Word.signs
  | 0, _, _, _, _, h => by simp [spells] at h
  | most + 1, left, leaves, right, words, h => by
    unfold spells at h
    split at h
    · rename_i hp
      split at h
      · rename_i leaf leaves
        have ih := spells_sound most _ _ _ _ h
        rw [List.flatMap_cons, ih, ← List.append_assoc, prefix_append_drop hp]
      · simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
        have hr := prefix_append_drop hp
        rw [h.1, List.append_nil] at hr
        have hw : words.flatMap Word.signs = [] := List.flatMap_eq_nil_iff.mpr fun word hm => h.2 word hm
        simp [hr, hw]
    · split at h
      · rename_i hp
        split at h
        · rename_i word words
          have ih := spells_sound most _ _ _ _ h
          rw [List.flatMap_cons, ← ih, ← List.append_assoc, prefix_append_drop hp]
        · simp at h
      · simp at h

def isSpelled (leaves words : List Word) : Bool := spells (leaves.length + words.length + 1) [] leaves [] words

/-- Which words are one of a name of the lexer. -/
def Ready.Grammar.isOne (grammar : Ready.Grammar) (n : Name) (word : Word) : Bool := (grammar.lexical.getD word.cls []).contains n

/-- Read all of these words as one production: the first way in which it matches them all, or the number of the word where it goes wrong. -/
def read (grammar : Ready.Grammar) (n : Name) (words : Array Word) : Except Nat Node :=
  match parseAll grammar n words with
  | .ok tree => if isValid grammar.isOne (ruleOf grammar.edition grammar.isLibrary) tree && isSpelled tree.leaves words.toList then .ok tree else .error 0
  | .error place => .error place

/-- spec 073 FR7, FR20: **what is read is a tree of the Reference's grammar, and has the tokens that were given**: each node is what its production says, and the signs of its leaves are
those of the words, in their order. -/
theorem read_sound {grammar : Ready.Grammar} {n : Name} {words : Array Word} {tree : Node} (h : read grammar n words = .ok tree) :
    Valid grammar.isOne (ruleOf grammar.edition grammar.isLibrary) tree ∧ tree.leaves.flatMap Word.signs = words.toList.flatMap Word.signs := by
  unfold read at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨isValid_sound _ _ hc.1, by simpa using spells_sound _ _ _ _ _ hc.2⟩
    · simp at h
  · simp at h

end Rust.Syntax
