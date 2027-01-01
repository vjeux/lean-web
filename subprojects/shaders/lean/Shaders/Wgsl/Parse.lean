import Shaders.Wgsl.TemplateList
import Shaders.Wgsl.Gen.States

/-!
# Parsing a module

The steps of WGSL §3.1. “Find template lists, using the algorithm in § 3.9 Template Lists. This step disambiguates uses of '<' (U+003C) and
'>' (U+003E) code points as template list delimiters versus other uses such as in comparison operators.” Then “Parse the whole text,
attempting to match the translation_unit grammar rule. Parsing uses a LALR(1) parser (one token of lookahead) …, with the
following customization:” its states are those that `cargo xtask gen` makes of the grammar, and “Tokenization is interleaved with parsing,
and is context-aware.”
-/

namespace Shaders.Wgsl

open Shaders.Syntax

/-- A module as the grammar says it. -/
abbrev SyntaxTree := Tree Token Production

/-- The grammar of the text. -/
def grammar : Grammar Token Nonterminal Production := ⟨Production.left, Production.right⟩

/-- Why a text is no module. “A shader-creation error results if:” one of these holds (§3.1). A place is a number of code points from the
start. -/
inductive SyntaxError where
  /-- §3: “The program text must not include a null code point (U+0000).” -/
  | nullCodePoint (place : Nat)
  /-- §3.3: a block comment has no end, which only the profile of a browser refuses. -/
  | openComment (place : Nat)
  /-- §3.1: “the entire source text cannot be converted into a finite sequence of valid tokens, or” -/
  | noToken (place : Nat)
  /-- §3.1: “the translation_unit grammar rule does not match the entire token sequence.” No rule goes on with this token. -/
  | unexpected (place : Nat) (token : String)
  /-- The same, where the text ends too early. -/
  | unfinished
  /-- §3.7: “An identifier must not have the same spelling as a keyword or as a reserved word.” -/
  | reserved (place : Nat) (word : String)
  /-- §3.7: “An identifier must not start with __ (two underscores, U+005F followed by U+005F).” -/
  | underscores (place : Nat) (word : String)
  /-- The states are none of this grammar, or the parser has gone on for longer than any text takes. No text is known for which that
  happens, and nothing proves it yet. -/
  | broken
deriving DecidableEq, Repr

/-! ## The states -/

/-- What a state does with each token, by the token's number, and behind those with the end of the text. -/
def actions : Array (Array (Action Production)) := (Gen.states.map row).toArray
where
  count : Nat := Token.all.length
  row (s : State Token Nonterminal Production) : Array (Action Production) :=
    let refuse := Array.replicate (count + 1) Action.refuse
    let reduce := s.reduces.foldl (init := refuse) fun row (p, atEnd, tokens) =>
      let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
      if atEnd then row.setIfInBounds count (.reduce p) else row
    let shift := s.shifts.foldl (fun row (t, to) => row.setIfInBounds t.ctorIdx (.shift to)) reduce
    if s.isEnd then shift.setIfInBounds count .accept else shift

def actionOf (state : Nat) (token : Option Token) : Action Production :=
  ((actions[state]?).bind (·[(token.map Token.ctorIdx).getD actions.count]?)).getD .refuse

/-- The state after a nonterminal, by the state before it. -/
def afters : Array (List (Nonterminal × Nat)) := (Gen.states.map (·.after)).toArray

def afterOf (state : Nat) (n : Nonterminal) : Option Nat := (afters[state]?).bind (·.lookup n)

/-- §3.1: whether a token is “a valid lookahead token for the current parser state”. -/
def isValid (state : Nat) (token : Token) : Bool := match actionOf state (some token) with
  | .refuse => false
  | _ => true

/-! ## The scanner -/

/-- What is left of a text without comments: where it is, and the ends of the template lists that are to come, each with whether it begins
one. -/
structure Rest where
  place : Nat
  chars : List Char
  marks : List (Nat × Bool)

/-- The tokens that can begin with a character, but for those of template lists, which are only where the lists are. At the same length a word
is meant before a pattern, and of two patterns the one that the text has first.

Reading: §3.1 takes the longest token and says nothing of two that are as long. A keyword is one before it is an identifier, and so is the
name of an attribute. A swizzle name is read as an identifier, like the name of a member; which of the two it is, the type of what stands
before the point says. §3: “A WGSL module is Unicode text using the UTF-8 encoding, with no byte order mark (BOM).” No token begins with one, and it
is no blankspace. -/
def tokensFrom (c : Char) : List Token :=
  let all := Token.all.filter fun t => t ≠ .template_args_start ∧ t ≠ .template_args_end ∧ t.pattern.canBegin c
  all.filter (·.pattern.isWord) ++ all.filter (!·.pattern.isWord)

/-- The same for the characters of ASCII. -/
def tokensFromAscii : Array (List Token) := (Array.range 128).map (tokensFrom <| Char.ofNat ·)

/-- The longest beginning of a text that is one of some tokens, the first of those that are as long. -/
def longestToken (tokens : List Token) (text : List Char) : Option (Token × Nat) :=
  tokens.foldl (fun best t => match best, t.pattern.longest text with
    | some (u, m), some n => if m < n then some (t, n) else some (u, m)
    | none, some n => some (t, n)
    | best, none => best) none

/-- Whether the parser goes on with a token behind what has been read. It takes fewer steps for each state of the stack than there are states, so that the number here is
more than any text takes that fits into a computer. -/
def goesOnWith (stack : Stack Token Nonterminal Production) (token : Token) : Bool := goesOn actionOf afterOf grammar token 1000000000000 [] stack

/-- The longest of some tokens that a text begins with and the parser goes on with behind what has been read. In its state behind the name of `a--2` the
token `--` is valid too, because of `a--;`, and `docs/spec-issues/wgsl-two-minus-signs.md` says why it is not the one there. A token that is only valid in the
state comes when there is no other, and is refused then: it is what is wrong. -/
def nextToken (profile : Profile) (stack : Stack Token Nonterminal Production) (all : List Token) (chars : List Char) : Option (Token × Nat) :=
  let valid := all.filter (isValid (top stack))
  -- Of two that are as long, as a keyword and a name are, the one that can stand there comes first.
  if profile.takesEveryToken then longestToken (valid ++ all.filter (!isValid (top stack) ·)) chars
  else (longestToken (valid.filter (goesOnWith stack)) chars).or (longestToken valid chars)

/-- Whether a name that is read in a state is that of a rule for diagnostics (§3.8.3): the state behind it makes a `diagnostic_name_token` of it. -/
def isRuleNext (state : Nat) : Bool :=
  ((afterOf state .ident_pattern_token).bind (Gen.states[·]?)).any (·.reduces.any (·.1 = .diagnostic_name_token))

/-- The token at the beginning of `chars`, which `c` begins. §3.1: “A token candidate is any WGSL token formed from the non-empty prefix of the
remaining unconsumed code points. The token returned is the longest token candidate that is also a valid lookahead token for the current
parser state.” §3.7: “An identifier must not have the same spelling as a keyword or as a reserved word.” §3.8 says the same of the names that
mean something only where they stand; the profile `firefox` takes such words for the rules of diagnostics, and for names that stand for something (`underscored` refuses the others). -/
def candidate (profile : Profile) (stack : Stack Token Nonterminal Production) (place : Nat) (chars : List Char) (c : Char)
    (marks : List (Nat × Bool)) : Except SyntaxError (Option (Token × String × Nat) × Rest) :=
  let all := match tokensFromAscii[c.toNat]? with
    | some all => all
    | none => tokensFrom c
  match nextToken profile stack all chars with
  | none => .error (.noToken place)
  | some (t, n) =>
    let word := String.ofList (chars.take n)
    let isWord := t = .ident_pattern_token && (Gen.keywords.contains word || Gen.reservedWords.contains word)
    if isWord && !(profile.takesWordsForNames || (profile.takesWordsForRules && isRuleNext (top stack))) then .error (.reserved place word)
    else .ok (some (t, word, place), ⟨place + n, chars.drop n, marks⟩)

/-- How much blankspace a text begins with, and semicolons too if so. -/
def countGap (semicolons : Bool) (count : Nat) : List Char → Nat
  | [] => count
  | c :: rest => if isBlank c || (semicolons && c = ';') then countGap semicolons (count + 1) rest else count

/-- Whether a state is behind the `;` of a `break if`. -/
def isBreakIfDone (state : Nat) : Bool := (Gen.states[state]?).any (·.reduces.any (·.1 = .break_if_statement))

/-- The next token behind what has been read. §3.1: “When the parser requests the next token: Consume and ignore an initial sequence of blankspace code
points. If the next code point is the start of a template list, consume it and return _template_args_start. If the next code point is the
end of a template list, consume it and return _template_args_end. Otherwise: A token candidate is any WGSL token formed from the non-empty
prefix of the remaining unconsumed code points. The token returned is the longest token candidate that is also a valid lookahead token for
the current parser state.” Behind a `break if` the profile `chromium` passes over semicolons (`docs/disagreements.md`). -/
def scan (profile : Profile) (stack : Stack Token Nonterminal Production) (rest : Rest) :
    Except SyntaxError (Option (Token × String × Nat) × Rest) :=
  let n := countGap (profile.passesSemicolons && isBreakIfDone (top stack)) 0 rest.chars
  let place := rest.place + n
  match rest.chars.drop n, rest.marks.dropWhile (·.1 < place) with
  | [], marks => .ok (none, ⟨place, [], marks⟩)
  | c :: chars, (at_, starts) :: marks =>
    if at_ = place ∧ starts = true ∧ c = '<' then .ok (some (.template_args_start, "<", place), ⟨place + 1, chars, marks⟩)
    else if at_ = place ∧ starts = false ∧ c = '>' then .ok (some (.template_args_end, ">", place), ⟨place + 1, chars, marks⟩)
    else candidate profile stack place (c :: chars) c ((at_, starts) :: marks)
  | c :: chars, [] => candidate profile stack place (c :: chars) c []

/-- The parser of modules. -/
def parser (profile : Profile) : Driver Token Nonterminal Production Rest SyntaxError where
  grammar := grammar
  start := .translation_unit
  action := actionOf
  after := afterOf
  scan := scan profile
  refused _ _ next := match next with
    | some (_, text, place) => .unexpected place text
    | none => .unfinished
  broken := .broken

/-- §3.7: “An identifier must not have the same spelling as a keyword or as a reserved word.” -/
def isReserved (word : String) : Bool := Gen.keywords.contains word || Gen.reservedWords.contains word

mutual
/-- The first name of a tree that starts with two underscores and must not. §3.7: “An identifier must not start with __ (two underscores, U+005F
followed by U+005F).” An identifier is an `ident` or a `member_ident`. A name that means something only where it stands (§3.8) is none, and
nothing is said about it; the profile of a browser refuses it too. Where a profile takes reserved words for names, all but those of rules for diagnostics are refused here, and but for the names in
expressions and of types, which are refused where somebody looks for what they stand for. -/
def underscored (profile : Profile) : SyntaxTree → Option (String × Nat)
  | .token t text place =>
    if t = .ident_pattern_token ∧ (profile.refusesEveryUnderscore ∧ text.startsWith "__" ∨ profile.takesWordsForNames ∧ isReserved text) then some (text, place) else none
  | .node p parts =>
    if p = .ident ∨ p = .member_ident then ((Tree.leavesOfAll parts).find? fun (_, text, _) => text.startsWith "__" || (profile.takesWordsForNames && isReserved text)).map (·.2)
    else if profile.takesWordsForNames ∧ p = .diagnostic_name_token then ((Tree.leavesOfAll parts).find? (·.2.1.startsWith "__")).map (·.2)
    else if profile.takesWordsForNames ∧ p = .template_elaborated_ident then underscoredBehind profile parts
    else underscoredIn profile parts

def underscoredIn (profile : Profile) : List SyntaxTree → Option (String × Nat)
  | [] => none
  | tree :: trees => match underscored profile tree with
    | some found => some found
    | none => underscoredIn profile trees

/-- The same behind the first of some trees. -/
def underscoredBehind (profile : Profile) : List SyntaxTree → Option (String × Nat)
  | [] => none
  | _ :: trees => underscoredIn profile trees
end

/-- The tree of a text that has no comments. -/
def treeOf (profile : Profile) (chars : List Char) : Except SyntaxError SyntaxTree :=
  let lists := templateLists profile chars
  let marks := (lists.map fun l => (l.start, true)) ++ lists.map fun l => (l.stop, false)
  -- A token is read in fewer steps than there are states, so this is more than any text takes.
  (parser profile).parse ((chars.length + 1) * 1024) ⟨0, chars, marks.mergeSort fun a b => a.1 ≤ b.1⟩

/-- Parse a text as a module (§3.1), as a profile does it. §3: “The program text must not include a null code point (U+0000).” -/
def parse (source : String) (profile : Profile := .standard) : Except SyntaxError SyntaxTree :=
  match source.toList.findIdx? (· = '\u0000') with
  | some place => .error (.nullCodePoint place)
  | none => match removeComments profile source.toList with
    | .error place => .error (.openComment place)
    | .ok chars => match treeOf profile chars with
      | .error why => .error why
      | .ok tree => match underscored profile tree with
        | some (word, place) => .error (if word.startsWith "__" then .underscores place word else .reserved place word)
        | none => .ok tree

/-! ## What a module is read as -/

theorem parse_tree {source : String} {profile : Profile} {tree : SyntaxTree} (h : parse source profile = .ok tree) :
    ∃ chars, removeComments profile source.toList = .ok chars ∧ treeOf profile chars = .ok tree := by
  simp only [parse] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i chars is
      refine ⟨chars, is, ?_⟩
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; assumption

/-- spec 067 FR1: **what `parse` gives is a tree of the text's grammar** for a `translation_unit`, with every profile. -/
theorem parse_derives {source : String} {profile : Profile} {tree : SyntaxTree} (h : parse source profile = .ok tree) :
    Derives grammar (.list .translation_unit) tree :=
  have ⟨_, _, is⟩ := parse_tree h
  (parser profile).parse_derives is

/-- Whether characters can be a token. That of the start of a template list is `<`, and that of its end `>`. -/
def Token.Spells (t : Token) (text : List Char) : Prop := t.pattern.Matches text

/-- Whether a character can stand between tokens: blankspace, and with the profile `chromium` a semicolon, which is behind a `break if`. -/
def isGap (profile : Profile) (c : Char) : Bool := isBlank c || (profile.passesSemicolons && c = ';')

/-- Tokens that make up a text from a place on, but for what is between them. -/
inductive Reads (profile : Profile) : (place : Nat) → List Char → List (Token × String × Nat) → Prop where
  | done (place : Nat) {gap : List Char} : gap.all (isGap profile) = true → Reads profile place gap []
  | more (place : Nat) {gap rest : List Char} {t : Token} {text : String} {tokens : List (Token × String × Nat)} :
    gap.all (isGap profile) = true → t.Spells text.toList → Reads profile (place + gap.length + text.length) rest tokens →
    Reads profile place (gap ++ text.toList ++ rest) ((t, text, place + gap.length) :: tokens)

theorem countGap_spec (profile : Profile) (state count : Nat) (text : List Char) :
    ∃ n, countGap (profile.passesSemicolons && isBreakIfDone state) count text = count + n ∧ n ≤ text.length ∧
      (text.take n).all (isGap profile) = true := by
  induction text generalizing count with
  | nil => exact ⟨0, rfl, Nat.le_refl _, rfl⟩
  | cons c text ih =>
    simp only [countGap]
    split
    · rename_i gap
      obtain ⟨n, is, le, all⟩ := ih (count + 1)
      refine ⟨n + 1, by omega, Nat.succ_le_succ le, ?_⟩
      have : isGap profile c = true := by
        simp only [isGap, Bool.or_eq_true, Bool.and_eq_true] at gap ⊢
        exact gap.imp id fun h => ⟨h.1.1, h.2⟩
      simp [this, all]
    · exact ⟨0, rfl, Nat.zero_le _, rfl⟩

theorem longestToken_spec {tokens : List Token} {text : List Char} {t : Token} {n : Nat}
    (h : longestToken tokens text = some (t, n)) : t.pattern.longest text = some n := by
  have step : ∀ (tokens : List Token) (best : Option (Token × Nat)),
      (∀ u m, best = some (u, m) → u.pattern.longest text = some m) →
      ∀ u m, tokens.foldl (fun best t => match best, t.pattern.longest text with
        | some (u, m), some n => if m < n then some (t, n) else some (u, m)
        | none, some n => some (t, n)
        | best, none => best) best = some (u, m) → u.pattern.longest text = some m := by
    intro tokens
    induction tokens with
    | nil => intro best holds u m is; exact holds u m is
    | cons v tokens ih =>
      intro best holds u m is
      refine ih _ ?_ u m is
      intro w k found
      dsimp only at found
      split at found
      · split at found
        · cases found; assumption
        · cases found; exact holds _ _ rfl
      · cases found; assumption
      · exact holds w k found
  exact step tokens none nofun t n h

/-- spec 067 FR1: the token that is found is as long as every other one of these at the beginning of the text. -/
theorem longestToken_is_longest {tokens : List Token} {text : List Char} {t : Token} {n : Nat}
    (h : longestToken tokens text = some (t, n)) : ∀ u ∈ tokens, ∀ m, u.pattern.longest text = some m → m ≤ n := by
  have step : ∀ (tokens : List Token) (best : Option (Token × Nat)),
      ∀ t n, tokens.foldl (fun best t => match best, t.pattern.longest text with
        | some (u, m), some n => if m < n then some (t, n) else some (u, m)
        | none, some n => some (t, n)
        | best, none => best) best = some (t, n) →
      (∀ u m, best = some (u, m) → m ≤ n) ∧ ∀ u ∈ tokens, ∀ m, u.pattern.longest text = some m → m ≤ n := by
    intro tokens
    induction tokens with
    | nil => intro best t n is; exact ⟨fun u m found => by cases (is.symm.trans found); exact Nat.le_refl _, nofun⟩
    | cons v tokens ih =>
      intro best t n is
      obtain ⟨kept, rest⟩ := ih _ t n is
      refine ⟨fun u m found => ?_, fun u there m long => ?_⟩
      · subst found
        dsimp only at kept
        split at kept
        · rename_i found _
          cases found
          split at kept
          · exact Nat.le_trans (Nat.le_of_lt ‹_›) (kept _ _ rfl)
          · exact kept _ _ rfl
        · rename_i found _; cases found
        · exact kept _ _ rfl
      · cases there with
        | tail _ there => exact rest u there m long
        | head =>
          dsimp only at kept
          rw [long] at kept
          cases best with
          | none => exact kept _ _ rfl
          | some best =>
            obtain ⟨w, k⟩ := best
            dsimp only at kept
            split at kept
            · exact kept _ _ rfl
            · exact Nat.le_trans (Nat.le_of_not_lt ‹_›) (kept _ _ rfl)
  exact (step tokens none t n h).2

theorem longestToken_none {tokens : List Token} {text : List Char} (h : longestToken tokens text = none) {t : Token} (mem : t ∈ tokens) :
    t.pattern.longest text = none := by
  cases is : t.pattern.longest text with
  | none => rfl
  | some n =>
    exfalso
    have step : ∀ (tokens : List Token) (best : Option (Token × Nat)), (best.isSome ∨ t ∈ tokens) →
        (tokens.foldl (fun best t => match best, t.pattern.longest text with
          | some (u, m), some n => if m < n then some (t, n) else some (u, m)
          | none, some n => some (t, n)
          | best, none => best) best).isSome := by
      intro tokens
      induction tokens with
      | nil => intro best has; simpa using has
      | cons u tokens ih =>
        intro best has
        refine ih _ ?_
        rcases has with has | mem
        · obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp has
          left
          show Option.isSome (match some b, u.pattern.longest text with
            | some (u', m), some n => if m < n then some (u, n) else some (u', m)
            | none, some n => some (u, n)
            | best, none => best) = true
          obtain ⟨u', m⟩ := b
          cases u.pattern.longest text with
          | none => rfl
          | some n => dsimp only; split <;> rfl
        · rcases List.mem_cons.mp mem with rfl | mem
          · left
            show Option.isSome (match best, t.pattern.longest text with
              | some (u', m), some n => if m < n then some (t, n) else some (u', m)
              | none, some n => some (t, n)
              | best, none => best) = true
            rw [is]
            cases best with
            | none => rfl
            | some b => obtain ⟨u', m⟩ := b; dsimp only; split <;> rfl
          · exact .inr mem
    have := step tokens none (.inr mem)
    rw [longestToken] at h
    rw [h] at this
    cases this

theorem nextToken_spec {profile : Profile} {stack : Stack Token Nonterminal Production} {all : List Token} {text : List Char} {t : Token} {n : Nat}
    (h : nextToken profile stack all text = some (t, n)) : t.pattern.longest text = some n := by
  simp only [nextToken] at h
  split at h
  · exact longestToken_spec h
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩ <;> exact longestToken_spec h

/-- spec 067 FR1: **of the tokens that the parser goes on with, none is longer than the one that is next** (§3.1): “The token returned is the longest token candidate that
is also a valid lookahead token for the current parser state.” A profile can take any token. -/
theorem nextToken_is_longest {profile : Profile} {stack : Stack Token Nonterminal Production} {all : List Token} {text : List Char}
    {t u : Token} {n m : Nat}
    (every : profile.takesEveryToken = false) (h : nextToken profile stack all text = some (t, n))
    (other : u ∈ all) (valid : isValid (top stack) u = true) (goes : goesOnWith stack u = true) (longest : u.pattern.longest text = some m) : m ≤ n := by
  have mem : u ∈ (all.filter (isValid (top stack))).filter (goesOnWith stack) := by simp [other, valid, goes]
  simp only [nextToken, every, Bool.false_eq_true, ite_false] at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨none, -⟩
  · exact longestToken_is_longest h u mem m longest
  · -- One token at least is there, so the first search finds one.
    exact absurd (longestToken_none none mem) (by simp [longest])

/-- What the scanner gives is a token of the text, behind what can stand between two. -/
theorem scan_some {profile : Profile} {stack : Stack Token Nonterminal Production} {rest rest' : Rest} {t : Token} {text : String} {place : Nat}
    (h : scan profile stack rest = .ok (some (t, text, place), rest')) :
    ∃ gap, gap.all (isGap profile) = true ∧ rest.chars = gap ++ text.toList ++ rest'.chars ∧ place = rest.place + gap.length ∧
      rest'.place = place + text.length ∧ t.Spells text.toList := by
  obtain ⟨n, is, le, all⟩ := countGap_spec profile (top stack) 0 rest.chars
  have whole : rest.chars = rest.chars.take n ++ rest.chars.drop n := (List.take_append_drop ..).symm
  have length : (rest.chars.take n).length = n := by simp [le]
  have found {c : Char} {chars : List Char} {marks : List (Nat × Bool)} (left : rest.chars.drop n = c :: chars)
      (h : candidate profile stack (rest.place + n) (c :: chars) c marks = .ok (some (t, text, place), rest')) :
      ∃ gap, gap.all (isGap profile) = true ∧ rest.chars = gap ++ text.toList ++ rest'.chars ∧ place = rest.place + gap.length ∧
        rest'.place = place + text.length ∧ t.Spells text.toList := by
    simp only [candidate] at h
    split at h
    · cases h
    · rename_i u m longest
      have spec := Pattern.longest_matches (nextToken_spec longest)
      split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
        refine ⟨rest.chars.take n, all, ?_, by rw [length], ?_, by simpa [Token.Spells] using spec.2⟩
        · rw [String.toList_ofList, List.append_assoc, List.take_append_drop, ← left]; exact whole
        · rw [String.length_ofList, List.length_take, Nat.min_eq_left spec.1]
  simp only [scan, is, Nat.zero_add] at h
  split at h
  · cases h
  · rename_i left _
    split at h
    · rename_i is
      obtain ⟨-, -, rfl⟩ := is
      simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨rest.chars.take n, all, whole.trans (by rw [left]; simp), by rw [length], rfl, rfl⟩
    · split at h
      · rename_i is
        obtain ⟨-, -, rfl⟩ := is
        simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
        exact ⟨rest.chars.take n, all, whole.trans (by rw [left]; simp), by rw [length], rfl, rfl⟩
      · exact found left h
  · rename_i left _
    exact found left h

/-- Where the scanner finds the end, nothing is left but what can stand between two tokens. -/
theorem scan_none {profile : Profile} {stack : Stack Token Nonterminal Production} {rest rest' : Rest}
    (h : scan profile stack rest = .ok (none, rest')) : rest.chars.all (isGap profile) = true := by
  obtain ⟨n, is, le, all⟩ := countGap_spec profile (top stack) 0 rest.chars
  have never {c : Char} {chars : List Char} {marks : List (Nat × Bool)} {place : Nat} :
      candidate profile stack place chars c marks ≠ .ok (none, rest') := by
    intro h
    simp only [candidate] at h
    split at h
    · cases h
    · split at h <;> cases h
  simp only [scan, is, Nat.zero_add] at h
  split at h
  · rename_i left
    rw [← List.take_append_drop n rest.chars, left, List.append_nil]
    exact all
  · split at h
    · cases h
    · split at h
      · cases h
      · exact absurd h never
  · exact absurd h never

/-- spec 067 FR1: **the leaves of what `parse` gives are the whole text without its comments**: tokens in their order, each at its place with its
characters, and nothing but blankspace between them, or with the profile `chromium` a semicolon behind a `break if`. -/
theorem parse_reads {source : String} {profile : Profile} {tree : SyntaxTree} (h : parse source profile = .ok tree) :
    ∃ chars, removeComments profile source.toList = .ok chars ∧ Reads profile 0 chars tree.leaves := by
  obtain ⟨chars, is, h⟩ := parse_tree h
  obtain ⟨next, rest, first, scans⟩ := (parser profile).parse_scans h
  -- What comes first is found from the start of the text on, and what comes next behind each token.
  have reads {next : Option (Token × String × Nat)} {rest : Rest} {tokens : List (Token × String × Nat)}
      (scans : Scans (parser profile) next rest tokens) : ∀ {stack : Stack Token Nonterminal Production} {before : Rest},
      scan profile stack before = .ok (next, rest) → Reads profile before.place before.chars tokens := by
    induction scans with
    | done rest => intro stack before found; exact .done _ (scan_none found)
    | @more t rest rest' next tokens stack' found' _ ih =>
      intro stack before found
      obtain ⟨t, text, place⟩ := t
      obtain ⟨gap, all, is, rfl, after, spells⟩ := scan_some found
      rw [is]
      exact .more _ all spells (after ▸ ih found')
  exact ⟨chars, is, reads scans first⟩

end Shaders.Wgsl
