import EcmaParse.Lex.Chars

/-!
# What the parse of a source text is (§12, §12.10)

`IsParse G U nt mask src ts t`: the source `src`, read as the tokens `ts`, has the parse tree `t` as
an instance of `nt`. The tokens are found from left to right. At each point the grammar decides
which lexical goal symbol reads the next input element, and whether a semicolon is inserted before
it. `Parse.sound` and `Parse.complete` prove the parser against these definitions, so this file,
`Grammar/Meaning.lean` and the transcribed grammar are what a reader has to agree with.
-/

namespace EcmaParse
open Ecma Ecma.Notation

variable (G : Prods) (U : Unicode)

/-- `nt` derives the first `n` code points of `cs`, with the tree `t`. The code points after them
only answer lookahead restrictions. -/
def LexDerives (nt : Name) (cs : List Ch) (n : Nat) (t : Raw) : Prop :=
  Derives G .codePoints (lexReading U cs) nt 0 0 n t

/-- “The source text is scanned from left to right, repeatedly taking the longest possible sequence
of code points as the next input element” (§12): under the goal symbol `g`, that is the first `n`
code points of `cs`. -/
def Longest (g : Name) (cs : List Ch) (n : Nat) : Prop :=
  0 < n ∧ (∃ t, LexDerives G U g cs n t) ∧ ∀ n' t, LexDerives G U g cs n' t → n' ≤ n

/-- The input elements that are not tokens. “Input elements other than white space and comments form
the terminal symbols for the syntactic grammar … line terminators, although not considered to be
tokens, also become part of the stream of input elements” (§5.1.2). Annex B.1.1 lets a script start with an
|HTMLCloseComment|; without the annex there is no such nonterminal. -/
def triviaNames : List Name :=
  [n%"WhiteSpace", n%"LineTerminator", n%"Comment", n%"HashbangComment", n%"HTMLCloseComment"]

/-- The first `n` code points of `cs` are white space, a line terminator or a comment. -/
def Trivia (cs : List Ch) (n : Nat) : Prop := ∃ nt ∈ triviaNames, ∃ t, LexDerives G U nt cs n t

/-- |LineTerminator| (§12.3): <LF>, <CR>, <LS>, <PS>. -/
def isLineTerminator (c : Nat) : Bool :=
  Nat.beq c 0x0A || Nat.beq c 0x0D || Nat.beq c 0x2028 || Nat.beq c 0x2029

/-- Is there a line terminator among the first `n` code points of `cs`? For a comment: “if a
|MultiLineComment| contains one or more line terminators, then it is replaced by a single line
terminator, which becomes part of the stream of input elements” (§5.1.2). -/
def hasLineTerminator (cs : List Ch) (n : Nat) : Bool := (cs.take n).any fun c => isLineTerminator c.cp

/-- `Skip G U g c cs nl cs' c'`: input elements that are not tokens lead from `cs` to `cs'`; `nl`
tells whether a line terminator is among them. The goal symbol is `c` for the first element, `g` for
the ones after it, and `c'` for the element at `cs'`. -/
inductive Skip (g : Name) : Name → List Ch → Bool → List Ch → Name → Prop where
  | none {c cs} : Skip g c cs false cs c
  | more {c cs n nl cs' c'} : Longest G U c cs n → Trivia G U cs n →
      Skip g g (cs.drop n) nl cs' c' → Skip g c cs (hasLineTerminator cs n || nl) cs' c'

/-- What must not come right after a |NumericLiteral|. -/
def afterNumber : List Name := [n%"IdentifierStart", n%"DecimalDigit"]

/-- “The |SourceCharacter| immediately following a |NumericLiteral| must not be an |IdentifierStart| or
|DecimalDigit|. For example: `3in` is an error and not the two input elements `3` and `in`.” (§12.9.3):
this is so when the first `n` code points of `cs` are the next token. It is asked of the longest match, so
`1.a` is an error too, and not `1` and `.a`. -/
def Separated (cs : List Ch) (n : Nat) : Prop :=
  (∃ t, LexDerives G U n%"NumericLiteral" cs n t) →
    ¬ ∃ nt ∈ afterNumber, ∃ m t, LexDerives G U nt (cs.drop n) m t

/-- `NextToken G U g c cs nl src n`: the next token of `cs` is the first `n` code points of `src`,
and `nl` tells whether a line terminator comes before it. -/
def NextToken (g c : Name) (cs : List Ch) (nl : Bool) (src : List Ch) (n : Nat) : Prop :=
  ∃ c', Skip G U g c cs nl src c' ∧ Longest G U c' src n ∧ ¬ Trivia G U src n ∧ Separated G U src n

/-- No token is left in `cs`. -/
def NoToken (g c : Name) (cs : List Ch) : Prop := ∃ nl c', Skip G U g c cs nl [] c'

/-- A token, or a semicolon that was inserted. -/
inductive Token where
  /-- The first `n` code points of `src`, which is the source from the token on. -/
  | source (src : List Ch) (n : Nat)
  /-- An inserted semicolon: after a token that ends at offset `pos`, in front of `rest`. With
  `doWhile`, it may only end a do-while statement. -/
  | semicolon (doWhile : Bool) (pos : Nat) (rest : List Ch)
deriving Repr, Inhabited

/-- The offset where the first `n` of some code points end; `d` when `n` is 0. -/
def endOf (d : Nat) : List Ch → Nat → Nat
  | c :: cs, n + 1 => endOf c.stop cs n
  | _, _ => d

namespace Token

/-- The code points of a token. -/
def text : Token → List Nat
  | .source src n => (src.take n).map (·.cp)
  | .semicolon _ _ _ => [0x3B]

/-- The source after a token. -/
def rest : Token → List Ch
  | .source src n => src.drop n
  | .semicolon _ _ rest => rest

/-- Where a token starts, as an offset in the source. -/
def start : Token → Nat
  | .source (c :: _) _ => c.start
  | .source [] _ => 0
  | .semicolon _ pos _ => pos

/-- Where a token ends. -/
def stop : Token → Nat
  | .source src n => endOf 0 src n
  | .semicolon _ pos _ => pos

/-- The tree of a token that the lexical grammar derives, inside a tree of the syntactic grammar:
`Raw.node 0` marks one terminal. -/
def tokenTree (t : Raw) : Raw := .node 0 0 [t]

/-- `k.Is G U e r`: the token `k` is an instance of the terminal `e`, with the tree `r`. A terminal
of fixed text is a token with exactly that text; a terminal that the lexical grammar defines is a
token which that nonterminal derives. An inserted semicolon is only where §12.10.1 allows one. -/
def Is : Token → Elem → Raw → Prop
  | .source src n, .word w, r =>
    (source src n).text = w ∧ r = .leaf (source src n).start (source src n).stop 0
  | .source src n, .semi _, r =>
    (source src n).text = [0x3B] ∧ r = .leaf (source src n).start (source src n).stop 0
  | .source src n, .token nt excluded, r =>
    ∃ t, LexDerives G U nt src n t ∧ (source src n).text ∉ excluded ∧ r = tokenTree t
  | .semicolon doWhile pos _, .semi s, r =>
    (s = .doWhile ∨ (s = .free ∧ doWhile = false)) ∧ r = .leaf pos pos 0
  | _, _, _ => False

end Token

/-- The source after the first `i` of the tokens `ts`; `src` is the whole source. -/
def restAt (src : List Ch) (ts : List Token) : Nat → List Ch
  | 0 => src
  | i + 1 => match ts[i]? with
    | some k => k.rest
    | none => []

/-- The goal symbol of the first input element after `j` tokens of a parse for `nt`, where `g` is that
of the ones after it: “The |InputElementHashbangOrRegExp| goal is used at the start of a |Script| or
|Module|” (§12). -/
def firstGoal (nt : Name) (j : Nat) (g : Name) : Name :=
  if Nat.beq j 0 && (Nat.beq nt n%"Script" || Nat.beq nt n%"Module") then
    n%"InputElementHashbangOrRegExp"
  else g

/-- The source goes on with a sequence of tokens (§5.1.5.7). “It is considered an editorial error for
a token sequence … to appear in a lookahead restriction … if the choices of lexical goal symbols to
use could change whether or not [it] would be a prefix of the resulting token sequence”: every goal
symbol of a place answers the same, and this uses |InputElementDiv|. `g` is the goal symbol of the
first input element, which is another one only at the start of a |Script| or |Module|. -/
def GoesOn : (g : Name) → List Ahead → List Ch → Prop
  | _, [], _ => True
  | g, .noLineTerminator :: s, cs =>
    (∀ src n, ¬ NextToken G U n%"InputElementDiv" g cs true src n) ∧ GoesOn g s cs
  | g, .elem e :: s, cs => ∃ nl src n, NextToken G U n%"InputElementDiv" g cs nl src n ∧
      (∃ w, e = .word w ∧ (Token.source src n).text = w) ∧
      GoesOn n%"InputElementDiv" s (src.drop n)

/-- A restriction holds where the source goes on with `cs`; `g` is the goal symbol of the first input
element there. -/
def TokenHolds (g : Name) (cs : List Ch) : Check → Prop
  /- “it may not be used if a |LineTerminator| occurs in the input stream at the indicated position”
  (§5.1.5.8) -/
  | .noLineTerminator => GoesOn G U g [.noLineTerminator] cs
  | .lookahead must seqs => (∃ s ∈ seqs, GoesOn G U g s cs) ↔ must = true
  | .butNot _ | .onlyIf _ | .notAhead _ _ => False

/-- How the syntactic grammar reads the tokens `ts` of the source `src`. `g` is the goal symbol of the
first input element of `src`, for the restrictions there. -/
def tokenReading (g : Name) (src : List Ch) (ts : List Token) : Reading where
  elem j e r := ∃ k, ts[j]? = some k ∧ k.Is G U e r
  holds j c _ :=
    TokenHolds G U (if Nat.beq j 0 then g else n%"InputElementDiv") (restAt src ts j) c

section parse
variable (nt : Name) (mask : Nat) (src : List Ch)

/-- How the tokens `ts` of the source are read in a parse for `nt`. -/
abbrev readingOf (ts : List Token) : Reading :=
  tokenReading G U (firstGoal nt 0 n%"InputElementDiv") src ts

/-- The grammar permits the input element `e` after the tokens `ts`. -/
def PermitsAfter (ts : List Token) (e : Elem) : Prop :=
  Permitted G .tokens (readingOf G U nt src ts) nt mask ts.length e

/-- The lexical goal symbol after the tokens `ts` (§12). -/
def GoalAfter (ts : List Token) (g : Name) : Prop :=
  let regExp := PermitsAfter G U nt mask src ts (.token n%"RegularExpressionLiteral" [])
  let tail := PermitsAfter G U nt mask src ts (.token n%"TemplateMiddle" []) ∨
    PermitsAfter G U nt mask src ts (.token n%"TemplateTail" [])
  /- “The |InputElementRegExpOrTemplateTail| goal is used in syntactic grammar contexts where a
  |RegularExpressionLiteral|, a |TemplateMiddle|, or a |TemplateTail| is permitted. The
  |InputElementRegExp| goal symbol is used in all syntactic grammar contexts where a
  |RegularExpressionLiteral| is permitted but neither a |TemplateMiddle|, nor a |TemplateTail| is
  permitted. The |InputElementTemplateTail| goal is used in all syntactic grammar contexts where a
  |TemplateMiddle| or a |TemplateTail| is permitted but a |RegularExpressionLiteral| is not
  permitted. In all other contexts, |InputElementDiv| is used as the lexical goal symbol.” -/
  (regExp ∧ tail ∧ g = n%"InputElementRegExpOrTemplateTail") ∨
  (regExp ∧ ¬ tail ∧ g = n%"InputElementRegExp") ∨
  (¬ regExp ∧ tail ∧ g = n%"InputElementTemplateTail") ∨
  (¬ regExp ∧ ¬ tail ∧ g = n%"InputElementDiv")

/-- The token `k` is “allowed by [some] production of the grammar” after the tokens `ts`. -/
def Allowed (ts : List Token) (k : Token) : Prop :=
  ∃ e r, k.Is G U e r ∧ PermitsAfter G U nt mask src ts e

/-- The source goes on with `/` at `s`, where division or an assignment with `/=` may follow the tokens `ts`: “where the first
non-whitespace, non-comment code point after a |LineTerminator| is U+002F (SOLIDUS) and the syntactic context allows division or
division-assignment, no semicolon is inserted at the |LineTerminator|” (§12, its note). The rule of §12.10.1 asks whether the token is
allowed, and `/=` is not where only `/` is, after `a in b`: docs/spec-issues/semicolon-before-division-assignment.md. -/
def Divides (ts : List Token) (s : List Ch) : Prop :=
  s.head?.map Ch.cp = some 0x2F ∧
    (PermitsAfter G U nt mask src ts (.word [0x2F]) ∨ PermitsAfter G U nt mask src ts (.word [0x2F, 0x3D]))

/-- Where the last of the tokens ends. -/
def lastStop (ts : List Token) : Nat := (ts.getLast?.map Token.stop).getD 0

/-- `Follows ts k`: after the tokens `ts`, the source is read as the token `k`. -/
inductive Follows (ts : List Token) : Token → Prop where
  /-- The next token of the source, when it is allowed. -/
  | token {g nl s n} : GoalAfter G U nt mask src ts g →
      NextToken G U g (firstGoal nt ts.length g) (restAt src ts ts.length) nl s n →
      Allowed G U nt mask src ts (.source s n) → Follows ts (.source s n)
  /-- “When … a token (called the offending token) is encountered that is not allowed by any
  production of the grammar, then a semicolon is automatically inserted before the offending token if
  … The offending token is separated from the previous token by at least one |LineTerminator|. The
  offending token is `}`.” (§12.10.1) At a |LineTerminator| in front of `/` it is not where the source can
  go on with a division (`Divides`).

  A production with `[no LineTerminator here]` “may not be used if a |LineTerminator| occurs”
  there, so this rule also inserts the semicolon before a restricted token. -/
  | semicolon {g nl s n} : GoalAfter G U nt mask src ts g →
      NextToken G U g (firstGoal nt ts.length g) (restAt src ts ts.length) nl s n →
      ¬ Allowed G U nt mask src ts (.source s n) →
      (nl = true ∧ ¬ Divides G U nt mask src ts s ∨ (Token.source s n).text = [0x7D]) →
      Allowed G U nt mask src ts (.semicolon false (lastStop ts) s) →
      Follows ts (.semicolon false (lastStop ts) s)
  /-- “The previous token is `)` and the inserted semicolon would then be parsed as the terminating
  semicolon of a do-while statement.” -/
  | doWhile {g nl s n} : GoalAfter G U nt mask src ts g →
      NextToken G U g (firstGoal nt ts.length g) (restAt src ts ts.length) nl s n →
      ¬ Allowed G U nt mask src ts (.source s n) →
      ¬ (nl = true ∧ ¬ Divides G U nt mask src ts s ∨ (Token.source s n).text = [0x7D]) →
      ts.getLast?.map Token.text = some [0x29] →
      Allowed G U nt mask src ts (.semicolon true (lastStop ts) s) →
      Follows ts (.semicolon true (lastStop ts) s)

/-- The source is read as the tokens `ts`, and maybe more. -/
inductive Reads : List Token → Prop where
  | nil : Reads []
  | snoc {ts k} : Reads ts → Follows G U nt mask src ts k → Reads (ts ++ [k])

/-- After the tokens `ts` the source has no more. -/
def Finished (ts : List Token) : Prop :=
  ∃ g, GoalAfter G U nt mask src ts g ∧
    NoToken G U g (firstGoal nt ts.length g) (restAt src ts ts.length)

/-- `t` is a parse tree of the tokens `ts`. -/
def Tree (ts : List Token) (t : Raw) : Prop :=
  Derives G .tokens (readingOf G U nt src ts) nt mask 0 ts.length t

/-- The parse of the source `src` as an instance of `nt` with the parameters `mask`: its tokens and
its parse tree. -/
inductive IsParse : List Token → Raw → Prop where
  | whole {ts t} : Reads G U nt mask src ts → Finished G U nt mask src ts →
      Tree G U nt mask src ts t → IsParse ts t
  /-- “When … the end of the input stream of tokens is encountered and the parser is unable to parse
  the input token stream as a single instance of the goal nonterminal, then a semicolon is
  automatically inserted at the end of the input stream.” (§12.10.1) -/
  | semicolon {ts t} : Reads G U nt mask src ts → Finished G U nt mask src ts →
      (∀ t', ¬ Tree G U nt mask src ts t') →
      Tree G U nt mask src (ts ++ [.semicolon false (lastStop ts) []]) t →
      IsParse (ts ++ [.semicolon false (lastStop ts) []]) t

end parse
end EcmaParse
