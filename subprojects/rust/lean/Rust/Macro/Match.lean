import Rust.Macro.Follow
import Rust.Syntax.Parse

/-!
# Matching an invocation (macro.decl.transcription)

"When matching, no lookahead is performed; if the compiler cannot unambiguously determine how to parse the macro invocation one token at a time, then it is an error."
(macro.decl.transcription.lookahead) So all places of the matcher that the tokens read so far can have led to are kept, and with each token either all that ask for it go on, or the single
one that waits for a fragment reads that.
-/

namespace Rust.Macro

open Grammar Grammar.Reference Lexer Syntax

/-- What a metavariable is bound to: the words that replace it, or the same for each repetition. -/
inductive Bound where
  | one (words : List Word)
  | many (all : List Bound)
  deriving Inhabited

abbrev Bindings := List (String × Bound)

/-- What is still to be matched. -/
inductive Todo where
  | part (own : Matcher)
  | separator (own : Word)
  /-- The end of one repetition, with the place where it began. -/
  | again (parts : List Matcher) (separator : Option Word) (how : Often) (since : Nat)

/-- A place in the matcher, with what is bound so far: of each repetition that it's in, what the repetitions before have bound, the last first, and what this one has. -/
structure Thread where
  todo : List Todo
  frames : List Bindings

def bindAll (names : List String) : Bindings := names.map fun name => (name, .many [])

/-- What the names of a repetition have with one repetition more: "metavariables are matched to every repetition of their corresponding fragment" (macro.decl.repetition.fragment). "Each matched metavariable in a
macro repetition in matching is bound separately, where the matches are stored in an ordered collection" (macros.fls_b5u47tuu136r/1): "The matching sequence of tokens is stored in an ordered collection at the
current repetition index", and "The current repetition index is incremented by one" (macros.fls_wpi2i6hoj3li/1, macros.fls_uuey421a8n96/1), which here is how many there are: it "is
initialized to zero, and incremented by one" (macros.fls_finzfb5ljkf8/1). -/
def gathered (all : Bindings) (one : Bindings) : Bindings :=
  all.map fun (name, before) => (name, match before with
    | .many others => .many (((one.lookup name).getD (.many [])) :: others)
    | own => own)

/-- The repetitions of each name were put in front of each other. -/
def turned (all : Bindings) : Bindings := all.map fun (name, own) => (name, match own with
  | .many others => .many others.reverse
  | own => own)

/-- All places from which the next token is looked at, and the ends that were reached. "A macro repetition in matching allows for a syntactic pattern to be matched zero or multiple times during macro matching"
(macros.fls_8byjmlgum2f3/1), and "Repetition in a macro matcher is matched based on how many times the pattern appears consecutively optionally separated by a separator" (macros.fls_ghqjk6xj85ng/1). `place` is how many words were read, so that a repetition that has read nothing isn't begun again. -/
def settle (place : Nat) : (most : Nat) → List Thread → List Thread
  | 0, all => all
  | _, [] => []
  | most + 1, thread :: rest =>
    match thread.todo, thread.frames with
    | .part (.often parts separator how) :: todo, frame :: frames =>
      let names := (boundInAll 0 parts).map (·.1.name)
      let without := if how == .some then [] else [Thread.mk todo ((bindAll names ++ frame) :: frames)]
      let within : Thread := ⟨parts.map .part ++ .again parts separator how place :: todo, [] :: bindAll names :: frame :: frames⟩
      settle place most (within :: without ++ rest)
    | .again parts separator how since :: todo, one :: all :: frame :: frames =>
      let all := gathered all one
      let out : Thread := ⟨todo, (turned all ++ frame) :: frames⟩
      /- With a separator a repetition gets on, also one that matches nothing between two of them. -/
      let more := if how == .optional || (since == place && separator.isNone) then [] else
        let begin' := match separator with
          | some own => [Todo.separator own]
          | none => []
        [Thread.mk (begin' ++ parts.map .part ++ .again parts separator how place :: todo) ([] :: all :: frame :: frames)]
      settle place most (out :: more ++ rest)
    | _, _ => thread :: settle place most rest

/-- Why no rule was taken. -/
inductive Failed where
  /-- The words don't match, and the next rule is tried. -/
  | no (place : Nat)
  /-- The rule of the text that is broken, and no other rule is tried. -/
  | wrong (rule : String) (place : Nat)

/-- Whether two tokens are the same for a matcher. "Tokens that aren't part of such an invocation are matched and transcribed literally" (macro.decl.transcription.syntax), and names as they are normalized,
for "procedural and declarative macros receive normalized identifiers in their input" (ident.normalization). "The second macro can't use literal tokens to match the fragments in the matcher, only a fragment
specifier of the same type" (macro.decl.transcription.fragment): a fragment is never the same as a token. -/
def sameWord (one other : Word) : Bool :=
  match one, other with
  | .token a _ _, .token b _ _ => a.text == b.text || (match one.ident?, other.ident? with
    | some a, some b => a.name == b.name && a.isRaw == b.isRaw
    | _, _ => false)
  | _, _ => false

section
variable (grammar : Ready.Grammar) (words : Array Word)

/-- The production that a fragment is one of, and under which name it's kept as a whole (macro.decl.meta.specifier). The FLS has the same as a list: "Fragment specifier block requires a block expression"
(macros.fls_p9eqa17d3dx/1), "Fragment specifier item requires an item" (macros.fls_9fioah171ojx/1), "Fragment specifier literal requires optional character 0x2D (hyphen-minus), followed by a literal expression"
(macros.fls_w5dzv3z4zd5a/1), "Fragment specifier meta requires an attribute content" (macros.fls_wtol98rrqka5/1), "Fragment specifier pat requires a pattern" (macros.fls_iorqt9q4ie9j/1), "Fragment specifier
pat_param requires a pattern-without-alternation" (macros.fls_2zjed913qpvi/1), "Fragment specifier path requires a type path" (macros.fls_3zdts0fsa36u/1), "Fragment specifier ty requires a type specification"
(macros.fls_6annifhk6cd8/1) and "Fragment specifier vis requires a possibly empty visibility modifier" (macros.fls_2zu22efr6ncy/1), and an empty one isn't matched everywhere
(`docs/spec-issues/rust-visibilities-with-nothing-in-them.md`). -/
def Fragment.production : Fragment → Name × Name
  /- "`block`: a BlockExpressionNoInnerAttributes" (macro.decl.meta.specifier/2) -/
  | .block => (.BlockExpressionNoInnerAttributes, .BlockExpression)
  /- "`expr`: an Expression" (macro.decl.meta.specifier/3) -/
  | .expr | .expr2021 => (.Expression, .Expression)
  /- "`item`: an Item" (macro.decl.meta.specifier/6) -/
  | .item => (.Item, .Item)
  /- "`literal`: matches `-`^?LiteralExpression" (macro.decl.meta.specifier/8), which is what LiteralPattern says. -/
  | .literal => (.LiteralPattern, .LiteralExpression)
  /- "`meta`: an Attr, the contents of an attribute" -/
  | .meta => (.Attr, .Attr)
  /- "`pat`: a Pattern (see macro.decl.meta.edition2021)" -/
  | .pat => (.Pattern, .Pattern)
  /- "`pat_param`: a PatternNoTopAlt" -/
  | .patParam => (.PatternNoTopAlt, .PatternNoTopAlt)
  /- "`path`: a TypePath" (macro.decl.meta.specifier/12) -/
  | .path => (.TypePath, .TypePath)
  | .stmt => (.Statement, .Statement)
  /- "`ty`: a Type" (macro.decl.meta.specifier/15) -/
  | .ty => (.«Type», .«Type»)
  | .vis => (.Visibility, .Visibility)
  | .ident | .lifetime | .tt => (.Token, .Token)

/-- Whether a specifier is tried on what another macro has matched as a whole. Where it is, and that doesn't fit, no other rule is tried. No text says it, and this is what `rustc` does
(`docs/spec-issues/rust-fragments-that-are-passed-on.md`). -/
def Fragment.isTriedOn (fragment : Fragment) (is : Name) (tree : Node) : Bool :=
  let isExpression := is == .Expression || is == .LiteralExpression
  match fragment with
  | .tt | .item | .stmt => true
  | .block => isExpression || is == .BlockExpression || is == .Statement
  | .expr | .expr2021 => isExpression || is == .BlockExpression || is == .TypePath
  | .literal => is == .LiteralExpression || (is == .Expression && isLiteral tree)
  | .pat | .patParam => isExpression || [.Attr, .Pattern, .PatternNoTopAlt, .TypePath, .«Type»].contains is
  | .path | .meta => isExpression || [.Attr, .Pattern, .PatternNoTopAlt, .TypePath, .Statement, .«Type»].contains is
  | .ty => is == .TypePath || is == .«Type»
  | .vis => true
  | .ident | .lifetime => false

/-- Whether a specifier keeps what another macro has matched as it is: "only a fragment specifier of the same type" (macro.decl.transcription.fragment), and those that `rustc` takes, too
(`docs/spec-issues/rust-fragments-that-are-passed-on.md`). -/
def Fragment.keeps (fragment : Fragment) (is : Name) : Bool :=
  is == (production fragment).2 || match fragment, is with
    | .expr2021, .Expression | .literal, .Expression | .expr, .LiteralExpression | .expr2021, .LiteralExpression => true
    | .pat, _ | .patParam, _ => [.Expression, .LiteralExpression, .Pattern, .PatternNoTopAlt].contains is
    | _, _ => false

/-- The keywords that an expression can begin with, where a macro looks at one token only. -/
def expressionWords : List String :=
  ["crate", "self", "super", "Self", "async", "break", "continue", "false", "for", "if", "loop", "match", "move", "return", "static", "true", "unsafe", "while", "box", "yield", "try", "gen"]

def typeWords : List String := ["crate", "self", "super", "Self", "dyn", "extern", "fn", "for", "impl", "unsafe", "typeof"]

/-- Whether a specifier is tried where a word comes next. "No lookahead is performed" (macro.decl.transcription.lookahead), and no text says what a fragment can begin with for a macro. This is what
`rustc` does with each token in each edition (`docs/spec-issues/rust-where-a-fragment-begins.md`). "Fragment specifier expr and expr_2021 requires an expression that is not an underscore expression or const block expression"
(macros.fls_k00bck2k8tde/1): `expr` takes both from the 2024 edition on, as the Reference says (`docs/spec-issues/rust-slips.md`). -/
def Fragment.canBegin (fragment : Fragment) : Word → Bool
  | .fragment is tree => fragment.isTriedOn is tree
  | .token own cls mark =>
    let word := Word.token own cls mark
    let isBlank := word.hasText "_"
    let isWord := (own.is == .IDENTIFIER_OR_KEYWORD && !isBlank) || own.is == .RAW_IDENTIFIER || own.body == "$crate"
    let isName := own.body == "$crate" || (grammar.lexical.getD cls []).contains .IDENTIFIER
    let isLiteral := [.CHAR_LITERAL, .STRING_LITERAL, .RAW_STRING_LITERAL, .BYTE_LITERAL, .BYTE_STRING_LITERAL, .RAW_BYTE_STRING_LITERAL, .C_STRING_LITERAL, .RAW_C_STRING_LITERAL, .FLOAT_LITERAL,
      .INTEGER_LITERAL].contains own.is
    let isOneOf (signs : List String) : Bool := signs.any word.hasText
    let typeSigns := ["(", "[", "::", "*", "!", "&", "&&", "<<", "<", "?"]
    match fragment with
    /- "`ident`: an IDENTIFIER_OR_KEYWORD except `_`, RAW_IDENTIFIER, or `$crate`" (macro.decl.meta.specifier): keywords too, where by the FLS "Fragment specifier ident requires a pure identifier"
    (macros.fls_pf0qrz5nadl2/1; `docs/spec-issues/rust-slips.md`). -/
    | .ident => isWord
    /- "`lifetime`: a LIFETIME_TOKEN" (macro.decl.meta.specifier) "Fragment specifier lifetime requires character sequence 0x27 0x5F (apostrophe, low line), or character 0x27 (apostrophe) followed by an
    identifier." (macros.fls_j2o0f52zyvyb/1) -/
    | .lifetime => own.is == .LIFETIME_TOKEN
    | .tt | .item | .stmt => !isClosing word
    | .vis => isWord || isBlank || own.is == .LIFETIME_TOKEN || isOneOf ("," :: typeSigns)
    | .block => word.hasText "{"
    /- "In particular, the `literal` fragment specifier for by-example macros matches literal tokens with arbitrary suffixes." (lex.token.literal.suffix.validity) -/
    | .literal => isLiteral || isOneOf ["true", "false", "-"]
    | .meta | .path => isWord || isBlank || word.hasText "::"
    | .pat | .patParam => isWord || isBlank || isLiteral || isOneOf ["(", "[", "::", "-", "&", "&&", "<<", "<", "..", "..."] || (fragment == .pat && word.hasText "|")
    | .ty => isName || isBlank || own.is == .LIFETIME_TOKEN || isOneOf (typeWords ++ typeSigns)
    | .expr | .expr2021 => isName || isLiteral || own.is == .LIFETIME_TOKEN
      || isOneOf (expressionWords ++ ["(", "[", "{", "::", "-", "*", "!", "&", "|", "&&", "||", "<<", "<", "..", "...", "..=", "#"]) || (fragment == .expr && isOneOf ["_", "const"])

/-- The longest of some ways, if there is one. -/
def longest (all : Array Parsed) : Option Parsed :=
  all.foldl (fun best one => match best with
    | some own => if own.to < one.to then some one else best
    | none => some one) none

mutual
/-- Whether an expression is one of these, or ends with one. -/
def endsIn (these : List Name) : Node → Bool
  | .leaf _ => false
  | .node n parts => these.contains n || lastEndsIn these parts

def lastEndsIn (these : List Name) : List Node → Bool
  | [] => false
  | [one] => endsIn these one
  | _ :: rest => lastEndsIn these rest
end

/-- What a metavariable takes from a place on: its words, and where it ends, which can be inside of a token that is taken apart. In `<$t:ty>` the type of `<Vec<u8>>` ends behind the first `>` of the `>>`. "It is a static error if matching a
candidate macro matcher fails while parsing into a metavariable and having consumed at least one token while parsing the metavariable" (macros.fls_3qzes4lr8yuv): nothing comes if a way went on behind the
longest that matches and broke off there, as in `a +` for an expression (`docs/spec-issues/rust-fragments-that-break-off.md`). -/
def Fragment.take (fragment : Fragment) (place : Nat) (memo : Memo) : Option (List Word × Spot) × Memo :=
  let depth := (words.size + 1) * 400
  let whole (own : Option Parsed) (memo : Memo) : Option (List Word × Spot) := own.bind fun own =>
    /- Behind a range another `..` "requires parentheses" (expr.precedence), and so it's left for what comes next. -/
    let isRange := endsIn [.RangeExpression] own.tree && (wordAt grammar.classes words own.to).any fun (next, _) => next.hasText ".." || next.hasText "..="
    if own.to < memo.furthest && !isRange then none else some ([.fragment (production fragment).2 own.tree], own.to)
  let behind (count : Nat) : Spot := (place + count) * 64
  let memo := { memo with furthest := behind 0 }
  let has (i : Nat) (text : String) : Bool := (words[place + i]?).any (·.hasText text)
  /- "A Statement without the trailing semicolon (except for item statements that require semicolons)" (macro.decl.meta.specifier) "Fragment specifier stmt requires a statement without trailing character 0x3B
  (semicolon), excluding items that require character 0x3B (semicolon)." (macros.fls_mb3yr1j7npv5/1) -/
  let statement (memo : Memo) : Option (List Word × Spot) × Memo :=
    /- No item begins with `default` there, which is a name (`unstableRule`). -/
    let first := behindAttributes words.size place
    let isName := (words[first]?).any (·.hasText "default") && !((words[first + 1]?).any fun own => own.hasText "!" || own.hasText "::")
    let (items, memo) := if isName then (#[], memo) else parse grammar words depth ⟨.Item, .free, place * 64⟩ memo
    let items := items.filter fun one => !(one.tree.leaves.getLast?.any (·.hasText ";") && (part? .MacroItem one.tree).any (fun own => (part? .MacroInvocationSemi own).isSome))
    let withoutLast := match grammar.rules[(Name.LetStatement).ctorIdx]! with
      | .seq parts => .seq parts.dropLast
      | other => other
    let (lets, memo) := run grammar words (parse grammar words depth) .free 1000 withoutLast { trees := [], to := place * 64 } memo
    let (others, memo) := parse grammar words depth ⟨.Expression, .free, place * 64⟩ memo
    let all := items ++ lets.map (fun one => { tree := .node .LetStatement one.trees.reverse, to := one.to }) ++ others
    let all := all.map fun one => { one with tree := .node .Statement [one.tree] }
    /- And one that was matched before, with attributes in front of it. -/
    match if all.isEmpty then matchedBehind grammar words (parse grammar words depth) .Statement (place * 64) memo else none with
    | some own => (some ([.fragment .Statement own.tree], own.to), memo)
    | none => (notChained (whole (longest all) memo), memo)
  match words[place]? with
  | some word =>
    match fragment, word with
    /- "The `ident`, `lifetime`, and `tt` fragment types are an exception, and can be matched by literal tokens" (macro.decl.transcription.fragment): their tokens stay what they are. -/
    | .ident, _ | .lifetime, _ => (if fragment.canBegin grammar word then some ([word], behind 1) else none, memo)
    /- "`tt`: a TokenTree (a single token or tokens in matching delimiters `()`, `[]`, or `{}`)" (macro.decl.meta.specifier) "Fragment specifier tt requires a `TokenTree`." (macros.fls_xbuixjt9pum6/1) -/
    | .tt, _ =>
      if isOpening word then
        let length := treeLength 0 (words.toList.drop place)
        (some ((words.extract place (place + length)).toList, behind length), memo)
      else (some ([word], behind 1), memo)
    | .stmt, .fragment .Statement _ => (some ([word], behind 1), memo)
    | other, .fragment is _ =>
      if other == .stmt then statement memo
      else if other == .vis then (some (if other.keeps is then ([word], behind 1) else ([], behind 0)), memo)
      else
        /- More can stand behind it that belongs to the same expression, type or pattern. -/
        let (all, memo) := parse grammar words depth ⟨(production other).1, .free, place * 64⟩ memo
        let best := longest all
        (if best.any (·.to < memo.furthest) then none else if other.keeps is && best.all (·.to ≤ behind 1) then some ([word], behind 1) else whole best memo, memo)
    /- "`vis`: a possibly empty Visibility qualifier" (macro.decl.meta.specifier) -/
    | .vis, _ =>
      let (all, memo) := parse grammar words depth ⟨.Visibility, .free, place * 64⟩ memo
      let own := (longest all).map fun own => ([Word.fragment .Visibility own.tree], own.to)
      /- `pub` alone is one, too, whatever comes behind it, but for `pub(in`. -/
      (if has 0 "pub" && has 1 "(" && has 2 "in" && own.all (·.2 == behind 1) then none else some (own.getD ([], behind 0)), memo)
    | .expr2021, _ =>
      /- "An Expression except UnderscoreExpression and ConstBlockExpression" (macro.decl.meta.specifier). "They are allowed within subexpressions." (macro.decl.meta.edition2024) -/
      let (all, memo) := parse grammar words depth ⟨.Expression, .free, place * 64⟩ memo
      (notChained (whole (longest (all.filter fun one => !isOneOf [.UnderscoreExpression, .ConstBlockExpression] one.tree)) memo), memo)
    | .stmt, _ => statement memo
    | other, _ =>
      let (all, memo) := parse grammar words depth ⟨(production other).1, .free, place * 64⟩ memo
      (notChained (whole (longest all) memo), memo)
  | none => (none, memo)
where
  /-- Where the first word behind the attributes at a place is. -/
  behindAttributes : (most : Nat) → Nat → Nat
    | 0, i => i
    | most + 1, i =>
      if (words[i]?).any (·.hasText "#") && (words[i + 1]?).any (·.hasText "[") then behindAttributes most (i + 1 + treeLength 0 (words.toList.drop (i + 1))) else i
  /-- Comparisons "require parentheses" to stand in one another, so a second one is none that is left for the next part of the matcher. -/
  notChained (own : Option (List Word × Spot)) : Option (List Word × Spot) := own.filter fun (taken, behind) =>
    !(taken.any fun word => match word with
      | .fragment _ tree => endsIn [.ComparisonExpression] tree
      | _ => false) || !(wordAt grammar.classes words behind).any fun (next, _) => ["==", "!=", "<", ">", "<=", ">="].any next.hasText
end

section
variable (grammar : Ready.Grammar) (wrong? : Node → Option (String × Nat))

/-- Go on with all places of the matcher, a token at a time. "When matching, no lookahead is performed; if the compiler cannot unambiguously determine how to parse the macro invocation one token at a time, then
it is an error." (macro.decl.transcription.lookahead) "The macro match of a candidate macro matcher is tried against the `TokenTree` of the macro invocation by matching individual tokens, in left-to-right order.
Matching does not employ lookahead. It is a static error if matching a candidate macro matcher is ambiguous. Matching does not employ backtracking." (macros.fls_3qzes4lr8yuv/1, 2, 3, 4) "Any other token in a macro
matcher is matched literally" (macros.fls_rb1tu4e7dpma/1), "Once a metavariable is matched, the matching sequence of tokens is bound to that metavariable" (macros.fls_dqroklsaayzb/1), and "It is a static error if
the `TokenTree` of the macro invocation contains leftover tokens after macro matching" (macros.fls_c76sdvos5xeo/1): then no place is at the end. `wrong?` says of what a metavariable takes whether it's wrong as soon as it's read: then no other rule is tried. -/
def step : (most : Nat) → (words : Array Word) → (place : Nat) → List Thread → Memo → Except Failed Bindings × Memo
  | 0, _, place, _, memo => (.error (.no place), memo)
  | most + 1, words, place, threads, memo =>
    let threads := settle place (64 * (words.size + 64)) threads
    match words[place]? with
    | none =>
      let binding := threads.filterMap fun thread => match thread.todo, thread.frames with
        | [], [all] => some all
        | _, _ => none
      match binding with
      | [all] => (.ok all, memo)
      | [] => (.error (.no place), memo)
      | _ => (.error (.wrong "macro.decl.transcription.lookahead" place), memo)
    | some word =>
      let literal := threads.filterMap fun thread => match thread.todo with
        | .part (.word own) :: todo | .separator own :: todo => if sameWord own word then some { thread with todo } else none
        | _ => none
      let binding := threads.filterMap fun thread => match thread.todo, thread.frames with
        | .part (.bind name fragment) :: todo, frame :: frames => if fragment.canBegin grammar word then some (name, fragment, todo, frame, frames) else none
        | _, _ => none
      match literal, binding with
      | [], [] => (.error (.no place), memo)
      | all, [] => step most words (place + 1) all memo
      | [], [(name, fragment, todo, frame, frames)] =>
        let (own, memo) := fragment.take grammar words place memo
        match own with
        | some (taken, behind) =>
          /- What another macro has matched as a whole was asked then. -/
          let isOld := word matches .fragment .. && behind == (place + 1) * 64
          let wrong := taken.findSome? fun own => match own with
            | .fragment _ tree => wrong? tree
            | _ => none
          match if isOld then none else wrong with
          | some (rule, _) => (.error (.wrong rule place), memo)
          | none =>
            let threads := [⟨todo, ((name.name, .one taken) :: frame) :: frames⟩]
            match if behind % 64 == 0 then none else wordAt grammar.classes words behind with
            | none => step most words (behind / 64) threads memo
            /- What is left of the token comes next, and only for this rule. -/
            | some (rest, _) => ((step most (words.set! (behind / 64) rest) (behind / 64) threads { known := Array.replicate (words.size + 1) [] }).1, memo)
        | none => (.error (.wrong "macro.decl.meta.specifier" place), memo)
      | _, _ => (.error (.wrong "macro.decl.transcription.lookahead" place), memo)

/-- Match the words between the brackets of an invocation with a matcher. "The outer `Delimiters` of a macro matcher match any outer `Delimiters` in the macro invocation" (macros.fls_g1rml9tavh8v/1): neither has
its brackets here. -/
def matchWords (words : Array Word) (matcher : List Matcher) (memo : Memo) : Except Failed Bindings × Memo :=
  step grammar wrong? (2 * words.size + 64) words 0 [⟨matcher.map .part, [[]]⟩] memo
end

end Rust.Macro
