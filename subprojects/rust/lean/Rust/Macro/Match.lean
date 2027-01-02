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

/-- What the names of a repetition have with one repetition more. -/
def gathered (all : Bindings) (one : Bindings) : Bindings :=
  all.map fun (name, before) => (name, match before with
    | .many others => .many (((one.lookup name).getD (.many [])) :: others)
    | own => own)

/-- The repetitions of each name were put in front of each other. -/
def turned (all : Bindings) : Bindings := all.map fun (name, own) => (name, match own with
  | .many others => .many others.reverse
  | own => own)

/-- All places from which the next token is looked at, and the ends that were reached. `place` is how many words were read, so that a repetition that has read nothing isn't begun again. -/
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
      let more := if how == .optional || since == place then [] else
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
for "procedural and declarative macros receive normalized identifiers in their input" (ident.normalization). -/
def sameWord (one other : Word) : Bool :=
  match one, other with
  | .token a _ _, .token b _ _ => a.text == b.text || (match one.ident?, other.ident? with
    | some a, some b => a.name == b.name && a.isRaw == b.isRaw
    | _, _ => false)
  | _, _ => false

section
variable (grammar : Ready.Grammar) (words : Array Word)

/-- The production that a fragment is one of, and under which name it's kept as a whole (macro.decl.meta.specifier). -/
def Fragment.production : Fragment → Name × Name
  | .block => (.BlockExpressionNoInnerAttributes, .BlockExpression)
  | .expr | .expr2021 => (.Expression, .Expression)
  | .item => (.Item, .Item)
  | .literal => (.LiteralPattern, .LiteralExpression)
  | .meta => (.Attr, .Attr)
  | .pat => (.Pattern, .Pattern)
  | .patParam => (.PatternNoTopAlt, .PatternNoTopAlt)
  | .path => (.TypePath, .TypePath)
  | .stmt => (.Statement, .Statement)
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

/-- Whether a specifier keeps what another macro has matched as it is. -/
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
`rustc` does with each token in each edition (`docs/spec-issues/rust-where-a-fragment-begins.md`). -/
def Fragment.canBegin (fragment : Fragment) : Word → Bool
  | .fragment is tree => fragment.isTriedOn is tree
  | .token own cls mark =>
    let word := Word.token own cls mark
    let isBlank := word.hasText "_"
    let isWord := (own.is == .IDENTIFIER_OR_KEYWORD && !isBlank) || own.is == .RAW_IDENTIFIER || own.body == "$crate"
    let isName := own.is == .RAW_IDENTIFIER || own.body == "$crate" || (own.is == .IDENTIFIER_OR_KEYWORD && !grammar.classes.keywords.contains own.body)
    let isLiteral := [.CHAR_LITERAL, .STRING_LITERAL, .RAW_STRING_LITERAL, .BYTE_LITERAL, .BYTE_STRING_LITERAL, .RAW_BYTE_STRING_LITERAL, .C_STRING_LITERAL, .RAW_C_STRING_LITERAL, .FLOAT_LITERAL,
      .INTEGER_LITERAL].contains own.is
    let isOneOf (signs : List String) : Bool := signs.any word.hasText
    let typeSigns := ["(", "[", "::", "*", "!", "&", "&&", "<<", "<", "?"]
    match fragment with
    | .ident => isWord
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

/-- What a metavariable takes from a place on: its words, and the place behind them. -/
def Fragment.take (fragment : Fragment) (place : Nat) (memo : Memo) : Option (List Word × Nat) × Memo :=
  let depth := (words.size + 1) * 400
  let whole (own : Option Parsed) : Option (List Word × Nat) := own.bind fun own =>
    if own.to % 64 == 0 then some ([.fragment (production fragment).2 own.tree], own.to / 64) else none
  match words[place]? with
  | some word =>
    match fragment, word with
    | .ident, _ | .lifetime, _ => (if fragment.canBegin grammar word then some ([word], place + 1) else none, memo)
    | .tt, _ =>
      if isOpening word then
        let length := treeLength 0 (words.toList.drop place)
        (some ((words.extract place (place + length)).toList, place + length), memo)
      else (some ([word], place + 1), memo)
    | other, .fragment is _ =>
      if other == .vis then (some (if other.keeps is then ([word], place + 1) else ([], place)), memo)
      else
        /- More can stand behind it that belongs to the same expression, type or pattern. -/
        let (all, memo) := parse grammar words depth ⟨(production other).1, .free, place * 64⟩ memo
        let best := longest all
        (if other.keeps is && best.all (·.to ≤ (place + 1) * 64) then some ([word], place + 1) else whole best, memo)
    | .vis, _ =>
      let (all, memo) := parse grammar words depth ⟨.Visibility, .free, place * 64⟩ memo
      (some ((whole (longest all)).getD ([], place)), memo)
    | .expr2021, _ =>
      /- "An Expression except UnderscoreExpression and ConstBlockExpression" -/
      let (all, memo) := parse grammar words depth ⟨.Expression, .free, place * 64⟩ memo
      (whole (longest (all.filter fun one => !isOneOf [.UnderscoreExpression, .ConstBlockExpression] one.tree)), memo)
    | .stmt, _ =>
      /- "A Statement without the trailing semicolon (except for item statements that require semicolons)" -/
      let (items, memo) := parse grammar words depth ⟨.Item, .free, place * 64⟩ memo
      let items := items.filter fun one => !(one.tree.leaves.getLast?.any (·.hasText ";") && (part? .MacroItem one.tree).any (fun own => (part? .MacroInvocationSemi own).isSome))
      let withoutLast := match grammar.rules[(Name.LetStatement).ctorIdx]! with
        | .seq parts => .seq parts.dropLast
        | other => other
      let (lets, memo) := run grammar words (parse grammar words depth) .free 1000 withoutLast { trees := [], to := place * 64 } memo
      let (others, memo) := parse grammar words depth ⟨.Expression, .free, place * 64⟩ memo
      let all := items ++ lets.map (fun one => { tree := .node .LetStatement one.trees.reverse, to := one.to }) ++ others
      (whole (longest (all.map fun one => { one with tree := .node .Statement [one.tree] })), memo)
    | other, _ =>
      let (all, memo) := parse grammar words depth ⟨(production other).1, .free, place * 64⟩ memo
      (whole (longest all), memo)
  | none => (none, memo)

variable (wrong? : Node → Option (String × Nat))

/-- Go on with all places of the matcher, a token at a time. `wrong?` says of what a metavariable takes whether it's wrong as soon as it's read: then no other rule is tried. -/
def step : (most : Nat) → (place : Nat) → List Thread → Memo → Except Failed Bindings × Memo
  | 0, place, _, memo => (.error (.no place), memo)
  | most + 1, place, threads, memo =>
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
      | all, [] => step most (place + 1) all memo
      | [], [(name, fragment, todo, frame, frames)] =>
        let (own, memo) := fragment.take grammar words place memo
        match own with
        | some (taken, behind) =>
          /- What another macro has matched as a whole was asked then. -/
          let isOld := word matches .fragment .. && behind == place + 1
          let wrong := taken.findSome? fun own => match own with
            | .fragment _ tree => wrong? tree
            | _ => none
          match if isOld then none else wrong with
          | some (rule, _) => (.error (.wrong rule place), memo)
          | none => step most behind [⟨todo, ((name.name, .one taken) :: frame) :: frames⟩] memo
        | none => (.error (.wrong "macro.decl.meta.specifier" place), memo)
      | _, _ => (.error (.wrong "macro.decl.transcription.lookahead" place), memo)

/-- Match the words between the brackets of an invocation with a matcher. -/
def matchWords (matcher : List Matcher) (memo : Memo) : Except Failed Bindings × Memo :=
  step grammar words wrong? (2 * words.size + 64) 0 [⟨matcher.map .part, [[]]⟩] memo
end

end Rust.Macro
