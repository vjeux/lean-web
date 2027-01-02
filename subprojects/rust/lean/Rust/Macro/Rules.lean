import Rust.Syntax.View

/-!
# Macros by example: what a definition says (macro.decl)

"Each macro by example has a name, and one or more rules. Each rule has two parts: a matcher, describing the syntax that it matches, and a transcriber, describing the syntax that will replace
a successfully matched invocation." (macro.decl.intro)
-/

namespace Rust.Macro

open Grammar Grammar.Reference Lexer Syntax

/-- The fragment specifiers (macro.decl.meta.specifier). -/
inductive Fragment where
  | block | expr | expr2021 | ident | item | lifetime | literal | «meta» | pat | patParam | path | stmt | tt | ty | vis
  deriving DecidableEq, Repr, Inhabited

def Fragment.all : List (String × Fragment) :=
  [("block", .block), ("expr", .expr), ("expr_2021", .expr2021), ("ident", .ident), ("item", .item), ("lifetime", .lifetime), ("literal", .literal), ("meta", .meta), ("pat", .pat),
   ("pat_param", .patParam), ("path", .path), ("stmt", .stmt), ("tt", .tt), ("ty", .ty), ("vis", .vis)]

/-- What a specifier means in the edition of the definition: "Starting with the 2021 edition, `pat` fragment-specifiers match top-level or-patterns", before "they match exactly the same
fragments as `pat_param`" (macro.decl.meta.edition2021), and "before the 2024 edition, `expr` fragment specifiers do not match UnderscoreExpression or ConstBlockExpression at the top level"
(macro.decl.meta.edition2024). "The relevant edition is the one in effect for the `macro_rules!` definition." So "before the 2021 edition, `pat` may also be followed by `|`"
(macro.decl.follow-set.edition2021), for it is a `pat_param` there. -/
def Fragment.inEdition (edition : Edition) : Fragment → Fragment
  | .pat => if edition.isFrom .e2021 then .pat else .patParam
  | .expr => if edition.isFrom .e2024 then .expr else .expr2021
  | other => other

/-- The repetition operators (macro.decl.repetition.operators). "`*` - Zero or more repetitions." "`+` - One or more repetitions." "`?` - Zero or one repetition." (macros.fls_hf4gj5pfl437/1,
macros.fls_tm0w0680wf4x/1, macros.fls_10lsg5212ffb/1) -/
inductive Often where
  /-- "`*` — indicates any number of repetitions." -/
  | any
  /-- "`+` — indicates any number but at least one." -/
  | some
  /-- "`?` — indicates an optional fragment with zero or one occurrence." -/
  | optional
  deriving DecidableEq, Repr, Inhabited

def Often.ofText : String → Option Often
  | "*" => Option.some .any
  | "+" => Option.some .some
  | "?" => Option.some .optional
  | _ => none

/-- A part of a matcher. The brackets inside of one are tokens like others. -/
inductive Matcher where
  | word (own : Word)
  /-- "`$` name `:` fragment-specifier matches a Rust syntax fragment of the kind specified and binds it to the metavariable `$`name." (macro.decl.meta.intro) "Declarative macros employ metavariables to match a
  token of a particular kind and bind its value to a name for use during macro transcription." (macros.fls_g93r3teei8wo/1) -/
  | bind (name : Ident) (as : Fragment)
  /-- "Repetitions are indicated by placing the tokens to be repeated inside `$(`…`)`, followed by a repetition operator, optionally with a separator token between."
  (macro.decl.repetition.intro) -/
  | often (parts : List Matcher) (separator : Option Word) (how : Often)
  deriving Inhabited

/-- A part of a transcriber. -/
inductive Transcriber where
  | word (own : Word)
  /-- A `$` that begins neither a metavariable nor a repetition, and isn't the last token of its tree. -/
  | dollar (own : Word)
  | use (name : Ident) (dollar : Word)
  /-- `${ignore($x)}`: a metavariable that decides how often a repetition comes, and gives nothing. Only the library's own source has this and the next ones, by the
  features `macro_metavar_expr` and `macro_metavar_expr_concat`. -/
  | ignore (name : Ident)
  /-- `${index()}`: how many repetitions of the innermost one came before. -/
  | index
  /-- `${count($x)}`: how often a metavariable is repeated. -/
  | count (name : Ident)
  /-- `${concat($x, _small)}`: one name, made from several. -/
  | concat (parts : List Word)
  | often (parts : List Transcriber) (separator : Option Word) (how : Often)
  deriving Inhabited

/-- "Each rule has two parts: a matcher, describing the syntax that it matches, and a transcriber, describing the syntax that will replace a successfully matched invocation." (macro.decl.intro) -/
structure Rule where
  matcher : List Matcher
  transcriber : List Transcriber
  deriving Inhabited

mutual
/-- The names that a matcher binds, each with how many repetitions it stands in. -/
def boundIn (depth : Nat) : Matcher → List (Ident × Fragment × Nat)
  | .word _ => []
  | .bind name fragment => [(name, fragment, depth)]
  | .often parts _ _ => boundInAll (depth + 1) parts

def boundInAll (depth : Nat) : List Matcher → List (Ident × Fragment × Nat)
  | [] => []
  | part :: parts => boundIn depth part ++ boundInAll depth parts
end

/-- The metavariable that a `MacroMatch` binds, if it does. -/
def bindOf? (edition : Edition) (parts : List Node) : Option Matcher :=
  match parts with
  | [.leaf dollar, .leaf name, .leaf _, .node .MacroFragSpec [.leaf spec]] => do
    guard (dollar.hasText "$")
    let name ← name.ident?
    let fragment ← Fragment.all.lookup spec.text
    return .bind name (fragment.inEdition edition)
  | _ => none

/-- "The separator token can be any token other than a delimiter or one of the repetition operators" (macro.decl.repetition.separator), which is what `MacroRepSep` says. -/
def separatorOf? (parts : List Node) : Option Word :=
  parts.findSome? fun part => match part with
    | .node .MacroRepSep [.leaf word] => some word
    | _ => none

def oftenOf? (parts : List Node) : Option Often :=
  parts.findSome? fun part => match part with
    | .node .MacroRepOp [.leaf word] => Often.ofText word.text
    | _ => none

/-- The class of `$crate`, which is one token of the productions and that no lexer gives. -/
def crateClass : Nat := (texts.findIdx? (· == "$crate")).getD 0

/-- `$crate` as one token, from the word behind the `$`. -/
def crateWord (word : Word) : Word := .token { is := .PUNCTUATION, body := "$crate", offset := (word.token?.map (·.offset)).getD 0 } crateClass word.mark

mutual
/-- The parts of a `MacroMatcher` with its brackets, or of a `MacroMatch`. "In both the matcher and transcriber, repetitions are indicated by placing the tokens to be repeated inside `$(`…`)`, followed by a
repetition operator, optionally with a separator token between." (macro.decl.repetition.intro) "Nested repetitions are permitted." (macro.decl.repetition.separator) "In both the matcher and the transcriber,
the `$` token is used to invoke special behaviours from the macro engine" (macro.decl.transcription.syntax/1): of these two. -/
def matchersOf (edition : Edition) : Node → List Matcher
  | .leaf word => [.word word]
  | .node .MacroMatch parts =>
    match oftenOf? parts, bindOf? edition parts with
    | some how, _ => [.often (repeatedIn edition parts) (separatorOf? parts) how]
    | none, some own => [own]
    | none, none => match parts with
      | [.leaf dollar, .leaf word] => if dollar.hasText "$" && word.hasText "crate" then [.word (crateWord word)] else [.word dollar, .word word]
      | _ => matchersOfAll edition parts
  | .node _ parts => matchersOfAll edition parts

def matchersOfAll (edition : Edition) : List Node → List Matcher
  | [] => []
  | part :: parts => matchersOf edition part ++ matchersOfAll edition parts

/-- Only what stands in a repetition: neither its brackets, nor its separator and operator. -/
def repeatedIn (edition : Edition) : List Node → List Matcher
  | [] => []
  | part :: parts => (if isA .MacroMatch part then matchersOf edition part else []) ++ repeatedIn edition parts
end

def isOpening (word : Word) : Bool := ["(", "[", "{"].any word.hasText
def isClosing (word : Word) : Bool := [")", "]", "}"].any word.hasText

/-- How many words a token tree takes at the beginning of some words, with both of its brackets if it has them. `opened` are the brackets that wait. -/
def treeLength : (opened : Nat) → List Word → Nat
  | _, [] => 0
  | opened, word :: rest =>
    let isOpening := ["(", "[", "{"].any word.hasText
    let isClosing := [")", "]", "}"].any word.hasText
    let opened := if isOpening then opened + 1 else if isClosing then opened - 1 else opened
    if opened == 0 then 1 else 1 + treeLength opened rest

/-- What `${…}` says, from the words between its braces. -/
def specialOf? (inside : List Word) : Option Transcriber :=
  match inside with
  | name :: opening :: rest =>
    if !opening.hasText "(" then none
    else if name.hasText "ignore" then (rest.findSome? Word.ident?).map .ignore
    else if name.hasText "index" then some .index
    else if name.hasText "count" then (rest.findSome? Word.ident?).map .count
    else if name.hasText "concat" then some (.concat (rest.dropLast.filter fun word => !word.hasText ","))
    else none
  | _ => none

/-- The parts of a transcriber. "In both the matcher and the transcriber, the `$` token is used to invoke special behaviours from the macro engine. Tokens that aren't part of such an
invocation are matched and transcribed literally", but for `$` itself (macro.decl.transcription.syntax). "Unresolved metavariable indications are kept as tokens in the output verbatim"
(macros.fls_jgitbqmyixem): a `$` with a name that the matcher doesn't bind belongs to a macro that is defined by this one. `isLibrary` says whether `${…}` is there, by a feature that isn't stable. Repetitions are
written as in a matcher: "in both the matcher and transcriber, repetitions are indicated by placing the tokens to be repeated inside `$(`…`)`" (macro.decl.repetition.intro), and "nested repetitions are
permitted" (macro.decl.repetition.separator). -/
def transcribersOf (isLibrary : Bool) (bound : List String) : (most : Nat) → List Word → List Transcriber
  | 0, _ | _, [] => []
  | most + 1, word :: rest =>
    if word.hasText "$" && (rest.head?).all isClosing then .word word :: transcribersOf isLibrary bound most rest
    else if word.hasText "$" then
      match rest with
      | next :: rest' =>
        if next.hasText "(" then
          let length := treeLength 0 rest
          let inside := (rest.take (length - 1)).drop 1
          let behind := rest.drop length
          let parts := transcribersOf isLibrary bound most inside
          match behind with
          | first :: second :: others =>
            match Often.ofText first.text, Often.ofText second.text with
            | some how, _ => .often parts none how :: transcribersOf isLibrary bound most (second :: others)
            | none, some how => .often parts (some first) how :: transcribersOf isLibrary bound most others
            | none, none => .dollar word :: transcribersOf isLibrary bound most rest
          | [first] =>
            match Often.ofText first.text with
            | some how => [.often parts none how]
            | none => .dollar word :: transcribersOf isLibrary bound most rest
          | [] => .dollar word :: transcribersOf isLibrary bound most rest
        else if isLibrary && next.hasText "{" then
          let length := treeLength 0 rest
          match specialOf? ((rest.take (length - 1)).drop 1) with
          | some own => own :: transcribersOf isLibrary bound most (rest.drop length)
          | none => .dollar word :: transcribersOf isLibrary bound most rest
        else
          match next.ident? with
          | some name =>
            if name.name == "crate" && !name.isRaw then
              /- "The keyword metavariable `$crate` can be used to refer to the current crate." (macro.decl.meta.dollar-crate) -/
              .word (crateWord next) :: transcribersOf isLibrary bound most rest'
            else if bound.contains name.name then .use name word :: transcribersOf isLibrary bound most rest'
            else .word word :: .word next :: transcribersOf isLibrary bound most rest'
          | none => .dollar word :: transcribersOf isLibrary bound most rest
      | [] => [.dollar word]
    else .word word :: transcribersOf isLibrary bound most rest

/-- The parts of a matcher without its comments: no text says what one means there, and `rustc` matches nothing for it (`docs/spec-issues/rust-comments-in-macros.md`). All that stands for a comment has its
place (`Rust.Syntax.undocumented`). -/
def withoutComments (most : Nat) (parts : List Matcher) : List Matcher :=
  match most, parts with
  | 0, _ | _, [] => parts
  | most + 1, part :: rest =>
    let offsetOf : Matcher → Option Nat
      | .word (.token own _ _) => some own.offset
      | _ => none
    let isSign : Matcher → Bool
      | .word own => own.hasText "#"
      | _ => false
    let length := (rest.takeWhile fun own => offsetOf own == offsetOf part).length
    if isSign part && 5 ≤ length then withoutComments most (rest.drop length)
    else (match part with
      | .often parts separator how => .often (withoutComments most parts) separator how
      | own => own) :: withoutComments most rest

/-- A rule, from its matcher and its transcriber. "Both the matcher and the transcriber must be surrounded by delimiters" (macro.decl.intro), as their productions have it. "The outer delimiters for the matcher will match any pair of delimiters" (macro.decl.transcription.syntax), so they are left out.
"A metavariable is visible in the macro transcriber of the macro rule of the macro matcher it is declared in" (macros.fls_2HguXbL7DjKH/1): a name that this matcher doesn't bind is none there. -/
def ruleOf (edition : Edition) (isLibrary : Bool) (matcher transcriber : Node) : Rule :=
  let parts := (matchersOfAll edition (partsOf matcher) |>.drop 1).dropLast
  let parts := withoutComments (matcher.leaves.length + 1) parts
  let bound := (boundInAll 0 parts).map (·.1.name)
  let inside := insideBrackets transcriber
  { matcher := parts, transcriber := transcribersOf isLibrary bound (inside.length + 1) inside }

/-- The rules of a definition, from its `MacroRulesDef`: "each macro by example has a name, and one or more rules" (macro.decl.intro). -/
def rulesOf (edition : Edition) (isLibrary : Bool) (definition : Node) : List Rule :=
  match part? .MacroRules definition with
  | some all => (partsNamed .MacroRule all).filterMap fun rule => do
    return ruleOf edition isLibrary (← part? .MacroMatcher rule) (← part? .MacroTranscriber rule)
  | none => []

/-- The rules of a `macro`, from its `MacroDefinition`: matchers and transcribers in turn. -/
def rulesOfMacro (edition : Edition) (definition : Node) : List Rule :=
  let parts := (partsOf definition).filter fun part => isA .MacroMatcher part || isA .MacroTranscriber part
  let rec go : List Node → List Rule
    | matcher :: transcriber :: rest => ruleOf edition true matcher transcriber :: go rest
    | _ => []
  go parts

end Rust.Macro
