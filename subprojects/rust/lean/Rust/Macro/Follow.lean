import Rust.Macro.Rules

/-!
# What may stand behind a metavariable (macro.decl.follow-set, macro.ambiguity)

"Whatever actual token that comes after a matcher, if any, must be somewhere in the predetermined follow set. This ensures that a legal macro definition will continue to assign the same
determination as to where `... tt` ends and `uu ...` begins, even as new syntactic forms are added to the language." (macro.ambiguity.invariant.follow-matcher)
-/

namespace Rust.Macro

open Grammar Grammar.Reference Lexer Syntax

/-- "FIRST(M) and LAST(M) may also contain a distinguished non-token element ε ("epsilon"), which indicates that M can match the empty fragment." (macro.ambiguity.sets.intro) The tokens are
matchers that are no repetitions: "the term "token" generally includes simple NTs" (macro.ambiguity.convention.sequence-vars). -/
structure Tokens where
  all : List Matcher := []
  hasEmpty : Bool := false

def Tokens.and (one other : Tokens) : Tokens := ⟨one.all ++ other.all, one.hasEmpty || other.hasEmpty⟩

def ofSeparator : Option Word → Tokens
  | some word => ⟨[.word word], false⟩
  | none => {}

/-- "FIRST(M) is defined by case analysis on the sequence M and the structure of its first token-tree" (macro.ambiguity.sets.def.first.intro). "We will treat `$v:vis` as actually being
`$($v:vis)?`" (macro.ambiguity.convention.sequence-vars). -/
def first : List Matcher → Tokens
  /- "If M is the empty sequence, then FIRST(M) = { ε }" (macro.ambiguity.sets.def.first.epsilon) -/
  | [] => ⟨[], true⟩
  /- "If M starts with a token t, then FIRST(M) = { t }" "(Note: this covers the case where M starts with a delimited token-tree sequence, `M = OPEN tt ... CLOSE ...`, in which case `t = OPEN` and thus
  FIRST(M) = { `OPEN` }.)" (macro.ambiguity.sets.def.first.token) Brackets are tokens here. -/
  | .word own :: _ => ⟨[.word own], false⟩
  | .bind name .vis :: rest => (Tokens.mk [.bind name .vis] false).and (first rest)
  | .bind name fragment :: _ => ⟨[.bind name fragment], false⟩
  /- "Otherwise, M is a token-tree sequence starting with a complex NT: `M = $( tt ... ) OP α`, or `M = $( tt ... ) SEP OP α`, (where `α` is the (potentially empty) sequence of token trees for the rest of the
  matcher)." "FIRST(M) = (FIRST(`tt ...`) \ {ε}) ∪ SEP_SET(M) ∪ ALPHA_SET(M)." (macro.ambiguity.sets.def.first.complex) -/
  | .often parts separator how :: rest =>
    let inside := first parts
    /- "Let SEP_SET(M) = { SEP } if SEP is present and ε ∈ FIRST(`tt ...`); otherwise SEP_SET(M) = {}." -/
    let sep := if inside.hasEmpty then ofSeparator separator else {}
    /- "Let ALPHA_SET(M) = FIRST(`α`) if OP = `*` or `?` and ALPHA_SET(M) = {} if OP = `+`." -/
    let alpha := if how == .some then {} else first rest
    (Tokens.mk inside.all false).and (sep.and alpha)

mutual
/-- "LAST(M), defined by case analysis on M itself (a sequence of token-trees)" (macro.ambiguity.sets.def.last.intro): of a single one. -/
def lastOf : Matcher → Tokens
  | .bind name .vis => ⟨[.bind name .vis], true⟩
  | .often parts separator how =>
    /- "Let sep_set = { SEP } if SEP present; otherwise sep_set = {}." (macro.ambiguity.sets.def.last.rep-star, macro.ambiguity.sets.def.last.rep-plus) -/
    let inside := last parts
    match how with
    /- "If M is the singleton complex NT repeating zero or one time, `M = $( tt ...) ?`, then LAST(M) = LAST(`tt ...`) ∪ {ε}." (macro.ambiguity.sets.def.last.rep-question) -/
    | .optional => { inside with hasEmpty := true }
    /- "If M is the singleton complex NT repeating zero or more times, `M = $( tt ... ) *`, or `M = $( tt ... ) SEP *`" [macro.ambiguity.sets.def.last.rep-star/1, 2, 3]: "if ε ∈ LAST(`tt ...`) then
    LAST(M) = LAST(`tt ...`) ∪ sep_set" (macro.ambiguity.sets.def.last.rep-star/5), "otherwise, the sequence `tt ...` must be non-empty; LAST(M) = LAST(`tt ...`) ∪ {ε}." -/
    | .any => if inside.hasEmpty then inside.and (ofSeparator separator) else { inside with hasEmpty := true }
    /- "If M is the singleton complex NT repeating one or more times, `M = $( tt ... ) +`, or `M = $( tt ... ) SEP +`" [macro.ambiguity.sets.def.last.rep-plus/1, 2, 3]: "if ε ∈ LAST(`tt ...`) then
    LAST(M) = LAST(`tt ...`) ∪ sep_set" (macro.ambiguity.sets.def.last.rep-plus/5), "otherwise, the sequence `tt ...` must be non-empty; LAST(M) = LAST(`tt ...`)" -/
    | .some => if inside.hasEmpty then inside.and (ofSeparator separator) else inside
  /- "If M is a singleton token t, then LAST(M) = { t }" (macro.ambiguity.sets.def.last.token) -/
  | own => ⟨[own], false⟩

/-- "If M is the empty sequence, then LAST(M) = { ε }" (macro.ambiguity.sets.def.last.empty). "If M is a delimited token-tree sequence `OPEN tt ... CLOSE`, then LAST(M) = { `CLOSE` }"
(macro.ambiguity.sets.def.last.delim): the bracket is its last token. "If M is a non-empty sequence of token-trees `tt uu ...`": "If ε ∈ LAST(`uu ...`), then LAST(M) = LAST(`tt`) ∪ (LAST(`uu ...`) \ { ε }). Otherwise, the sequence `uu ...` must be non-empty; then LAST(M) = LAST(`uu ...`)."
(macro.ambiguity.sets.def.last.sequence) -/
def last : List Matcher → Tokens
  | [] => ⟨[], true⟩
  | tree :: rest =>
    let behind := last rest
    if behind.hasEmpty then (Tokens.mk behind.all false).and (lastOf tree) else behind
end

/-- "The tokens that can begin a type are, as of this writing, {`(`, `[`, `!`, `*`, `&`, `&&`, `?`, lifetimes, `>`, `>>`, `::`, any non-keyword identifier, …}" (macro.ambiguity.sets.def.follow.type-first/1). The list has `>` and `>>`, where only `<` and `<<` can be meant
(`docs/spec-issues/rust-slips.md`). -/
def beginsType (word : Word) : Bool :=
  ["(", "[", "!", "*", "&", "&&", "?", "<", "<<", "::", "super", "self", "Self", "extern", "crate", "$crate", "_", "for", "impl", "fn", "unsafe", "typeof", "dyn"].any word.hasText
    || (match word with
      | .token own _ _ => own.is == .LIFETIME_TOKEN || own.is == .RAW_IDENTIFIER
      | .fragment .. => false)

/-- Whether a token is in FOLLOW of another one. The FLS has the lists of the Reference in other words: "`expr` and `expr_2021` shall only be followed by `=>`, `,`, or `;`" (macros.fls_PxR9vNHsaFnI/1), "`stmt`
shall only be followed by `=>`, `,`, or `;`" (macros.fls_DFMRwsWI8e5z/1), "`pat_param` shall only be followed by `=>`, `,`, `=`, `|`, `if`, or `in`" (macros.fls_80cOMpIMU2gx/1), "`path` shall only be followed by
`=>`, `,`, `=`, `|`, `;`, `:`, `>`, `>>`, `[`, `{`, `as`, `where`, or a metavariable with the `block` fragment specifier kind" and `ty` by the same (macros.fls_0j7VOV4ewfeY/1, macros.fls_BoIGgrFdyhwH/1), and "Any other
kind may be followed by any token" (macros.fls_lZ8F1zUJju33/1). Of `pat` and `vis` it says something else (macros.fls_ePyoTeJJ11N0/1, macros.fls_NBbygZwUxjFp/1; `docs/spec-issues/rust-slips.md`). "In particular, in addition to the rule about ambiguous expansions, a nonterminal matched by a metavariable must be followed by a token which has been decided can be
safely used after that kind of match." (macro.decl.follow-set.token-restriction) The invariants are about what stands between two brackets, so what closes them may
stand behind everything. -/
def mayFollow : (before behind : Matcher) → Bool
  | .bind _ fragment, behind =>
    let isOneOf (signs : List String) : Bool := match behind with
      | .word own => signs.any own.hasText
      | _ => false
    let isBound (these : List Fragment) : Bool := match behind with
      | .bind _ other => these.contains other
      | _ => false
    (match behind with | .word own => isClosing own | _ => false) || match fragment with
    /- "`expr` and `stmt` may only be followed by one of: `=>`, `,`, or `;`." (macro.decl.follow-set.token-expr-stmt) "FOLLOW(expr) = FOLLOW(expr_2021) = FOLLOW(stmt) = {`=>`, `,`, `;`}`."
    (macro.ambiguity.sets.def.follow.expr-stmt) -/
    | .expr | .expr2021 | .stmt => isOneOf ["=>", ",", ";"]
    /- "`pat_param` may only be followed by one of: `=>`, `,`, `=`, `|`, `if`, or `in`." (macro.decl.follow-set.token-pat_param) -/
    | .patParam => isOneOf ["=>", ",", "=", "|", "if", "in"]
    /- "`pat` may only be followed by one of: `=>`, `,`, `=`, `if`, or `in`." (macro.decl.follow-set.token-pat) "FOLLOW(pat) = {`=>`, `,`, `=`, `|`, `if`, `in`}`" (macro.ambiguity.sets.def.follow.pat/1)
    has the `|` of the editions before 2021 (`docs/spec-issues/rust-slips.md`). -/
    | .pat => isOneOf ["=>", ",", "=", "if", "in"]
    /- "`path` and `ty` may only be followed by one of: `=>`, `,`, `=`, `|`, `;`, `:`, `>`, `>>`, `[`, `{`, `as`, `where`, or a macro variable of `block` fragment specifier."
    (macro.decl.follow-set.token-path-ty) "FOLLOW(ty) = FOLLOW(path) = {`{`, `[`, `,`, `=>`, `:`, `=`, `>`, `>>`, `;`, `|`, `as`, `where`, block nonterminals}." (macro.ambiguity.sets.def.follow.ty-path) -/
    | .path | .ty => isOneOf ["=>", ",", "=", "|", ";", ":", ">", ">>", "[", "{", "as", "where"] || isBound [.block]
    /- "`vis` may only be followed by one of: `,`, an identifier other than a non-raw `priv`, any token that can begin a type, or a metavariable with a `ident`, `ty`, or `path` fragment
    specifier." (macro.decl.follow-set.token-vis) "FOLLOW(vis) = {`,`l any keyword or identifier except a non-raw `priv`; any token that can begin a type; ident, ty, and path nonterminals}"
    (macro.ambiguity.sets.def.follow.vis/1) -/
    | .vis => isBound [.ident, .ty, .path] || match behind with
      | .word own => own.hasText "," || beginsType own || (own.ident?.any fun name => name.isRaw || name.name != "priv")
      | _ => false
    /- "All other fragment specifiers have no restrictions." (macro.decl.follow-set.token-other) "FOLLOW(t) = ANYTOKEN for any other simple token, including block, ident, tt, item, lifetime, literal and meta
    simple nonterminals, and all terminals." (macro.ambiguity.sets.def.follow.simple) -/
    | _ => true
  | _, _ => true

/-- "A nonterminal matched by a metavariable must be followed by a token which has been decided can be safely used after that kind of match. … The specific rules are:"
(macro.decl.follow-set.token-restriction) the one that says it of a specifier. -/
def Fragment.followRule : Fragment → String
  | .expr | .expr2021 | .stmt => "macro.decl.follow-set.token-expr-stmt"
  | .patParam => "macro.decl.follow-set.token-pat_param"
  | .pat => "macro.decl.follow-set.token-pat"
  | .path | .ty => "macro.decl.follow-set.token-path-ty"
  | .vis => "macro.decl.follow-set.token-vis"
  | _ => "macro.decl.follow-set.token-other"

/-- "FOLLOW(M), for any other M, is defined as the intersection, as t ranges over (LAST(M) \ {ε}), of FOLLOW(t)." (macro.ambiguity.sets.def.follow.other-matcher) Gives what isn't allowed behind what, if
there is such a pair, with the rule that says so. "When repetitions are involved, then the rules apply to every possible number of expansions, taking separators into account."
(macro.decl.follow-set.repetition) -/
def wrongPair? (before : Tokens) (behind : Tokens) : Option (String × Matcher) :=
  before.all.findSome? fun t => (behind.all.find? fun u => !mayFollow t u).map fun u => (match t with
    | .bind _ fragment => fragment.followRule
    | _ => "macro.decl.follow-set.token-restriction", u)

mutual
/-- The three invariants (macro.ambiguity.invariant.list). `before` is what LAST has of everything in front. The third one is "For an unseparated complex NT in a matcher, `M = ... $(tt ...) OP ...`, if OP = `*`
or `+`, we must have FOLLOW(`tt ...`) ⊇ FIRST(`tt ...`)" [macro.ambiguity.invariant.list/7, 8, 9], which "is currently unenforced" (macro.ambiguity.invariant.unseparated-complex-nt). So is "If the repetition
can repeat multiple times (`*` or `+`), then the contents must be able to follow themselves" (macro.decl.follow-set.repetition). `rustc` asks for neither, and nothing is refused for it
(`docs/spec-issues/rust-repetitions-in-macros.md`), nor is it for "If the repeated pattern can appear multiple times, then the repeated pattern must be able to follow itself" (macros.fls_cz44evkjzv29/1) and "If the
repetition operator is `*` or `+`, then the possible beginnings of the `MacroRepetitionMatchContent` shall be allowed by its `MacroRepetitionMatchContent`'s fragment specifier restrictions"
(macros.fls_Rdvs8Dz6OUU7/1). -/
def wrongIn : Matcher → Option (String × Matcher)
  | .often parts separator how =>
    if how == .optional && separator.isSome then
      /- "Since `?` represents at most one occurrence, it cannot be used with a separator." (macro.decl.repetition.optional-restriction) -/
      some ("macro.decl.repetition.optional-restriction", .often parts separator how)
    /- "This invariant also requires they be nonempty": what a repetition without a separator repeats (macro.ambiguity.invariant.unseparated-complex-nt). -/
    else if separator.isNone && (first parts).hasEmpty then
      some ("macro.ambiguity.invariant.unseparated-complex-nt", .often parts separator how)
    else
      /- "If the repetition includes a separator, that separator must be able to follow the contents of the repetition." (macro.decl.follow-set.repetition) "For any separated complex NT in a matcher,
      `M = ... $(tt ...) SEP OP ...`, we must have `SEP` ∈ FOLLOW(`tt ...`)." [macro.ambiguity.invariant.list/4, 5, 6] "If the macro repetition has a separator, the separator shall be allowed by the
      `MacroRepetitionMatchContent`'s fragment specifier restrictions" (macros.fls_Sm4qVsHKYLY2/1), and "If the repeated pattern includes a separator, then the separator must be able to follow the repeated pattern"
      (macros.fls_lzwl4en5wcw0/1). -/
      match wrongPair? (last parts) (ofSeparator separator) with
      | some wrong => some wrong
      | none => wrongInAll {} parts
  | _ => none

/-- "For any two successive token tree sequences in a matcher `M` (i.e. `M = ... tt uu ...`) with `uu ...` nonempty, we must have FOLLOW(`... tt`) ∪ {ε} ⊇ FIRST(`uu ...`)." (macro.ambiguity.invariant.list)
"The contents of the repetition must be able to follow whatever comes before, and whatever comes after must be able to follow the contents of the repetition. If the repetition can match zero times (`*`
or `?`), then whatever comes after must be able to follow whatever comes before." (macro.decl.follow-set.repetition) Both are so because FIRST and LAST have them. In the FLS: "The possible beginnings of the
`MacroRepetitionMatchContent` must be allowed by the preceding `MacroMatch`'s fragment specifier restrictions" (macros.fls_yp2XxDv4DzEi/1), "The succeeding `MacroMatch` must be allowed by the possible endings of the
`MacroRepetitionMatchContent`'s fragment specifier restrictions" (macros.fls_n5TkJKWiDhCD/1), "If the repetition operator is `?` or `*`, then the succeeding `MacroMatch` must be allowed by the preceding `MacroMatch`'s
fragment specifier restrictions" (macros.fls_UIlj6Csow81w/1); and "The repeated pattern must be able to follow the preceding pattern" (macros.fls_1ch299zp8h7/1), "The succeeding pattern must be able to follow the
repeated pattern" (macros.fls_55ptfjlvoo8o/1). Of what stands on both sides of a repetition of nothing that list has it the other way round, "the preceding pattern must be able to follow the succeeding pattern"
(macros.fls_o2exsai4m0gy/1; `docs/spec-issues/rust-slips.md`): here it's as the Reference and the other list of the FLS say. -/
def wrongInAll (before : Tokens) : List Matcher → Option (String × Matcher)
  | [] => none
  | tree :: rest =>
    match wrongIn tree with
    | some wrong => some wrong
    | none =>
      let own := lastOf tree
      let before := if own.hasEmpty then (Tokens.mk own.all false).and before else own
      match wrongPair? before (first rest) with
      | some wrong => some wrong
      | none => wrongInAll before rest
end

mutual
/-- The names that a transcriber uses, with how many repetitions they stand in. -/
def usedIn (depth : Nat) : Transcriber → List (Ident × Nat)
  | .use name _ | .ignore name => [(name, depth)]
  | .often parts _ _ => usedInAll (depth + 1) parts
  | _ => []

def usedInAll (depth : Nat) : List Transcriber → List (Ident × Nat)
  | [] => []
  | part :: parts => usedIn depth part ++ usedInAll depth parts
end

mutual
/-- "The character `$` cannot be matched or transcribed literally" (macro.decl.transcription.syntax), but for one that is the last token of its tree (`docs/spec-issues/rust-dollars-in-macros.md`). No production
of a matcher has another one; this is the first in a transcriber. -/
def literalDollar? : Transcriber → Option Nat
  | .dollar own => some ((own.token?.map (·.offset)).getD 0)
  | .often parts _ _ => literalDollarIn? parts
  | _ => none

def literalDollarIn? : List Transcriber → Option Nat
  | [] => none
  | part :: parts => match literalDollar? part with
    | some place => some place
    | none => literalDollarIn? parts
end

/-- What is wrong with a rule: the rule of the text that it breaks, and the place. What a transcriber does with its metavariables is looked at when it's transcribed
(`docs/spec-issues/rust-repetitions-in-macros.md`). -/
def Rule.wrong? (rule : Rule) : Option (String × Nat) :=
  let bound := boundInAll 0 rule.matcher
  let names := bound.map (·.1.name)
  let placeOf (matcher : Matcher) : Nat := match matcher with
    | .word (.token own _ _) => own.offset
    | .bind name _ => name.offset
    | _ => 0
  match wrongInAll {} rule.matcher with
  | some (why, u) => some (why, placeOf u)
  | none =>
    if let some place := literalDollarIn? rule.transcriber then some ("macro.decl.transcription.syntax", place) else
    match bound.find? fun (name, _, _) => (names.filter (· == name.name)).length > 1 with
    | some (name, _, _) => some ("macro.decl.meta.intro", name.offset)
    | none => none

end Rust.Macro
