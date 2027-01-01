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

/-- "FIRST(M) is defined by case analysis on the sequence M and the structure of its first token-tree" (macro.ambiguity.sets.def.first). "We will treat `$v:vis` as actually being
`$($v:vis)?`" (macro.ambiguity.convention.sequence-vars). -/
def first : List Matcher → Tokens
  | [] => ⟨[], true⟩
  | .word own :: _ => ⟨[.word own], false⟩
  | .bind name .vis :: rest => (Tokens.mk [.bind name .vis] false).and (first rest)
  | .bind name fragment :: _ => ⟨[.bind name fragment], false⟩
  | .often parts separator how :: rest =>
    let inside := first parts
    /- "Let SEP_SET(M) = { SEP } if SEP is present and ε ∈ FIRST(`tt ...`); otherwise SEP_SET(M) = {}." -/
    let sep := if inside.hasEmpty then ofSeparator separator else {}
    /- "Let ALPHA_SET(M) = FIRST(`α`) if OP = `*` or `?` and ALPHA_SET(M) = {} if OP = `+`." -/
    let alpha := if how == .some then {} else first rest
    (Tokens.mk inside.all false).and (sep.and alpha)

mutual
/-- LAST of a single token tree (macro.ambiguity.sets.def.last). -/
def lastOf : Matcher → Tokens
  | .bind name .vis => ⟨[.bind name .vis], true⟩
  | .often parts separator how =>
    let inside := last parts
    match how with
    | .optional => { inside with hasEmpty := true }
    | .any => if inside.hasEmpty then inside.and (ofSeparator separator) else { inside with hasEmpty := true }
    | .some => if inside.hasEmpty then inside.and (ofSeparator separator) else inside
  | own => ⟨[own], false⟩

/-- "If ε ∈ LAST(`uu ...`), then LAST(M) = LAST(`tt`) ∪ (LAST(`uu ...`) \ { ε }). Otherwise, the sequence `uu ...` must be non-empty; then LAST(M) = LAST(`uu ...`)."
(macro.ambiguity.sets.def.last.sequence) -/
def last : List Matcher → Tokens
  | [] => ⟨[], true⟩
  | tree :: rest =>
    let behind := last rest
    if behind.hasEmpty then (Tokens.mk behind.all false).and (lastOf tree) else behind
end

/-- "The tokens that can begin a type are, as of this writing, …" (macro.ambiguity.sets.def.follow.type-first). The list has `>` and `>>`, where only `<` and `<<` can be meant
(`docs/spec-issues/rust-slips.md`). -/
def beginsType (word : Word) : Bool :=
  ["(", "[", "!", "*", "&", "&&", "?", "<", "<<", "::", "super", "self", "Self", "extern", "crate", "$crate", "_", "for", "impl", "fn", "unsafe", "typeof", "dyn"].any word.hasText
    || (match word with
      | .token own _ _ => own.is == .LIFETIME_TOKEN || own.is == .RAW_IDENTIFIER
      | .fragment .. => false)

/-- Whether a token is in FOLLOW of another one (macro.decl.follow-set.token-restriction and the rules below it). The invariants are about what stands between two brackets, so what closes them may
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
    /- "`expr` and `stmt` may only be followed by one of: `=>`, `,`, or `;`." -/
    | .expr | .expr2021 | .stmt => isOneOf ["=>", ",", ";"]
    /- "`pat_param` may only be followed by one of: `=>`, `,`, `=`, `|`, `if`, or `in`." -/
    | .patParam => isOneOf ["=>", ",", "=", "|", "if", "in"]
    /- "`pat` may only be followed by one of: `=>`, `,`, `=`, `if`, or `in`." -/
    | .pat => isOneOf ["=>", ",", "=", "if", "in"]
    /- "`path` and `ty` may only be followed by one of: `=>`, `,`, `=`, `|`, `;`, `:`, `>`, `>>`, `[`, `{`, `as`, `where`, or a macro variable of `block` fragment specifier." -/
    | .path | .ty => isOneOf ["=>", ",", "=", "|", ";", ":", ">", ">>", "[", "{", "as", "where"] || isBound [.block]
    /- "`vis` may only be followed by one of: `,`, an identifier other than a non-raw `priv`, any token that can begin a type, or a metavariable with a `ident`, `ty`, or `path` fragment
    specifier." -/
    | .vis => isBound [.ident, .ty, .path] || match behind with
      | .word own => own.hasText "," || beginsType own || (own.ident?.any fun name => name.isRaw || name.name != "priv")
      | _ => false
    /- "All other fragment specifiers have no restrictions." -/
    | _ => true
  | _, _ => true

/-- "FOLLOW(M), for any other M, is defined as the intersection, as t ranges over (LAST(M) \ {ε}), of FOLLOW(t)." (macro.ambiguity.sets.def.follow.other-matcher) Gives a pair that isn't
allowed, if there is one. -/
def wrongPair? (before : Tokens) (behind : Tokens) : Option (Matcher × Matcher) :=
  before.all.findSome? fun t => (behind.all.find? fun u => !mayFollow t u).map fun u => (t, u)

mutual
/-- The three invariants (macro.ambiguity.invariant.list). The third one "is currently unenforced" (macro.ambiguity.invariant.unseparated-complex-nt), so it refuses nothing. `before` is what
LAST has of everything in front. -/
def wrongIn : Matcher → Option (String × Matcher × Matcher)
  | .often parts separator how =>
    if how == .optional && separator.isSome then
      /- "Since `?` represents at most one occurrence, it cannot be used with a separator." -/
      some ("macro.decl.repetition.optional-restriction", .often parts separator how, .often parts separator how)
    /- "This invariant also requires they be nonempty": what a repetition without a separator repeats (macro.ambiguity.invariant.unseparated-complex-nt). -/
    else if separator.isNone && (first parts).hasEmpty then
      some ("macro.ambiguity.invariant.unseparated-complex-nt", .often parts separator how, .often parts separator how)
    else
      match wrongPair? (last parts) (ofSeparator separator) with
      | some (t, u) => some ("macro.decl.follow-set.repetition", t, u)
      | none => wrongInAll {} parts
  | _ => none

def wrongInAll (before : Tokens) : List Matcher → Option (String × Matcher × Matcher)
  | [] => none
  | tree :: rest =>
    match wrongIn tree with
    | some wrong => some wrong
    | none =>
      let own := lastOf tree
      let before := if own.hasEmpty then (Tokens.mk own.all false).and before else own
      match wrongPair? before (first rest) with
      | some (t, u) => some ("macro.decl.follow-set.token-restriction", t, u)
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
  | some (why, _, u) => some (why, placeOf u)
  | none =>
    match bound.find? fun (name, _, _) => (names.filter (· == name.name)).length > 1 with
    | some (name, _, _) => some ("macro.decl.meta.intro", name.offset)
    | none => none

end Rust.Macro
