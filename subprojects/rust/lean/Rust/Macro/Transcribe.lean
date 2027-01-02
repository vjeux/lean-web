import Rust.Macro.Match

/-!
# Transcribing a match (macro.decl.meta.transcription, macro.decl.repetition.fragment)

"Metavariables are replaced with the syntax element that matched them. Metavariables can be transcribed more than once or not at all."
-/

namespace Rust.Macro

open Syntax

/-- The same bindings for each repetition: of each name that is repeated, its next one. "If multiple metavariables appear in the same repetition, they must be bound to the same number of fragments"
(macro.decl.repetition.fragment), and nothing comes if they aren't. -/
def rounds : (names : List (String × List Bound)) → (most : Nat) → Option (List Bindings)
  | [], _ => some []
  | _, 0 => some []
  | all, most + 1 =>
    if all.all (·.2.isEmpty) then some []
    else if all.any (·.2.isEmpty) then none
    else do
      let now := all.filterMap fun (name, own) => own.head?.map fun one => (name, one)
      let rest ← rounds (all.map fun (name, own) => (name, own.tail)) most
      return now :: rest

/-- "The repeated fragment both matches and transcribes to the specified number of the fragment, separated by the separator token." (macro.decl.repetition.fragment) -/
def joined (between : List Word) : List (Except Nat (List Word)) → Except Nat (List Word)
  | [] => .ok []
  | [one] => one
  | one :: rest => do
    let one ← one
    let rest ← joined between rest
    return one ++ between ++ rest

/-- The class of a name that no production has the text of. -/
def identifierClass : Nat := Syntax.texts.size

mutual
/-- How many fragments a name is bound to, in all its repetitions. -/
def Bound.count : Bound → Nat
  | .one _ => 1
  | .many all => countAll all

def countAll : List Bound → Nat
  | [] => 0
  | one :: rest => one.count + countAll rest
end

/-- A number as a word. -/
def numberWord (n : Nat) (mark : Nat) : Word := .token { is := .INTEGER_LITERAL, body := toString n, offset := 0 } (Syntax.texts.size + 5) mark

/-- The parts of `concat` without the dollars, each with whether it had one. -/
def withoutDollars : List Word → List (Word × Bool)
  | dollar :: word :: rest => if dollar.hasText "$" then (word, true) :: withoutDollars rest else (dollar, false) :: withoutDollars (word :: rest)
  | [word] => [(word, false)]
  | [] => []

section
variable (mark : Nat → Nat)

mutual
/-- The words of a transcriber. Each of its own words gets the mark of this expansion, by which local variables and labels are "looked up at the macro definition site" (macro.decl.hygiene.intro);
what a metavariable is replaced with keeps its own. "In the transcriber, metavariables are referred to simply by `$`name, since the fragment kind is specified in the matcher. Metavariables are replaced with the
syntax element that matched them. Metavariables can be transcribed more than once or not at all." (macro.decl.meta.transcription) "Every metavariable indication found in the `DelimitedTokenTree` of the macro
transcriber that belongs to a matched macro rule is replaced by the matched sequence of tokens of the metavariable" (macros.fls_iw7322ycvhkc/1), and "A macro repetition in transcription allows for a syntactic pattern to be
transcribed zero or multiple times during macro transcription" (macros.fls_ltdp3zs60dzr/1). Nothing comes where the repetitions don't fit, with the place: "a metavariable
must appear in exactly the same number, kind, and nesting order of repetitions in the transcriber as it did in the matcher" (macro.decl.repetition.fragment), as far as `rustc` minds that
(`docs/spec-issues/rust-repetitions-in-macros.md`), and "this requirement applies to every layer of nested repetitions" (macro.decl.repetition.fragment). -/
def transcribe (bindings : Bindings) (index : Nat) : Transcriber → Except Nat (List Word)
  | .word own => .ok [own.withMark (mark own.mark)]
  | .dollar own => .error ((own.token?.map (·.offset)).getD 0)
  | .use name _ =>
    match bindings.lookup name.name with
    | some (.one words) => .ok words
    | _ => .error name.offset
  | .ignore _ => .ok []
  | .index => .ok [numberWord index (mark 0)]
  | .count name => .ok [numberWord (((bindings.lookup name.name).map Bound.count).getD 0) (mark 0)]
  | .concat parts =>
    let texts := (withoutDollars parts).map fun (word, isVariable) =>
      if isVariable then match bindings.lookup word.text with
        | some (.one [own]) => (own.ident?.map (·.name)).getD own.text
        | _ => ""
      else (word.ident?.map (·.name)).getD word.text
    .ok [.token { is := .IDENTIFIER_OR_KEYWORD, body := String.join texts, offset := (parts.head?.bind Word.token? |>.map (·.offset)).getD 0 } identifierClass (mark 0)]
  | .often parts separator how =>
    let used := (usedInAll 0 parts).map (·.1)
    let repeated := used.filterMap fun name => match bindings.lookup name.name with
      | some (.many all) => some (name.name, all)
      | _ => none
    let most := repeated.foldl (fun most (_, all) => max most all.length) 0
    match rounds repeated most with
    /- "If multiple metavariables appear in the same repetition, they must be bound to the same number of fragments." -/
    | none => .error ((used.head?.map (·.offset)).getD 0)
    /- "Each repetition in the transcriber must contain at least one metavariable to decide how many times to expand it." -/
    /- "`+` — indicates any number but at least one." (macro.decl.repetition.operators) What the matcher had for it says nothing here. -/
    | some all => if repeated.isEmpty || (how == .some && all.isEmpty) then .error ((used.head?.map (·.offset)).getD 0) else
      let between := match separator with
        | some own => [own.withMark (mark own.mark)]
        | none => []
      joined between (all.mapIdx fun i round => transcribeAll (round ++ bindings) i parts)

def transcribeAll (bindings : Bindings) (index : Nat) : List Transcriber → Except Nat (List Word)
  | [] => .ok []
  | part :: parts => do
    let own ← transcribe bindings index part
    let rest ← transcribeAll bindings index parts
    return own ++ rest
end
end

/-- A macro by example. "Each macro by example has a name, and one or more rules." (macro.decl.intro) The edition and the crate are those of its definition. -/
structure Definition where
  name : String
  rules : List Rule
  edition : Edition
  crate : Nat := 0

/-- Expand an invocation: "When a macro is invoked, the macro expander looks up macro invocations by name, and tries each macro rule in turn. It transcribes the first successful match; if this results in an error, then
future matches are not tried." (macro.decl.transcription.intro) "The macro matchers of all macro rules that belong to a resolved macro are tried against the `TokenTree` of the macro invocation, in declarative order.
In the event of a static error, no further attempts at selecting a subsequent macro matcher are made." (macros.fls_r6i1ykrhb49j/1, 2) "It is a static error if no macro matcher is satisfied", "It is a static error if no
macro matcher is selected" (macros.fls_76prdp6k1fga/1, macros.fls_76prdp6k1fga/2, macros.fls_r878ysvsy4jb/1). "The macro transcriber of the satisfied macro rule produces its result, with all metavariable indications resolved. It is a static error
if the macro transcriber fails to produce its result." (macros.fls_76u274l4kew8/1, 2) -/
def Definition.expand (grammar : Ready.Grammar) (own : Definition) (words : List Word) (mark : Nat → Nat) (wrong? : Node → Option (String × Nat) := fun _ => none) :
    Except (String × Nat) (List Word) :=
  let words := words.toArray
  let rec go : List Rule → Memo → Except (String × Nat) (List Word)
    | [], _ => .error ("macro.decl.transcription.intro", 0)
    | rule :: rules, memo =>
      match matchWords grammar wrong? words rule.matcher memo with
      | (.ok bindings, _) =>
        match transcribeAll mark bindings 0 rule.transcriber with
        | .ok out => .ok out
        | .error place => .error ("macro.decl.repetition.fragment", place)
      | (.error (.no _), memo) => go rules memo
      | (.error (.wrong why place), _) => .error (why, place)
  go own.rules { known := Array.replicate (words.size + 1) [] }

/-- What is wrong with some rules. -/
def wrongRule? (rules : List Rule) : Option (String × Nat) := rules.findSome? Rule.wrong?

/-- The definition that a tree with a `MacroRulesDef` has, or the rule that one of its rules breaks. -/
def define (edition : Edition) (isLibrary : Bool) (crate : Nat) (tree : Node) : Checked Definition :=
  match ident? tree, part? .MacroRulesDef tree with
  | some name, some body =>
    let rules := rulesOf edition isLibrary body
    /- A tree of tokens that are no rules. -/
    if rules.isEmpty then .refuse "macro.decl.syntax" ⟨0, offsetOf body⟩
    else match wrongRule? rules with
      | some (rule, place) => .refuse rule ⟨0, place⟩
      | none => .ok { name := name.name, rules, edition, crate }
  | _, _ => .refuse "macro.decl.syntax" ⟨0, offsetOf tree⟩

end Rust.Macro
