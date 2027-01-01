import Ecma.Mutation
import EcmaParse.Meta.CompileGrammar
import Run.LaterPrograms
import Run.Texts
import Std.Data.HashMap

/-!
# `lean-web-mutations`

`cargo xtask mutate` asks the tests of a text whether they notice a single change of it (spec 004 FR13). This is the runner for that, for the algorithms of ECMA-262, Temporal and ECMA-402:

- `lean-web-mutations --places <text> <first number>` writes `places.jsonl`, a line for each change, and on the error output how many changes there are of each kind that nothing can tell from the original.
- With `LEAN_WEB_TEXT=<text>`, `LEAN_WEB_FIRST=<first number>` and `LEAN_WEB_MUTATION=<number>` it answers as `lean-web-run` does, with the program that has this change.
- With `LEAN_WEB_REACHED=<file>` in place of the last it answers with the program as it is, and before each answer it adds the numbers of the places to the file that it has come to.
- A change that the parser makes is in no step; its line in the list has `"texts": true`. With `LEAN_WEB_TEXTS=<directory>` beside `LEAN_WEB_REACHED` the program keeps each text there that its parser was asked for
  (`Run.Texts`), and adds the names of the files to `<file>.texts`.
- With `--tells <directory>` behind its arguments, and `LEAN_WEB_MUTATION=<number>` for such a change, it reads names of texts there, a line for each, and writes back at once those that the parser reads otherwise with it. Who asks can
  stop when there are enough.

Functions that know what some steps return are left out (`Machine.Program.plain`): the steps are what is asked. A change is one of the program of the notation, before linking and lowering (`Ecma.Mutation`).
-/

namespace Run.Mutations

open Ecma Ecma.Notation EcmaEngine

/-- The text with all that is added to it, as every engine ships it. -/
def standard : Notation.Program := Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program

/-- What of the standard a text has written: `own` is the program that it makes of the program `before`. -/
def namesOf (before own : Notation.Program) : List Name :=
  let ofText := NameMap.ofEntries ((Mutation.partsBeyond before own).map fun part => (part.ids.headD 0, part.words))
  ((Mutation.parts standard).filter fun part => ofText.find? (part.ids.headD 0) == some part.words).map (·.ids.headD 0)

open EcmaParse.Meta

set_option maxRecDepth 1000000

hint ofEcma262 := namesOf {} Ecma.Gen.Es2026.AnnexB.Next.program
hint ofTemporal := namesOf Ecma.Gen.Es2026.AnnexB.Next.program Ecma.Gen.Es2026.AnnexB.Next.Later.program
hint ofEcma402 := namesOf Ecma.Gen.Es2026.AnnexB.Next.Later.program standard

/-- The parts of a program that a text has written; `all` stands for the three one after the other. -/
def partsOf (p : Notation.Program) (text : String) : Option (List Mutation.Part) :=
  let parts := Mutation.parts p
  let of (names : List Name) :=
    let ofText := NameMap.ofEntries (names.map fun id => (id, ()))
    parts.filter fun part => (ofText.find? (part.ids.headD 0)).isSome
  [("ecma262", [ofEcma262]), ("temporal", [ofTemporal]), ("ecma402", [ofEcma402]), ("all", [ofEcma262, ofTemporal, ofEcma402])].lookup text |>.map (·.flatMap of)

/-! ## The parser of a changed grammar

The parser is made from the productions when Lean is built (`EcmaParse.Es2026.AnnexB.Next.Later.edition`). For a production without one of its restrictions it is made again, by the same functions, when the program starts.
Modules have a grammar of their own, the main text's without Annex B: that is made with the same change, where it has the production as the other one has it. -/

open EcmaParse in
/-- The tables of a grammar for these goal symbols, as `compile_grammar` makes them. -/
def tablesOf (G : Prods) (level : Level) (goals : List (Name × Nat)) : Except String (Tables × CG) := match discover G level goals with
  | .error why => .error (", ".intercalate why.toList)
  | .ok x => match compile G level x with
    | some c => .ok (x, c)
    | none => .error "the grammar does not compile"

open EcmaParse in
/-- A parser of source text. An HTML-like comment is a goal symbol where the grammar has one (§B.1.1). -/
def parserOf (G : Prods) : Except String (Parser × Lexer) := do
  let comments := match G.find? n%"HTMLCloseComment" with
    | some _ => [(n%"HTMLCloseComment", 0)]
    | none => []
  let (x, c) ← tablesOf G .codePoints (comments ++ Es2026.lexicalGoals)
  let lexer := Lexer.ofTables x c Es2026.unicode
  let (x, c) ← tablesOf G .tokens Es2026.laterSourceGoals
  match Parser.ofTables lexer x c with
  | some parser => .ok (parser, lexer)
  | none => .error "the grammar has no parser"

open EcmaParse Es2026.AnnexB.Next.Later in
/-- The parsers that an edition has for the productions of `p`, where those of `before` are the ones that Lean was built with. `module` are the productions for modules. -/
def editionOf (before p : Notation.Program) (module : Prods) : Except String Edition := do
  let G := p.productions
  let changed := (G.toList.zip before.productions.toList).filterMap fun ((nt, q), (_, q')) => if (repr q).pretty == (repr q').pretty then none else some (nt, q, q')
  let roles (G : Prods) : Except String Roles := match rolesOf G p.earlyErrors p.asBlocks with
    | some roles => .ok roles
    | none => .error "a rule has a form that is not known"
  let module := changed.foldl (fun G (nt, q, q') => G.modify (fun own => if (repr own).pretty == (repr q').pretty then q else own) nt) module
  let (source, _) ← parserOf G
  let (ofModules, _) ← parserOf module
  let (x, c) ← tablesOf G .codePoints allTextGoals
  let texts := Lexer.ofTables x c Es2026.unicode
  let ordered := inOrder G Es2026.AnnexB.orderedNames n%"Pattern"
  let masks := [0, 4, 5, 7]
  let (x, c) ← tablesOf ordered .codePoints (masks.map (n%"Pattern", ·))
  let lexer := Lexer.ofTables x c Es2026.unicode
  let first := CG.firsts lexer.C (PatternParser.size lexer) 16
  return { source, roles := ← roles G, module := ofModules, moduleRoles := ← roles module, texts, patterns := { lexer, asked := (PatternParser.findAsked lexer first masks).1, groups := PatternParser.groupsOf ordered } }

/-- The goal symbols whose texts a parser can read otherwise when it has a change in this part. A text that is no source text goes by what its goal symbol leads to. Source text goes by all that it's made of: its tokens, what
stands between them, and what a cover grammar is parsed again as. -/
structure Goals where
  /-- Of each goal symbol of a text that is no source text, whether the change is of what it leads to. -/
  ofTexts : List (Name × Bool)
  /-- Whether it is of source text. -/
  ofSource : Bool

open EcmaParse Es2026.AnnexB.Next.Later in
/-- What is asked of a part once, and not with each text: it goes through what all goal symbols lead to. -/
def goalsOf (G : Prods) (part : Mutation.Part) : Goals :=
  let leads (goals : List Name) : Bool := match part with
    | .production q => (reached G (2 ^ 16) goals []).any (Nat.beq q.nt)
    | _ => false
  let ofSource := match part with
    | .production _ => leads (n%"HTMLCloseComment" :: (Es2026.lexicalGoals ++ Es2026.laterSourceGoals).map (·.1))
    | _ => part.isOfParser
  { ofTexts := (n%"Pattern" :: n%"JSONText" :: allTextGoals.map (·.1)).eraseDups.map fun goal => (goal, leads [goal]), ofSource }

/-- Whether a text of this goal symbol can be read otherwise. -/
def Goals.concerns (goals : Goals) (goal : Name) : Bool := (goals.ofTexts.lookup goal).getD goals.ofSource

/-- Say of the texts of a directory that somebody names whether a changed parser reads them otherwise, as long as there are names. Only those are parsed that it can read otherwise: with one of these goal symbols, and with all
of these words in them. -/
def sayWhichTell (changed : ParserOps) (concerns : Name → Bool) (words : List (List Nat)) (directory : System.FilePath) (input output : IO.FS.Stream) : IO Unit := do
  let own := EcmaParse.Es2026.AnnexB.Next.Later.edition.ops
  repeat
    let name := (← input.getLine).trimAscii.toString
    if name.isEmpty then return
    if concerns (Texts.goalOf name) then
      let some text := Texts.read (← IO.FS.readBinFile (directory / name)) | throw (IO.userError s!"{name} is no text that a run has kept")
      if words.all (Texts.hasWord text.source) && Texts.tells own changed text then
        output.putStrLn name
        output.flush

/-- The operations that the test host has steps for, in place of those that the text has as a default. -/
def filled : List Name := Host.Test.programOfLaterTexts.fills.map (·.id)

/-- The program of a profile, from a standard that a change was made in, with each operation called by its steps. -/
def programOf (p : Profile) (es : Notation.Program) (parser : ParserOps := EcmaParse.Es2026.AnnexB.Next.Later.edition.ops) : Except String Machine.Program :=
  (Test262.withHost (Test262.inZones p.timeZones (Intl.withAnswers (Mutation.bySteps es))) parser Host.Test.programOfLaterTexts).map (·.plain)

/-- The model and the program of a profile with locale data, from a standard that a change was made in. -/
def what (change : Notation.Program → Notation.Program) (parser : ParserOps := EcmaParse.Es2026.AnnexB.Next.Later.edition.ops) (p : Profile) : Option Intl.Data.Release → Except String ((_ : Model) × Machine.Program)
  | none => .error "it asks for --locales"
  | some data => match implementation p data with
    | .ok I => (programOf p (change standard) parser).map fun P => ⟨Intl.model p I (Intl.Zones.answers p), P⟩
    | .error why => .error why

open Protocol (Json)

/-- The line of a place in the list; `broken` says why there is no program with the change. -/
def lineOf (number «at» : Nat) (part : Mutation.Part) (x : Mutation.Place) (broken : Option String) : Json :=
  .obj ([("number", .num number), ("declaration", .str part.name), ("kind", .str x.change.word), ("at", .num «at»), ("was", .str (x.was ())), ("now", .str (x.now ())),
    ("place", .str (Test262.showStep x.at))] ++ (if x.isOfParser then [("texts", .bool true)] else []) ++ (broken.map fun why => ("broken", Json.str why)).toList)

/-- For each change that the parser makes why it can't be made with it, when it can't. All of them are tried at once: each takes a third of a second. -/
def brokenOf (parts : List Mutation.Part) : List (Nat × Task (Option String)) :=
  let all := (parts.flatMap fun part => part.places.1.map (·.isOfParser)).zipIdx
  (all.filter (·.1)).map fun (_, n) => (n, .spawn fun _ => do
    let (p, _) ← Mutation.mutateIn standard parts n
    match editionOf standard p Ecma.Gen.Es2026.Next.productions with | .ok _ => none | .error why => some why)

/-- A line for each place, with which of its kind it is in its part. -/
def writePlaces (parts : List Mutation.Part) (first : Nat) : IO Unit := do
  let out ← IO.getStdout
  let broken := Std.HashMap.ofList (brokenOf parts)
  let mut number := first
  let mut same : List Mutation.Change := []
  for part in parts do
    let (places, alike) := part.places
    same := alike ++ same
    let mut counts : List (Mutation.Change × Nat) := []
    for x in places do
      let n := (counts.lookup x.change).getD 0 + 1
      counts := (x.change, n) :: counts.filter (·.1 != x.change)
      out.putStrLn (toString (lineOf number n part x (broken[number - first]?.bind (·.get))))
      number := number + 1
  for change in [Mutation.Change.step, .condition, .exchange, .neighbor, .bang, .return_, .production, .early] do
    IO.eprintln s!"{change.word}: {same.count change} that nothing can tell from the original"

/-- Take notes from now on, and add the numbers to the file before each answer. -/
def watch (parts : List Mutation.Part) (first : Nat) (file : String) (P : Machine.Program) : IO (IO Unit) := do
  Reached.notes.set (some (.of P))
  return do
    let some notes ← Reached.notes.get | return
    let steps := notes.steps P
    if steps.lost != 0 then throw (IO.userError s!"the run came {steps.lost} times to something that the notes have no place for")
    let numbers := Reached.numbersOf parts filled first steps
    IO.FS.withFile file .append fun h => h.putStr (String.join (numbers.toList.map fun n => s!"{n}\n"))
    if let some directory ← IO.getEnv "LEAN_WEB_TEXTS" then Texts.keep directory (file ++ ".texts")

end Run.Mutations

open Run Run.Mutations in
def main (args : List String) : IO UInt32 := do
  let refuse (why : String) : IO UInt32 := do IO.eprintln s!"lean-web-mutations: {why}"; return 2
  let (text, first, args) ← match args with
    | "--places" :: text :: first :: _ => pure (some text, some first, [])
    | args => pure (← IO.getEnv "LEAN_WEB_TEXT", ← IO.getEnv "LEAN_WEB_FIRST", args)
  let some parts := text.bind (partsOf standard) | refuse "which text? `ecma262`, `temporal`, `ecma402` or `all`"
  let some first := first.bind String.toNat? | refuse "which number has the first change?"
  let numbered := Ecma.Mutation.numbered standard
  let some noted := text.bind (partsOf numbered) | refuse "which text?"
  if args.isEmpty then
    -- A list with a place that the notes can't say would call it one that no run comes to.
    match programOf .test262 numbered with
    | .error why => return ← refuse why
    | .ok P =>
      let { ofHost, mistakes } := Reached.unsaid noted filled P
      for (name, n) in ofHost.reverse do IO.eprintln s!"{name}: {n} that no run comes to, for the host answers"
      unless mistakes.isEmpty do
        return ← refuse s!"the notes can't say {(mistakes.map (·.2)).sum} of these places: {", ".intercalate (mistakes.reverse.map (·.1))}"
    writePlaces parts first
    return 0
  let answer (change : Ecma.Notation.Program → Ecma.Notation.Program) (watch : Ecma.Machine.Program → IO (IO Unit)) (parser := EcmaParse.Es2026.AnnexB.Next.Later.edition.ops) : IO UInt32 :=
    Run.Test262.answerAll Run.Later.readLocales (Run.Mutations.what change parser) args watch
  match ← IO.getEnv "LEAN_WEB_MUTATION", ← IO.getEnv "LEAN_WEB_REACHED" with
  | some n, _ => match n.toNat?.bind fun n => Ecma.Mutation.mutateIn standard parts (n - first) with
    | some (p, part, x) => match part.isOfParser, editionOf standard p Ecma.Gen.Es2026.Next.productions, args.dropWhile (· != "--tells") with
      | false, _, "--tells" :: _ => refuse s!"the parser is the same with change number {n}"
      | false, _, _ => answer (fun _ => p) fun _ => return pure ()
      | true, .ok edition, ["--tells", directory] => do
        sayWhichTell edition.ops (goalsOf standard.productions part).concerns x.words directory (← IO.getStdin) (← IO.getStdout)
        return 0
      | true, .ok edition, _ => answer (fun _ => p) (fun _ => return pure ()) edition.ops
      | true, .error why, _ => refuse why
    | none => refuse s!"there is no change number {n}"
  | none, some file => answer (fun _ => numbered) (watch noted first file) (Texts.listening EcmaParse.Es2026.AnnexB.Next.Later.edition.ops)
  | none, none => answer id fun _ => return pure ()
