import Ecma.Gen.Es2026.Clauses.TypeConversion
import Ecma.Gen.Es2026.Clauses.EcmascriptLanguageTypes
import Web.CssSyntaxRun
import Web.Gen.CssValues4.R20240312.Program
import Web.Gen.CssCascade5.R20220113.Clauses.Kept
import Web.Gen.CssColor.R20261217.Program
import Web.Gen.Cssom1.R20210826.Program
import Web.Gen.Svg2.R20261006.Program
import Web.Gen.Webidl.R202609.Program
import Web.RealsRun

/-!
# Running the algorithms of CSS Values 4

`matched` gives what a grammar takes from a text, and `calculated` what the serialization of a math function is, as a specified value or as one of which more is known. Both show a value in the short form of
`CssSyntaxRun.lean`, and Numbers and fractions as decimals. `CssValuesTest.lean` has the cases.
-/

namespace Web.CssValues

open Ecma Machine Notation Web.InfraTest Web.CssSyntax

/-- How long one of a relative unit is in the cases: a font of 16 pixels, and a window of 800. -/
def lengthOfOne : Alg :=
  { id := n%"TheUsedLengthOfOne", clause := n%"case", params := [{ name := n%"unit" }, { name := n%"element" }, { name := n%"property" }]
    body := .steps [.if_ 1 (.is (.var n%"unit") (.lit (.string u%"vw"))) [.return_ 0x0100 (.lit (.math 8 1))] [], .return_ 2 (.lit (.math 16 1))] }

/-- The math function in a text, as CSS writes it again: as a specified value, or as a computed one. -/
def written : Alg :=
  let var (x : Name) : Expr := .var x
  let serialized (value : Expr) : Expr := .call n%"SerializeAMathFunction" [.call n%"TheTreeOf" [value], .lit (.enum n%"specified"), .lit .null]
  { id := n%"Written", clause := n%"case", params := [{ name := n%"text" }, { name := n%"grammar" }, { name := n%"stage" }]
    body := .steps [.let_ 1 n%"value" (.call n%"ParseSomethingAccordingToACSSGrammar" [var n%"text", var n%"grammar"]),
      .if_ 2 (.is (var n%"value") (.lit (.enum n%"failure"))) [.return_ 0x0200 (.lit (.string u%""))] [],
      .if_ 3 (.isA (var n%"value") (.record n%"math function")) [] [.return_ 0x0300 (.call n%"SerializeANumericCSSValue" [var n%"value"])],
      .if_ 7 (.is (var n%"stage") (.lit (.enum n%"specified"))) [.return_ 0x0700 (serialized (var n%"value"))] [],
      .let_ 4 n%"computed" (.call n%"TheComputedValueOfAMathFunction" [var n%"value", .lit (.bool true), .lit .null, .lit .null]),
      .if_ 5 (.isA (var n%"computed") (.record n%"math function")) [.return_ 0x0500 (serialized (var n%"computed"))] [],
      .return_ 6 (.call n%"SerializeANumericCSSValue" [var n%"computed"])] }

/-- The value between those of two texts, `p` of the way, as CSS writes it. -/
def between : Alg :=
  let var (x : Name) : Expr := .var x
  let computed (n : Nat) (x : Name) : Step := .if_ n (.isA (var x) (.record n%"math function")) [.set (n * 256) (var x) (.call n%"TheComputedValueOfAMathFunction" [var x, .lit (.bool true), .lit .null, .lit .null])] []
  let isOf (n : Nat) (grammar : Utf16) (steps : List Step) : Step := .if_ n (.is (var n%"grammar") (.lit (.string grammar))) steps []
  let text (v : Expr) : Expr := .call n%"SerializeANumericCSSValue" [v]
  let args : List Expr := [var n%"a", var n%"b", var n%"p"]
  { id := n%"Between", clause := n%"case", params := [{ name := n%"from" }, { name := n%"to" }, { name := n%"grammar" }, { name := n%"p" }]
    body := .steps [.let_ 1 n%"a" (.call n%"ParseSomethingAccordingToACSSGrammar" [var n%"from", var n%"grammar"]),
      .let_ 2 n%"b" (.call n%"ParseSomethingAccordingToACSSGrammar" [var n%"to", var n%"grammar"]), computed 3 n%"a", computed 4 n%"b",
      isOf 5 u%"<integer>" [.return_ 0x0500 (text (.call n%"InterpolatedInteger" args))],
      isOf 6 u%"<ratio>" [.return_ 0x0600 (.call n%"SerializeARatio" [.call n%"InterpolatedRatio" args])],
      isOf 7 u%"<position>" [.return_ 0x0700 (.call n%"TheTwoComponentsSerialized" [.call n%"InterpolatedPosition" args])],
      .return_ 8 (text (.call n%"InterpolatedValue" args))] }

/-- The text with all that its steps call: CSS Syntax 3 and its texts, the real functions of HTML and SVG 2, and how CSSOM writes a number. -/
def program : Machine.Program :=
  let language := [Ecma.Gen.Es2026.«StringToCodePoints», Ecma.Gen.Es2026.«CodePointsToString», Ecma.Gen.Es2026.«CodePointAt», Ecma.Gen.Es2026.«UTF16EncodeCodePoint»,
    Ecma.Gen.Es2026.«UTF16SurrogatePairToCodePoint»]
  let text := Web.Gen.CssValues4.R20240312.program
  let others := [Web.Gen.Infra.R202607.program, Web.Gen.Encoding.R202612.program, Web.Gen.Url.R202608.program, Web.Gen.CssSyntax3.R20261001.program].flatMap (·.algs.toList)
  let real := Web.RealsRun.ofTheHost.map fun a => (a.id, a)
  let isReal (a : Name × Alg) : Bool := real.any fun one => Nat.beq one.1 a.1
  let later := [Web.Gen.Cssom1.R20210826.program, Web.Gen.Svg2.R20261006.program, Web.Gen.Webidl.R202609.program, Web.Gen.CssColor.R20261217.program].flatMap fun p => p.algs.toList.filter (!isReal ·)
  let numbers := [Ecma.Gen.Es2026.«ToString», Ecma.Gen.Es2026.«Number::toString»].map fun a => (a.id, a)
  let own := text.algs.toList.filter fun a => !(a.1 == n%"TheUsedLengthOfOne")
  let tables := .ofEntries (text.tables.toList ++ Web.Gen.CssColor.R20261217.program.tables.toList)
  lower { text with tables := tables, algs := .ofEntries (language.map (fun a => (a.id, a)) ++ others ++ later ++ numbers ++ real ++ own ++ [Web.Gen.CssCascade5.R20220113.«OnceForEachText», lengthOfOne, written, between].map (fun a => (a.id, a))) } { parse := fun _ _ _ _ => .error .limit }

/-- A rational number with at most four digits behind its point, and `~` in front when it has more. -/
def decimal (q : Rat) : String :=
  let sign := if q < 0 then "-" else ""
  let q := if q < 0 then -q else q
  let scaled := (q * 10000 + 1 / 2).floor.toNat
  let digits := toString (scaled % 10000)
  let behind := ("".pushn '0' (4 - digits.length) ++ digits).toList.reverse.dropWhile (· == '0') |>.reverse
  (if (scaled : Rat) / 10000 == q then "" else "~") ++ sign ++ toString (scaled / 10000) ++ (if behind.isEmpty then "" else "." ++ String.ofList behind)

/-- A value from the store, in a line. Fields that are as they always are, `false`, null and an empty List, are left out. -/
partial def line (σ : M.Store) (depth : Nat) (v : Value M) : String :=
  if depth == 0 then "…" else
  match v with
  | .math m => match m.rat? with | some q => decimal q | none => "∞"
  | .num x => match (M.numMath x).bind (·.rat?) with
    | some q => (if M.numIs x M.numNegZero then "-" else "") ++ decimal q ++ "𝔽"
    | none => if M.numIs x M.numNaN then "NaN" else if M.numLt x (M.numOf (.int 0)) then "-∞𝔽" else "∞𝔽"
  | .str s => "\"" ++ String.ofList ((M.strUnits s).map Char.ofNat) ++ "\""
  | .enum n => "~" ++ Name.toString n ++ "~"
  | .bool b => toString b
  | .null => "null"
  | .list r => "[" ++ ", ".intercalate ((M.elems σ r).map (line σ (depth - 1))) ++ "]"
  | .record r =>
    let field (n : Name) : Value M := M.field σ r n
    let of (n : Name) : String := line σ (depth - 1) (field n)
    let text (n : Name) : String := match field n with | .str s => String.ofList ((M.strUnits s).map Char.ofNat) | .enum n => Name.toString n | v => line σ (depth - 1) v
    match (M.kind σ r).map Name.toString with
    | some "percentage" => of n%"percentage" ++ "%"
    | some "dimension" => of n%"value" ++ text n%"unit"
    | some "numeric value" => of n%"value" ++ text n%"unit"
    | some "url value" => s!"{text n%"name"}({text n%"url function"})"
    | some "function value" => text n%"name" ++ "(" ++ ((of n%"arguments").drop 1).dropEnd 1 ++ ")"
    | some kind => "{" ++ kind ++ ": " ++ ", ".intercalate ((M.fields σ r).filterMap fun (n, v) => match v with
        | .bool false | .null | .absent => none
        | _ => some (Name.toString n ++ " " ++ line σ (depth - 1) v)) ++ "}"
    | none => "?"
  | _ => "?"

set_option linter.unusedVariables false in
/-- What an operation gives, in a line, or why it stops. -/
def gives (alg : Name) (args : List V) : String :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program alg vs σ with
      | .error why => s!"stops: {repr why}"
      | .ok (frame, σ) => match Machine.run 100000000 program (Web.environment M Web.RealsRun.answered).toOps ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done v c _ => line c.store 40 v
        | .stop (.unsupported name) _ _ => s!"stops: nothing defines {Name.toString name}"
        | .stop (.stuck name place why) _ _ => s!"stops: in {Name.toString name} at {place}: {Name.toString why}"
        | .stop why _ _ => s!"stops: {repr why}"
        | _ => "goes on"

/-- A rational number as an argument. -/
def givesWith (alg : Name) (args : List V) (q : Rat) : String :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program alg (vs ++ [.math (.ofRat q)]) σ with
      | .error why => s!"stops: {repr why}"
      | .ok (frame, σ) => match Machine.run 100000000 program (Web.environment M Web.RealsRun.answered).toOps ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done v c _ => line c.store 40 v
        | .stop why _ _ => s!"stops: {repr why}"
        | _ => "goes on"

/-- What a grammar takes from a text. -/
def matched (grammar css : String) : String := gives n%"ParseSomethingAccordingToACSSGrammar" [.s (.ofString css), .s (.ofString grammar)]

/-- What a page reads in `style` for a math function, and in the computed style. -/
def writtenAgain (css : String) (grammar := "<length-percentage>") : String := gives n%"Written" [.s (.ofString css), .s (.ofString grammar), .e n%"specified"]
def asComputed (css : String) (grammar := "<length-percentage>") : String := gives n%"Written" [.s (.ofString css), .s (.ofString grammar), .e n%"computed"]

/-- The value between two others, `p` of the way. -/
def betweenTwo (a b grammar : String) (p : Rat) : String := givesWith n%"Between" [.s (.ofString a), .s (.ofString b), .s (.ofString grammar)] p

/-- What stands between quotes, as the browsers say it, and the initial value of the property where the declaration is invalid. -/
def asAPageReadsIt (text : String) (otherwise : String := "") : String :=
  if text == "\"\"" then otherwise else if text.startsWith "\"" then ((text.drop 1).dropEnd 1).toString else text

/-- The name of a property from that of its attribute in a program, with a hyphen and a small letter for each capital (CSSOM §6.6.1). -/
def cssNameOf (name : String) : String := String.join (name.toList.map fun c => if c.isUpper then "-" ++ c.toLower.toString else c.toString)

/-- Whether a text has one of these in it. -/
def hasOneOf (text : String) (parts : List String) : Bool := parts.any fun part => (text.splitOn part).length > 1

/-- What the steps give for a question of the page `tests/profiles/css/values`, by its group and its words, or what no step of ours is written for. -/
def answer : List String → Except String String
  | ["specified", css] => .ok (asAPageReadsIt (writtenAgain css))
  | ["computed", css] =>
    if hasOneOf css ["1ex", "1ch"] then .error "the measures of a font" else if hasOneOf css ["vw"] then .error "the size of a window" else .ok (asAPageReadsIt (asComputed css) "0px")
  | ["range", css, grammar] => .ok (asAPageReadsIt (asComputed css grammar))
  | ["factors", css] => .ok (asAPageReadsIt (writtenAgain s!"calc(1px * {css})"))
  | ["numbers", css, "0"] => .ok (asAPageReadsIt (writtenAgain css "<integer>"))
  | ["numbers", css, "1"] => .ok (asAPageReadsIt (asComputed css "<integer>") "auto")
  | ["numbers", css, "2"] => .ok (asAPageReadsIt (writtenAgain css "<number [0,∞]>"))
  | ["numbers", css, "3"] => .ok (asAPageReadsIt (asComputed css "<number [0,∞]>") "0")
  | ["numbers", _, "4"] => .error "what `opacity` does with its value"
  | ["between", question] => match question.splitOn ": " with
    | [property, rest] => match rest.splitOn " at " with
      | [values, p] => match values.splitOn " to " with
        | [a, b] =>
          let p : Rat := if p == "0.25" then 1 / 4 else if p == "0.5" then 1 / 2 else if p == "1" then 1 else 0
          let property := cssNameOf property
          let grammar := if property == "z-index" then "<integer>" else if property == "aspect-ratio" then "<ratio>" else if property == "object-position" then "<position>" else if property == "flex-grow" then "<number [0,∞]>" else "<length-percentage>"
          -- A degenerate ratio is not interpolated (§5.7): the steps say so, and what a property does then is for the texts about animations.
          if a == "0 / 1" || property == "transition-property" then .error "values that aren't interpolated" else .ok (asAPageReadsIt (betweenTwo a b grammar p))
        | _ => .error "this form of a question"
      | _ => .error "this form of a question"
    | _ => .error "this form of a question"
  | ["others", question] => .error s!"what `{((question.splitOn ":").headD question)}` does with its value"
  | ["others", question, _] => .error s!"what `{((question.splitOn ":").headD question)}` does with its value"
  | _ => .error "this form of a question"

end Web.CssValues
