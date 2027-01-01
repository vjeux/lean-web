import Web.Gen.CssSyntax3.R20261001.Program
import Web.Gen.Encoding.R202612.Program
import Web.Gen.Url.R202608.Program
import Web.Indexes
import Web.InfraRun

/-!
# Running the algorithms of CSS Syntax 3

`parsed` runs an entry point of the text (§5.4) on a string and shows what it gives in a short form, so that a case is a line: a function as `name(…)`, a block by its brackets, a declaration as
`name: value !important;`, a rule as `@name prelude { … }` or `prelude { … }`, and a token as what it is made of, in angle brackets where its text alone doesn't say which it is.
`CssSyntaxTest.lean` has the cases.
-/

namespace Web.CssSyntax

open Ecma Machine Notation Web.InfraTest

/-- The text with those that its steps call: Infra, Encoding, and ECMA-262's §11.1. -/
def program : Machine.Program :=
  let language := [Ecma.Gen.Es2026.«StringToCodePoints», Ecma.Gen.Es2026.«CodePointsToString», Ecma.Gen.Es2026.«CodePointAt», Ecma.Gen.Es2026.«UTF16EncodeCodePoint»,
    Ecma.Gen.Es2026.«UTF16SurrogatePairToCodePoint»]
  let text := Web.Gen.CssSyntax3.R20261001.program
  let others := [Web.Gen.Infra.R202607.program, Web.Gen.Encoding.R202612.program, Web.Gen.Url.R202608.program].flatMap (·.algs.toList)
  lower { text with algs := .ofEntries (language.map (fun a => (a.id, a)) ++ others ++ text.algs.toList) } { parse := fun _ _ _ _ => .error .limit }

def field (r : List (Name × V)) (name : Name) : V := ((r.find? fun (n, _) => decide (n = name)).map (·.2)).getD .other

def text : V → String
  | .s u => String.ofList ((Utf16.units u).map Char.ofNat)
  | .n i => if i < 0 then "EOF" else String.singleton (Char.ofNat i.toNat)
  | _ => "?"

/-- A number as its shortest decimal, for the cases have no others. -/
def number : Value M → String
  | .math m => match m with
    | .int i => toString i
    | _ => "fraction"
  | _ => "?"

partial def shown : V → String
  | .xs items => "[" ++ ", ".intercalate (items.map shown) ++ "]"
  | .e name => "~" ++ Name.toString name ++ "~"
  | .null => "null"
  | .s u => "\"" ++ text (.s u) ++ "\""
  | .n i => toString i
  | .b b => toString b
  | .stops (.unsupported name) => s!"stops: nothing defines {Name.toString name}"
  | .stops (.stuck name place why) => s!"stops: in {Name.toString name} at {place}: {Name.toString why}"
  | .stops why => s!"stops: {repr why}"
  | .goesOn => "goes on"
  | .r kind fs =>
    let f := field fs
    let all (v : V) : String := match v with | .xs items => " ".intercalate ((items.map shown).filter (· != "")) | _ => ""
    let of (type : String) : String := match type with
      | "ident-token" => text (f n%"value")
      | "function-token" => text (f n%"value") ++ "("
      | "at-keyword-token" => "@" ++ text (f n%"value")
      | "hash-token" => s!"<#{text (f n%"value")} {text (f n%"type flag")}>"
      | "string-token" => "'" ++ text (f n%"value") ++ "'"
      | "url-token" => s!"<url {text (f n%"value")}>"
      | "delim-token" => text (f n%"value")
      | "number-token" => s!"<{shown (f n%"value")} {text (f n%"type flag")}>"
      | "percentage-token" => s!"<{shown (f n%"value")}%>"
      | "dimension-token" => s!"<{shown (f n%"value")} {text (f n%"unit")}>"
      | "unicode-range-token" => s!"<U+{shown (f n%"start of range")}-{shown (f n%"end of range")}>"
      | "whitespace-token" => "_"
      | "colon-token" => ":"
      | "semicolon-token" => ";"
      | "comma-token" => ","
      | "CSS function" => text (f n%"name") ++ "(" ++ all (f n%"value") ++ ")"
      | "simple block" =>
        let a := text (f n%"associated token")
        (a.take 1).toString ++ all (f n%"value") ++ (if a == "{-token" then "}" else if a == "[-token" then "]" else ")")
      | other => s!"<{other}>"
    match Name.toString kind with
    | "CSS token" | "CSS function" | "simple block" => of (text (f n%"type"))
    | "declaration" => text (f n%"name") ++ ": " ++ (match f n%"original text" with | .s u => text (.s u) | _ => all (f n%"value")) ++ (if same (f n%"important") (.b true) then " !important" else "") ++ ";"
    | "at rule" => "@" ++ text (f n%"name") ++ " " ++ all (f n%"prelude") ++ (match f n%"child rules" with | .xs rules => " { " ++ all (.xs rules) ++ " }" | _ => ";")
    | "qualified rule" => all (f n%"prelude") ++ " { " ++ all (f n%"declarations") ++ " | " ++ all (f n%"child rules") ++ " }"
    | "nested declarations rule" => "& " ++ all (f n%"declarations")
    | "CSS stylesheet" => all (f n%"rules")
    | other => other
  | _ => "?"

/-- What an algorithm gives, or why it stops. -/
def gives (alg : Name) (args : List V) : V :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program alg vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 10000000 program (Web.environment M Web.Indexes.own).toOps ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done v c _ => show_ c.store 40 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-- What an entry point gives for a string. -/
def parsed (alg : Name) (css : String) : String := shown (gives alg [.s (.ofString css)])

end Web.CssSyntax
