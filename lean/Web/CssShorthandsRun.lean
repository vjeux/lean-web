import Web.CssDeclarationsRun

/-!
# What the longhands have after a declaration of a shorthand

`expanded` gives the value of each longhand by `ExpandAShorthand` (CSS Cascade 5, 3), and compares it with what the browsers show. They show text: both are the same when CSSOM's steps write the same text for our
value, or when the text, read by the longhand's own grammar, has our value, since the browsers write some values in other ways. What was left out is the initial value, and the keyword `initial` too, as Chromium
shows it.
-/

namespace Web.CssShorthands

open Ecma Machine Notation Web.InfraTest Web.CssSyntax Web.CssValues

private def var (x : Name) : Expr := .var x
private def alg (name : Name) (params : List Name) (steps : List Step) : Alg :=
  { id := name, clause := n%"case", params := params.map fun p => { name := p }, body := .steps steps }

/-- The text of a value by CSSOM's steps. -/
private def textOf (name value : Expr) : Expr := .call n%"SerializeACSSValue" [.call n%"ACSSDeclaration" [name, value, .lit (.bool false)]]

/-- The values by the longhands, in a List of their names, their values and the texts of these by turns; and the value that a text is for a property. -/
def asked : List Alg := [
  alg n%"TheValueOfAText" [n%"name", n%"text"] [
    .let_ 1 n%"values" (.call n%"ParseAListOfComponentValues" [var n%"text"]),
    .if_ 2 (.is (.call n%"TheCSSWideKeywordIn" [var n%"values"]) (.lit (.enum n%"initial"))) [.return_ 0x0200 (.call n%"TheInitialValueToCompare" [var n%"name"])] [],
    .return_ 3 (.call n%"TheValueOfADeclaration" [.call n%"ThePropertyWithTheName" [var n%"name"], var n%"values"])],
  alg n%"TheInitialValueToCompare" [n%"name"] [.return_ 1 (.call n%"TheValueOfADeclaration" [var n%"name", .call n%"TheComponentsOfTheInitialValueOf" [var n%"name"]])],
  alg n%"TheValuesByTheirLonghands" [n%"name", n%"text"] [
    .if_ 6 (.is (.call n%"IsAShorthand" [var n%"name"]) (.lit (.bool false))) [
      .let_ 0x0601 n%"own" (.call n%"TheValueOfAText" [var n%"name", var n%"text"]),
      .if_ 0x0602 (.is (var n%"own") (.lit (.enum n%"failure"))) [.return_ 0x060201 (var n%"own")] [],
      .return_ 0x0603 (.list [var n%"name", var n%"own", textOf (var n%"name") (var n%"own")])] [],
    .let_ 1 n%"given" (.call n%"ExpandAShorthand" [var n%"name", .call n%"ParseAListOfComponentValues" [var n%"text"]]),
    .if_ 2 (.is (var n%"given") (.lit (.enum n%"failure"))) [.return_ 0x0200 (var n%"given")] [],
    .let_ 3 n%"out" (.list []),
    .forEach 4 n%"one" (var n%"given") [
      .let_ 0x0401 n%"value" (.field (var n%"one") n%"value"),
      .if_ 0x0402 (.or [.is (var n%"value") (.lit (.enum n%"left out")), .is (var n%"value") (.lit (.enum n%"initial"))]) [.set 0x040201 (var n%"value") (.call n%"TheInitialValueToCompare" [.field (var n%"one") n%"property"])] [],
      .act 0x0403 .append [.field (var n%"one") n%"property", var n%"out"],
      .act 0x0404 .append [var n%"value", var n%"out"],
      .act 0x0405 .append [textOf (.field (var n%"one") n%"property") (var n%"value"), var n%"out"]],
    .return_ 5 (var n%"out")]]

/-- The program of the declarations with these. -/
def program : Machine.Program := Web.CssDeclarations.programWith asked

/-- What an operation gives for some texts, with its store, or why it stops. -/
def gives (alg : Name) (args : List String) : Except String (M.Store × Value M) :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll (args.map fun a => .s (.ofString a)) σ with
    | (vs, σ) => match activate program alg vs σ with
      | .error why => .error s!"stops: {repr why}"
      | .ok (frame, σ) => match Machine.run 100000000 program (Web.environment M Web.CssDeclarations.answered).toOps ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done v c _ => .ok (c.store, v)
        | .stop (.unsupported name) _ _ => .error s!"stops: nothing defines {Name.toString name}"
        | .stop (.stuck name place why) _ _ => .error s!"stops: in {Name.toString name} at {place}: {Name.toString why}"
        | .stop why _ _ => .error s!"stops: {repr why}"
        | _ => .error "goes on"

/-- The longhands with the lines of their values and their texts; none where the declaration is invalid. -/
def valuesOf (property css : String) : Except String (Option (List (String × String × String))) := do
  let (σ, v) ← gives n%"TheValuesByTheirLonghands" [property, css]
  match v with
  | .list r =>
    let all := (M.elems σ r).map fun v => match v with | .str s => String.ofList ((M.strUnits s).map Char.ofNat) | v => line σ 40 v
    let lines := (M.elems σ r).map (line σ 40)
    let rec triples : List (String × String) → List (String × String × String)
      | (name, _) :: (_, value) :: (text, _) :: more => (name, value, text) :: triples more
      | _ => []
    return some (triples (all.zip lines))
  | _ => return none

/-- What a value says and a browser leaves out when it writes it: the value with the same left out. -/
def shorter (name value : String) : String :=
  let without (value : String) (of : String × String) : String := of.2.intercalate (value.splitOn of.1)
  let range := if name.endsWith "-start" then [("~, 0%", "~")] else if name.endsWith "-end" then [("~, 100%", "~")] else []
  let place := if name == "offset-position" || name == "offset-anchor" then [("[~center~, ~center~]", "~center~"), ("[~left~, ~center~]", "~left~")] else []
  let size := if name == "background-size" || name == "mask-size" then [(", ~auto~]", "]")] else []
  ([("~first~, ", ""), (", ~end~)", ")"), ("[], ", ""), (", []", ""), ("[~span~, 1, ", "[~span~, ")] ++ range ++ place ++ size).foldl without value

/-- What a browser calls a longhand that a text has by another name, or not at all. -/
def nameHere (name : String) : String := if name == "font-stretch" then "font-width" else name

/-- Whether what a browser shows has our values, longhand by longhand, as far as both have it. What is different is named. -/
def differing (ours : List (String × String × String)) (theirs : String) : Except String (List String) := do
  let mut out := []
  for one in theirs.splitOn "; " do
    let (name, text) := match one.splitOn ": " with | name :: rest => (nameHere name, ": ".intercalate rest) | [] => ("", "")
    -- A system font has no values that a page can read.
    if text == "" then continue
    if let some (_, value, own) := ours.find? (·.1 == name) then
      if own == text then continue
      let (σ, v) ← gives n%"TheValueOfAText" [name, if text == "rgba(0, 0, 0, 0)" then "transparent" else text]
      if shorter name (line σ 40 v) != shorter name value then out := out ++ [s!"{name}: {value}"]
  return out

/-- The answer for a declaration, `margin: 1px`: what one of the browsers shows, where our values are the same, and otherwise the longhands that are different from the first of them. -/
def expanded (question : String) (shown : List (Option String)) : String :=
  let (property, css) := match question.splitOn ": " with | name :: rest => (name, ": ".intercalate rest) | [] => ("", "")
  match valuesOf property css with
  | .error why => why
  | .ok none => ""
  | .ok (some ours) =>
    let given := shown.filterMap id |>.filter (· != "")
    let all := given.map fun theirs => (theirs, differing ours theirs)
    match all.find? fun | (_, .ok []) => true | _ => false with
    | some (theirs, _) => theirs
    | none => match all with
      | (_, .ok different) :: _ => "; ".intercalate different
      | (_, .error why) :: _ => why
      | [] => "; ".intercalate (ours.map fun (name, _, text) => s!"{name}: {text}")

end Web.CssShorthands
