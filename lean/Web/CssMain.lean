import Protocol.Batch
import Web.CssCascadeRun
import Web.CssDeclarationsRun
import Web.CssShorthandsRun

/-!
# `lean-web-css`

Answers the suite `css` (`crates/css-tests/`), a line of JSON for a line of JSON (spec 004 FR18). A request is `{"page", "question"}`: a page of `tests/profiles/css/`, and one of the questions that it asks a
browser, as its words are in the browsers' answers, behind the name of its group where these have groups, with ` ¦ ` between them. The answer is `{"gives"}`, what our steps give, `{"stopped"}` with the
reason, or `{"unsupported"}` where no step of ours is written for it. Where the values are compared and not their text, `shown` has what the browsers show.
-/

open Protocol (Json)

/-- What our steps give for a question of a page; none when the page isn't one of those that are asked here. -/
def given (page question : String) (shown : List (Option String)) : Option (Except String String) :=
  let parts := question.splitOn " ¦ "
  if page == "cascade" then some (.ok (Web.CssCascade.computed (parts.map fun part => part.trimAscii.toString)))
  else if page == "values" then some (Web.CssValues.answer parts)
  else if page == "declarations" then some (.ok (Web.CssDeclarations.shown parts))
  else if page == "shorthands" then some (if Web.CssValues.hasOneOf question ["sibling-index()"] then .error "the functions of CSS Values 5" else .ok (Web.CssShorthands.expanded question shown))
  else none

def answer (request : Json) : Except String (IO Json) := do
  request.only ["page", "question", "shown"]
  let page ← request.get "page" Json.str?
  let question ← request.get "question" Json.str?
  let shown : List (Option String) := match request.field? "shown" with
    | some (.arr all) => all.map fun one => match one with | .str text => some text | _ => none
    | _ => []
  let some said := given page question shown | throw s!"no page `{page}` is asked here"
  return pure (.obj [match said with
    | .error what => ("unsupported", .str what)
    | .ok said => if said.startsWith "stops: " || said == "goes on" then ("stopped", .str said) else ("gives", .str said)])

def main : IO UInt32 := Protocol.serve answer
