import Protocol.Batch
import Web.CssCascadeRun

/-!
# `lean-web-css`

Answers the suite `css` (`crates/css-tests/`), a line of JSON for a line of JSON (spec 004 FR18). A request is `{"page", "question"}`: a page of `tests/profiles/css/`, and one of the questions that it asks a
browser, as its words are in the browsers' answers, behind the name of its group where these have groups, with ` ¦ ` between them. The answer is `{"gives"}`, what our steps give, `{"stopped"}` with the
reason, or `{"unsupported"}` where no step of ours is written for it.
-/

open Protocol (Json)

/-- What our steps give for a question of a page; none when the page isn't one of those that are asked here. -/
def given (page question : String) : Option (Except String String) :=
  let parts := question.splitOn " ¦ "
  if page == "cascade" then some (.ok (Web.CssCascade.computed (parts.map fun part => part.trimAscii.toString)))
  else if page == "values" then some (Web.CssValues.answer parts)
  else none

def answer (request : Json) : Except String (IO Json) := do
  request.only ["page", "question"]
  let page ← request.get "page" Json.str?
  let question ← request.get "question" Json.str?
  let some said := given page question | throw s!"no page `{page}` is asked here"
  return pure (.obj [match said with
    | .error what => ("unsupported", .str what)
    | .ok said => if said.startsWith "stops: " || said == "goes on" then ("stopped", .str said) else ("gives", .str said)])

def main : IO UInt32 := Protocol.serve answer
