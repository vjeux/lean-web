import Protocol.Batch
import Web.CssCascadeRun

/-!
# `lean-web-css`

Answers the suite `css` (`crates/css-tests/`), a line of JSON for a line of JSON (spec 004 FR18). A request is `{"page", "question"}`: a page of `tests/profiles/css/`, and one of the questions that it asks a
browser, as its words are in the browsers' answers. The answer is `{"gives"}`, what our steps give, or `{"stopped"}` with the reason.
-/

open Protocol (Json)

/-- What our steps give for a question of a page; none when the page isn't one of those that are asked here. -/
def given (page question : String) : Option String :=
  if page == "cascade" then
    some (Web.CssCascade.computed ((question.splitOn " ¦ ").map fun part => part.trimAscii.toString))
  else none

def answer (request : Json) : Except String (IO Json) := do
  request.only ["page", "question"]
  let page ← request.get "page" Json.str?
  let question ← request.get "question" Json.str?
  let some said := given page question | throw s!"no page `{page}` is asked here"
  return pure (.obj [(if said.startsWith "stops: " || said == "goes on" then ("stopped", .str said) else ("gives", .str said))])

def main : IO UInt32 := Protocol.serve answer
