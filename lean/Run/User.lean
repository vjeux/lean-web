import Run.Interfaces

/-!
# Somebody before a page

`act(["down", "a"], ["up", "a"])` is what a user does, for a program that says it: a key goes down by its name, a key that is down repeats (`repeat`), it goes up, an input method shows a text (`compose`), and the user accepts one
(`commit`). The promise that it gives is fulfilled when the page has dealt with all of it. `crates/browsers` has the same function for a browser, where the browser itself does these things.

What a user does is no function of the page but a choice of the run (spec 014, Annex D). So the function only notes what there is to do, and whoever takes the turns of the event loop has it done: one thing after the other, each
when nothing can happen in the page any more before some time has passed.
-/

namespace Run.User

open Ecma Ecma.Notation
open Host.Test (var unused realm operation atomic agentRecord)
open Run.Interfaces

/-- Who waits for what the user does, in the order in which they asked: Records with a promise and its global object. -/
def waiting : Name := n%"who waits for the user"

/-- `act(…)`: each argument is a list of an act and what it is about. -/
def act : Alg := { Host.Test.function n%"User.act" [n%"acts"] [
    .forEach 1 n%"one" (var n%"acts") [
      .let_ 0x0101 n%"act" (.returnIfAbrupt (.call n%"ToString" [.returnIfAbrupt (.call n%"Get" [var n%"one", text u%"0"])])),
      .let_ 0x0102 n%"what" (.returnIfAbrupt (.call n%"ToString" [.returnIfAbrupt (.call n%"Get" [var n%"one", text u%"1"])])),
      .perform 0x0103 (.call n%"HostTheUserWill" [var n%"act", var n%"what"])],
    .let_ 2 n%"promise" (.returnIfAbrupt (.call n%"ANewPromise" [realm])),
    .if_ 3 (.hasField agentRecord waiting) [] [.set 0x0301 (.field agentRecord waiting) (.list [])],
    .act 4 .append [.record n%"Record" [n%"promise", n%"global"] [var n%"promise", .field realm n%"GlobalObject"], .field agentRecord waiting],
    .perform 5 (.call n%"HostTheUserIsDone" []),
    .return_ 6 (.field (var n%"promise") n%"Promise")] with params := [{ name := n%"acts", mode := .rest }] }

/-- The page has dealt with what the first of them asked for, who hears of it in a task. -/
def tell : Alg := operation n%"User.Tell" [] [
  .let_ 1 n%"one" (.index (.field agentRecord waiting) (.lit (.math 0 1))),
  .act 2 .removeFirst [.field agentRecord waiting],
  .let_ 3 n%"promise" (.field (var n%"one") n%"promise"),
  .perform 4 (.call n%"QueueAGlobalTask" [.lit (.enum n%"networking task source"), .field (var n%"one") n%"global",
    .closure false [] [n%"promise"] [.perform 1 (.call n%"Resolve" [var n%"promise", .lit .undefined]), .return_ 2 unused]]),
  .return_ 5 unused]

/-- What a shell with a user has besides. -/
def algorithms : List Alg := [act, tell, atomic n%"HostTheUserWill" [n%"act", n%"what"], atomic n%"HostTheUserIsDone" []]

/-- Whether nothing can happen in a page before some time has passed. -/
def onlyWaits (s : Web.State M) : Bool := s.offers.all fun | .now _ => true | _ => false

/-- What comes next where somebody sits before the page: an act of theirs, which is among the page's choices then, or somebody hears that there is none any more. -/
inductive Turn where
  | does (state : State)
  | tells (state : State)

/-- The user's turn, where it is theirs. -/
def turn? (s : State) : Option Turn := match onlyWaits s.page, s.acts with
  | true, some event :: acts => some (.does { s with acts, page := { s.page with events := [(event, 1)] } })
  | true, none :: acts => some (.tells { s with acts })
  | _, _ => none

/-- The choice of a run whose user does something: that goes first. -/
def chosen (s : Web.State M) : Option Host.Choice := s.offers.find? fun | .userEvent _ => true | _ => false

end Run.User
