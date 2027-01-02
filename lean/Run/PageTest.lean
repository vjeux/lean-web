import Run.Page

/-!
# The steps by which a page is opened and shown

What the texts do in a page is asked of `lean-web-page` by the suite `pages`, beside three browsers. Here are only the steps of our own around them.
-/

namespace Run.PageTest

open Ecma Ecma.Notation

/-- Whether a step is one with the realm of a page: what its algorithm is given as `context` is pushed, before anything else is done. -/
def entersTheRealm (a : Alg) : Bool := match a.body with
  | .steps (.act _ .pushContext [.var given] :: _) => Nat.beq given n%"context"
  | _ => false

/-- Whether the algorithm leaves the realm again just before it returns. -/
def leavesTheRealm (a : Alg) : Bool := match a.body with
  | .steps steps => match steps.reverse with
    | .return_ .. :: .act _ .removeContext [.var given] :: _ => Nat.beq given n%"context"
    | _ => false
  | _ => false

/-- spec 020 FR4 (HTML §4.12.3): what we run by ourselves with the texts' steps runs in the realm of the page: they make objects, as the contents of a `template` that nobody has asked for before, and an object without a realm of its own gets that
of the running execution context. So each operation that gets the context of a page enters it first and leaves it last. -/
theorem our_steps_run_in_the_realm_of_the_page :
    (Page.besideTheTexts.filter fun a => a.params.any fun p => Nat.beq p.name n%"context").map (fun a => (a.id, entersTheRealm a, leavesTheRealm a)) =
      [(n%"Page.Open", true, true), (n%"Page.TheTree", true, true), (n%"Page.ReadTheStyleSheets", true, true)] := by decide +kernel

end Run.PageTest
