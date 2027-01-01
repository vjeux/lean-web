import Web.CssCascadeRun

/-!
# The cascade of CSS Cascade 5 and 6, run

One case for each thing that decides, with the sentence of the text that says so. The 395 cases that three browsers answered are the suite `css` (`crates/css-tests/`, `cascade/…`), which the compiled program
`lean-web-css` answers.
-/

namespace Web.CssCascade

/-- A property, the style sheet of the document, the one of the element's shadow tree, its `style` attribute, the value of an animation; and the computed value. -/
def cases : List (List String × String) := [
  -- “The declaration with the highest specificity wins.” (6, §2.1)
  (["padding-left", "#x { padding-left: 1px } .x { padding-left: 2px }", "", "", ""], "1px"),
  -- “for normal rules the declaration whose cascade layer is latest in the layer order wins, and for important rules the declaration whose cascade layer is earliest wins” (6, §2.1)
  (["padding-left", "@layer a { .x { padding-left: 1px ! important } } @layer b { #x { padding-left: 2px ! important } }", "", "", ""], "1px"),
  -- “for normal rules the declaration from the outer context wins, and for important rules the declaration from the inner context wins” (6, §2.1)
  (["padding-left", ".x { padding-left: 1px ! important }", ":host { padding-left: 2px ! important }", "", ""], "2px"),
  -- “Important declarations from all origins take precedence over animations.” (5, §6.3)
  (["list-style-type", "", "", "list-style-type: circle ! important", "decimal"], "circle"),
  -- “the cascaded value is rolled back to the layer below, so that the specified value is calculated as if no rules were specified in the current cascade layer” (5, §7.3.5)
  (["padding-left", "@layer a { .x { padding-left: 1px } } #x { padding-left: 2px } #x { padding-left: revert-layer }", "", "", ""], "1px"),
  -- “For the root element, which has no parent element, the inherited value is the initial value of the property.” (5, §7.2), and “unset” for an inherited property (§7.3.3): here the parent has a square
  (["list-style-type", ".x { list-style-type: unset }", "", "", ""], "square")]

/-- spec 022 FR5: origins, contexts, layers, importance, attached styles and specificity decide which declaration wins, and `revert-layer` takes away what its layer says. -/
def nothing_is_wrong : Bool := cases.all fun (question, expected) => computed question == expected

#guard nothing_is_wrong

/-- spec 022 FR5: “The computed value is the result of resolving the specified value” (5, §4.4), so the element has another one when its `style` attribute has changed, and nothing of the first question is left. -/
def a_change_is_seen : Bool := computed ["list-style-type", "list-style-type: circle", "list-style-type: square"] n%"ComputedAgain" == "[\"circle\", \"square\"]"

#guard a_change_is_seen

end Web.CssCascade
