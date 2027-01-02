import Web.CssDeclarationsRun

/-!
# Declarations as text, run

The 1,480 declarations that three browsers wrote are the suite `css` (`crates/css-tests/`, `declarations/…`), which the compiled `lean-web-css` answers. It takes what one of the three shows. So here are those about which they
differ and a sentence says who is right, each with that sentence.
-/

namespace Web.CssDeclarations

/-- What the `style` attribute gets, and what `cssText` shows: a declaration under the other one. -/
def cases : List (String × String) := [
  -- “omitting components when possible without changing the meaning” (CSS Transforms 1, 4.1), “If <ty> is not provided, ty has zero as a value.” and “If the second parameter is not provided, it takes a value equal to the first.” (9.1).
  -- A percentage is no length, and stays.
  ("transform: translate(1px, 0) scale(2, 2) translate(1px, 0%)", "transform: translate(1px) scale(2) translate(1px, 0%);"),
  -- “If only one <length-percentage> is provided, both radiuses use the provided value.”, and a percentage is another length then (CSS Shapes 1, 3.1.1)
  ("clip-path: shape(from 0 0, arc to 1px 1px of 1px 1px, arc to 1px 1px of 50% 50%)", "clip-path: shape(from 0px 0px, arc to 1px 1px of 1px, arc to 1px 1px of 50% 50%);"),
  -- “hex colors, named colors, and rgb(), rgba(), hsl(), hsla() and hwb() values with no missing components are all sRGB-interpolating colors” (CSS Color 4, 13.3), so `in srgb` has to be said where a component is missing
  ("background-image: radial-gradient(in srgb, red, rgb(none 0 0))", "background-image: radial-gradient(in srgb, red, color(srgb none 0 0));"),
  -- “Values outside these ranges are not invalid, but are clamped to the ranges defined here at parsed-value time.” (CSS Color 4, 5.1), and “the alpha is 1, it is omitted from the serialization” (16.1)
  ("color: rgba(calc(sign(1em - 1px) * 10), 300, 2, 1)", "color: rgb(calc(10 * sign(1em - 1px)) 255 2);"),
  -- “for each layer the shorthand first sets the corresponding value of each of background-image, …” (CSS Backgrounds 4, 2.12): each list has an item for each layer, or the shorthand doesn't say it
  ("transition: a 1s, b 2s; transition-delay: 0s",
    "transition-property: a, b; transition-duration: 1s, 2s; transition-timing-function: ease, ease; transition-behavior: normal, normal; transition-delay: 0s;")]

/-- spec 022 FR1, FR5: what a value has anyway is left out, and a shorthand isn't written where its syntax can't say what its longhands have. -/
def nothing_is_wrong : Bool := shown ["cssText", "; ".intercalate (cases.map (·.1))] == " ".intercalate (cases.map (·.2))

#guard nothing_is_wrong

end Web.CssDeclarations
