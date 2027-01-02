import Web.CssValuesRun
import Web.Gen.CssCascade5.R20220113.Program
import Web.Gen.CssCascade6.R20240906.Program
import Web.Gen.Compat.R202612.Program
import Web.Gen.CssVariables1.R20220616.Program
import Web.Gen.AnimationTriggers1.R20261020.Program
import Web.Gen.CssAlign3.R20261008.Program
import Web.Gen.CssAnimations1.R20230302.Program
import Web.Gen.CssBackgrounds4.R20251125.Program
import Web.Gen.CssBorders.R20251216.Program
import Web.Gen.CssBreak4.R20181218.Program
import Web.Gen.CssConditional3.R20240815.Program
import Web.Gen.CssFlexbox1.R20251014.Program
import Web.Gen.CssFonts4.R20261203.Program
import Web.Gen.CssGaps1.R20260624.Program
import Web.Gen.CssGrid2.R20250326.Program
import Web.Gen.CssInline3.R20241218.Program
import Web.Gen.CssLists3.R20201117.Program
import Web.Gen.CssMasking.R20210805.Program
import Web.Gen.CssOverflow4.R20230321.Program
import Web.Gen.CssText4.R20260814.Program
import Web.Gen.CssTransitions1.R20260108.Program
import Web.Gen.ScrollAnimations1.R20230606.Program

/-!
# Running the cascade of CSS Cascade 5 and 6

`computed` gives the computed value of a property for one element, with the style sheets of the document and of a shadow tree that the element has, its `style` attribute and an animation. What other texts say
of these is in the algorithms here, each as short as the cases allow: selectors are `#x`, `.x`, the element's name, two of them together, and `:host` with or without one of them; and a parent has the values that the
cases begin with. `CssCascadeTest.lean` has a few cases, and the suite `css` those that browsers answered.
-/

namespace Web.CssCascade

open Ecma Machine Notation Web.InfraTest Web.CssSyntax Web.CssValues

private def v (x : Name) : Expr := .var x
private def str (s : Utf16) : Expr := .lit (.string s)
private def alg (name : Name) (params : List Name) (steps : List Step) : Alg :=
  { id := name, clause := n%"case", params := params.map fun p => { name := p }, body := .steps steps }
private def made (kind : Name) (fields : List (Name × Expr)) : Expr := .record kind (fields.map (·.1)) (fields.map (·.2))

/-- What the cases have in the place of Selectors, CSSOM and the texts of these two properties. -/
def stand : List Alg := [
  alg n%"TheStyleSheetsThatApplyAround" [n%"element"] [.return_ 1 (.field (v n%"element") n%"sheets")],
  alg n%"TheDeclarationsOfTheStyleAttributeOf" [n%"element"] [.return_ 1 (.field (v n%"element") n%"style")],
  -- The animation of a case is of the property that the case asks for.
  alg n%"TheDeclaredValuesOfAnimationsOf" [n%"element", n%"property"] [.return_ 1 (.field (v n%"element") n%"animated")],
  -- No element of a case is one of SVG, which animation elements are for.
  alg n%"TheValuesOfAnimationElementsFor" [n%"element", n%"property"] [.return_ 1 (.list [])],
  -- The selectors of a case are tokens, which have no place in an index.
  alg n%"TheRulesThatCanApplyTo" [n%"element", n%"sheet"] [.return_ 1 (.field (v n%"sheet") n%"rules")],
  -- No selector of a case has a pseudo-element.
  alg n%"NoteThePseudoElementsIn" [n%"selectors", n%"walk", n%"scope"] [.return_ 1 (.lit (.enum n%"unused"))],
  -- A case has the value of its animation, and no property that says so.
  alg n%"CanHaveAnAnimation" [n%"declarations"] [.return_ 1 (.lit (.bool true))],
  alg n%"ThePresentationalHintsOf" [n%"element"] [.return_ 1 (.list [])],
  -- No case sets a logical property beside the physical one, and none asks for a property whose computed value is another than that of its value.
  alg n%"ThePairedPropertyOf" [n%"property", n%"element"] [.return_ 1 (.lit .null)],
  alg n%"TheComputedValueByItsLine" [n%"value", n%"element", n%"property"] [.return_ 1 (.call n%"TheComputedValueOfASpecifiedValue" [v n%"value", v n%"element", v n%"property"])],
  alg n%"TheNumberOfShadowTreesAround" [n%"element"] [.return_ 1 (.lit (.math 0 1))],
  alg n%"TheSelectorsOfAStyleRuleWithin" [n%"rule", n%"around", n%"isInAScope", n%"context"] [.return_ 1 (.field (v n%"rule") n%"prelude")],
  alg n%"IsAConditionalGroupRule" [n%"rule"] [.return_ 1 (.lit (.bool false))],
  alg n%"ASelectorContext" [n%"namespaces"] [.return_ 1 (.lit .null)],
  alg n%"TheNamespacesDeclaredBy" [n%"rules"] [.return_ 1 (.list [])],
  alg n%"TheSpecificityWithWhichTheSelectorsMatch" [n%"selectors", n%"element", n%"root", n%"scope"] [.return_ 1 (.call n%"SpecificityOf" [v n%"selectors"])],
  alg n%"TheElementToInheritFrom" [n%"element"] [.return_ 1 (.lit .null)],
  alg n%"TheInheritedValueOf" [n%"element", n%"name"] [
    .if_ 1 (.is (v n%"name") (str u%"padding-left")) [.return_ 0x0100 (made n%"dimension" [(n%"value", .lit (.math 77 1)), (n%"unit", str u%"px")])] [], .return_ 2 (.lit (.enum n%"square"))],
  -- The specificity of a selector with its tokens: `#x` has an id, `.x`, `:host` and what stands in its parentheses a class, and a name alone a type.
  alg n%"SpecificityOf" [n%"tokens"] [
    .let_ 1 n%"ids" (.lit (.math 0 1)), .let_ 2 n%"classes" (.lit (.math 0 1)), .let_ 3 n%"types" (.lit (.math 0 1)), .let_ 4 n%"behind" (.lit (.bool false)),
    .forEach 5 n%"one" (v n%"tokens") [
      .let_ 0x0501 n%"type" (.field (v n%"one") n%"type"),
      .if_ 0x0502 (.is (v n%"type") (str u%"hash-token")) [.set 0x050201 (v n%"ids") (.prim .add [v n%"ids", .lit (.math 1 1)])] [],
      .if_ 0x0503 (.is (v n%"type") (str u%"ident-token")) [.if_ 0x050301 (.is (v n%"behind") (.lit (.bool true)))
        [.set 0x05030101 (v n%"classes") (.prim .add [v n%"classes", .lit (.math 1 1)])] [.set 0x05030102 (v n%"types") (.prim .add [v n%"types", .lit (.math 1 1)])]] [],
      .if_ 0x0504 (.is (v n%"type") (str u%"CSS function")) [.set 0x050401 (v n%"classes") (.prim .add [v n%"classes", .lit (.math 1 1)]),
        .let_ 0x050402 n%"inner" (.call n%"SpecificityOf" [.field (v n%"one") n%"value"]), .set 0x050403 (v n%"ids") (.prim .add [v n%"ids", .call n%"ItemAt" [v n%"inner", .lit (.math 0 1)]]),
        .set 0x050404 (v n%"classes") (.prim .add [v n%"classes", .call n%"ItemAt" [v n%"inner", .lit (.math 1 1)]])] [],
      .if_ 0x0505 (.or [.is (v n%"type") (str u%"delim-token"), .is (v n%"type") (str u%"colon-token")]) [.set 0x050501 (v n%"behind") (.lit (.bool true))] [.set 0x050502 (v n%"behind") (.lit (.bool false))]],
    .return_ 6 (.list [v n%"ids", v n%"classes", v n%"types"])],
  alg n%"DeclarationsOfARule" [n%"rules"] [.if_ 1 (.is (.call n%"SizeOf" [v n%"rules"]) (.lit (.math 0 1))) [.return_ 0x0100 (.list [])] [], .return_ 2 (.call n%"ItemAt" [v n%"rules", .lit (.math 0 1)])],
  -- `sheets` has a List for each: the text, whether it is that of the shadow tree, and the origin.
  alg n%"Appending" [n%"item", n%"items"] [.act 1 .append [v n%"item", v n%"items"], .return_ 2 (v n%"items")],
  alg n%"Computed" [n%"property", n%"outer", n%"inner", n%"style", n%"animated"] [
    .let_ 1 n%"sheets" (.list []),
    .perform 3 (.call n%"Appending" [.call n%"ACascadingStyleSheet" [.field (.call n%"ParseAStylesheet" [v n%"outer"]) n%"rules", .lit (.enum n%"author"), .lit (.math 0 1), .lit .null, .lit .null], v n%"sheets"]),
    .perform 4 (.call n%"Appending" [.call n%"ACascadingStyleSheet" [.field (.call n%"ParseAStylesheet" [v n%"inner"]) n%"rules", .lit (.enum n%"author"), .lit (.math 1 1), .lit (.bool true), .lit .null], v n%"sheets"]),
    .let_ 5 n%"animations" (.list []),
    .if_ 6 (.not (.is (v n%"animated") (str u%""))) [
      .let_ 0x0601 n%"value" (.call n%"TheValueOfADeclaration" [v n%"property", .call n%"ParseAListOfComponentValues" [v n%"animated"]]),
      .perform 0x0602 (.call n%"Appending" [made n%"declared value" [(n%"property", v n%"property"), (n%"value", v n%"value"), (n%"origin", .lit (.enum n%"animation")), (n%"important", .lit (.bool false)),
        (n%"context", .lit (.math 0 1)), (n%"attached", .lit (.bool false)), (n%"layer", .lit (.math 0 1)), (n%"specificity", .list [.lit (.math 0 1), .lit (.math 0 1), .lit (.math 0 1)]), (n%"hops", .lit .null), (n%"order", .lit (.math 0 1)),
        (n%"style sheet", .lit .null)], v n%"animations"])] [],
    .let_ 7 n%"element" (made n%"case" [(n%"sheets", v n%"sheets"), (n%"style", .call n%"DeclarationsOfARule" [.call n%"ParseABlocksContents" [v n%"style"]]), (n%"animated", v n%"animations")]),
    .return_ 8 (.call n%"TheSpecifiedValueFor" [v n%"element", v n%"property"])],
  -- The computed value of an element, and the one that it has when its `style` attribute is another one.
  alg n%"ComputedAgain" [n%"property", n%"first", n%"second"] [
    .let_ 1 n%"element" (made n%"case" [(n%"sheets", .list []), (n%"style", .call n%"DeclarationsOfARule" [.call n%"ParseABlocksContents" [v n%"first"]]), (n%"animated", .list []), (n%"computed style", .lit .null), (n%"known", .lit .null), (n%"element with its style", .lit .null)]),
    .let_ 2 n%"before" (.call n%"TheComputedValueOf" [v n%"element", v n%"property"]),
    .set 3 (.field (v n%"element") n%"style") (.call n%"DeclarationsOfARule" [.call n%"ParseABlocksContents" [v n%"second"]]),
    .return_ 4 (.list [v n%"before", .call n%"TheComputedValueOf" [v n%"element", v n%"property"]])]]

/-- The texts that say what the longhands of their shorthands have. -/
def ofShorthands : List Notation.Program := [Web.Gen.AnimationTriggers1.R20261020.program, Web.Gen.CssAlign3.R20261008.program, Web.Gen.CssAnimations1.R20230302.program, Web.Gen.CssBackgrounds4.R20251125.program, Web.Gen.CssBorders.R20251216.program, Web.Gen.CssBreak4.R20181218.program, Web.Gen.CssFlexbox1.R20251014.program, Web.Gen.CssFonts4.R20261203.program, Web.Gen.CssGaps1.R20260624.program, Web.Gen.CssGrid2.R20250326.program, Web.Gen.CssInline3.R20241218.program, Web.Gen.CssLists3.R20201117.program, Web.Gen.CssMasking.R20210805.program, Web.Gen.CssOverflow4.R20230321.program, Web.Gen.CssText4.R20260814.program, Web.Gen.CssTransitions1.R20260108.program, Web.Gen.ScrollAnimations1.R20230606.program]

/-- The text with those below it, more texts, and algorithms in the place of others or beside them. All else is that of `base`, which has to be the language where a step parses something. -/
def programOf (more : List Notation.Program) (stand : List Alg) (base : Notation.Program := Web.Gen.CssCascade5.R20220113.program) (parser : ParserOps := { parse := fun _ _ _ _ => .error .limit }) : Machine.Program :=
  let isStand (id : Name) : Bool := stand.any fun a => Nat.beq a.id id
  let language := [Ecma.Gen.Es2026.«StringToCodePoints», Ecma.Gen.Es2026.«CodePointsToString», Ecma.Gen.Es2026.«CodePointAt», Ecma.Gen.Es2026.«UTF16EncodeCodePoint», Ecma.Gen.Es2026.«UTF16SurrogatePairToCodePoint»]
  let text := Web.Gen.CssCascade5.R20220113.program
  let others := [Web.Gen.Svg2.R20261006.program, Web.Gen.Webidl.R202609.program, Web.Gen.CssCascade6.R20240906.program, Web.Gen.CssConditional3.R20240815.program, Web.Gen.CssVariables1.R20220616.program, Web.Gen.Infra.R202607.program, Web.Gen.Encoding.R202612.program, Web.Gen.Url.R202608.program, Web.Gen.CssSyntax3.R20261001.program, Web.Gen.CssValues4.R20240312.program, Web.Gen.CssColor.R20261217.program] ++ ofShorthands ++ more
  let real := Web.RealsRun.ofTheHost.map fun a => (a.id, a)
  let isReal (a : Name × Alg) : Bool := real.any fun one => Nat.beq one.1 a.1
  let below := others.flatMap fun p => p.algs.toList.filter (!isReal ·)
  let tables := .ofEntries ((text :: others ++ [Web.Gen.Compat.R202612.program]).flatMap (·.tables.toList))
  let algs := language.map (fun a => (a.id, a)) ++ below ++ real ++ text.algs.toList.filter (fun a => !isStand a.1) ++ stand.map (fun a => (a.id, a))
  lower { base with tables := tables, algs := .ofEntries algs } parser

def programWith (stand : List Alg) : Machine.Program := programOf [] stand

def program : Machine.Program := programWith stand

/-- The value of a property for the element of a case, as a browser writes it, or what another algorithm of this page gives. -/
def computed (args : List String) (alg : Name := n%"Computed") : String :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll (args.map fun a => .s (.ofString a)) σ with
    | (vs, σ) => match activate program alg vs σ with
      | .error why => s!"stops: {repr why}"
      | .ok (frame, σ) => match Machine.run 100000000 program (Web.environment M Web.RealsRun.answered).toOps ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done v c _ => match show_ c.store 40 v with
          | .e name => Name.toString name
          -- The name of a counter style is a `<custom-ident>`, and so a String.
          | .s u => Web.CssSyntax.text (V.s u)
          | .r _ fs => match field fs n%"value", field fs n%"unit" with | .n i, .s u => s!"{i}{Web.CssSyntax.text (V.s u)}" | _, _ => "?"
          | given => Web.CssSyntax.shown given
        | .stop (.stuck name place why) _ _ => s!"stops: in {Name.toString name} at {place}: {Name.toString why}"
        | .stop (.unsupported name) _ _ => s!"stops: nothing defines {Name.toString name}"
        | .stop why _ _ => s!"stops: {repr why}"
        | _ => "goes on"

end Web.CssCascade
