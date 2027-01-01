import Ecma.Gen.Es2026.Program
import EcmaParse.Es2026.Parser
import Web.Gen.Selectors4.R20260122.Program
import Web.CssCascadeRun
import Web.Idl.Bindings
import Web.Gen.Cssom1.R20210826.Program
import Web.Gen.CssShapes.R20250612.Program
import Web.Gen.CssTransforms.R20190214.Program
import Web.Gen.CssTransforms2.R20211109.Program
import Web.Gen.CssImages.R20231218.Program
import Web.Gen.CssImages4.R20250930.Program
import Web.Gen.CssEasing2.R20240829.Program
import Web.Gen.CssTextDecor4.R20220504.Program
import Web.Gen.CssScrollSnap1.R20210311.Program
import Web.Gen.Motion1.R20241105.Program
import Web.Gen.CssDisplay4.R20261203.Program
import Web.Gen.CssCounterStyles3.R20210727.Program
import Web.Gen.CssOverflow3.R20251007.Program
import Web.Gen.CssStyleAttr.R20131107.Program
import Web.Gen.FilterEffects.R20181218.Program

/-!
# Declarations as text

`shown` declares something in the `style` of an element that has nothing else, by the steps of `setProperty()` or of the setter of `cssText` (CSSOM 1, 6.6.1), and gives what `cssText` shows then. The steps are CSSOM's
own, with those of each text that says what can be left out of its values. The block is a Record with the fields that the objects have, since no step here asks for more of them.
-/

namespace Web.CssDeclarations

open Ecma Machine Notation Web.InfraTest Web.CssSyntax Web.CssValues

private def var (x : Name) : Expr := .var x
private def alg (name : Name) (params : List Name) (steps : List Step) : Alg :=
  { id := name, clause := n%"case", params := params.map fun p => { name := p }, body := .steps steps }

/-- A block that no element has. -/
def block : Expr := .record n%"CSSStyleDeclaration" [n%"computed flag", n%"declarations", n%"parent CSS rule", n%"owner node", n%"updating flag"] [.lit (.bool false), .list [], .lit .null, .lit .null, .lit (.bool false)]

/-- What a page does for each question. -/
def asked : List Alg := [
  alg n%"AfterSetProperty" [n%"name", n%"value"] [
    .let_ 1 n%"block" block,
    .perform 2 (.call n%"SetPropertyOfABlock" [var n%"block", var n%"name", var n%"value", .lit (.string u%"")]),
    .return_ 3 (.call n%"SerializeACSSDeclarationBlock" [var n%"block"])],
  alg n%"AfterCssText" [n%"text"] [
    .let_ 1 n%"block" block,
    .perform 2 (.call n%"set CSSStyleDeclaration.cssText" [var n%"block", var n%"text"]),
    .return_ 3 (.call n%"SerializeACSSDeclarationBlock" [var n%"block"])]]

/-- The texts beside those of the cascade: CSSOM, and those whose values it writes. -/
def texts : List Notation.Program := [
  Web.Gen.Cssom1.R20210826.program,
  Web.Gen.CssShapes.R20250612.program,
  Web.Gen.CssTransforms.R20190214.program,
  Web.Gen.CssTransforms2.R20211109.program,
  Web.Gen.CssImages.R20231218.program,
  Web.Gen.CssImages4.R20250930.program,
  Web.Gen.CssEasing2.R20240829.program,
  Web.Gen.CssTextDecor4.R20220504.program,
  Web.Gen.CssScrollSnap1.R20210311.program,
  Web.Gen.Motion1.R20241105.program,
  Web.Gen.CssDisplay4.R20261203.program,
  Web.Gen.CssCounterStyles3.R20210727.program,
  Web.Gen.CssOverflow3.R20251007.program,
  Web.Gen.CssStyleAttr.R20131107.program,
  Web.Gen.FilterEffects.R20181218.program]

/-- These with the language, which reads and writes their numbers (`StringToNumber`, `Number::toString`), with the operation of Selectors 4 that CSS Variables 1 asks for, and with algorithms that ask them something. -/
def programWith (asked : List Alg) : Machine.Program :=
  let own := Web.Gen.Selectors4.R20260122.program.algs.toList.filterMap fun (id, a) => if Nat.beq id n%"WithoutWhitespaceAtTheEnds" then some a else none
  Web.CssCascade.programOf (Ecma.Gen.Es2026.program :: texts) (Web.CssCascade.stand ++ own ++ asked) Ecma.Gen.Es2026.program EcmaParse.Es2026.edition.ops

def program : Machine.Program := programWith asked

/-- What the host answers: the functions of real numbers, and the letters of an enum. -/
def answered (alg : AlgId) (args : List (Value M)) : Option (StoreOp M) :=
  match Nat.beq alg n%"TheNameOfAnEnum", args with
  | true, [value] => some (Web.Bindings.nameOfAnEnum value)
  | _, _ => Web.RealsRun.answered alg args

/-- What `cssText` shows for a question: `setProperty` with a name and a value, or `cssText` with a text. -/
def shown (question : List String) : String :=
  let (alg, args) := match question with
    | "setProperty" :: given => (n%"AfterSetProperty", given)
    | _ :: given => (n%"AfterCssText", given)
    | [] => (n%"AfterCssText", [])
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll (args.map fun a => .s (.ofString a)) σ with
    | (vs, σ) => match activate program alg vs σ with
      | .error why => s!"stops: {repr why}"
      | .ok (frame, σ) => match Machine.run 100000000 program (Web.environment M answered).toOps ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done (.str s) _ _ => String.ofList ((M.strUnits s).map Char.ofNat)
        | .done _ _ _ => "stops: it gives no text"
        | .stop (.unsupported name) _ _ => s!"stops: nothing defines {Name.toString name}"
        | .stop (.stuck name place why) _ _ => s!"stops: in {Name.toString name} at {place}: {Name.toString why}"
        | .stop why _ _ => s!"stops: {repr why}"
        | _ => "goes on"

end Web.CssDeclarations
