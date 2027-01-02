import Images.Bmp.Browser.Page
import Protocol.Json
import Run.Interfaces
import Run.OperationsCss
import Run.OperationsText
import Std.Data.HashMap
import Web.RealsRun

/-!
# Which operations of a text run, and where one stops

The steps of a text can be right word by word and still stop when they run: a value of another kind, a slot that nobody made, a name that is wrong. So every operation gets a question. The questions are scripts
(`tests/operations/`): each case is a function whose answer is compared with the browsers', and the run notes every algorithm that was entered. What no script reaches is asked for by its name, `ask("Name", …)`.

A document is here what the steps of SVG ask of one: DOM's own steps make it with its elements and attributes, and its attribute change steps tell SVG's what changed. The cascade and the grammars of CSS are not
written yet, so this file and `OperationsCss.lean` stand in for them. An operation that a text has is never replaced, but for the functions of real numbers, which the machine does not compare yet
(`Web.RealsRun`).
-/

namespace Run.Operations

open Ecma Ecma.Notation
open Ecma.Machine (activate createAgent)
open Host.Test (var undef unused running realm operation atomic)
open Run.Interfaces (M shown whereItWas textOf)

/-! ## The stand-ins' steps -/

abbrev str (s : Utf16) : Expr := .lit (.string s)
abbrev null : Expr := .lit .null
abbrev yes : Expr := .lit (.bool true)
abbrev no : Expr := .lit (.bool false)
abbrev at_ (x f : Name) : Expr := .field (var x) f

/-- What DOM declares, as far as the interfaces of the texts here go back to it. -/
def ownIDL : String := "
[Exposed=Window] interface Animation : EventTarget { };
[Exposed=Window] interface CSSPseudoElement : EventTarget { };
interface mixin LinkStyle { };
partial interface Element { Element? find(DOMString name); };"

/-- What HTML, CSSOM and the Selection API say that nodes have from the start, as far as the steps here read it. -/
def ownSlots : List (Name × List Member) :=
  let one (name : Name) (default : Option Lit := some .null) : Member := { name, default }
  [(n%"Element", [one n%"associated CSS style sheet"]),
   (n%"Document", [one n%"node navigable", one n%"current document readiness" (some (.string u%"complete")), one n%"default document timeline", one n%"selection"]),
   (n%"ProcessingInstruction", [one n%"associated CSS style sheet"])]

/-- An operation, or the method steps of a member, which end with a completion as those of the texts do. -/
def step (id : Name) (params : List Name) (steps : List Step) : Alg :=
  { operation id params (steps ++ [.return_ 99 unused]) (completion := (id.toString.splitOn ".").head? ∈ [some "Element", some "Document"]) with quantities := true }

/-- The tasks that wait. -/
def tasks : Expr := .field Host.Test.agentRecord n%"tasks of the shell"
def files : Expr := .field Host.Test.agentRecord n%"files of the shell"

/-- What the text renderer here asks of an element, by the names of the properties. -/
def propertiesOfAText : List Utf16 := [u%"font-size", u%"line-height", u%"letter-spacing", u%"word-spacing", u%"white-space-collapse", u%"text-wrap-mode", u%"writing-mode", u%"direction", u%"unicode-bidi", u%"text-orientation", u%"dominant-baseline",
  u%"alignment-baseline", u%"baseline-shift"]

-- A name is a number of eight bits for each letter.
set_option exponentiation.threshold 1024 in
/-- The steps of the stand-ins. -/
def ownSteps : List Alg := [
  /- `svg(markup)`: the root element of a new document with these elements. -/
  Host.Test.function n%"Operations.svg" [n%"markup"] [
    .let_ 1 n%"document" (.call n%"CreateADocument" [.call n%"TheInterface" [str u%"Document"], realm]),
    .set 2 (at_ n%"document" n%"content type") (str u%"image/svg+xml"),
    .let_ 3 n%"url" (.call n%"URLParser" [str u%"https://example.org/page.svg"]),
    .set 4 (at_ n%"document" n%"URL") (var n%"url"),
    .set 5 (at_ n%"document" n%"origin") (.call n%"OriginOfURL" [var n%"url"]),
    .perform 12 (.call n%"Operations.Remember" [var n%"document"]),
    .let_ 6 n%"tree" (.call n%"Operations.TheTreeOf" [var n%"markup"]),
    .let_ 7 n%"root" (.call n%"Operations.Built" [var n%"tree", null, var n%"document"]),
    .perform 8 (.call n%"Insert" [var n%"root", var n%"document", null]),
    .perform 9 (.call n%"WhenADocumentHasLoaded" [var n%"document"]),
    .return_ 10 (var n%"root")],
  /- `wait()`: what happens while a page waits: a frame, which brings the animations of each document up to date, and the tasks that are queued, one after the other. -/
  Host.Test.function n%"Operations.wait" [] [
    .perform 5 (.call n%"Operations.LetTheFilesArrive" []),
    .forEach 1 n%"document" (.call n%"Operations.TheDocuments" []) [
      .forEach 0x0101 n%"timeline" (at_ n%"document" n%"animation timelines") [.perform 0x010101 (.call n%"SampleTheTimeline" [var n%"timeline"])]],
    .perform 2 (.call n%"PerformAMicrotaskCheckpoint" []),
    .if_ 3 (.hasField Host.Test.agentRecord n%"tasks of the shell") [
      .while_ 0x0301 (.not (.pred .isEmpty [tasks])) [
        .let_ 0x030101 n%"steps" (.prim .first [tasks]),
        .act 0x030102 .removeFirst [tasks],
        .perform 0x030103 (.apply (var n%"steps") []),
        .perform 0x030104 (.call n%"PerformAMicrotaskCheckpoint" [])]] [],
    .return_ 4 (.lit .undefined)],
  /- There is no network here: what an element refers to in another file is asked for, and never arrives. A `data:` URL has its file in it, which comes when the page waits: the response has what
  Fetch's §4.4 gives it, and no stream, for all who ask here want its bytes. -/
  step n%"CreateAPotentialCORSRequest" [n%"url", n%"destination", n%"corsAttributeState"] [.return_ 1 (.record n%"request" [n%"URL", n%"destination", n%"client", n%"origin"] [var n%"url", var n%"destination", null, null])],
  step n%"ShouldRequestBeBlockedByContentSecurityPolicy" [n%"request"] [.return_ 1 (.lit (.enum n%"allowed"))],
  step n%"Operations.Fetch" [n%"request", n%"processRequestBodyChunkLength", n%"processRequestEndOfBody", n%"processEarlyHintsResponse", n%"processResponse", n%"processResponseEndOfBody", n%"processResponseConsumeBody"] [
    .if_ 1 (.is (.field (at_ n%"request" n%"URL") n%"scheme") (str u%"data")) [] [.return_ 0x0100 unused],
    .let_ 2 n%"given" (.call n%"DataURLProcessor" [at_ n%"request" n%"URL"]),
    .let_ 3 n%"response" (.call n%"ANetworkError" []),
    .let_ 4 n%"body" null,
    .if_ 5 (.is (var n%"given") (.lit (.enum n%"failure"))) [] [
      .set 0x0501 (at_ n%"response" n%"type") (str u%"basic"),
      .set 0x0502 (at_ n%"response" n%"status") (.lit (.math 200 1)),
      .set 0x0503 (at_ n%"response" n%"header list") (.list [.list [.call n%"IsomorphicEncode" [str u%"Content-Type"], .call n%"SerializeAMIMETypeToBytes" [at_ n%"given" n%"MIME type"]]]),
      .set 0x0504 (at_ n%"response" n%"URL list") (.list [at_ n%"request" n%"URL"]),
      .set 0x0505 (var n%"body") (at_ n%"given" n%"body")],
    .if_ 6 (.hasField Host.Test.agentRecord n%"files of the shell") [] [.set 0x0600 files (.list [])],
    .act 7 .append [.record n%"file" [n%"steps", n%"response", n%"body"] [var n%"processResponseConsumeBody", var n%"response", var n%"body"], files],
    .return_ 8 unused],
  /- The files that were asked for arrive, and those that they ask for. -/
  step n%"Operations.LetTheFilesArrive" [] [
    .if_ 1 (.hasField Host.Test.agentRecord n%"files of the shell") [
      .while_ 0x0101 (.not (.pred .isEmpty [files])) [
        .let_ 0x010101 n%"file" (.prim .first [files]),
        .act 0x010102 .removeFirst [files],
        .perform 0x010103 (.apply (at_ n%"file" n%"steps") [at_ n%"file" n%"response", at_ n%"file" n%"body"])]] []],
  /- What `navigator.languages` gives in the browsers that answer. -/
  step n%"Operations.TheLanguagePreferencesOfTheUser" [n%"document"] [.return_ 1 (.list [.lit (.string u%"en-US"), .lit (.string u%"en")])],
  /- HTML's tasks wait in one list, whatever their source, until the page waits (`wait()`). Behind each comes a microtask checkpoint (HTML §8.1.7.3). -/
  step n%"Operations.QueueAnElementTask" [n%"source", n%"element", n%"steps"] [
    .if_ 1 (.hasField Host.Test.agentRecord n%"tasks of the shell") [] [.set 0x0100 tasks (.list [])],
    .act 2 .append [var n%"steps", tasks]],
  /- The one that was queued last, and one that is taken back: the steps stand for their task here. -/
  step n%"Operations.TheJustQueuedTask" [] [.return_ 1 (.prim .last [tasks])],
  step n%"Operations.RemoveFromItsTaskQueue" [n%"task"] [.act 1 .remove [var n%"task", tasks]],
  step n%"NewXMLParser" [n%"document"] [.return_ 1 (.record n%"XML parser" [n%"document"] [var n%"document"])],
  step n%"ParseXML" [n%"parser", n%"text"] [
    .let_ 1 n%"tree" (.call n%"Operations.TheXMLIn" [var n%"text"]),
    .if_ 2 (.is (var n%"tree") null) [.return_ 0x0200 no] [],
    .perform 3 (.call n%"Insert" [.call n%"Operations.Built" [var n%"tree", null, at_ n%"parser" n%"document"], at_ n%"parser" n%"document", null]),
    .return_ 4 yes],
  step n%"Operations.Built" [n%"tree", n%"parent", n%"document"] [
    .if_ 1 (.hasField (var n%"tree") n%"data") [
      .let_ 0x0101 n%"text" (.call n%"CreateANode" [.call n%"TheInterface" [str u%"Text"], var n%"document"]),
      .set 0x0102 (at_ n%"text" n%"data") (at_ n%"tree" n%"data"),
      .perform 0x0103 (.call n%"AppendAChild" [var n%"text", var n%"parent"]),
      .return_ 0x0104 (var n%"text")] [],
    .let_ 4 n%"element" (.call n%"CreateAnElement" [var n%"document", at_ n%"tree" n%"local name", at_ n%"tree" n%"namespace"]),
    .forEach 10 n%"attribute" (at_ n%"tree" n%"attributes") [
      .perform 0x0A01 (.call n%"AppendAnAttribute" [.call n%"CreateAnAttribute" ([var n%"document"] ++ [n%"local name", n%"namespace", n%"namespace prefix", n%"value"].map (at_ n%"attribute")), var n%"element"])],
    .if_ 11 (.is (var n%"parent") null) [] [.perform 0x0B01 (.call n%"AppendAChild" [var n%"element", var n%"parent"])],
    .forEach 12 n%"child" (at_ n%"tree" n%"children") [.perform 0x0C01 (.call n%"Operations.Built" [var n%"child", var n%"element", var n%"document"])],
    .return_ 13 (var n%"element")],
  /- `element.find(name)`: the first element below with this local name, or `#name`, that with this ID, as a page gets it by `querySelector`. -/
  step n%"Element.find" [n%"thisObject", n%"name"] [
    .if_ 1 (.is (.prim .substring [var n%"name", .lit (.math 0 1), .lit (.math 1 1)]) (str u%"#")) [
      .return_ 0x0100 (.call n%"TheElementWithTheID" [.call n%"Root" [var n%"thisObject"], .prim .substringFrom [var n%"name", .lit (.math 1 1)]])] [],
    .forEach 2 n%"node" (.call n%"Descendants" [var n%"thisObject"]) [
      .if_ 0x0201 (.and [.is (.call n%"IsAnElement" [var n%"node"]) yes, .is (at_ n%"node" n%"local name") (var n%"name")]) [.return_ 0x020100 (var n%"node")] []],
    .return_ 3 null],
  step n%"IsSameOrigin" [n%"a", n%"b"] [.if_ 1 (.is (at_ n%"a" n%"host") (at_ n%"b" n%"host")) [.return_ 0x0100 yes] [], .return_ 2 no],
  /- A list of filter functions has colors, and a property can be one, whose steps CSS Color has; `<color>` itself is read by the one who asked. -/
  step n%"ParseSomethingAccordingToACSSGrammar" [n%"input", n%"grammar"] [
    .if_ 6 (.is (var n%"grammar") (str u%"<'transform'>")) [.return_ 0x0600 (.call n%"OfTheText.ParseSomethingAccordingToACSSGrammar" [var n%"input", var n%"grammar"])] [],
    .let_ 1 n%"value" (.call n%"Operations.Parsed" [var n%"input", var n%"grammar"]),
    .let_ 4 n%"raw" (.call n%"Operations.TheRawColorOf" [var n%"value"]),
    .if_ 5 (.is (var n%"raw") null) [] [
      .let_ 0x0501 n%"color" (.call n%"TheColorFor" [var n%"raw"]),
      .if_ 0x0502 (.is (var n%"color") (.lit (.enum n%"invalid"))) [.return_ 0x050200 (.lit (.enum n%"failure"))] [],
      .return_ 0x0503 (var n%"color")],
    .if_ 2 (.is (var n%"grammar") (str u%"<filter-value-list>")) [
      .forEach 0x0201 n%"place" (.call n%"Operations.ThePlacesOfColorsInAList" [var n%"value"]) [
        .perform 0x020101 (.call n%"Operations.PutTheColor" [var n%"place", .call n%"TheUsedColorWithoutAnElement" [.call n%"TheColorFor" [at_ n%"place" n%"raw"]]])]] [],
    .return_ 3 (var n%"value")],
  /- `picture(element, width, height)`: the bytes of a picture of the document, one color for each pixel, that of its middle. What it refers to is there by then, as in a page. -/
  Host.Test.function n%"Operations.picture" [n%"element", n%"width", n%"height"] [
    .perform 5 (.call n%"Operations.LetTheFilesArrive" []),
    -- All colors are one question to the cascade: nothing changes while they are read.
    .return_ 1 (.call n%"WhileNothingChanges" [.closure false [] [n%"element", n%"width", n%"height"] [
      .let_ 1 n%"picture" (.call n%"PaintInOrder" [.call n%"TheLayersOf" [var n%"element"], .call n%"TheTransparentBackdrop" []]),
      .let_ 2 n%"bytes" (.list []),
      .forEach 3 n%"place" (.call n%"Operations.ThePlacesOfPixels" [var n%"width", var n%"height"]) [
        .let_ 0x0301 n%"color" (.call n%"TheColorAt" [var n%"picture", var n%"place"]),
        .act 0x0302 .append [var n%"color", var n%"bytes"]],
      .return_ 4 (.call n%"Operations.TheBytesOf" [var n%"bytes"])]])],
  /- `ask(name, …)`: what an operation gives, as text. -/
  { Host.Test.function n%"Operations.ask" [] [
    .let_ 1 n%"result" (.call n%"Operations.Called" [var n%"name", var n%"given"]),
    .return_ 2 (.call n%"Operations.Shown" [var n%"result"])] with params := [{ name := n%"name" }, { name := n%"given", mode := .rest }] },
  Host.Test.function n%"Operations.shown" [n%"value"] [.return_ 1 (.call n%"Operations.Shown" [var n%"value"])],
  /- `hit(root, x, y)`: the name of the element that a pointer at this point is over, as a page is told it: that of a `use` for what is in it, `svg` where nothing takes it, and `none` where no drawing is shown. -/
  Host.Test.function n%"Operations.hit" [n%"root", n%"x", n%"y"] [
    .let_ 1 n%"found" (.call n%"TheTargetOfAPointer" [at_ n%"root" n%"node document", .call n%"Operations.APoint" [var n%"x", var n%"y"]]),
    .while_ 2 (.and [.not (.is (var n%"found") null), .not (.is (.call n%"IsInAUseElementShadowTree" [var n%"found"]) no)]) [
      .set 0x0201 (var n%"found") (.field (.call n%"Root" [var n%"found"]) n%"host")],
    .if_ 3 (.is (var n%"found") null) [.if_ 0x0300 (.is (.call n%"IsDrawn" [var n%"root"]) yes) [.return_ 0x030000 (str u%"svg")] [.return_ 0x030001 (str u%"none")]] [],
    .let_ 4 n%"id" (.call n%"AttributeWith" [var n%"found", null, str u%"id"]),
    .if_ 5 (.is (var n%"id") null) [.return_ 0x0500 (at_ n%"found" n%"local name")] [],
    .return_ 6 (at_ n%"id" n%"value")],
  /- `cascadedValue(element, name)`: the value that wins the cascade of CSS Cascade 5 and 6 for an element, in a document whose `style` elements count, and the empty string where no declaration applies. -/
  Host.Test.function n%"Operations.cascadedValue" [n%"element", n%"name"] [
    .let_ 2 n%"won" (.call n%"TheCascadedValueIn" [.call n%"TheOutputOfTheCascade" [.call n%"TheDeclaredValuesFor" [var n%"element", var n%"name"]]]),
    .if_ 3 (.is (var n%"won") (.lit (.enum n%"none"))) [.return_ 0x0300 (str u%"")] [],
    .return_ 4 (.call n%"Operations.TheTextOfAValue" [at_ n%"won" n%"value"])],
  /- `computedValue(element, name)`: the text of the computed value of a property by CSS Cascade 5 and CSS Variables 1, in such a document. -/
  Host.Test.function n%"Operations.computedValue" [n%"element", n%"name"] [
    .if_ 2 (.is (.call n%"StartsWith" [var n%"name", str u%"--"]) yes) [.return_ 0x0200 (.call n%"SerializeACustomValue" [.call n%"TheComputedValueOf" [var n%"element", var n%"name"]])] [],
    .return_ 3 (.call n%"Operations.TheTextOfAValue" [.call n%"TheComputedValueOf" [var n%"element", var n%"name"]])],
  /- “Text layout begins by passing to a CSS-based text renderer the content of the ‘text’ element … along with styling information” (SVG 2, §11.5): what the renderer here asks of an element and of each one around it, as CSS has computed it. -/
  step n%"LayOutAsIfAbsolutelyPositioned" [n%"parts", n%"inlineSize", n%"blockSize"] [
    .let_ 1 n%"styles" (.list []),
    .forEach 2 n%"part" (var n%"parts") [
      .let_ 0x0201 n%"element" (at_ n%"part" n%"element"),
      .while_ 0x0202 (.is (.call n%"IsAnElement" [var n%"element"]) yes) [
        .let_ 0x020201 n%"style" (.list []),
        .forEach 0x020202 n%"name" (.list (propertiesOfAText.map fun name => .lit (.string name))) [
          .let_ 0x02020201 n%"value" (.call n%"TheSingleValueOf" [var n%"element", var n%"name"]),
          .if_ 0x02020202 (.or [.isA (var n%"value") (.record n%"dimension"), .isA (var n%"value") (.record n%"math function")]) [.set 0x0202020200 (var n%"value") (.call n%"TheLengthInPixelsOf" [var n%"value", var n%"element"])] [],
          .act 0x02020203 .append [.list [var n%"name", var n%"value"], var n%"style"]],
        .act 0x020203 .append [.list [var n%"element", var n%"style"], var n%"styles"],
        .if_ 0x020204 (.is (at_ n%"element" n%"local name") (str u%"text")) [.set 0x02020400 (var n%"element") null] [.set 0x02020401 (var n%"element") (.call n%"TheParentInTheRenderedTreeOf" [var n%"element"])]]],
    .return_ 3 (.call n%"Operations.LaidOut" [var n%"parts", var n%"inlineSize", var n%"styles"])],
  step n%"TheOwnerNodeOf" [n%"sheet"] [.return_ 1 (var n%"sheet")],
  /- `style(element, name)`: the text of a computed value. -/
  Host.Test.function n%"Operations.style" [n%"element", n%"name"] [
    .let_ 1 n%"list" (.list []),
    .forEach 2 n%"one" (.call n%"TheLonghandsOf" [var n%"name"]) [
      .act 0x0201 .append [.call n%"ACSSDeclaration" [var n%"one", .call n%"Operations.TheResolvedValueOf" [var n%"element", var n%"one"], .lit (.bool false)], var n%"list"]],
    .if_ 3 (.pred .isEmpty [var n%"list"]) [.return_ 0x0300 (.call n%"SerializeACSSValue" [.call n%"ACSSDeclaration" [var n%"name", .call n%"Operations.TheResolvedValueOf" [var n%"element", var n%"name"], .lit (.bool false)]])] [],
    .return_ 4 (.call n%"SerializeACSSValue" [var n%"list"])],
  /- The resolved value of a property (CSSOM §9) without a layout: the computed one, with `currentcolor` as the color that it is, a `transform` as one matrix (CSS Transforms 1, §11) and an origin in pixels (§6). -/
  step n%"Operations.TheResolvedValueOf" [n%"element", n%"name"] [
    .let_ 1 n%"value" (.call n%"TheComputedValueOf" [var n%"element", var n%"name"]),
    .if_ 2 (.is (var n%"value") (.lit (.enum n%"currentcolor"))) [.return_ 0x0200 (.call n%"ResolvedColor" [.lit (.enum n%"currentcolor"), var n%"element"])] [],
    -- A paint is a List of one.
    .if_ 8 (.is (.call n%"TheSingleValueIn" [var n%"value"]) (.lit (.enum n%"currentcolor"))) [.return_ 0x0800 (.list [.call n%"ResolvedColor" [.lit (.enum n%"currentcolor"), var n%"element"]])] [],
    .if_ 7 (.is (var n%"name") (str u%"letter-spacing")) [.return_ 0x0700 (.call n%"TheResolvedLetterSpacing" [var n%"value"])] [],
    -- “If the property applies to the element … and the resolved value of the display property is not none or contents, then the resolved value is the used value.”
    .if_ 9 (.and [.or [.is (var n%"name") (str u%"width"), .is (var n%"name") (str u%"height")], .is (.call n%"IsSizedByItsProperties" [var n%"element"]) yes, .not (.is (.call n%"TheSingleValueOf" [var n%"element", str u%"display"]) (.lit (.enum n%"none")))]) [
      .return_ 0x0900 (.call n%"Operations.InPixels" [.call n%"TheUsedValueInUserUnits" [var n%"element", var n%"name"]])] [],
    .if_ 3 (.and [.is (var n%"name") (str u%"d"), .isA (var n%"value") .string]) [.return_ 0x0300 (.record n%"function value" [n%"name", n%"arguments"] [.lit (.enum n%"path"), .list [.record n%"CSS string" [n%"string"] [var n%"value"]]])] [],
    .if_ 4 (.and [.is (var n%"name") (str u%"transform"), .not (.is (var n%"value") (.lit (.enum n%"none")))]) [
      .let_ 0x0401 n%"box" (.call n%"TheReferenceBoxForTransformsOf" [var n%"element"]),
      .return_ 0x0402 (.list [.call n%"TheTransformAsOneMatrix" [var n%"value", at_ n%"box" n%"width", at_ n%"box" n%"height", var n%"element"]])] [],
    .if_ 5 (.is (.call n%"IsTheOriginOfTransforms" [var n%"name"]) yes) [
      .lets 0x0501 [n%"x", n%"y", n%"z"] (.call n%"TheOriginOfTransforms" [var n%"element", .call n%"TheReferenceBoxForTransformsOf" [var n%"element"]]),
      .return_ 0x0502 (.list [.call n%"Operations.InPixels" [var n%"x"], .call n%"Operations.InPixels" [var n%"y"]])] [],
    .return_ 6 (var n%"value")],
  step n%"Operations.InPixels" [n%"number"] [.return_ 1 (.record n%"dimension" [n%"value", n%"unit"] [var n%"number", str u%"px"])],
  step n%"TheSizeOfTheWindow" [] [.return_ 1 (.list [.lit (.math 800 1), .lit (.math 600 1)])],
  /- A box of CSS without a layout: that of an `svg` is as large as the `svg`, which has no border and no padding here, and every other one is a square of 8 pixels. -/
  step n%"TheRectangleOfABox" [n%"element", n%"box"] [
    .if_ 1 (.is (.call n%"IsAnSVGElementNamed" [var n%"element", str u%"svg"]) yes) [
      .return_ 0x0100 (.record n%"Record" [n%"x", n%"y", n%"width", n%"height"] [.lit (.math 0 1), .lit (.math 0 1), .call n%"TheUsedValueInUserUnits" [var n%"element", str u%"width"], .call n%"TheUsedValueInUserUnits" [var n%"element", str u%"height"]])] [],
    .return_ 2 (.record n%"Record" [n%"x", n%"y", n%"width", n%"height"] [.lit (.math 0 1), .lit (.math 0 1), .lit (.math 8 1), .lit (.math 8 1)])],
  /- “a media query list that matches the user's environment” (HTML §2.3.10), by Media Queries 5: whoever asks has no element at hand, and the cases have one page. -/
  step n%"DoesTheMediaQueryListMatch" [n%"string"] [.return_ 1 (.call n%"DoesAMediaQueryListMatch" [.call n%"ParseAMediaQueryList" [.call n%"ParseAListOfComponentValues" [var n%"string"]], .call n%"Operations.TheLastDocument" []])],
  /- `activate(element)`: what a click does to a link, whose event a page makes. -/
  Host.Test.function n%"Operations.activate" [n%"element"] [.perform 1 (.call n%"WhenALinkIsActivated" [var n%"element", str u%"activation"]), .return_ 2 (.lit .undefined)],
  /- `stacks(around, tag, style)`: whether an element of HTML with this style is a stacking context, in another one that has the style `around`. -/
  Host.Test.function n%"Operations.stacks" [n%"around", n%"tag", n%"style"] [
    .let_ 1 n%"document" (.call n%"CreateADocument" [.call n%"TheInterface" [str u%"Document"], realm]),
    .let_ 2 n%"root" (.call n%"CreateAnElement" [var n%"document", str u%"html", str u%"http://www.w3.org/1999/xhtml"]),
    .perform 3 (.call n%"Insert" [var n%"root", var n%"document", null]),
    .let_ 4 n%"outer" (.call n%"CreateAnElement" [var n%"document", str u%"div", str u%"http://www.w3.org/1999/xhtml"]),
    -- A `div` is a block by the style sheet of HTML, which nobody reads here.
    .perform 5 (.call n%"SetAnAttributeValue" [var n%"outer", str u%"style", .prim .stringConcat [str u%"display: block; ", var n%"around"]]),
    .perform 6 (.call n%"AppendAChild" [var n%"outer", var n%"root"]),
    .let_ 7 n%"element" (.call n%"CreateAnElement" [var n%"document", var n%"tag", str u%"http://www.w3.org/1999/xhtml"]),
    .let_ 11 n%"own" (str u%""),
    .if_ 12 (.is (var n%"tag") (str u%"div")) [.set 0x0C00 (var n%"own") (str u%"display: block; ")] [],
    .perform 8 (.call n%"SetAnAttributeValue" [var n%"element", str u%"style", .prim .stringConcat [var n%"own", var n%"style"]]),
    .perform 9 (.call n%"AppendAChild" [var n%"element", var n%"outer"]),
    .return_ 10 (.call n%"IsAnIsolatedGroup" [var n%"element"])],
  /- `focusable(element)`: whether it can have the focus. -/
  Host.Test.function n%"Operations.focusable" [n%"element"] [.return_ 1 (.call n%"IsAFocusableElement" [var n%"element"])],
  /- `languageOf(element)` and `directionOf(element)`: its language tag, and `ltr` or `rtl` (HTML §3.2.6.2, §3.2.6.4). -/
  Host.Test.function n%"Operations.languageOf" [n%"element"] [.return_ 1 (.call n%"Language" [var n%"element"])],
  Host.Test.function n%"Operations.directionOf" [n%"element"] [.return_ 1 (.call n%"Directionality" [var n%"element"])],
  /- `color(text)`: what an element answers whose `color` was set to that, or the empty string when that is no color. -/
  Host.Test.function n%"Operations.color" [n%"text"] [
    .let_ 1 n%"value" (.call n%"Operations.TheColorIn" [var n%"text"]),
    .if_ 2 (.is (var n%"value") null) [.return_ 0x0200 (str u%"")] [],
    .let_ 3 n%"color" (.call n%"TheColorFor" [var n%"value"]),
    .if_ 4 (.is (var n%"color") (.lit (.enum n%"invalid"))) [.return_ 0x0400 (str u%"")] [],
    .return_ 5 (.call n%"SerializeAColor" [.call n%"TheUsedColorWithoutAnElement" [var n%"color"]])],
  /- `combinedElements(how, first, second, progress)`: the sixteen elements of the matrix that two values of `transform` have together, as text: between them, one added to the other, or accumulated to it (CSS Transforms 1, 11 to 13; CSS
  Transforms 2, 13 to 15). Both are read by the grammar of the property, and the reference box is 8 wide and 2 high. -/
  Host.Test.function n%"Operations.combinedElements" [n%"how", n%"first", n%"second", n%"progress"] [
    .let_ 1 n%"a" (.call n%"OfTheText.ParseSomethingAccordingToACSSGrammar" [var n%"first", str u%"<'transform'>"]),
    .let_ 2 n%"b" (.call n%"OfTheText.ParseSomethingAccordingToACSSGrammar" [var n%"second", str u%"<'transform'>"]),
    .let_ 3 n%"value" (.call n%"InterpolatedTransforms" [var n%"a", var n%"b", .prim .toMath [var n%"progress"], .lit (.math 8 1), .lit (.math 2 1), null]),
    .if_ 4 (.is (var n%"how") (str u%"add")) [.set 0x0400 (var n%"value") (.call n%"TheSumOfTwoTransformLists" [var n%"a", var n%"b"])] [],
    .if_ 5 (.is (var n%"how") (str u%"accumulate")) [.set 0x0500 (var n%"value") (.call n%"TheAccumulationOfTwoTransformLists" [var n%"a", var n%"b", .lit (.math 8 1), .lit (.math 2 1), null])] [],
    .return_ 6 (.call n%"Operations.Shown" [.call n%"TheElementsInColumnMajorOrder" [.call n%"TheMatrixOfATransform" [.call n%"AsAListOfFunctions" [var n%"value"], .lit (.math 8 1), .lit (.math 2 1), null]]])],
  /- `individualTransform(how, name, first, second, progress)`: the same of two values of `translate`, `rotate` or `scale`, as CSSOM writes what they have together (CSS Transforms 2, 5). -/
  Host.Test.function n%"Operations.individualTransform" [n%"how", n%"name", n%"first", n%"second", n%"progress"] [
    .let_ 1 n%"grammar" (.prim .stringConcat [str u%"<'", var n%"name", str u%"'>"]),
    .let_ 2 n%"a" (.call n%"OfTheText.ParseSomethingAccordingToACSSGrammar" [var n%"first", var n%"grammar"]),
    .let_ 3 n%"b" (.call n%"OfTheText.ParseSomethingAccordingToACSSGrammar" [var n%"second", var n%"grammar"]),
    .let_ 4 n%"value" (.call n%"InterpolatedIndividualTransform" [var n%"name", var n%"a", var n%"b", .prim .toMath [var n%"progress"]]),
    .if_ 5 (.is (var n%"how") (str u%"add")) [.set 0x0500 (var n%"value") (.call n%"AddedIndividualTransform" [var n%"name", var n%"a", var n%"b"])] [],
    .if_ 6 (.is (var n%"how") (str u%"accumulate")) [.set 0x0600 (var n%"value") (.call n%"AccumulatedIndividualTransform" [var n%"name", var n%"a", var n%"b"])] [],
    .return_ 7 (.call n%"SerializeACSSValue" [.record n%"CSS declaration" [n%"property name", n%"value", n%"important"] [var n%"name", var n%"value", .lit (.bool false)]])],
  /- `mixed(how, first, second)`: what `color-mix(how, first, second)` is, by the interpolation of CSS Color 4; CSS Color 5 §2.2 writes the result in the space of sRGB as `color(srgb …)`. -/
  Host.Test.function n%"Operations.mixed" [n%"how", n%"first", n%"second"] [
    .let_ 1 n%"parts" (.call n%"Operations.TheMixtureOf" [var n%"how", var n%"first", var n%"second"]),
    .let_ 2 n%"a" (.call n%"TheUsedColorWithoutAnElement" [.call n%"TheColorFor" [at_ n%"parts" n%"first"]]),
    .let_ 3 n%"b" (.call n%"TheUsedColorWithoutAnElement" [.call n%"TheColorFor" [at_ n%"parts" n%"second"]]),
    .let_ 4 n%"mixed" (.call n%"InterpolatedColor" [var n%"a", var n%"b", at_ n%"parts" n%"progress", at_ n%"parts" n%"space", at_ n%"parts" n%"way"]),
    .if_ 5 (.or [.is (at_ n%"parts" n%"space") (str u%"hsl"), .is (at_ n%"parts" n%"space") (str u%"hwb")]) [.set 0x0500 (var n%"mixed") (.call n%"ConvertedToTheSpaceOfColor" [var n%"mixed", str u%"srgb"])] [],
    .if_ 6 (.is (at_ n%"mixed" n%"space") (str u%"srgb")) [.set 0x0600 (at_ n%"mixed" n%"form") (str u%"color")] [],
    .if_ 7 (.not (.is (at_ n%"mixed" n%"alpha") (.lit (.enum n%"none")))) [.set 0x0700 (at_ n%"mixed" n%"alpha") (.prim .mul [at_ n%"mixed" n%"alpha", at_ n%"parts" n%"alpha multiplier"])] [],
    .return_ 8 (.call n%"SerializeAColor" [var n%"mixed"])]]

/-- What the host does in one step, by name with the names of its arguments. -/
def ownAtoms : List Alg := ([
  (n%"Operations.TheTreeOf", [n%"markup"]), (n%"Operations.TheRawColorOf", [n%"value"]), (n%"Operations.Remember", [n%"document"]), (n%"Operations.TheDocuments", []), (n%"Operations.TheLastDocument", []),
  (n%"Operations.PutTheColor", [n%"place", n%"color"]), (n%"Operations.ThePlacesOfPixels", [n%"width", n%"height"]), (n%"Operations.TheBytesOf", [n%"colors"]),
  (n%"Operations.Called", [n%"name", n%"given"]), (n%"Operations.Shown", [n%"value"]), (n%"Operations.TheColorIn", [n%"text"]), (n%"Operations.TheMixtureOf", [n%"how", n%"first", n%"second"]),
  (n%"Operations.APoint", [n%"x", n%"y"]), 
  (n%"DocumentBaseURL", [n%"document"]), (n%"TheDefaultURLSearchVariance", []), (n%"TheMediaDataOf", [n%"resource"]), (n%"HasDecodingErrors", [n%"media"]), (n%"Operations.TheXMLIn", [n%"text"]),
  (n%"Operations.Parsed", [n%"input", n%"grammar"]), (n%"Operations.ThePlacesOfColorsInAList", [n%"items"]), (n%"Operations.TheTextOfAValue", [n%"value"]),
  (n%"TheDefaultSizingAlgorithm", [n%"specified", n%"natural", n%"default"]), (n%"RulesForParsingIntegers", [n%"input"]), (n%"ContentDocument", [n%"element"]),
  (n%"TheUsedColorSchemeOf", [n%"element"]), (n%"TheInkOverflowAreaOf", [n%"element"]),
  (n%"TheColorOfTheBackgroundAt", [n%"element", n%"place"]), (n%"TheColorOfTheBordersAt", [n%"element", n%"place"]), (n%"TheColorOfTheContentAt", [n%"element", n%"block", n%"place"]),
  (n%"TheFontWithExplicitValues", [n%"font", n%"size", n%"weight"]), (n%"TheFontSerializedWithoutLineHeight", [n%"font"]), (n%"TheSerializedFormOf", [n%"value"]), (n%"MatchASelectorAgainstAnElement", [n%"selector", n%"element"]),
  (n%"Operations.LaidOut", [n%"parts", n%"inlineSize", n%"styles"]),
  (n%"TheInlineBoxInAnInfinitelyWideLineBox", [n%"text", n%"language", n%"properties", n%"faces"]), (n%"TheFontFaceSetOf", [n%"source"])] : List (Name × List Name)).map fun (id, params) => atomic id params
/-! ## The host -/

structure State where
  page : Run.Interfaces.State
  /-- The documents that a case made, in their order. -/
  documents : List (Value M) := []

mutual
partial def make : CV → M.Store → Value M × M.Store
  | .n q, σ => (.math (.ofRat q), σ)
  | .s text, σ => (.str (M.strLit (.ofString text)), σ)
  | .e name, σ => (.enum (Name.ofString name), σ)
  | .b b, σ => (.bool b, σ)
  | .null, σ => (.null, σ)
  | .l items, σ => let (vs, σ) := makeAll items σ; list vs σ
  | .r kind fields, σ =>
    let (vs, σ) := makeAll (fields.map (·.2)) σ
    let (r, σ) := M.alloc σ (Name.ofString kind) ((fields.map fun f => Name.ofString f.1).zip vs)
    (.record r, σ)
partial def makeAll (items : List CV) (σ : M.Store) : List (Value M) × M.Store := match items with
  | [] => ([], σ)
  | one :: more => let (v, σ) := make one σ; let (vs, σ) := makeAll more σ; (v :: vs, σ)
partial def list (vs : List (Value M)) (σ : M.Store) : Value M × M.Store := let (r, σ) := M.alloc σ n%"List" []; (.list r, M.setElems σ r vs)
end

def stringOf : Value M → String
  | .str s => Host.Test.textOf s
  | _ => ""

def elems (σ : M.Store) : Value M → List (Value M)
  | .list r => M.elems σ r
  | _ => []

def field (σ : M.Store) (f : Name) : Value M → Value M
  | .record r | .obj r => M.field σ r f
  | _ => .absent

def refOf : Value M → Option Nat
  | .record r | .obj r | .list r => some r
  | _ => none

def isSame (a b : Value M) : Bool := match a, b with
  | .obj a, .obj b | .record a, .record b => a == b
  | .str a, .str b => M.strIs a b
  | .null, .null => true
  | .enum a, .enum b => a == b
  | _, _ => false

/-! ### The tree -/

def attributesOf (σ : M.Store) (element : Value M) : List (Value M) := elems σ (field σ n%"attribute list" element)

def qualified? (σ : M.Store) (element : Value M) (name : String) : Option (Value M) :=
  (attributesOf σ element).find? fun one =>
    let own := stringOf (field σ n%"local name" one)
    (match field σ n%"namespace prefix" one with | .str p => Host.Test.textOf p ++ ":" ++ own | _ => own) == name





/-! ### Markup -/

/-- A text with what its character references stand for. -/
def unescaped (text : String) : String := match text.splitOn "&" with
  | first :: more => first ++ String.join (more.map fun one => match one.splitOn ";" with
    | name :: rest@(_ :: _) =>
      let digits (base : Nat) (s : String) : Nat := s.toList.foldl (fun n c => base * n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
      let stands := if name.startsWith "#x" then some (Char.ofNat (digits 16 (name.drop 2).toString)) else if name.startsWith "#" then some (Char.ofNat (digits 10 (name.drop 1).toString))
        else [("amp", '&'), ("lt", '<'), ("gt", '>'), ("quot", '"'), ("apos", '\'')].lookup name
      match stands with | some c => c.toString ++ ";".intercalate rest | none => "&" ++ one
    | _ => "&" ++ one)
  | [] => ""

/-! ### Files of XML

XML 1.0 and its namespaces have no steps here yet. Until somebody writes them, this says whether a file is well-formed (XML 1.0, 2.1; Namespaces in XML 1.0, 7) and gives its elements and its text. Comments
and processing instructions are left out, and so is what stands in a document type declaration. -/

def startsAName (c : Char) : Bool := c.isAlpha || c == '_' || c == ':' || 0x80 ≤ c.toNat
def isInAName (c : Char) : Bool := startsAName c || c.isDigit || c == '-' || c == '.'
def skip (cs : List Char) : List Char := cs.dropWhile isSpace

/-- What stands before a mark, and what behind it. -/
def upTo (mark : String) : List Char → Option (String × List Char)
  | [] => none
  | cs@(c :: r) => if mark.toList.isPrefixOf cs then some ("", cs.drop mark.length) else (upTo mark r).map fun (s, r) => (c.toString ++ s, r)

def nameIn : List Char → Option (String × List Char)
  | c :: r => if startsAName c then some (String.ofList (c :: r.takeWhile isInAName), r.dropWhile isInAName) else none
  | [] => none

/-- A text whose references are all to characters and to the five entities that every file has. -/
def withoutReferences? (text : String) : Option String :=
  let isHex (c : Char) : Bool := c.isDigit || decide ('a' ≤ c.toLower) && decide (c.toLower ≤ 'f')
  let isKnown (one : String) : Bool :=
    let name := (one.takeWhile (· != ';')).toString
    name.length < one.length && (["amp", "lt", "gt", "quot", "apos"].contains name
      || name.startsWith "#x" && 2 < name.length && (name.toList.drop 2).all isHex || name.startsWith "#" && 1 < name.length && (name.toList.drop 1).all Char.isDigit)
  if ((text.splitOn "&").drop 1).all isKnown then some (unescaped text) else none

/-- The attributes of a start tag by their names, and whether the element ends there. -/
partial def startTagIn (cs : List Char) (done : List (String × String)) : Option ((List (String × String) × Bool) × List Char) := match skip cs with
  | '>' :: r => some ((done.reverse, false), r)
  | '/' :: '>' :: r => some ((done.reverse, true), r)
  | r => do
    if r.length == cs.length then failure
    let (name, r) ← nameIn r
    let (q, r) ← match skip r with | '=' :: r => (match skip r with | q :: r => if q == '"' || q == '\'' then some (q, r) else none | [] => none) | _ => none
    let (value, r) ← upTo q.toString r
    if value.contains '<' || (done.lookup name).isSome then failure
    startTagIn r ((name, ← withoutReferences? value) :: done)

/-- The expanded name of an element or of an attribute, whose prefix has to be one that stands for something. -/
def expanded? (scope : List (String × String)) (name : String) (isAttribute : Bool) : Option (Option String × Option String × String) := match name.splitOn ":" with
  | [own] => some (if isAttribute then (if own == "xmlns" then some "http://www.w3.org/2000/xmlns/" else none) else (scope.lookup "").filter (· != ""), none, own)
  | ["xmlns", own] => if isAttribute then some (some "http://www.w3.org/2000/xmlns/", some "xmlns", own) else none
  | ["xml", own] => some (some "http://www.w3.org/XML/1998/namespace", some "xml", own)
  | [prefix', own] => if own.isEmpty then none else (scope.lookup prefix').map fun space => (some space, some prefix', own)
  | _ => none

/-- The comments, the processing instructions and the white space at a place, in front of an element or behind it. -/
partial def miscIn (cs : List Char) : Option (List Char) := match skip cs with
  | '<' :: '!' :: '-' :: '-' :: r => match upTo "--" r with | some (_, '>' :: r) => miscIn r | _ => none
  | '<' :: '?' :: r => match nameIn r, upTo "?>" r with | some (target, _), some (_, r) => if target.toLower == "xml" then none else miscIn r | _, _ => none
  | r => some r

mutual
partial def elementIn (cs : List Char) (scope : List (String × String)) : Option (CV × List Char) := do
  let '<' :: r := cs | none
  let (name, r) ← nameIn r
  let ((attributes, isEmpty), r) ← startTagIn r []
  let scope := attributes.filterMap (fun (key, value) => if key == "xmlns" then some ("", value) else if key.startsWith "xmlns:" then some ((key.drop 6).toString, value) else none) ++ scope
  let orNull (s : Option String) : CV := s.elim .null .s
  let (space, _, own) ← expanded? scope name false
  let all ← attributes.mapM fun (key, value) => do
    let (space, prefix', own) ← expanded? scope key true
    return (.r "attribute" [("namespace", orNull space), ("namespace prefix", orNull prefix'), ("local name", .s own), ("value", .s value), ("element", .null)] : CV)
  let (children, r) ← if isEmpty then some ([], r) else do
    let (children, r) ← contentIn r scope
    let (last, r) ← nameIn r
    match skip r with | '>' :: r => if last == name then some (children, r) else none | _ => none
  return (.r "tree" [("namespace", orNull space), ("local name", .s own), ("attributes", .l all), ("children", .l children)], r)
/-- What stands in an element, up to its end tag. -/
partial def contentIn (cs : List Char) (scope : List (String × String)) : Option (List CV × List Char) := match cs with
  | [] => none
  | '<' :: '/' :: r => some ([], r)
  | '<' :: '!' :: '-' :: '-' :: r => match upTo "--" r with | some (_, '>' :: r) => contentIn r scope | _ => none
  | '<' :: '?' :: r => (upTo "?>" r).bind fun (_, r) => contentIn r scope
  | '<' :: '!' :: r => do
    guard ("[CDATA[".toList.isPrefixOf r)
    let (text, r) ← upTo "]]>" (r.drop 7)
    let (more, r) ← contentIn r scope
    return (.r "tree" [("data", .s text)] :: more, r)
  | '<' :: _ => do
    let (one, r) ← elementIn cs scope
    let (more, r) ← contentIn r scope
    return (one :: more, r)
  | _ => do
    let text := String.ofList (cs.takeWhile (· != '<'))
    if (text.splitOn "]]>").length > 1 then failure
    let text ← withoutReferences? text
    let (more, r) ← contentIn (cs.dropWhile (· != '<')) scope
    return (.r "tree" [("data", .s text)] :: more, r)
end

/-- The root element of a file, or nothing for one that isn't well-formed. -/
def xmlIn (text : String) : Option CV := do
  let cs := text.toList
  let cs ← if "<?xml ".toList.isPrefixOf cs then (upTo "?>" cs).map (·.2) else some cs
  let cs ← miscIn cs
  let cs ← if "<!DOCTYPE ".toList.isPrefixOf cs then
      let (head, r) ← upTo ">" cs
      if head.contains '[' then miscIn (skip (← upTo "]" cs).2 |>.drop 1) else miscIn r
    else some cs
  let (root, r) ← elementIn cs []
  if (← miscIn r).isEmpty then some root else none

/-! ### Styles -/

/-- An ordered map of Infra. -/
def mapOf (entries : List (Value M × Value M)) (σ : M.Store) : Value M × M.Store :=
  let (vs, σ) := entries.foldl (fun (done, σ) (k, v) => let (r, σ) := M.alloc σ n%"map entry" [(n%"key", k), (n%"value", v)]; ((.record r : Value M) :: done, σ)) (([] : List (Value M)), σ)
  let (l, σ) := list vs.reverse σ
  let (r, σ) := M.alloc σ n%"ordered map" [(n%"entries", l)]
  (.record r, σ)

def entryOf (σ : M.Store) (map : Value M) (name : String) : Option Nat :=
  (elems σ (field σ n%"entries" map)).findSome? fun one => if stringOf (field σ n%"key" one) == name then refOf one else none

/-- A bitmap as HTML's canvas has one, from the picture that a file decodes to. -/
def bitmapOf (picture : Images.Bmp.Picture) (σ : M.Store) : Value M × M.Store :=
  let bytes := picture.pixels.toList.flatMap fun (p : UInt32) => [p >>> 16, p >>> 8, p, p >>> 24].map fun (c : UInt32) => CV.n ((c &&& 255).toNat : Rat)
  make (.r "bitmap" [("width", .n (picture.width : Rat)), ("height", .n (picture.height : Rat)), ("color type", .s "unorm8"), ("color space", .s "srgb"), ("premultiplied", .b false),
    ("origin-clean", .b true), ("alpha is fixed", .b false), ("data", .l bytes)]) σ


def ratOf : Value M → Option Rat
  | .math x => x.rat?
  | .num x => (M.numMath x).bind (·.rat?)
  | _ => none



/-- Where a value has a color whose steps have not run: the Record with it and the field, for all values of a style. -/
partial def placesOfColors (σ : M.Store) (holder : Nat) (name : Name) (v : Value M) : List (Nat × Name × Value M) := match v with
  | .record r => match M.field σ r n%"raw" with
    | .absent => (M.fields σ r).flatMap fun (f, v) => placesOfColors σ r f v
    | raw => [(holder, name, raw)]
  | .list l => (M.elems σ l).flatMap fun | .record r => placesOfColors σ holder name (.record r) | _ => []
  | _ => []

/-! ### Numbers, bytes and text -/


/-- A number with at most six digits behind the point. -/
def decimal (q : Rat) : String :=
  let scaled := (q * 1000000 + 1 / 2).floor
  let n := scaled.natAbs
  let part := toString (n % 1000000)
  let part := ("".pushn '0' (6 - part.length)) ++ part
  let part := String.ofList (part.toList.reverse.dropWhile (· == '0')).reverse
  (if scaled < 0 then "-" else "") ++ toString (n / 1000000) ++ (if part.isEmpty then "" else "." ++ part)

def quoted (s : String) : String := toString (Protocol.Json.str s)

partial def text (σ : M.Store) (depth : Nat) (v : Value M) : String := match v with
  | .undefined => "undefined" | .null => "null" | .absent => "absent" | .bool b => toString b
  | .str s => quoted (Host.Test.textOf s)
  | .math .posInf => "Infinity" | .math .negInf => "-Infinity"
  | .math _ => ((ratOf v).map decimal).getD "?"
  | .num _ => ((ratOf v).map decimal).getD "NaN"
  | .enum e => "~" ++ e.toString ++ "~"
  | .completion t v _ => if t == n%"normal" then text σ depth v else s!"{t.toString} {(Host.Test.describe σ v).1}"
  | .list _ => if depth == 0 then "[…]" else "[" ++ ", ".intercalate ((elems σ v).map (text σ (depth - 1))) ++ "]"
  | .obj r => match M.field σ r n%"PrimaryInterface" with
    | .record i => s!"<{stringOf (M.field σ i n%"identifier")}>"
    | _ => if depth == 0 then "{…}" else
      let own := (M.props σ r).filterMap fun | (.str k, .data v ..) => some (Host.Test.textOf k, v.val) | _ => none
      if own.any (·.1 == "length") then "[" ++ ", ".intercalate ((own.filter (·.1 != "length")).map fun (_, v) => text σ (depth - 1) v) ++ "]"
      else "{" ++ ", ".intercalate (own.map fun (k, v) => quoted k ++ ": " ++ text σ (depth - 1) v) ++ "}"
  | .record r => if depth == 0 then "{…}" else
    "{" ++ ", ".intercalate ((M.fields σ r).map fun (f, v) => quoted f.toString ++ ": " ++ text σ (depth - 1) v) ++ "}"
  | _ => "?"

/-- A value of a script as the steps have it: a number is a mathematical value, an Array a List, `"~word~"` an enum, and any other object a Record, whose kind is in `$`. An object of an interface stays what it is. -/
partial def fromScript (v : Value M) (σ : M.Store) : Value M × M.Store := match v with
  | .num x => match M.numMath x with
    | some m => (.math m, σ)
    | none => (v, σ)
  | .str s =>
    let t := Host.Test.textOf s
    if t.length > 2 && t.startsWith "~" && t.endsWith "~" then (.enum (Name.ofString ((t.drop 1).dropEnd 1).toString), σ) else (v, σ)
  | .obj r => if !(M.field σ r n%"PrimaryInterface").isAbsent then (v, σ) else
    let own := (M.props σ r).filterMap fun | (.str k, .data v ..) => some (Host.Test.textOf k, v.val) | _ => none
    let (vs, σ) := own.foldl (fun (done, σ) (k, v) => let (v, σ) := fromScript v σ; ((k, v) :: done, σ)) (([] : List (String × Value M)), σ)
    let own := vs.reverse
    if own.any (·.1 == "length") then list ((own.filter (·.1 != "length")).map (·.2)) σ else
    let kind := (own.lookup "$").map stringOf |>.getD "Record"
    let (r, σ) := M.alloc σ (Name.ofString kind) ((own.filter (·.1 != "$")).map fun (k, v) => (Name.ofString k, v))
    (.record r, σ)
  | v => (v, σ)

/-- “The default sizing algorithm” (CSS Images 3 §4.3.1): the size of an object from the size that is asked for, its natural dimensions and a default size. -/
def defaultSize (σ : M.Store) (specified natural default : Value M) : Rat × Rat :=
  let two (v : Value M) : Option Rat × Option Rat := match v with
    | .list _ => match elems σ v with | [a, b] => (ratOf a, ratOf b) | _ => (none, none)
    | v => (ratOf (field σ n%"width" v), ratOf (field σ n%"height" v))
  let (w, h) := two specified
  let (nw, nh) := two natural
  let ratio := match ratOf (field σ n%"ratio" natural) with
    | some q => some q
    | none => match nw, nh with | some w, some h => if h == 0 then none else some (w / h) | _, _ => none
  let (dw, dh) := match two default with | (some w, some h) => (w, h) | _ => (300, 150)
  match w, h with
  | some w, some h => (w, h)
  | some w, none => (w, match ratio with | some r => w / r | none => nh.getD dh)
  | none, some h => (match ratio with | some r => h * r | none => nw.getD dw, h)
  | none, none => match nw, nh with
    | some w, some h => (w, h)
    | some w, none => (w, match ratio with | some r => w / r | none => dh)
    | none, some h => (match ratio with | some r => h * r | none => dw, h)
    | none, none => match ratio with
      | some r => if dw / r ≤ dh then (dw, dw / r) else (dh * r, dh)
      | none => (dw, dh)

/-! ### Text

CSS makes the inline box that HTML's canvas measures and paints. Here it is one of characters in a row, in Ahem: the units of its em are 1000, its ascent is 800 and its descent 200, and every character is a square as large as the em but
the few below, each with what its glyph has of the square. -/

/-- The size in `20px Ahem`, and the values of `letter-spacing` and `word-spacing`, in pixels: `em` is of that size. -/
def sizeOfFont (font : String) : Rat := ((tokensOf font).findSome? fun | .dim q u => if u.toLower == "px" then some q else none | _ => none).getD 10
def spacing (size : Rat) (v : Value M) (σ : M.Store) : Rat := match ratOf v, ratOf (field σ n%"value" v) with
  | some q, _ => q
  | none, some q => if (stringOf (field σ n%"unit" v)).toLower == "em" then q * size else q
  | none, none => 0

/-- “A hypothetical infinitely-wide CSS line box containing a single inline box containing the text”: the letters' spacing is behind each of them (CSS Text 4, `letter-spacing`), and that of words behind each space.
The top of the box is its ascent, and the em box is from there to its descent, since these are 1 em apart (CSS Inline 3, A.1). Ahem has no baselines but these, so the hanging one is .6 em above the alphabetic one, as A.2 there says. -/
def inlineBoxOf (text : String) (properties : Value M) (σ : M.Store) : Value M × M.Store :=
  let property (name : String) : Value M := ((entryOf σ properties name).map fun e => M.field σ e n%"value").getD .null
  let size := sizeOfFont (stringOf (property "font"))
  let (letters, words) := (spacing size (property "letter-spacing") σ, spacing size (property "word-spacing") σ)
  let chars := if stringOf (property "direction") == "rtl" && text.toList.all (fun c => !c.isAlphanum) then text.toList.reverse else text.toList
  let unit := size / 1000
  let point (x y : Rat) : CV := .l [.n x, .n y]
  let (glyphs, width) := chars.foldl (fun (done, x) c =>
    let (advance, shape) := glyphOfAhem c
    let corners := match shape with
      | some (left, lower, right, upper) => [(left, upper), (right, upper), (right, lower), (left, lower)].map fun (a, b) => point (x + a * unit) (800 * unit - b * unit)
      | none => []
    let segments : List CV := corners.zipIdx.map fun (p, i) => .r "segment" [("kind", .e (if i == 0 then "point" else "line")), ("end", p)]
    let path : CV := .r "path" [("subpaths", .l (if segments.isEmpty then [] else [.r "subpath" [("segments", .l segments), ("closed", .b true)]])), ("need new subpath", .b true)]
    (.r "glyph shape" [("path", path), ("origin", point x (800 * unit)), ("narrowing", .n 1)] :: done, x + advance * unit + letters + (if c == ' ' || c == '\u00A0' then words else 0))) (([] : List CV), (0 : Rat))
  let baselines : List (String × Rat) := [("em-over", 0), ("hanging", size / 5), ("alphabetic", size * 4 / 5), ("ideographic-under", size), ("em-under", size)]
  let (baselines, σ) := mapOf (baselines.map fun (name, y) => (.str (M.strLit (.ofString name)), .math (.ofRat y))) σ
  let (made, σ) := make (.r "inline box" [("left", .n 0), ("width", .n width), ("ascent", .n 0), ("descent", .n size), ("glyphs", .l glyphs.reverse)]) σ
  match refOf made with
  | some box => let (box, σ) := M.alloc σ n%"inline box" ([n%"left", n%"width", n%"ascent", n%"descent", n%"glyphs"].map (fun f => (f, M.field σ box f)) ++ [(n%"baselines", baselines)]); (.record box, σ)
  | none => (made, σ)

/-! ### The layout of a text in lines -/

/-- How far the baselines of Ahem are above its alphabetic one, in its em. The font names none of them: `hanging` and `mathematical` are at .8 and .5 of the ascent as in all three engines (CSS Inline Layout 3, A.2, leaves it to them), and the
middle is at half of the height of an `x`, which is the ascent. -/
def baselinesOfAhem : List (String × Rat) :=
  [("alphabetic", 0), ("central", 3 / 10), ("middle", 4 / 10), ("hanging", 64 / 100), ("mathematical", 4 / 10), ("ideographic", -2 / 10), ("text-top", 8 / 10), ("text-bottom", -2 / 10)]

section
variable (styleOf : Value M → Option (Value M)) (σ : M.Store)

def propertyOf (style : Value M) (name : String) : Value M := ((elems σ style).findSome? fun one => match elems σ one with | [key, v] => if stringOf key == name then some v else none | _ => none).getD .null
def wordOf (style : Value M) (name : String) : String := match propertyOf σ style name with | .enum word => word.toString | v => stringOf v
def fontSizeOf (style : Value M) : Rat := let v := propertyOf σ style "font-size"; ((ratOf v).or (ratOf (field σ n%"value" v))).getD 16
/-- A length of a style in pixels, `em` and percentages of a size. -/
def lengthIn (size whole : Rat) (v : Value M) : Option Rat := match v with
  | .record _ => ((ratOf (field σ n%"percentage" v)).map (· / 100 * whole)).or ((ratOf (field σ n%"value" v)).map (· * size))
  | v => ratOf v
def lineHeightOf (style : Value M) : Rat := let size := fontSizeOf σ style; (lengthIn σ size size (propertyOf σ style "line-height")).getD size

def isVertical (mode : String) : Bool := ["vertical-rl", "vertical-lr"].contains mode
/-- The dominant baseline of an element, as `TheDominantBaselineOf` has it. -/
def dominantOf (mode : String) (style : Value M) : String := match wordOf σ style "dominant-baseline" with
  | "auto" => if isVertical mode && wordOf σ style "text-orientation" != "sideways" then "central" else "alphabetic"
  | word => word
def baselineIn (style : Value M) (name : String) : Rat := (baselinesOfAhem.lookup name).getD 0 * fontSizeOf σ style

/-- How far the alignment point of an element's glyphs is above that of its `text`. With `alignment-baseline` its box has one of its baselines where the element around it has the same one (CSS Inline Layout 3, §4.2.2), and `baseline-shift`
raises it: `sub` and `super` by the parts of the font's size that the text gives (§4.2.3). -/
def heightAbove (mode : String) : Nat → Value M → Rat
  | 0, _ => 0
  | fuel + 1, element => if stringOf (field σ n%"local name" element) == "text" then 0 else match styleOf element, field σ n%"parent" element with
    | some own, .obj up => match styleOf (.obj up) with
      | none => 0
      | some around =>
        let base := heightAbove mode fuel (.obj up)
        let aligned := match wordOf σ own "alignment-baseline" with
          | "baseline" | "" => base
          | name => base - baselineIn σ around (dominantOf σ mode around) + baselineIn σ around name - baselineIn σ own name + baselineIn σ own (dominantOf σ mode own)
        aligned + match wordOf σ own "baseline-shift" with
          | "sub" => -(fontSizeOf σ around) / 5
          | "super" => fontSizeOf σ around / 3
          | _ => (lengthIn σ (fontSizeOf σ own) (lineHeightOf σ own) (propertyOf σ own "baseline-shift")).getD 0
    | _, _ => 0

/-- The embeddings that `unicode-bidi` makes of the elements from the `text` to this one. -/
def embeddingsAround : Nat → Value M → List (Bool × Bool)
  | 0, _ => []
  | fuel + 1, element => match styleOf element with
    | none => []
    | some own =>
      let goesLeft := wordOf σ own "direction" == "rtl"
      let here := match wordOf σ own "unicode-bidi" with
        | "embed" | "isolate" => [(goesLeft, false)]
        | "bidi-override" | "isolate-override" => [(goesLeft, true)]
        | _ => []
      match stringOf (field σ n%"local name" element), field σ n%"parent" element with
      | "text", _ => here
      | _, .obj up => embeddingsAround fuel (.obj up) ++ here
      | _, _ => here

def textStyleOf (mode : String) (element style : Value M) : TextStyle :=
  let size := fontSizeOf σ style
  let spacingOf (name : String) : Rat := (lengthIn σ size size (propertyOf σ style name)).getD 0
  { size, letterSpacing := spacingOf "letter-spacing", wordSpacing := spacingOf "word-spacing", lineHeight := lineHeightOf σ style, collapse := wordOf σ style "white-space-collapse",
    wraps := wordOf σ style "text-wrap-mode" != "nowrap", height := heightAbove styleOf σ mode 64 element, embeddings := embeddingsAround styleOf σ 64 element }

/-- The `text` around an element in it. -/
def textAround : Nat → Value M → Value M
  | 0, element => element
  | fuel + 1, element => if stringOf (field σ n%"local name" element) == "text" then element else match field σ n%"parent" element with | .obj up => textAround fuel (.obj up) | _ => element
end

/-- “Laid out as if it were an absolutely positioned element” (SVG 2, §11.5): the typographic characters of a text, from left to right and from the top to the bottom. -/
def layoutOf (styleOf : Value M → Option (Value M)) (parts limit : Value M) (σ : M.Store) : Value M × M.Store :=
  let given := (elems σ parts).flatMap fun part => (elems σ (field σ n%"characters" part)).map fun one => (one, (styleOf (field σ n%"element" part)).getD .null)
  let element (one : Value M) : Value M := field σ n%"element" one
  let text := (given.head?.map fun (one, _) => textAround σ 64 (element one)).getD .null
  let whole := (styleOf text).getD .null
  let mode := wordOf σ whole "writing-mode"
  let unitOf (one : Value M) : Nat := match field σ n%"code units" one with | .str s => s.units.headD 0 | _ => 0
  -- The two code units of one code point are one letter.
  let pairs := given.foldl (init := ([] : List (List (Value M) × List Nat × Value M))) fun done (one, style) => match done with
    | (own, [lead], around) :: more => if 0xD800 ≤ lead && lead < 0xDC00 && 0xDC00 ≤ unitOf one && unitOf one < 0xE000 then (own ++ [one], [lead, unitOf one], around) :: more else ([one], [unitOf one], style) :: done
    | _ => ([one], [unitOf one], style) :: done
  let letters : List (Letter (Value M)) := pairs.reverse.map fun (own, units, style) =>
    { own, char := match units with
        | [lead, trail] => Char.ofNat (0x10000 + (lead - 0xD800) * 0x400 + (trail - 0xDC00))
        | units => Char.ofNat (units.headD 0xFFFD)
      style := textStyleOf styleOf σ mode (element (own.headD .null)) style }
  let placed := laidOut (textStyleOf styleOf σ mode text whole) (wordOf σ whole "direction" == "rtl") (ratOf limit) letters
  let (made, σ) := (if mode == "sideways-lr" then placed.reverse else placed).foldl (init := (([] : List (Value M)), σ)) fun (made, σ) one =>
    let (letter, style) := (one.letter, one.letter.style)
    let unit := style.size / 1000
    let own := (letter.own.head?.map element).getD .null
    let corners : List (Rat × Rat) := if letter.isFeed then [] else match (glyphOfAhem letter.char).2 with
      | some (left, lower, right, upper) => [(left * unit, -upper * unit), (right * unit, -upper * unit), (right * unit, -lower * unit), (left * unit, -lower * unit)]
      | none => []
    -- A closed subpath of SVG has the line that closes it.
    let segments : List CV := corners.zipIdx.map (fun ((x, y), i) => .r "segment" [("kind", .e (if i == 0 then "point" else "line")), ("end", .l [.n x, .n y])]) ++
      (corners.take 1).map fun (x, y) => .r "segment" [("kind", .e "line"), ("end", .l [.n x, .n y]), ("closes", .b true)]
    let outline : CV := .r "path" [("subpaths", .l (if segments.isEmpty then [] else [.r "subpath" [("segments", .l segments), ("closed", .b true)]])), ("need new subpath", .b true)]
    -- A letter of Chinese or Japanese stands upright in lines that go down, and others lie on their side (UAX #50).
    let isUpright := isVertical mode && match wordOf σ ((styleOf own).getD .null) "text-orientation" with
      | "upright" => true | "sideways" => false | _ => '\u2E80' ≤ letter.char && letter.char ≤ '\u9FFF'
    let (baselines, σ) := mapOf (baselinesOfAhem.map fun (name, height) => (.enum (Name.ofString name), .math (.ofRat (height * style.size)))) σ
    let (font, σ) := M.alloc σ n%"font" [(n%"ascent", .math (.ofRat (style.size * 4 / 5))), (n%"descent", .math (.ofRat (style.size / 5))), (n%"baselines", baselines)]
    let (outline, σ) := make outline σ
    let advance : Value M := .math (.ofRat letter.advance)
    let (glyph, σ) := M.alloc σ n%"glyph" [(n%"font", .record font), (n%"orientation", .enum (if isUpright then n%"upright" else n%"sideways")), (n%"outline", outline), (n%"horizontal advance", advance), (n%"vertical advance", advance)]
    let (glyphs, σ) := list [.record glyph] σ
    let (characters, σ) := list letter.own σ
    let (x, y) := match mode with
      | "vertical-rl" | "sideways-rl" => (style.height - one.across, one.along)
      | "vertical-lr" => (one.across + style.height, one.along)
      | "sideways-lr" => (one.across - style.height, -one.along)
      | _ => (one.along, one.across - style.height)
    let (r, σ) := M.alloc σ n%"typographic character" [(n%"characters", characters), (n%"glyphs", glyphs), (n%"element", own), (n%"x", .math (.ofRat x)), (n%"y", .math (.ofRat y)), (n%"starts a line", .bool one.startsALine),
      (n%"is from right to left", .bool letter.goesLeft), (n%"horizontal advance", advance), (n%"vertical advance", advance), (n%"kerning", .math (.ofRat 0))]
    (.record r :: made, σ)
  let (all, σ) := list made.reverse σ
  let (r, σ) := M.alloc σ n%"text layout" [(n%"typographic characters", all)]
  (.record r, σ)

/-! ### The operations -/


abbrev Answer := HostAnswer M State Host.Choice

def give (v : Value M) (σ : M.Store) (s : State) : Option Answer := some (.value v σ s)
def goOnAs (alg : AlgId) (args : List (Value M)) (σ : M.Store) (s : State) : Option Answer := some (.call alg args σ s)
def halt (why : Stop) : Option Answer := some (.stop why)


/-- What an operation gives for its arguments, or nothing when the host has none of that name. -/
def own (alg : AlgId) (args : List (Value M)) (σ : M.Store) (s : State) : Option Answer :=
  let value (v : Value M) : Option Answer := give v σ s
  let made (p : Value M × M.Store) : Option Answer := give p.1 p.2 s
  match alg, args with
  | n%"Operations.TheTreeOf", [markup] => match xmlIn (stringOf markup) with
    | some root => made (make root σ)
    | none => halt (.stuck alg 0 n%"no well-formed document")
  | n%"Operations.TheXMLIn", [text] => match xmlIn (stringOf text) with
    | some root => made (make root σ)
    | none => value .null
  | n%"Operations.TheRawColorOf", [v] => value (match v with | .record r => if M.kind σ r == some n%"raw color" then M.field σ r n%"raw" else .null | _ => .null)
  | n%"Operations.Remember", [document] => give (.enum n%"unused") σ { s with documents := s.documents ++ [document] }
  | n%"Operations.TheDocuments", [] => made (list s.documents σ)
  | n%"Operations.TheLastDocument", [] => value (s.documents.getLast?.getD .null)
  | n%"Operations.ThePlacesOfColorsInAList", [items] =>
    let places := (elems σ items).flatMap fun | .record r => placesOfColors σ r n%"arguments" (.record r) | _ => []
    let (vs, σ) := places.foldl (fun (done, σ) (holder, name, raw) => let (r, σ) := M.alloc σ n%"place" [(n%"holder", .record holder), (n%"name", .enum name), (n%"raw", raw)]; ((.record r : Value M) :: done, σ)) (([] : List (Value M)), σ)
    made (list vs.reverse σ)
  | n%"Operations.PutTheColor", [place, color] => match field σ n%"holder" place, field σ n%"name" place with
    | .record r, .enum name => give (.enum n%"unused") (M.setField σ r name color) s
    | _, _ => halt (.stuck alg 0 n%"no place")
  /- The value is a computed one, or the text of an attribute, which is declared as another one is. -/
  /- What `getComputedStyle()` shows: a number of a length has the unit that it stands for (SVG 2, §13.5.3), and a `letter-spacing` of zero is `normal` (CSS Text 3, §7.2). -/
  /- What a property with a color has in its place: whether that is one is CSS Color's to say. -/
  /- Whether the `style` attribute declares a property with `!important`, which stands above animations (CSS Cascading 5, §6.1). -/
  | n%"Operations.ThePlacesOfPixels", [width, height] =>
    let (w, h) := ((ratOf width).map (·.floor.toNat) |>.getD 0, (ratOf height).map (·.floor.toNat) |>.getD 0)
    made (make (.l ((List.range h).flatMap fun (y : Nat) => (List.range w).map fun (x : Nat) => .l [.n ((x : Rat) + 7 / 18), .n ((y : Rat) + 19 / 30)])) σ)
  | n%"Operations.TheBytesOf", [colors] =>
    let bytes := (elems σ colors).map fun one => match (elems σ one).map ratOf with
      | [some r, some g, some b, some a] => ",".intercalate ([r, g, b, a].map fun q => toString (q * 255 + 1 / 2).floor)
      | _ => text σ 3 one
    value (.str (M.strLit (.ofString (" ".intercalate bytes))))
  | n%"Operations.Called", [name, given] =>
    let (vs, σ) := (elems σ given).foldl (fun (done, σ) v => let (v, σ) := fromScript v σ; (v :: done, σ)) (([] : List (Value M)), σ)
    goOnAs (Name.ofString (stringOf name)) vs.reverse σ s
  | n%"Operations.Shown", [v] => value (.str (M.strLit (.ofString (text σ 7 v))))
  | n%"Operations.APoint", [x, y] => match ratOf x, ratOf y with
    | some x, some y => made (make (.l [.n x, .n y]) σ)
    | _, _ => halt (.stuck alg 0 n%"no point")
  | n%"Operations.TheColorIn", [t] => match colorOfText (stringOf t) with | some (v, none) => made (make v σ) | _ => value .null
  | n%"Operations.TheMixtureOf", [how, first, second] => match mixture (stringOf how) (stringOf first) (stringOf second) with
    | some v => made (make v σ)
    | none => halt (.unsupported n%"no mixture")
  | n%"DocumentBaseURL", [document] => value (field σ n%"URL" document)
  | n%"TheMediaDataOf", [resource] => match field σ n%"bytes" resource with
    | .text bytes => match Images.Bmp.Browser.Firefox.bitmap? (ByteArray.mk ((M.strUnits bytes).map (·.toUInt8)).toArray) with
      | some picture => made (bitmapOf picture σ)
      | none => value (.enum n%"broken")
    | _ => halt (.unsupported alg)
  | n%"HasDecodingErrors", [media] => value (.bool (media matches .enum _))
  /- “no-vary params is an empty list, vary params is *wildcard*, and vary on key order is true” (the draft of No-Vary-Search, §4), until that text has its own steps. -/
  | n%"TheDefaultURLSearchVariance", [] => made (make (.r "URL search variance" [("no-vary params", .l []), ("vary params", .e "wildcard"), ("vary on key order", .b true)]) σ)
  /- A style that was computed is that of a moment: what it was computed with is kept beside it, the time of the element's document and which of its animations are active. -/
  | n%"Operations.Parsed", [input, grammar] => match valueByGrammar (stringOf input) (stringOf grammar) with
    | some v => made (make v σ)
    | none => value (.enum n%"failure")
  | n%"Operations.TheTextOfAValue", [v] => match v with
    | .record r => if (match M.field σ r n%"url function" with | .absent => false | _ => true) then value (.str (M.strLit (.ofString s!"url({stringOf (M.field σ r n%"url function")})"))) else
      match ratOf (M.field σ r n%"percentage"), ratOf (M.field σ r n%"value"), M.field σ r n%"space" with
      | some q, _, _ => value (.str (M.strLit (.ofString (decimal q ++ "%"))))
      | _, some q, _ => value (.str (M.strLit (.ofString (decimal q ++ stringOf (M.field σ r n%"unit")))))
      | _, _, _ => goOnAs n%"SerializeAColor" [v] σ s
    | v => match ratOf v with
      | some q => value (.str (M.strLit (.ofString (decimal q))))
      | none => match v with
        | .enum e => value (.str (M.strLit (.ofString e.toString)))
        | .str _ => value v
        | .list _ => value (.str (M.strLit (.ofString (", ".intercalate ((elems σ v).map fun one => match ratOf one with | some q => decimal q | none => decimal ((ratOf (field σ n%"value" one)).getD 0) ++ stringOf (field σ n%"unit" one))))))
        | _ => halt (.unsupported alg)
  | n%"TheDefaultSizingAlgorithm", [specified, natural, default] => let (w, h) := defaultSize σ specified natural default; made (make (.l [.n w, .n h]) σ)
  | n%"RulesForParsingIntegers", [input] => match number? (stringOf input).toList with
    | some (q, _) => made (make (.n q) σ)
    | none => value (.enum n%"error")
  | n%"ContentDocument", [_] => value .null
  | n%"TheUsedColorSchemeOf", [_] => value (.str (M.strLit u%"light"))
  | n%"TheInkOverflowAreaOf", [_] => made (make (.r "Record" [("x", .n 0), ("y", .n 0), ("width", .n 8), ("height", .n 8)]) σ)
  | n%"TheFontWithExplicitValues", [font, _, _] => value font
  | n%"TheFontSerializedWithoutLineHeight", [font] => value font
  | n%"TheSerializedFormOf", [v] => match ratOf v, ratOf (field σ n%"value" v) with
    | some q, _ => value (.str (M.strLit (.ofString (decimal q ++ "px"))))
    | _, some q => value (.str (M.strLit (.ofString (decimal q ++ stringOf (field σ n%"unit" v)))))
    | none, none => halt (.unsupported alg)
  | n%"TheInlineBoxInAnInfinitelyWideLineBox", [text, _, properties, _] => made (inlineBoxOf (stringOf text) properties σ)
  | n%"Operations.LaidOut", [parts, width, styles] =>
    let given := (elems σ styles).filterMap fun one => match elems σ one with | [.obj element, style] => some (element, style) | _ => none
    made (layoutOf (fun | .obj element => (given.find? (·.1 == element)).map (·.2) | _ => none) parts width σ)
  | n%"TheFontFaceSetOf", [_] => made (make (.r "Record" [("set entries", .l [])]) σ)
  | n%"TheColorOfTheBackgroundAt", [_, _] | n%"TheColorOfTheBordersAt", [_, _] | n%"TheColorOfTheContentAt", [_, _, _] => made (make (.l [.n 0, .n 0, .n 0, .n 0]) σ)
  | _, _ => none

/-- The host: the stand-ins first, then the functions of real numbers, then a page. -/
def host (S : Web.Bindings.Source) (agent : Ref) : HostOps M where
  State := State
  Choice := Host.Choice
  op alg args step σ s := match own alg args σ s with
    | some answer => answer
    | none => match Web.RealsRun.answered alg args with
      | some f => match f σ with
        | .value v σ _ => .value v σ s
        | _ => .stop (.unsupported alg)
      | none => match (Run.Interfaces.host S agent).op alg args step σ s.page with
        | .value v σ page => .value v σ { s with page }
        | .call alg args σ page => .call alg args σ { s with page }
        | .choose answer => .choose fun x => (answer x).map fun (v, σ, page) => (v, σ, { s with page })
        | .stop why => .stop why

/-! ## The program -/

/-- The global functions of a case. -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] (
  ([(Host.Test.print, u%"print")] ++ [(n%"Operations.svg", u%"svg"), (n%"Operations.picture", u%"picture"), (n%"Operations.ask", u%"ask"), (n%"Operations.shown", u%"shown"), (n%"Operations.color", u%"color"),
      (n%"Operations.hit", u%"hit"), (n%"Operations.focusable", u%"focusable"), (n%"Operations.activate", u%"activate"), (n%"Operations.style", u%"style"), (n%"Operations.cascadedValue", u%"cascadedValue"), (n%"Operations.computedValue", u%"computedValue"), (n%"Operations.stacks", u%"stacks"), (n%"Operations.wait", u%"wait"),
      (n%"Operations.mixed", u%"mixed"), (n%"Operations.combinedElements", u%"combinedElements"), (n%"Operations.individualTransform", u%"individualTransform"), (n%"Operations.languageOf", u%"languageOf"), (n%"Operations.directionOf", u%"directionOf")].filterMap fun (id, name) =>
      (ownSteps.find? (·.id == id)).map (·, name)).zipIdx.map (fun ((alg, name), i) => Host.Test.defineGlobal (i + 1) name (Host.Test.newFunction alg name)) ++
  [.perform 98 (.call n%"Idl.GiveADocument" [var n%"global"]), .return_ 99 unused])

/-- The name under which the texts' own steps are kept where the stand-ins have theirs. -/
def ofTheText (name : Name) : Name := Name.ofString s!"OfTheText.{name.toString}"

/-- The same steps under another name. -/
def renamed (a : Alg) (name : Name) : Alg := { a with id := name }

/-- The members of SVG's interfaces that only read what is there. All that one of them asks of the cascade is one question (`WhileNothingChanges`, CSS Cascade 5, §4), for nothing changes while it runs. -/
def members : List Name :=
  let byInterface : List (String × List String) := [
    ("SVGGraphicsElement", ["getBBox", "getCTM", "getScreenCTM"]),
    ("SVGGeometryElement", ["getPointAtLength", "isPointInFill", "isPointInStroke", "getTotalLength"]),
    ("SVGPathElement", ["getPathSegmentAtLength"]),
    ("SVGTextContentElement", ["getNumberOfChars", "getComputedTextLength", "getSubStringLength", "getStartPositionOfChar", "getEndPositionOfChar", "getExtentOfChar", "getRotationOfChar", "getCharNumAtPosition"]),
    ("SVGSVGElement", ["getIntersectionList", "getEnclosureList", "checkIntersection", "checkEnclosure"])]
  n%"TheTargetOfAPointer" :: byInterface.flatMap fun (interface, own) => own.map fun one => Name.ofString s!"{interface}.{one}"

/-- Such a member as one question, and its steps under another name. -/
def asOneQuestion (a : Alg) : List (Name × Alg) :=
  let own := ofTheText a.id
  let names := a.params.map (·.name)
  [(own, renamed a own), (a.id, { a with body := .steps [.return_ 1 (.call n%"WhileNothingChanges" [.closure false [] names [.return_ 1 (.call own (names.map var))]])] })]

structure Ready where
  program : Machine.Program
  source : Web.Bindings.Source

/-- What is linked with ECMA-262: the texts, whose functions of real numbers are the host's, and the stand-ins, where no text has steps of that name. -/
def ready : Except String Ready := do
  let reals := Web.RealsRun.ofTheHost
  /- CSS Syntax 3 and CSS Values 4 have the steps of “parse something according to a CSS grammar”. They give a keyword as an enum, where many of SVG 2's steps take a String for one of an attribute. Until
  these take an enum too, the stand-in has the place of the whole. CSS Cascade 5 has the steps of the others: they need every property's own text. `cascadedValue` and `computedValue` run them. -/
  let notYet : List Name := [n%"ParseSomethingAccordingToACSSGrammar"]
  /- The texts' own steps of these names are there as `OfTheText.…`, and the stand-ins go on with them for an element whose document has style sheets that count. -/
  let texts := Run.Interfaces.webs.map fun p => { p with algs := .ofEntries (p.algs.toList.flatMap fun (name, a) =>
    if notYet.contains name then [(ofTheText name, renamed a (ofTheText name))] else if members.contains name then asOneQuestion a else [(name, a)]) }
  let isTheTexts (id : Name) : Bool := texts.any (·.algs.contains id)
  let stand := (Run.Interfaces.readTheStyleSheets :: ownSteps ++ ownAtoms).filter fun a => !isTheTexts a.id
  let shell := { Run.Interfaces.shell with
    algs := ← Run.Interfaces.withoutTwice ((Run.Interfaces.shell.algs.toList.filter fun (id, _) => id != n%"DoesTheMediaQueryListMatch") ++ stand.map fun a => (a.id, a))
    fills := Run.Interfaces.shell.fills.filter (·.id != n%"HostDefineGlobalProperties") ++ [defineGlobalProperties] }
  let others := reals ++ [(n%"Operations.Fetch", n%"Fetch"), (n%"Operations.QueueAnElementTask", n%"QueueAnElementTask"), (n%"Operations.TheJustQueuedTask", n%"TheJustQueuedTask"),
      (n%"Operations.RemoveFromItsTaskQueue", n%"RemoveFromItsTaskQueue"), (n%"Operations.TheLanguagePreferencesOfTheUser", n%"TheLanguagePreferencesOfTheUser")].filterMap fun (own, theirs) =>
    (ownSteps.find? (·.id == own)).map ({ · with id := theirs })
  let texts := texts.map fun p => { p with algs := .ofEntries (p.algs.toList.map fun (id, a) => (id, match others.find? (·.id == id) with | some r => r | none => { a with quantities := true })) }
  match Program.link (Ecma.Gen.Es2026.AnnexB.program :: shell :: texts) with
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"
  | .ok p =>
    let own ← match Web.Idl.definitions (Run.Interfaces.textOfString ownIDL) with
      | .ok all => .ok all
      | .error _ => .error "the stand-ins' IDL is none"
    return { program := lower p EcmaParse.Es2026.AnnexB.edition.ops, source := ← Run.Interfaces.sourceOf p.algs own (.ofSorted (Web.Bindings.byName ownSlots)) }

/-! ## Running, with a note of what was entered -/

/-- How often each algorithm was entered. -/
abbrev Entered := Std.HashMap Name Nat

inductive Ended where
  | done (v : Value M)
  | stopped (why : Stop) (frames : List (Ecma.Frame M.toSorts))
deriving Inhabited

/-- What the clock of a case says whenever it is asked: noon of Jan 1 2027 (`Run.Interfaces.noon`). A case that lets time pass sets the time of its animations itself. -/
def noon : Host.Choice := .now Interfaces.noon

/-- Runs to the end, or to the end of the budget, and counts each activation. A question for the time of day is answered with `noon`, one for the monotonic clock with the time that it shows (`Run.Interfaces.still`), and every
other choice stops the run. -/
def go (P : Machine.Program) (H : HostOps M) (clock : H.State → Option Web.Need → H.Choice) (budget : Nat) (entered : Entered) (c : Machine.Config M H) : Ended × Entered × Machine.Config M H :=
  match budget with
  | 0 => (.stopped (.limit n%"steps") c.frames, entered, c)
  | n + 1 => match Machine.step P H c with
    | .next c =>
      let entered := match c.frames with
        | .alg id 0 _ _ :: _ => entered.alter id fun k => some (k.getD 0 + 1)
        | _ => entered
      go P H clock n entered c
    | .needs c k => match k (clock c.host ((Machine.nextCall P c).map fun (alg, args) => Web.need alg args c.store)) with
      | some c => go P H clock n entered c
      | none => (.stopped (.unsupported n%"a choice") c.frames, entered, c)
    | .done v c => (.done v, entered, c)
    | .stop why c => (.stopped why c.frames, entered, c)

structure Live where
  agent : Ref
  context : Value M
  store : M.Store
  state : State

/-- What came of a run: its value, or why it stopped and in which algorithms it was then. -/
structure Outcome where
  value : Except (Stop × List Name) (Value M)
  entered : Entered
  live : Live
  /-- Where it stopped, the locals of the innermost algorithms, as text. -/
  held : List String := []

def Live.call (R : Ready) (r : Live) (alg : AlgId) (args : List (Value M)) (entered : Entered) (budget : Nat) : Outcome :=
  match activate R.program alg args r.store with
  | .error why => { value := .error (why, []), entered, live := r }
  | .ok (frame, σ) =>
    let answer (s : State) : Option Web.Need → Host.Choice := fun need => (need.bind (·.still s.page.page)).getD noon
    let (ended, entered, c) := go R.program (host R.source r.agent) answer budget entered ⟨[frame], [], r.agent, σ, r.state, 0⟩
    let live := { r with store := c.store, state := c.host }
    match ended with
    | .done v => { value := .ok v, entered, live }
    | .stopped why frames =>
      let held := (frames.take 3).filterMap fun
        | .alg id _ locals _ => some s!"{Name.toString id}: {" ; ".intercalate (locals.toList.map (text c.store 4))}"
        | _ => none
      { value := .error (why, frames.filterMap fun | .alg id .. => some id | _ => none), entered, live, held }

def Live.new (R : Ready) : Except String (Live × Entered) :=
  match createAgent R.program M 0 none M.empty with
  | (agent, σ) =>
    let begun : Live := { agent, context := .null, store := σ, state := { page := { global := .ofString "Window", page := { page := {}, events := [], server := [] } } } }
    let one (alg : AlgId) (args : List (Value M)) (live : Live) (entered : Entered) : Except String (Value M × Live × Entered) :=
      let o := live.call R alg args entered 400000000
      match o.value with
      | .ok (.completion t v _) => if Nat.beq t n%"normal" then .ok (v, o.live, o.entered) else .error s!"no realm: an error in {Name.toString alg}"
      | .ok v => .ok (v, o.live, o.entered)
      | .error (why, at_) => .error s!"no realm: {shown why}, in {" < ".intercalate ((at_.take 8).map Name.toString)}"
    do
      let (live, entered) ← Run.Interfaces.ofAnAgent.foldlM (fun (live, entered) first => (·.2) <$> one first [.record agent] live entered) (begun, ({} : Entered))
      let (context, live, entered) ← one n%"Idl.NewRealm" [] live entered
      return ({ live with context }, entered)

/-- The realm behind HTML's style sheets (`Run.Interfaces.readTheStyleSheets`), for a script whose cases ask the cascade: each case begins with the realm that its script leaves, and would read them again. -/
def Live.withStyleSheets (R : Ready) (r : Live) : Except String Live :=
  let o := r.call R n%"Page.ReadTheStyleSheets" [r.context] {} 400000000
  match o.value with
  | .ok _ => .ok o.live
  | .error (why, at_) => .error s!"no style sheets: {shown why}, in {" < ".intercalate ((at_.take 8).map Name.toString)}"

/-- A script in the realm: its completion. -/
def Live.run (R : Ready) (r : Live) (source : String) (entered : Entered) (budget : Nat := 60000000) : Outcome :=
  r.call R n%"Idl.RunScript" [r.context, Run.Interfaces.sourceText source] entered budget

end Run.Operations
