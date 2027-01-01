# Plan: CSS

How spec 022 is built: in which order its texts are written, what the base is that all of them use, and how two agents share the work.

## The order

1. **The base**, both halves need it: `css-syntax-3`, `css-values-4`, `css-cascade-5` and `css-cascade-6` (written), `selectors-4`, `css-variables-1`, `css-nesting-1`, `css-namespaces-3`, `css-style-attr`.
2. **A, layout and text**: CSS 2, display, the box model, sizing, flex, grid, alignment, tables, positioning, multi-column, fragmentation, inline layout, text and its decoration, fonts, writing modes, ruby, lists and counters, generated content, logical properties, overflow, paged media, rhythm, gaps, anchors, containment, scroll snap and anchoring, exclusions, round displays, the layout API, scrollbars, overscroll, the viewport.
3. **B, all else**: `compositing`, `css-animation-worklet-1`, `css-animations-1`, `css-animations-2`, `css-backgrounds`, `css-backgrounds-4`, `css-borders`, `css-color`, `css-color-5`, `css-color-adjust-1`, `css-color-hdr`, `css-conditional-3`, `css-conditional-4`, `css-conditional-5`, `css-easing-1`, `css-easing-2`, `css-env-1`, `css-font-loading-3`, `css-forms-1`, `css-highlight-api-1`, `css-images`, `css-images-4`, `css-link-params-1`, `css-masking`, `css-mixins-1`, `css-nav-1`, `css-paint-api-1`, `css-properties-values-api-1`, `css-pseudo-4`, `css-shapes`, `css-speech-1`, `css-transforms`, `css-transforms-2`, `css-transitions-1`, `css-transitions-2`, `css-typed-om-1`, `css-ui-3`, `css-ui-4`, `css-values-5`, `css-view-transitions-1`, `css-view-transitions-2`, `css-will-change-1`, `cssom-1`, `cssom-view-1`, `fill-stroke-3`, `geometry`, `intersection-observer`, `mediaqueries-4`, `mediaqueries-5`, `motion-1`, `pointerevents`, `resize-observer-1`, `scroll-animations-1`, `selectors-5`, `web-animations-1`, `web-animations-2`.

Each text is written as a whole before the next (`docs/notation.md`, “Writing sentences”). `cargo xtask next <lane>` shows what is left.

**Where to begin with B:** CSSOM §6.2, “create”, “add” and “remove a CSS style sheet”. HTML's `style` elements stop there, and 39 of WPT's tests of the tree builder with them. Their names are `CreateACSSStyleSheet`, `AddACSSStyleSheet(sheet)` and `RemoveACSSStyleSheet(sheet)`; HTML's steps call them.

An operation has one name in all texts: a program with two texts that both define a name doesn't link, and only the suites `idl` and `operations` say so.

## What there is before a text is written

- **Marks.** `marks.txt` of a text says which of its paragraphs ask for nothing. `css-animation-worklet-1` and `css-box-3` have none yet.
- **Tables.** `tables.notation` has the rows of the property definition tables and the productions of the value grammars, as `notation web lists` takes them from the page. Steps look a row up by the name of a column: `#tableValue(~css-align-3-properties~, "Name", name, "Initial")`. CSS 2 has its properties in another form of table, which the reader doesn't take yet.

## What the base gives

| What | Where |
|---|---|
| A style sheet as rules, and a string as tokens or component values, with the text's recovery from errors | `spec-data/css-syntax-3/`: `ParseAStylesheet`, `ParseABlocksContents`, `ParseADeclaration`, `ParseAListOfComponentValues` |
| What a token, a function, a block, a declaration and a rule are | the first comment of its `phrasebook.txt` |
| What is valid “in the current context” | the text “intentionally does not specify” how that is passed around. Here a token stream has an algorithm that says it (`PutIntoAContext`, `IsValidInTheCurrentContext`), and without one everything is valid. `ParseACSSStylesheet` gives it `IsValidInAStylesheet` |
| An+B | `ParseAnAnPlusB`, `SerializeAnAnPlusBValue`, `IsRepresentedByAnPlusB` |

`IsCustomPropertyNameString` stands in `css-syntax-3` until `css-typed-om-1`, whose definition it is, is written.

| What a grammar takes from a list of component values, also by the name of a type or a property of any text | `spec-data/css-values-4/`: `MatchAgainstTheGrammar(values, grammar)`, behind `ParseSomethingAccordingToACSSGrammar(input, grammar)`. `grammars.notation` has the grammars of all texts in one table, which `notation web lists` writes: the newest text that says one counts, and “New values” are added |
| What comes of it | the first comment of `matching.notation`: a keyword is the enum with its name in small letters, a number a mathematical value, and there are `percentage`, `dimension`, `function value`, `url value` and `math function`. A grammar that can have several values gives a List, and so does a type in it |
| Math functions: their types, their simplification, their text again, and what two values are together | `TheValueOfAMathFunctionFor`, `TheComputedValueOfAMathFunction(function, element, property, whole)`, `SerializeANumericCSSValue`, `InterpolatedValue`, `AddedValue` |
| What a property has in its table: its initial value, whether it is inherited, and the lines about computed values, percentages and animation | `css-properties`, beside `css-cascade-5`: 706 properties of all texts, each by the newest text that fills its cells in. `TheInitialValueFor(property, element)`, `IsAnInheritedProperty(property)` |
| The value of a property for an element | `TheSpecifiedValueFor(element, property)` by the cascade and by inheritance, and `TheComputedValueOf(element, property)`, which an element keeps once it was asked for. A property whose line “Computed value” says more than all have in common says it in its own text |
| Which declaration wins | `TheDeclarationsThatApplyTo(element)` gives them as `declared value` with its origin, context, layer, specificity, scope and order; `TheOutputOfTheCascade` sorts them |
| `@layer`, `@import`, `@scope` | `layers.notation`, `imports.notation` and `css-cascade-6`'s `cascade.notation` |
| Which elements a selector matches, and how specific it is | `spec-data/selectors-4/`: `ParseASelectorList(values, context)`, `MatchASelectorAgainstAnElement`, `TheSpecificityWithWhichTheSelectorsMatch`; a rule within others has its selectors by `TheSelectorsOfAStyleRuleWithin` (`css-nesting-1`) |
| `var()` and custom properties | `css-variables-1`: a declared value with `var()` is an `unsubstituted value`, and `TheSpecifiedValueWithoutVariables(element, property)` has it replaced. A shorthand with `var()` gives one to each of its longhands |
| How long `em`, `ch`, `lh`, `vw` and their like are | `TheUsedLengthOfOne(unit, element, property)` |

`lean/Web/CssSyntaxRun.lean` runs these steps on a text and shows what they give; `CssSyntaxTest.lean` has the cases. `CssValuesRun.lean` and `CssValuesTest.lean` are the same for CSS Values 4, and `CssCascadeRun.lean` and `CssCascadeTest.lean` for the cascade. What the browsers answered to the pages of `tests/profiles/css/` is the suite `css`, `cargo xtask conformance css`: the compiled program `lean-web-css` (`lean/Web/CssMain.lean`) answers it, and a page joins it in `crates/css-tests/src/suite.rs`. What asks for a tree of elements goes through DOM and is in `tests/operations/`: `selectors.js` by `querySelectorAll()`, and `cascade.js` by `cascaded(css, markup, name)`, which has the steps of the cascade with one style sheet (`lean/Run/Operations.lean`).

**Not there yet, and called:**

| Operation | Comes with |
|---|---|
| `TheMetricOfTheFirstAvailableFont`, `TheAdvanceMeasureOfAGlyph` | `css-fonts-4` with the fonts' tables |
| `TheSizeOfTheInitialContainingBlockOf` | CSS 2, §10.1 |
| `SerializeTheComponentValue` | `cssom-1`, §6.7.2 |
| `TheTypeOfAFunctionOfAnotherText`, `TheNumericValueOfAFunctionOfAnotherText` | `css-values-5`: `attr()`, `progress()` and their like in a calculation |
| `ApplyTheURLRequestModifierStepsOf` | `css-values-5`, §5 |
| `TheStyleSheetsThatApplyAround`, `TheStyleSheetOfAnImport`, `TheRulesOfAStyleSheetObject`, `TheOwnerNodeOf`, `ParseAMediaQueryList` | `cssom-1` |
| `TheLonghandsOf`, `TheExpansionOfAShorthand`, `TheValueWithoutLegacyAliases`, `TheInitialValueInProse`, `DoesAPropertyApplyTo`, `TheUsedValueOf` | each property with its text |
| `IsAConditionalGroupRule`, `IsTheConditionOfARuleTrue`, `IsAnElementSensitiveRule`, `IsASupportsConditionTrue`, `IsASupportedDeclaration`, `DoesAMediaQueryListMatch` | `css-conditional-3` to `-5` and `mediaqueries-5` |
| `TheDeclaredValuesOfAnimationsOf` | `css-animations-1`, `css-transitions-1` and `web-animations-1` |
| `ThePresentationalHintsOf` | HTML, §15.2, and SVG 2, §6.6 |
| `IsAValidPropertyDeclaration`, `IsAValidAtRule`, `IsAnAtRuleWithoutStyleRules`, `IsAValidRuleOf`, `HasDescriptors`, `IsAValidDescriptor` | each at-rule with its text, B's with B |

## The table of all properties

`css-properties`, which `notation web lists` writes beside `css-cascade-5` from the tables of all texts: the latest text that fills a cell in counts, and one that only says “see individual properties” or “same as” another one doesn't. The grammars stand in `css-grammars`, beside `css-values-4`. Nobody writes a list of properties: a module brings its own with its tables. Where a table says “see individual properties”, a sentence of the module says more, and its steps are found by the property's name.
