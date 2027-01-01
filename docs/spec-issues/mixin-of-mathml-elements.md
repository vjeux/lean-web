# The mixin of MathML's elements has another name in HTML

**Clause**: MathML Core of Jun 24 2025, §2.2.3 DOM and JavaScript, its Web IDL.

**What the text says.**

```webidl
interface MathMLElement : Element { };
MathMLElement includes GlobalEventHandlers;
MathMLElement includes HTMLOrForeignElement;
```

**The problem.** HTML defines no mixin `HTMLOrForeignElement`. The one that is meant, with `dataset`, `nonce`, `autofocus`, `tabIndex`, `focus()` and `blur()`, was `HTMLOrSVGElement` in HTML for years and is `HTMLOrSVGOrMathMLElement` in the review draft of July 2026 (§3.2.6).

**A program.**

```js
typeof document.createElementNS("http://www.w3.org/1998/Math/MathML", "mi").dataset;
```

**What the transcription does.** `idl.txt` of MathML Core has the name of today (`MIXINS` in `crates/notation/src/web/declared.rs`).

**What browsers do.** In Chromium, Firefox and WebKit, in the versions that `external.toml` pins, an `mi` element is a `MathMLElement` with all of these members; they were run on Jan 1 2027.

**Known elsewhere.** The text has an open issue of its own in the same section, which says to rename the mixin and to define `MathMLElement` in HTML.
