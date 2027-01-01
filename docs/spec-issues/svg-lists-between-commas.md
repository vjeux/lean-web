# SVG 2: the list `systemLanguage` is written back with spaces, and the one of an empty text

**In:** [SVG 2, 4.3.5](https://svgwg.org/svg2-draft/types.html#SynchronizingReflectedValues), "Synchronizing reflected values"; [5.6.5](https://svgwg.org/svg2-draft/struct.html#ConditionalProcessingSystemLanguageAttribute), "The 'systemLanguage' attribute".

## What the text says

`systemLanguage` is “a set of comma-separated tokens”, and the `SVGStringList` with this name reflects it. When a program changes the list, the attribute becomes “a string consisting of the strings in serialized elements joined and separated by single U+0020 SPACE characters”. So

```js
const e = document.createElementNS("http://www.w3.org/2000/svg", "rect");
e.setAttribute("systemLanguage", "en, de");
e.systemLanguage.appendItem("fr");
console.log(e.getAttribute("systemLanguage"), e.systemLanguage.length);
```

gives `en de fr` and a list of one token, for the list is synchronized with its attribute at once.

And the tokens of an empty text are none at all, by HTML's and Infra's way to split at commas, and those of `,` are one.

## What browsers do

Asked with `tests/operations/switches.js` on Jan 1 2027:

| | Chromium 159.0.8154.112 | Firefox 162.0.2, WebKit 27.2 |
|---|---|---|
| the program | `en,de,fr` 3 | `en, de, fr` 3 |
| `systemLanguage=""` | one empty token | one empty token |
| `systemLanguage=","` | two empty tokens | two empty tokens |
| an item `a,b` | stays one item | stays one item |

Web-platform-tests asserts the second and the third line (`svg/struct/systemLanguage-parsing.html`, `systemLanguage-dom.html`), and nothing about the first.

## What we do

An empty text has one token, and there is always one token more than there are commas, as web-platform-tests says (`SetOfCommaSeparatedTokens` in `spec-data/svg2/20261006/document.notation`). The list is written back as the text says, with spaces.

## What we suggest

Join the items of `systemLanguage` with a comma and a space, and say that an item that the separator is in stays one.
