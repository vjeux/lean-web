# A range that starts in a processing instruction is parsed without its parent

**Section**: HTML (Review Draft of July 2026) §8.5.7 The `createContextualFragment()` method, steps 4 to 6.

**What the text says.** The context for parsing is the start node of the range when that is an element, its parent when it is a `Text` or a `Comment`, and otherwise a new `body` element.

**The problem.** A processing instruction is character data like these two (DOM §4.13), and it has a parent, too, but the text goes on with a `body`. So markup that only stands in a table loses its tags there, and not beside it.

**A program.**

```js
const row = document.createElement("tr");
row.append(document.createProcessingInstruction("a", "b"));
const range = document.createRange();
range.setStart(row.firstChild, 0);
console.log(range.createContextualFragment("<td>x").firstChild.nodeName);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `TD`. They were run on Jan 1 2027. Read as written, it is `#text`.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `context-of-a-range-in-a-processing-instruction`). Step 5 asks for character data of any kind. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported. The living standard has the same words on Jan 1 2027.
