# An element that the parser inserts is not on the stack yet

**Section**: HTML (Review Draft of July 2026) §13.2.6.1 “insert a foreign element”, steps 3 and 4, beside §2.1.4, the insertion steps, step 4, and §4.2.6.

**What the text says.** The parser inserts an element and pushes it onto the stack of open elements afterwards: “If _onlyAddToElementStack_ is false, then run insert an element at the adjusted insertion location with _element_”, and then “Push _element_ onto the stack of open elements so that it is the new current node”. The insertion steps run within the first of the two, and ask whether the element “is not on the stack of open elements of an HTML parser”. So does the block of a `style` element, which is updated when the element “is not on the stack of open elements of an HTML parser or XML parser, and it becomes connected”.

**The problem.** While the insertion steps run, no element of the parser is on its stack. Read as written, the block of each `style` element is updated twice: empty, when its start tag is read, and once more at its end tag. A page would hear two `load` events for one block. And a link that waits for an element (`rel=expect`) would be content with its start tag.

**What browsers do.** `<style onload="log('load')">a { }</style>` logs `load` once in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit. Firefox and WebKit render a page with `<link rel=expect href="#a" blocking=render>` only when the element with that ID is whole. Chromium draws a document that `document.write()` makes at once, so the same page shows nothing there. Run on Jan 2 2027.

**What the transcription does.** An element that the parser is about to push counts as being on its stack. The correction is in `spec-data/html/2026-07/corrections.txt`.

**Known elsewhere.** Not looked for yet.
