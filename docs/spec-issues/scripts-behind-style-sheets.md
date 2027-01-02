# Which scripts wait for a style sheet

**Section**: HTML (Review Draft of July 2026) §4.2.7 “contributes a script-blocking style sheet”; §4.2.6 “update a `style` block”, steps 2 and 7, and the steps once the critical subresources are there, steps 1 and 4.3.

**What the text says.** An element contributes a script-blocking style sheet when, among others, “the last time the event loop reached step 1, _el_'s root was that `Document`”. Such an element goes into its document's script-blocking style sheet set when its block is updated, and comes out in the task that fires its `load` event, which begins with “Assert: _element_'s node document's script-blocking style sheet set contains _element_”.

**The problem.**

- A `style` element that the parser has made since the last turn of the event loop doesn't count by this sentence. So a script right behind it runs before the sheets that the block imports are there, unless a file was fetched in between, and then the same script waits.
- Where an element does count, its block goes into the set also when it imports nothing. Then a script behind it waits for a task that fires `load`, and no browser lets it.
- A block that is updated twice has two such tasks. The first takes the element out, and the assertion of the second is false. The same happens when the element's `media` comes to match between the two.

**What browsers do.** A page with `<style id=s onload="log('load')">a { }</style><script>log("script")</script>` logs `script` and then `load` in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit. With `@import "/i.css";` in the block the script runs when the imported rules are there, in all three: `s.sheet.cssRules[0].styleSheet.cssRules.length` is 1. Firefox fires `load` before it, and the other two behind it, so the order of these two is no answer. A block whose text a script changes twice has its `load` events without an error in each. Run on Jan 2 2027.

**What the transcription does.** As the browsers: an element counts when its root is the document now; it is in the set as long as its style sheet waits for others; and the task of a style sheet that is no longer the element's takes nothing out. The corrections are in `spec-data/html/2026-07/corrections.txt`.

**Known elsewhere.** Not looked for yet.
