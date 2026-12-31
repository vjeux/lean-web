# Four methods of `TreeWalker` give nothing

**Section**: DOM Standard (Review Draft of December 2026), §6.2, `firstChild()`, `lastChild()`, `nextSibling()` and `previousSibling()`.

**What the text says.** “The `firstChild()` method steps are to traverse children with this and *"first"*.” The other three say the same of their neighbours: “traverse children with this and *"last"*”, “traverse siblings with this and *"next"*”, “traverse siblings with this and *"previous"*”.

**The problem.** None of them says that the method returns what these steps return. The IDL declares `Node? firstChild()` and so on, and the steps of “traverse children” and “traverse siblings” end with “return _node_” or “return null”, which nobody takes then. A method whose steps return nothing has no value that Web IDL could convert to `Node?`. Everywhere else the text says it: “return the result of …”.

**What the transcription does.** Each of the four returns the result (`spec-data/dom/2026-12/corrections.txt`, `result-of-traversing-children`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What browsers do.** Run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2: for a walker on `<r><a>t</a><b/><c/></r>`, `firstChild()` gives `a`, then `nextSibling()` gives `b`, `lastChild()` of the root gives `c`, and `previousSibling()` gives `b`. Where there is no such node, each gives null.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
