# Steps that no method has say “this”

**Section**: DOM Standard (Review Draft of December 2026), §4.5, the internal `createElementNS` steps, step 2.

**What the text says.** “The internal `createElementNS` steps, given _document_, _namespace_, _qualifiedName_, and _options_, are as follows: … Let _registry_ and _isValue_ be the result of flattening element creation options given _options_ and this.”

**The problem.** The steps take a document, and are no method, so nothing says what “this” is. `createElementNS()` runs them with its own document, and there the two are the same. `DOMImplementation`'s `createDocument()` runs them with the new document, and its own “this” is no document, which is what flattening element creation options takes: “given _options_ (a string or an `ElementCreationOptions` dictionary) and _document_ (a document)”.

**What the transcription does.** The step gives _document_ (`spec-data/dom/2026-12/corrections.txt`, `this-in-internal-steps`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What browsers do.** Run on Dec 30 2026 in Chromium 159, Firefox 162 and WebKit 27.2: `document.implementation.createDocument("urn:x", "a:b", null).documentElement` is there, its `ownerDocument` is the new document, and its `customElementRegistry` is null, which is what the new document has. `document.createElementNS("urn:x", "a:b").customElementRegistry` is the registry of the window.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
