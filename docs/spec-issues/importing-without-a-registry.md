# `importNode()` asks a registry that isn't there whether it is scoped

**Section**: DOM Standard (Review Draft of December 2026), §4.5, `importNode(node, options)`, step 5.3.

**What the text says.** “Let _registry_ be null. … Otherwise: … If _options_[*"customElementRegistry"*] exists, then set _registry_ to it. If _registry_'s is scoped is false and _registry_ is not this's custom element registry, then throw a *"NotSupportedError"* `DOMException`. If _registry_ is null, then set _registry_ to the result of looking up a custom element registry given this.”

**The problem.** With a dictionary that has no `customElementRegistry`, `importNode(node, {})` or `importNode(node, { selfOnly: true })`, _registry_ is still null at the third of these steps, and null has no is scoped. The last step is there for just that case, so it is meant to be reached. The two other places that ask this question say “is non-null” first: `attachShadow()`, step 3, and flattening element creation options, step 3.3 (“If _registry_ is non-null, _registry_'s is scoped is false, and _registry_ is not _document_'s custom element registry, then throw …”).

**What the transcription does.** The step asks whether _registry_ is non-null first (`spec-data/dom/2026-12/corrections.txt`, `importing-without-a-registry`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What browsers do.** Run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2: `document.importNode(node, {})` gives a copy with its three children, and with `{ selfOnly: true }` one without any.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
