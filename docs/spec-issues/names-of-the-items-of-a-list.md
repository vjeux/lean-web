# A list in JSON asks ToString for the name of a mathematical value

**Section**: Infra (Review Draft of July 2026) §6 JSON: to convert a JSON-derived JavaScript value to an Infra value, step 2.3.1; to convert an Infra value to a JSON-compatible JavaScript value, step 2.3.2.

**What the text says.** The items of a list are read and written by “! ToString(_index_)” and “! ToString(_i_)”, where _index_ is an item of the range 0 to _length_ − 1 and _i_ is counted from 0.

**The problem.** Both are mathematical values, and ToString (ECMA-262 §7.1.17) is for values of the language. Its last step asserts that what it was given is an Object, which fails. ECMA-262 writes ! ToString(𝔽(_k_)) in all such places.

**A program.**

```js
const rules = document.createElement("script");
rules.type = "speculationrules";
rules.text = '{ "prefetch": [{ "urls": ["/next"] }] }';
document.head.append(rules);
```

**What browsers do.** They read the list. Nothing else could be meant.

**What the transcription does** (`spec-data/infra/2026-07/corrections.txt`, `names-of-the-items-of-a-list`). Both ask for the name of the Number with this value. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported.
