# Escaping a string does not say what it gives

**Section**: HTML (Review Draft of July 2026) §13.3 Serializing HTML fragments, escaping a string.

**What the text says.** Five steps replace characters in the string, and none returns it. The serialization appends the value “escaped as described below”.

**The problem.** The algorithm has no result, so whoever calls it is given nothing. What is meant is the string with all of these replacements.

**A program.**

```js
const p = document.createElement("p");
p.append("<&");
console.log(p.innerHTML);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `&lt;&amp;`. They were run on Jan 1 2027.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `result-of-escaping-a-string`). A step behind the last one returns the string. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported. The living standard has the same words on Jan 1 2027.
