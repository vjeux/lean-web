# Codes inside the name of a language, in V8

**Clause**: ECMA-402, 13th edition, §12.3.3, steps 6 to 8, and §12.2.3.

**What the text says.** `of` gives the name that the locale has for a code. Where it has none, the fallback `code` gives the code.

**The problem.** The name of a language such as `en-AA` is made of names for its parts, and a region can have none. Then there is no name of the whole, and the text gives `en-AA`. V8 has ICU put the code of such a part in the place of its name. So with the fallback `code` it nearly always has a name, and for the language `und` it is the word `root`. With the fallback `none` it has none, as the text says.

**A program.**

```js
const name = (code, fallback) => new Intl.DisplayNames("en", { type: "language", fallback }).of(code);
print(name("en-AA", "code"), "|", name("xx-US", "code"), "|", name("und-RU", "code"), "|", name("en-AA", "none"));
```

**What the transcription does.** The transcription and the other profiles follow the text. With the profile `v8` the method asks for the name with codes before it gives the code (`spec-data/ecma402/13/corrections.txt`, `intl-names-with-codes`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** Node 26.15.1 (V8 14.6) prints `English (AA) | xx (United States) | root (Russia) | undefined`; SpiderMonkey 162.0.2 and JavaScriptCore 331672@main print `en-AA | xx-US | und-RU | undefined`.

**Known elsewhere.** No report was looked for.
