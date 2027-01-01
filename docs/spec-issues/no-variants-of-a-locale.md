# `variants` of an Intl.Locale, by engine

**Clause**: ECMA-402, 13th edition, §15.1.2, step 8, and §15.3.23.

**What the text says.** An Intl.Locale has an accessor `variants`, and its constructor an option of that name.

**The problem.** Not every engine has it yet, and each engine's profile has what its engine ships turned on (spec 010 FR10).

**A program.**

```js
const locale = new Intl.Locale("de-1996", { variants: "1901" });
print("variants" in Intl.Locale.prototype, locale.toString());
```

**What the transcription does.** The transcription and all other profiles have both. With the profile `v8` a realm has no such accessor, and the constructor does not read the option (`spec-data/ecma402/13/corrections.txt`, `no-variants-of-a-locale`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** Node 26.15.1 (V8 14.6) prints `false de-1996`. SpiderMonkey 162.0.2 and JavaScriptCore 331672@main print `true de-1901`.

**Known elsewhere.** This is no mistake of the text.
