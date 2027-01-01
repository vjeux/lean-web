# Punctuation inside a letter

**Clause**: ECMA-402, 13th edition, §10.3.3.2 (CompareStrings), the sentence about [[IgnorePunctuation]].

**What the text says.** With `ignorePunctuation` two strings that differ in their punctuation alone are equal, whatever they are.

**The problem.** A letter can be more than one character: `ch` is one in Czech, and an accent belongs to the letter before it. The collation algorithm finds the letters first and ignores punctuation afterwards (UTS #10 §4, variable weighting), so a hyphen between the two parts them, and what is left without it are two letters where the other string has one.

**A program.**

```js
const compare = (locale, a, b) => new Intl.Collator(locale, { ignorePunctuation: true }).compare(a, b);
print(compare("en", "c-h", "ch"), compare("cs", "c-h", "ch"), compare("en", "a-\u0301", "a\u0301"));
```

**What the transcription does.** The law for a collation asks for the sentence only where the punctuation doesn't part what belongs together (`Intl.LawfulCollator.ignores_punctuation`, whose `joins` says so of two strings). `Intl.Collator` finds the letters first and ignores punctuation afterwards, so every profile prints what the engines print.

**What engines do.** All three print `0 -1 -1`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026. `tests/profiles/punctuation-inside-a-letter.js` has more of these, and [DIFFERENCES.md](../../DIFFERENCES.md) says that every profile does so.

**Known elsewhere.** No report was looked for.
