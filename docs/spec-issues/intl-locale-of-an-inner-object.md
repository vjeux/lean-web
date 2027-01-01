# The locale of an object inside of another one

**Clause**: ECMA-402, 13th edition, §18.1.1, step 17, and §13.5.14, step 6.

**What the text says.** An Intl.RelativeTimeFormat makes an Intl.PluralRules for its locale, and an Intl.DurationFormat an Intl.ListFormat. Each of the two looks for that locale among its own ones, as if a program had asked for it.

**The problem.** §9.1 lets each service have its own locales. Where the inner service does not have the locale of the outer one, the plural rules or the list are those of another locale, and the text is in two languages. V8 is the engine whose services differ: it has Low German, `nds`, for dates, numbers and durations, and not for plurals and lists.

**A program.**

```js
const duration = { hours: 1, minutes: 2, seconds: 3, milliseconds: 4 };
print(new Intl.DurationFormat("nds", { style: "narrow" }).format(duration));
print(new Intl.ListFormat("nds", { type: "unit", style: "narrow" }).resolvedOptions().locale);
```

**What the transcription does.** The transcription and the other profiles follow the text, and there both are the same, for their services have the same locales. With the profile `v8` the inner object has the locale of the outer one, its plural rules and its words for lists (`spec-data/ecma402/13/corrections.txt`, `intl-locale-of-an-inner-object`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** Node 26.15.1 (V8 14.6) prints `1 h, 2 min, 3 s, 4 ms`, with the commas of Low German, and then `en-US`, whose narrow lists have none. Of 42 such objects that were made in 21 locales on Jan 1 2027 it has the locale of the outer one in all. In SpiderMonkey 162.0.2 and JavaScriptCore 331672@main every locale that one service has the others have, too, but for Intl.Collator.

**Known elsewhere.** No report was looked for.
