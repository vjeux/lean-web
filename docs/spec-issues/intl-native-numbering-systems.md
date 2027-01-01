# The native digits of a locale

**Clause**: ECMA-402, 13th edition, §15.5, NumberingSystemsOfLocale, step 3.d.

**What the text says.** `getNumberingSystems()` of a locale gives a list with one numbering system: the first of those that the locale data has for it, which is the one that it writes numbers with unless somebody asks for another.

**The problem.** The text is clear, and so are the engines. test262 asks for more since December 3 2026 (`intl402/Locale/prototype/getNumberingSystems/selected-outputs.js`): for `ar` the list has to begin with `latn` and to have `arab`, too, and for `hi` `latn` and `deva`; for `en` it is `latn` alone, and for `ar-SA` `arab` alone.

**A program.**

```js
new Intl.Locale("ar").getNumberingSystems();
```

**What the locale data have.** The test names the files of Arabic and Hindi, where a locale has a default numbering system and its native digits (UTS #35 Part 3, `#otherNumberingSystems`). The default one and behind it the native one, where that is another, is what the test asks for in all four locales:

| Locale | The default | The native digits |
|---|---|---|
| `ar` | `latn` | `arab` |
| `ar-SA` | `arab` | `arab`, which it has from `ar` |
| `en` | `latn` | `latn`, which it has from the root |
| `hi` | `latn` | `deva` |

**What the transcription does.** The transcription and the profiles `v8`, `spidermonkey` and `javascriptcore` follow the text. With the profile `test262` the list has the native digits behind the default (`corrections.txt` of ECMA-402, `intl-native-numbering-systems`), because that profile does what test262 asserts; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three give `latn` alone for `ar` and `hi`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** The step came with [tc39/ecma402#942](https://github.com/tc39/ecma402/pull/942), “Normative: Intl Locale info”, on February 19 2026, and has not changed since, as of commit 23eeef2b of December 29 2026. Nobody has searched the issues of test262 yet.
