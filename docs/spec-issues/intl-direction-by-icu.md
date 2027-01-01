# The direction of a locale, by engine

**Clause**: ECMA-402, 13th edition, §15.5.16.

**What the text says.** The direction of the text in a locale is that of its script, or of the likely one. Where that is not known, there is none: the value is *undefined*.

**The problem.** V8 and JavaScriptCore have a direction for every locale, from two functions of ICU. The one that V8 calls goes by the script, and says left to right for what it does not know. The other goes by the layout in the locale data of ICU, which has few locales: of the 286 codes of two and three letters whose script runs from right to left, JavaScriptCore has 261 as left to right.

**A program.**

```js
const direction = (tag) => new Intl.Locale(tag).getTextInfo().direction;
print(direction("dv"), direction("az-Arab"), direction("xx"), direction("ckb-US"));
```

**What the transcription does.** The transcription, `test262` and `spidermonkey` follow the text. With the profile `v8` it is the direction of the script, or left to right, and with `javascriptcore` that of the layout in the data that ICU opens for the locale, or left to right (`spec-data/ecma402/13/corrections.txt`, `intl-direction-by-icu`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** SpiderMonkey 162.0.2 prints `rtl rtl undefined rtl`, Node 26.15.1 (V8 14.6) `rtl rtl ltr rtl`, and JavaScriptCore 331672@main `ltr ltr ltr rtl`.

**Known elsewhere.** No report was looked for.
