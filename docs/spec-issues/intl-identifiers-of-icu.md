# What ICU makes of a language tag

**Clause**: ECMA-402, 13th edition, §6.2.2, §9.2.1, step 7.c, §12.5.1, step 1.c, §15.1.1, steps 8 and 13, §15.3.2, §15.3.9, §15.3.10 and §15.3.15.

**What the text says.** A language tag has one canonical form, and that is the one of UTS #35 (Part 1, Annex C), which goes by the aliases of the locale data. An Intl.Locale keeps that tag, and all its parts are read from it.

**The problem.** V8 and JavaScriptCore have the canonical form from ICU. That library reads a tag into an identifier of its own, and writes a tag from one again. At either step it replaces some old codes by tables in its sources, which are other ones than the aliases of the locale data: some are of a registry of September 2018, and some are for whole tags such as `sgn-US`. V8 goes by the aliases in between, and JavaScriptCore does not. An Intl.Locale keeps the identifier, and not the tag, so its parts need not be those of the tag.

**A program.**

```js
const old = new Intl.Locale("iw-FX");
print(old.toString(), old.baseName, old.language, old.region);
print(Intl.getCanonicalLocales(["sh", "tl", "en-SU", "sv-aaland", "en-US-posix"]).join());
print(new Intl.Locale("en-US-posix").variants, new Intl.Locale("tl").maximize().toString());
```

**What the transcription does.** The transcription, `test262` and `spidermonkey` follow the text. With the profiles `v8` and `javascriptcore` an Intl.Locale keeps ICU's identifier, a tag is written from it wherever a program gets one, and `tw` stays `tw` in a list of locales of V8 (`spec-data/ecma402/13/corrections.txt`, `intl-identifiers-of-icu`; `lean/Intl/Locale/Codes.lean`, with the tables of ICU's `uloc.cpp`, `uloc_tag.cpp` and `langInfo.txt`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** SpiderMonkey 162.0.2 follows the text: `he-FR he-FR he FR`, `sr-Latn,fil,en-RU,sv-AX,en-US-posix` and `posix fil-Latn-PH`. JavaScriptCore 331672@main prints `he-FR he-FR iw FX`, `sh,tl,en-SU,sv-aaland,en-US-u-va-posix` and `posix fil-Latn-PH`. Node 26.15.1 (V8 14.6) prints `he-FR he-FR he FR`, `sr-Latn,fil,en-RU,sv-AX,en-US-u-va-posix` and `undefined fil-Latn-PH`, for it has no `variants`. Of 6,984 tags that were made with every alias of the locale data on Jan 1 2027, JavaScriptCore has another form than the text for 2,768, and V8 for 8.

**Known elsewhere.** ICU says of its first table that it is from IANA's registry of September 2018. No report to the engines was looked for.
