# The time zone of a formatter, by engine

**Clause**: ECMA-402, 13th edition, §6.5.2 and §11.1.2, as Temporal's chapter about ECMA-402 changes it (`sec-createdatetimeformat`, step 31.1; `sec-intl.datetimeformat.prototype.resolvedoptions`).

**What the text says.** A formatter keeps the name of the time zone that it was given, in the letters of the time zone database. ECMA-402 alone takes the primary name of the zone.

**The problem.** All three engines have Temporal, and only JavaScriptCore does as its chapter says. SpiderMonkey takes the primary name. V8 takes the name that ICU has for the zone, which is the one of the locale data: these keep a name for good, `Asia/Calcutta`, where the database has changed it. ICU also has 40 names that the database lacks, such as `PST` and `SystemV/EST5`, and a formatter of V8 knows them; Temporal does not there. For Greenwich V8 has some names by itself.

**A program.**

```js
const zone = (timeZone) => new Intl.DateTimeFormat("en", { timeZone }).resolvedOptions().timeZone;
print(zone("Asia/Kolkata"), zone("US/Pacific"), zone("Etc/GMT"), zone("EST5EDT"));
```

**What the transcription does.** The transcription, `test262` and `javascriptcore` follow the text of Temporal; JavaScriptCore has two of ICU's own names beside those of the database, in formatters and in Temporal, `US/Pacific-New` and `Canada/East-Saskatchewan`. With the profiles `v8` and `spidermonkey` the formatter asks for its name of the zone, and `resolvedOptions` for the one that it shows (`spec-data/ecma262/temporal-intl/corrections.txt`, `intl-zone-of-a-formatter`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it. V8's list of time zones is [another page](intl-zones-in-regions.md).

**What engines do.** Node 26.15.1 (V8 14.6) prints `Asia/Calcutta America/Los_Angeles UTC EST5EDT`, SpiderMonkey 162.0.2 `Asia/Kolkata America/Los_Angeles UTC America/New_York`, and JavaScriptCore 331672@main `Asia/Kolkata US/Pacific Etc/GMT EST5EDT`.

**Known elsewhere.** No report was looked for.
