# V8's list of time zones

**Clause**: ECMA-402, 13th edition, §6.5.2 and §8.3.2.

**What the text says.** `Intl.supportedValuesOf("timeZone")` has the primary identifiers of all available named time zones, which are those of the time zone database, and `UTC` is one of them.

**The problem.** V8 has ICU's own names of the zones, and only of those that ICU's data have in a country: its list is just that, name for name (seen in its `intl-objects.cc` on Jan 1 2027, and confirmed by comparing the two lists). So the list has `Asia/Calcutta` for `Asia/Kolkata`, for the locale data keep a name for good, and it has neither `UTC` nor `Etc/GMT+5`.

**A program.**

```js
const zones = Intl.supportedValuesOf("timeZone");
print(zones.length, "|", ["Asia/Kolkata", "Asia/Calcutta", "Etc/GMT+5", "UTC"].filter((name) => zones.includes(name)).join());
```

**What the transcription does.** The transcription and the other profiles follow the text. With the profile `v8` the list is that of ICU's data for the time zone database 2026e (`spec-data/ecma402/13/corrections.txt`, `intl-zones-in-regions`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it. What a formatter calls its zone is [another page](intl-zone-of-a-formatter.md).

**What engines do.** Node 26.15.1 (V8 14.6) prints `418 | Asia/Calcutta`; SpiderMonkey 162.0.2 and JavaScriptCore 331672@main print `445 | Asia/Kolkata,Etc/GMT+5,UTC`.

**Known elsewhere.** No report was looked for.
