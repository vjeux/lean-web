# The calendars `islamic` and `islamic-rgsa`, in V8

**Clause**: ECMA-402, 13th edition, §8.3.2 (`Intl.supportedValuesOf`), with the proposal "Intl era and monthCode" (`sec-createdatetimeformat`) and Temporal (`sec-temporal-handledatetimetemporaldate` and the four places like it).

**What the text says.** The calendar `islamic` does not say which of the Hijri calendars it is, and a formatter takes `islamic-tbla` for it. The list of calendars has the three whose rules are known, and neither `islamic` nor `islamic-rgsa`. A formatter takes a date of Temporal that has its own calendar, or for some kinds that of ISO 8601.

**The problem.** V8 has the calendars of ICU, where both are calendars of their own. Their months begin on the day behind a new moon, which ICU reckons for each month. A formatter keeps their names, and `Intl.supportedValuesOf` lists them. Temporal refuses both, so that a formatter of `islamic` would take no date of a Hijri calendar: V8 lets it take those of the other three. The two have the same dates, which are in some months a day away from those of `islamic-tbla`. Near the end of a month the date goes by the instant besides, so that a day in a zone east of Greenwich can begin in one month and end in the next.

**A program.**

```js
const day = (calendar, time) => new Intl.DateTimeFormat("en", { calendar, year: "numeric", month: "numeric", day: "numeric", timeZone: "UTC" }).format(time);
print(new Intl.DateTimeFormat("en", { calendar: "islamic" }).resolvedOptions().calendar, Intl.supportedValuesOf("calendar").filter((name) => name.startsWith("islamic")).join());
print(["islamic", "islamic-tbla", "islamic-civil"].map((calendar) => day(calendar, 1728000000000)).join(" | "));
```

**What the transcription does.** The transcription and the other profiles follow the text. With the profile `v8` a formatter keeps both calendars, the list has them, and a formatter of `islamic` takes those dates of Temporal (`intl-hijri-by-moon` in the `corrections.txt` of `spec-data/ecma402/13`, `spec-data/ecma262/temporal-intl` and `spec-data/ecma262/era-monthcode-intl`). Their days are found as ICU finds them (`EcmaEngine.Calendars.ByIcu`, with links to its files). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** Node 26.15.1 (V8 14.6) prints `islamic islamic,islamic-civil,islamic-rgsa,islamic-tbla,islamic-umalqura` and `4/2/1446 AH | 4/1/1446 AH | 3/30/1446 AH`; SpiderMonkey 162.0.2 and JavaScriptCore 331672@main print `islamic-tbla islamic-civil,islamic-tbla,islamic-umalqura` and `4/1/1446 AH | 4/1/1446 AH | 3/30/1446 AH`. Of the 36,525 days from 1950 to 2049, V8 has 739 with another date at midnight of the zone `Etc/GMT-14` than at noon of UTC, and none at midnight of UTC.

**Known elsewhere.** No report was looked for.
