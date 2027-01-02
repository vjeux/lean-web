# A part that says something of both dates of a range, behind the last one

**Clause**: ECMA-402, 13th edition, §11.5.9, step 19.3, and Temporal's chapter about it (`sec-partitiondatetimerangepattern`, step 20.3).

**What the text says.** The pattern of a range is a list of parts, and each part says whose it is: of the first date, of the last one, or of both. A part of both is written with the first date. The words are not here (spec 003 FR14).

**The problem.** The locale data have one pattern for both dates, and the last one begins where a field comes for the second time (UTS #35 Part 4, `#intervalFormats`). What stands behind that and comes once, such as the year of `MMM d–d, y`, says something of both dates, and ICU writes it with the last one, since it is in the pattern of that one. The two dates can have other values there: a range of hours in Spanish with the name for that time of the day has no pattern of its own for two names. Then `1–10 de la mañana` is from one o'clock to ten in the morning, and by the step it would be `1–10 de la madrugada`, which ten o'clock is not in.

**A program.**

```js
const parts = (locale, options, first, last) => new Intl.DateTimeFormat(locale, { timeZone: "UTC", hour12: true, ...options }).formatRangeToParts(first, last).map((part) => part.source + ":" + part.value).join("|");
print(parts("es", { hour: "numeric", dayPeriod: "long" }, 36e5, 36e6));
print(new Intl.DateTimeFormat("es", { hour: "numeric", dayPeriod: "long", hour12: true, timeZone: "UTC" }).formatRange(36e5, 36e6));
```

**What the transcription does.** The transcription has the step as it is. In what is generated a part of a range pattern has one more field where it stands in the pattern of the last date, and is written with that one then; it keeps the name `shared` (`intl-shared-parts-of-the-end` in the `corrections.txt` of `spec-data/ecma402/13` and of `spec-data/ecma262/temporal-intl`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `startRange:1|shared:–|endRange:10|shared: |shared:de la mañana` and `1–10 de la mañana`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Jan 2 2027. So do V8 and JavaScriptCore for 18,423 ranges, each of the 2,047 sets of fields in one of six languages with nine differences between the two times.

**Known elsewhere.** No report was looked for.
