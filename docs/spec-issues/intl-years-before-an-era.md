# The years before the first one of an era

**Clause**: ECMA-402, 13th edition, §11.5.5, steps 15.6.4, 15.6.9 and 15.8.2, and §11.5.12.

**What the text says.** A year that is 0 or less is subtracted from 1 before it is written, in every calendar. So the year before the first one is 1. A year in the form *"2-digit"* has the last two digits of its text, and the year of ISO 8601 beside the name of a year in a cycle has no form but *"numeric"*.

**The problem.** Two years get the same text. The Persian calendar has one era, which begins with its first year, in 622. By the step, `1 AP` is that year and the one before it. The step is right for an era that counts backwards: the year 0 of the Gregorian calendar is 1 BC, and the name of that era goes with the number. Where a year stays below 1, its last two digits leave out its sign: `21 AP` for the year −3621 and for the year 21.

**A program.**

```js
const year = (calendar, y) => new Intl.DateTimeFormat("en", { calendar, era: "short", year: "numeric", timeZone: "UTC" }).format(new Date(0).setUTCFullYear(y, 6, 1));
print(["persian", "indian", "buddhist"].map((calendar) => [-700, 0, 621, 622, 623].map((y) => year(calendar, y)).join(", ")).join("; "));
print(year("gregory", 0), year("roc", 1911));
print([-3000, -5].map((y) => new Intl.DateTimeFormat("en", { calendar: "persian", year: "2-digit", timeZone: "UTC" }).format(new Date(0).setUTCFullYear(y, 6, 1))).join(", "), new Intl.DateTimeFormat("en", { calendar: "chinese", year: "2-digit", month: "numeric", timeZone: "UTC" }).format(new Date(0).setUTCFullYear(7, 6, 1)));
```

**What the transcription does.** The transcription has the step as it is. In what is generated, it is done only where the era of the day counts backwards (`spec-data/ecma402/13/corrections.txt`, `intl-years-before-an-era`). Which eras do is in Unicode's locale data, `calendarData`: they have an `end` and no `start`. These are the one before Christ (`bce`), that before the Republic of China (`broc`), and that before the Hijra (`bh`). Every other era has a `start`, and the years before the first of these go on below 1. A negative year of two digits has its sign and the last two digits of its amount, and a year of ISO 8601 with a name beside it has two digits at least where the pattern of the locale data has two letters for it. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `-1321 AP, -621 AP, 0 AP, 1 AP, 2 AP; -778 Śaka, -78 Śaka, 543 Śaka, 544 Śaka, 545 Śaka; -157 BE, 543 BE, 1164 BE, 1165 BE, 1166 BE`, `1 BC 1 B.R.O.C.`, and `-21 AP, -26 AP` with `6/07` in V8 and JavaScriptCore and `5/07` in SpiderMonkey, which has another new moon there: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026, in 16 calendars and 28 years of each. In two calendars each does something else, here for the years 621 of the Islamic and 283 of the Coptic one (`years-before-an-era` in [disagreements.md](../disagreements.md)):

| Calendar | V8 | SpiderMonkey | JavaScriptCore | Here |
|---|---|---|---|---|
| `islamic-civil`, `islamic-tbla`, `islamic-umalqura` | `-1 AH` | `-1 AH` | `2 Before Hijra` | `2 BH`, by the era that the locale data have |
| `coptic` | `2`, with an empty name of an era | `-1 AM` | `2 Anno Martyrum` | `-1 AM`, for the data have one era |

**Known elsewhere.** Nothing was found with a search by keyword on Dec 31 2026.
