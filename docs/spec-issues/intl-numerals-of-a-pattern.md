# Numerals that a pattern of a date asks for

**Clause**: ECMA-402, 13th edition, §11.5.5, step 15.6.8 (16.6.8 in Temporal's chapter).

**What the text says.** A number of a date in the forms *"numeric"* and *"2-digit"* is written by a NumberFormat with the numbering system of the formatter, whichever format it is for.

**The problem.** Locales write some dates with other numerals. Unicode's locale data say so beside a pattern (`numbers`, UTS #35 Part 4, `#Date_Format_Patterns`): Hebrew letters in the Hebrew calendar, `初一` for the first day of a month in China's, and in Japanese a word for the first year of an era. Engines use that, and the text has no place for it.

**A program.**

```js
const day = Date.UTC(2019, 5, 1);
print(new Intl.DateTimeFormat("ja-u-ca-japanese", { dateStyle: "long", timeZone: "UTC" }).format(day));
print(new Intl.DateTimeFormat("he-u-ca-hebrew", { dateStyle: "long", timeZone: "UTC" }).format(day));
```

By the text it prints `令和1年6月1日` and `27 באייר 5779`. Every engine prints `令和元年6月1日`, and V8 and SpiderMonkey print `כ״ז באייר תשע״ט`.

**What the transcription does.** The transcription has the steps as they are. In what is generated, step 15.6.8 asks the implementation for the string of a number first (`corrections.txt` of ECMA-402 and of Temporal's chapter, `intl-numerals-of-a-pattern`), and goes on as the text does when it has none. The first year of an era is a word in every profile, for which [DIFFERENCES.md](../../DIFFERENCES.md) has the entry. The other numerals are in the profiles `v8` and `spidermonkey` alone, and a row of [disagreements.md](../disagreements.md) says so (`numerals-of-patterns`).

**What engines do.** Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Jan 1 2027.

*The first year, in all three:*

- It is `元` in Japanese, in the Japanese calendar, where `年` stands right behind the year in the pattern: with the styles `full`, `long` and `medium`, in single fields, with two-digit years, and in ranges. In `formatToParts` and `formatRangeToParts` the part `year` has the value `元`, and `年` is the literal behind it.
- Every other year has ASCII digits there, whatever the numbering system is: `令和2年٦月` with Arabic digits. A year of a Gregorian era, which SpiderMonkey has in that calendar before 1868, has the digits of the numbering system, and its first one is `西暦1年`.
- Where no `年` is beside it, the year is a number: `R1/6/1`. So it is in Chinese and Cantonese, which have `年`, too: `令和1年`; and in other calendars in Japanese: `民国1年`.
- The locale data ask for it in the three styles alone, by the system `jpanyear`, whose rules have `元` for 1 and digits for the rest. For single fields and ranges they ask for nothing, and the library that all three engines have does it by itself.

*The other numerals, in V8 and SpiderMonkey:*

- They are in date styles, alone and beside a time style, in the locales whose patterns ask for them: Hebrew and Yiddish, Chinese and Cantonese, Japanese in China's calendar, and Hawaiian, whose short dates have Roman months.
- They are not in single fields, not in ranges of two days, and not where a program asks for hours that the locale has not, for which another pattern is found.
- A Hebrew year from 5001 to 5999 is written without its thousands. UTS #35 doesn't say so: by its rules 5779 would begin with `ה׳`.

**Known elsewhere.** Nobody has searched yet.
