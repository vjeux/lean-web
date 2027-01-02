# Unicode's locale data as ICU finds them

**Clause**: UTS #35, revision 79 (CLDR 49), Parts 1 to 4; the places are in the table, by the anchor of their section. All are in revision 76 (CLDR 48), too.

**The problem.** The text says how a value is found in the locale data, and which form of it is taken. ICU finds some by other rules, and V8, SpiderMonkey and JavaScriptCore have their answers from ICU. So here a sentence of UTS #35 can be right, written and tested, and no profile does what it says.

| Place | What the text says | What all three engines do |
|---|---|---|
| Part 1, `#RG_KEY_VALUE`, `#SUBDIVISION_CODE`, `#Region_Override`, `#Unicode_Subdivision_Identifier`, `#Unicode_Subdivision_Codes`, `#Validity` | A value of `rg` or `sd` counts when it is a subdivision that the data have for that key, so `ussct` says nothing | Any value of three to six characters says the region of its first two letters, if there is one: `ussct` is the United States |
| Part 2, `#ListPatterns`, Spanish | "o" is "u" before each number that begins with eleven: `11.000` | Before 11 alone, or with a space behind it |
| Part 2, `#ListPatterns`, Hebrew | A hyphen stands before each text that begins with something other than a Hebrew letter | None stands before any character of the Hebrew script, a mark or a sign of punctuation among them |
| Part 2, `#Unit_Elements` | A unit has the plural category of its number as it is written | Beside a compact form it has that of the number before it was rounded, and per cent is a unit there |
| Part 3, `#Currencies`, and the variant `alphaNextToNumber` | Another pattern for a currency that has a letter next to the number | The ordinary pattern, with the spaces of `currencySpacing` |
| Part 3, `#Currencies`, the narrow symbol | A locale that has the ordinary symbol alone has that one for the narrow one (Part 1, `#Lateral_Inheritance`) | The parents of the locale are asked for a narrow one first |
| Part 3, `#Currencies`, the pattern for the name of a currency | That of the numbering system in use | That of the locale's own one, and that of `root` where it has none |
| Part 3, `#Compact_Number_Formats` | The patterns of the numbering system in use | Those for Latin digits where it has none |
| Part 3, `#Standard_and_Accounting_Currency_Format_Types` | The pattern for accounts, where that is asked for | The standard one for an amount that shows no sign |
| Part 3, `#Language_Plural_Rules`, `#Operands` | The rules are asked from `zero` to `many`, and look at all digits of a number | In the order of the alphabet, and at the last 18 digits of a whole number and the first ones of a fraction, as the nearest Number |
| Part 3, `#heading-330` | The name of a currency and its pattern are looked for in every parent but `root` | `root` is a parent as any other one |
| Part 3, `#Compact_Number_Formats`, percentages, and amounts in the long form | No locale has patterns for them, and then the ordinary form is written | A percentage has the patterns for numbers, and amounts have the short ones in each length |
| Part 3, `#Explicit_Plus`, `#Approximate_Number_Formatting` | A plus sign, or the sign of an approximate number, stands where the pattern for negative numbers has its minus sign, and nowhere where it has none | It stands in front there |
| Part 3, `#Collapsing_Number_Ranges` | What two numbers have in common is there once token by token, and a compact form never | All that stands around the digits is one thing, and is there once where it is the same for both |
| Part 3, `#Range_Pattern_Processing` | U+00A0 stands beside the sign of a range where a character next to it is no digit, and the pattern has no white space | U+0020 stands at each side that has no white space, where one of the numbers has more than digits left |
| Part 3, `#Special_Values` | What is no number has nothing around it | It has what its pattern has, as ECMA-402 says |
| Part 3, `#Plural_Ranges` | A pair of categories that the data do not have has that of the end | `other` |
| Part 4, `#Time_Zone_Goals`, `#Time_Zone_Format_Terminology` | A form of a name that is not there has another one in its place (type fallback); the name of a metazone, generic or specific, has a place behind it, unless the zone is the preferred one of the locale's country; countries have their short names | No other form is taken but the standard one, where a zone has no daylight saving time, and then for the generic one also when that is there; only a generic name has a place, where the clocks of the zone show something else than those of the preferred one; countries have their full names |
| Part 4, `#Time_Zone_Goals`, type fallback, the 184 days | The offset of the zone and that of its daylight saving time stay as they are for so long before and behind | There is no daylight saving time at the last change before and at the next one behind: a zone that changes its offset for good has one time all the same |
| Part 4, `#Metazone_Names`, the beginning and the end of a group | A zone is in a group from the beginning or for ever where the data have no `from` or no `to` | It is in it from 1970-01-01 00:00 and until 9999-12-31 23:59 |
| Part 4, `#Metazone_Names`, standard time and daylight saving time | The offsets that the data have for a zone, or else what the time zone database says | What ICU's own data of time zones say, in which no time is behind the standard one |
| Part 4, `#Date_Format_Patterns` | Literal text of a pattern is written as it is | An ordinary space stands for the narrow one, U+202F, that times have in the data since CLDR 42 |
| Part 2, `#locale_display_name_algorithm` | The longest part of an identifier that has a name gives it, and `und` has one | One with the script or one with the region is looked for, and never one with both; where both are there the language has its own name. `und` has the name that a locale has for `root`, and else none |
| Part 1, `#Lateral_Inheritance`, the short name of a region or a language | A locale that has the ordinary name alone has that one for the short one | The parents of the locale are asked for a short one first |
| Part 2, `#Unit_Elements`, per cent | Every unit has a pattern of its own | Per cent is written as a percentage in its short and its narrow form, where no compact form stands beside it |
| Part 2, `#durationUnit` | The pattern `hms` says how many digits hours have | They have one at least, in every locale |
| Part 4, `#dateTimeFormat` | Each length of a calendar inherits its pattern for a certain time by itself | The lengths are one entry, by the first locale that has such a pattern for one of them, and the others have its standard patterns |
| Part 1, `#Parent_Locales` | A locale has every word that it lacks itself from its parent | `sr-Cyrl-ME` has the names of currencies, units and time zones from `sr-Latn-ME`: ICU keeps them in files of their own, and where a locale has none it looks for the same one without its script (`uresbund.cpp`), which is `sr_ME`, another name for `sr_Latn_ME` |
| Part 1, `#Lateral_Inheritance`, and the aliases of `root` for `timeFormats` | The times of a calendar that a locale has nothing of are those of the locale's Gregorian calendar | Dates, times and what joins them are one entry of a calendar, so the times are those of `root` too, where `root` has the dates |
| Part 4, `#Calendar_Data`, the calendars of China and Korea | A day has the era that began last; the data have one, with the number 0 and without a name | Each cycle of sixty years is an era by its number, counted from the one that began in the Gregorian year -2636, and a range over two of them has two eras |
| Part 4, `#Matching_Skeletons` | Two letters of a kind are a small distance from each other, and so are two widths of a word; the text has no numbers for them, and CLDR's own tests take the pattern for `vvvv` where `zzzz` is asked for | Letter and width are one number for each field, by which `zzzz` is nearer to `v` than to `vvvv` |
| Part 4, `#Missing_Skeleton_Fields` | Every field that the closest pattern lacks is put behind it, one after the other, each by itself | One more pattern is put behind it, for two fields at once where the data have one, and what this one lacks as well is lost |
| Part 4, `#Missing_Skeleton_Fields`, step 2, several patterns that lack as many fields and are as close | The one with the field that comes first in a list of the text, which begins with the year, the month, the day and the era | The one whose missing fields come last in an order of ICU's own, which begins with the era: `GMMM` has the pattern for `G` and then the month |
| Part 4, `#availableFormats_appendItems`, a year in a calendar whose patterns with a year all have an era | The era is part of the answer, also where nobody asked for it | It is as the closest pattern has it, and the pattern of a style has a skeleton of its own fields, with a year and without an era |
| Part 4, `#Matching_Skeletons`, the third of the cases in which a width stays | Hours are as wide as the pattern has them, unless whoever asks wants something else | The engines ask for the width of the request (`UDATPG_MATCH_HOUR_FIELD_LENGTH`) |
| Part 4, `#Matching_Skeletons`, two patterns that are as close | The text takes none | The first one counts, by the letter of its first field and then by the name of its skeleton in ASCII |
| Part 4, `#availableFormats_appendItems` | A pattern keeps its period of a day, `a` or `B`, unless the request has `b` or `B` | It gets the one of the request, and that is `a` where the request has none |
| Part 4, `#dateTimeFormat`, the joining of a date and a time in a range | The standard pattern of the date's length, and not the one for a certain time | Two whole dates have the one for a certain time; a date with a range of times has the standard one of the Gregorian calendar for the length `medium` |
| Part 4, `#intervalFormats`, which fields are the same | `L` and `M` are one field where a pattern is broken in two | Each letter is a field of its own, so that a pattern with `L` and `M` stays in one piece, and the first date is written alone |
| Part 4, `#Interval_Format_Algorithm`, the first item: intervals of `root` | They are not taken, since two whole dates of the locale are better | They are |
| Part 4, `#Interval_Format_Algorithm`, the second item: the closest interval | It is found as for one date, and its fields have the widths and letters of the request | It is the one whose letters differ the least in number, and only a field as wide as in the name of the interval gets wider |
| Part 4, `#Interval_Format_Algorithm`, step 8 | Two whole dates, where the fields of the time have no interval in the data | The date once, and the fallback between the two times |
| Part 4, `#Interval_Format_Algorithm`, step 4 | Only the fields of the pattern count, and other names for the part of a day are a difference | A greater field that is another one is written although nobody asked for it, as the day of two times is; of the parts of a day the two halves alone are compared |
| Part 2, `#locale_display_name_algorithm` | Each variant of an identifier has its name | All variants are one code, such as `1994_ROZAJ`, and none of the data has a name for it |
| Part 2, `#locale_display_name_algorithm` | Brackets inside of the name of any part become others where the pattern for the whole name has some | Those in the name of the language itself stay |

**A program.**

```js
const day = (tag) => new Intl.Locale(tag).getWeekInfo().firstDay;
print(day("de-DE"), day("de-DE-u-rg-ussct"));
print(new Intl.ListFormat("es", { type: "disjunction" }).format(["10", "11.000"]), "|", new Intl.ListFormat("he").format(["a", "\u05F3"]));
const zone = (timeZone) => new Intl.DateTimeFormat("en", { timeZone, timeZoneName: "longGeneric" }).formatToParts(0).find((part) => part.type === "timeZoneName").value;
print(zone("America/Phoenix"), "|", zone("America/Vancouver"));
print(new Intl.DateTimeFormat("en", { timeStyle: "short", timeZone: "UTC" }).format(0).charCodeAt(5));
print(new Intl.DisplayNames("en", { type: "language" }).of("zh-Hant-HK"), "|", new Intl.NumberFormat("tr", { style: "unit", unit: "percent" }).format(-3), "|", new Intl.DurationFormat("af", { style: "digital" }).format({ hours: 5, minutes: 6 }));
print(["ak", "be"].map((locale) => new Intl.DateTimeFormat(locale, { calendar: locale === "ak" ? "indian" : "chinese", dateStyle: "medium", timeStyle: "full", timeZone: "UTC" }).format(1e12)).join(" | "));
const time = (locale, options) => new Intl.DateTimeFormat(locale, { hour: "numeric", hour12: true, timeZone: "UTC", ...options }).format(1e12);
print(time("es", { minute: "numeric", second: "numeric", timeZoneName: "long" }), "|", time("zh-Hant"), "|", new Intl.DisplayNames("en", { type: "language" }).of("hi-Latn"));
const fields = (locale, options) => new Intl.DateTimeFormat(locale, { timeZone: "UTC", ...options }).format(1e12);
print(fields("en", { era: "short", month: "numeric", weekday: "short" }), "|", fields("en", { era: "short", month: "long", weekday: "short" }), "|", fields("bg", { month: "short", day: "2-digit" }));
```

**What the transcription does.** `Intl.Locales`, `Intl.Lists`, `Intl.Names`, `Intl.Numbers`, `Intl.Dates` and `Intl.Zones` have both: the rules of the text, which are what they do by themselves, and those of ICU behind the switch `asIcu`, which every profile sets (`Run.implementation`). The space is a function of its own there. [DIFFERENCES.md](../../DIFFERENCES.md) lists all of it, with the numbers of each run, and with what the text gives for five of these inputs.

**What engines do.** All three print `1 7`, `10 o 11.000 | a ו׳`, `Mountain Standard Time | Pacific Time`, `32`, `Chinese (Traditional, Hong Kong SAR China) | -%3 | 5:06:00` `Śaka 1923 Bhadra 18, 1:46:40 AN Amansan Kɔdinatɛde Berɛ | 2001 7 22, 01:46:40 Універсальны каардынаваны час`, `1:46:40 a. m. tiempo universal coordinado | 上午1時 | Hindi (Latin)` and `AD (month: 9) | AD Sun | 9 сеп`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026, and for the last two lines on Jan 1 and 2 2027. The rows about ranges were asked in `tests/profiles/ranges-as-icu-finds-them.js` on Jan 2 2027.

**Known elsewhere.** No report was looked for.
