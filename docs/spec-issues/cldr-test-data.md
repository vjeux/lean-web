# Tests of CLDR that say something else than its text or its data

**Clause**: the test files that CLDR releases beside its data, `common/testData/`, in the versions 48.1, 48.2 and 49.1: `datetime/`, `decimal/`, `localeIdentifiers/`, `rbnf/` and `segmentation/`. UTS #35 is the text that they are about; the places are in the table, by the anchor of their section.

**What the text says.** The algorithms of UTS #35 and the data of a release give each of these files a result, and `cargo xtask conformance cldr` computes it from the same release.

**The problem.** Of 26,793 cases 373 come out otherwise, by six causes. In each of them the file is at odds with a sentence of the text or with the data that it was released with.

| File | What it has | What the text and the data of the same release give | Cases |
|---|---|---|---|
| `datetime/skeletons*.tsv` of 49.1, every skeleton with `C` in Gujarati, Hindi, Kannada, Malayalam, Marathi, Punjabi, Tamil and Telugu | the hours that are allowed first in India, `h a` | The entries of `timeData` are for regions or for locales (Part 4, `#Time_Data`), and these eight languages have one for India, such as `hi_IN`, whose first is `hB`: `B h` in Hindi | 92 of 1,211 |
| `datetime/skeletons*.tsv` of 49.1, skeletons with `J` where the locale has hours up to 12 | `hh:mm` and `hh`, the pattern for hours up to 24 with the letter `h` | `J` asks for what `j` does without the period of the day, and its example is `6:00` for 18:00 (Part 4, `#Date_Field_Symbol_Table`, hour): `h:mm a` in English without its `a` | 228 of 791 |
| `datetime/datetime.json`, Thai with hours up to 12 | `12:00:00 ก่อนเที่ยง` for the pattern `h:mm:ss a` | `12:00:00 AM`: the data have `ก่อนเที่ยง` for the stand-alone form and the wide one, and none for the abbreviated form within a pattern, for which `root` has `AM` | 9 of 312 in each version |
| `datetime/datetime.json` of 48.1 and 48.2, Arabic of Saudi Arabia, a month and a day in numbers with a time | `٢٤/٩، ١٢:٠٠:٠٠ ص`, with the comma of Arabic | `٢٤/٩, ١٢:٠٠:٠٠ ص`: the data of both versions join a short date and a time by `{1}, {0}` in this calendar, and the file of 49.1 has it so | 8 of 312 in both |
| `decimal/decimals_modern_locales.tsv` of 49.1, numbers in scientific notation in Gujarati, Hindi in both of its scripts, Lao, Marathi, Punjabi and Sinhala | `1.2E0`, by the pattern of `root` | Five of these locales have `[#E0]`, with brackets around the number, and two have `#`, which is no pattern with an exponent (Part 3, `#sci`) | 7 of 105 |
| `localeIdentifiers/likelySubtags.txt`, `qaa-Cyrl-CH` | `FAIL` | An identifier with a language, a script and a region is given back as it is (Part 1, `#Likely_Subtags`, the end of the first step) | 1 of 1,856 in 49.1, and of 1,802 in the others |

Some other files have to be read in a certain way, and say so nowhere:

- Numbers have six digits behind the point at most, whatever the pattern of the locale says, and compact ones have a separator only where two digits stand before it, as `useGrouping: "min2"` of ECMA-402.
- Patterns for skeletons are made from `availableFormats` alone, not from the styles for dates and times. Minutes and seconds alone are as wide as they are asked for, and a date and a time are joined for the current time, by the standard pattern.
- In patterns the quotation marks stand elsewhere than in the data, `'г'` for `г`, so what is compared is which characters stand for themselves.
- Of two patterns that are as close to a request, for which the text has no rule, the files have the one that is closer in the smallest unit in which both are not as close: `yMMMMEEEEd` has the pattern for `yMMMEEEEd` in Japanese, and not the one for `yMMMMEd`.
- CLDR 48 has a format for an offset of zero, `gmtZeroFormat`, `GMT`. Its files have `GMT+00:00` and `GMT+0`, as the examples of the text do (Part 4, `#Time_Zone_Format_Terminology`), and version 49 has the format no more.
- Behind the generic name of a time zone without a region and without a city, `Etc/GMT`, stands no place (Part 4, `#Time_Zone_Goals`, step 5). The text leaves open what stands there then.
- 23 lines of `rbnf/ak.ssv`, `ff.ssv`, `ga.ssv` and `root.ssv` begin with a `;` too many, and two lines of `segmentation/graphemeCluster/TestSegmenter-Devanagari.txt` end with a `÷` more than the others.

**A program.**

```js
print(new Intl.DateTimeFormat("th", { hour: "numeric", hour12: true, timeZone: "UTC" }).format(0));
print(["hi", "lo"].map((locale) => new Intl.NumberFormat(locale, { notation: "scientific" }).format(1234)).join(" | "));
print(new Intl.Locale("qaa-Cyrl-CH").maximize().toString(), new Intl.Locale("sc").maximize().toString());
```

**What the transcription does.** `Intl.Dates`, `Intl.Numbers` and `Intl.Locale` do what the text says with the data, and these cases are in `tests/expectations/cldr/latest.txt` with this page. `crates/locales-tests/src/released.rs` reads the files as above.

**What engines do.** Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main, run on Jan 1 2027, all print `12 AM`, `1.234E3 | 1,234E3` and `qaa-Cyrl-CH sc-Latn-IT`: the first and the last as the text has them. No program gets the pattern for scientific notation, for ICU writes a number without it.

**Known elsewhere.** No report was looked for.
