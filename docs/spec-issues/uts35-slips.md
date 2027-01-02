# Slips in UTS #35

**Clause**: UTS #35, revision 79 (CLDR 49); the places are in the table, by the part and the anchor of their section. All are in revision 76 (CLDR 48), too, but for the numbers of the steps of `#Interval_Format_Algorithm`, which has all seven there.

These places say something that the grammar, the algorithm, an example or the locale data of the same standard excludes. The words of the text are not here (spec 003 FR14).

| Place | What it has | What the rest of the standard or the data give |
|---|---|---|
| Part 1, `#Unicode_locale_identifier`: `tfield`, `tvalue` | No separator between a key of `-t-` and its value, and two subtags in a value at least | The separator, and one or more subtags, as RFC 6497 §3 and every example have it |
| Part 1, `#Canonical_Unicode_Locale_Identifiers`, on the value `true` | It is taken away from the keys of `-t-`, too | Annex C has the opposite, and there `en-t-d0-true` has no other form: a key of `-t-` cannot be without a value |
| Part 1, `#Old_Locale_Extension_Syntax` | `old_key` and `old_type` | No production has these names |
| Part 1, `#UnicodeSet_syntax`: `range` | Nothing between the characters of a range and its `-` | An example of the same section has a space there |
| Part 1, `#UnicodeSet_syntax`: `propName` | Letters, digits, `_` and spaces | An example has the name of a property with a `-` in it |
| Part 1, `#UnicodeSet_syntax`: `quoted` | Nine digits behind `\U` for the last code point, with one 0 too many | The escape has eight, by the table of the section before |
| Part 1, `#LanguageMatching`, the loop over the supported locales | A distance is compared with the best locale so far | With the best distance so far, which the next line sets |
| Part 1, `#Locale_Inheritance`, the example of two variants | The locale that is asked for has no region, and all in its chain but the last have `GB` | The same locale with `GB` is meant |
| Part 1, `#Language_Matching_Variables`, the region of a variable | It becomes the countries in it, so 009 is not in it | An example of the same section has `en-US` and `es-419` in one cluster, and 419 is no country. So a region with all of its countries there is there itself, too |
| Part 1, `#Likely_Subtags`, the fourth step, and `likelySubtags.txt` of CLDR 49.1 | A tag with a language, a script and a region is given back as it is | The file expects an error for one of its 1,856 lines, `qaa-Cyrl-CH`, whose language has no data |
| Part 2, `#Unit_Syntax`: `prefixed_unit` | A right side with no sign in front of it | `:=`, as every other production |
| Part 2, `#Unit_Syntax`: `dimensionality_prefix` | A digit without quotation marks before a set of digits | The digit itself |
| Part 2, `#Unit_Syntax`: `core_unit_identifier` | Behind a `per` at the beginning any number of units, also none, and nothing between them | One, and more with a `-` and another `per`, as the next line has it |
| Part 2, `#Unit_Identifier_Uniqueness`, the last row of the table | The identifier and the comment of the row before | Those of the unit in its first cell |
| Part 2, `#Unit_Syntax`: `base_component`, `suffix_component` | Three letters at least | Units of the data have two: `jo-jp`, `bu-jp`, `calorie-it`, `therm-us` |
| Part 2, `#Unit_Syntax`, the table of normal forms, and `#Compound_Units`, the second step | `per-1000`, and `per-10000-meter-second` for `per-10-meter-10-second-10` | 10 × 10 × 10 is 1000, and by the rule for constants `per-1000` is `per-1e3`, which the same section shows |
| Part 2, `#Compound_Units`, the units behind a power and a prefix | They get the first form that the data derive (`power0`, `prefix0`), "3 square furlong" | The first is that of the power itself, by the remarks beside the data, and the unit has the second one, that of the whole, "3 square furlongs", as ICU writes it |
| Part 2, `#Display_Name_Elements`, the example for `zh_Hant_CN_co_pinyin_cu_USD`, and the table of `#locale_display_name_algorithm` | "Currency: USD", and "Calendar: islamic-civil" | The data of the same version have a symbol for the first, which their test file expects, and a name for the second |
| Part 3, `#Plural_rules_syntax`: `sampleValue` | An exponent of two digits at least | The data and the examples have one |
| Part 1, `#Lateral_Inheritance`, the table for the names of currencies | A locale is looked at for the category, for `other` and for no count, before its parent | The steps of Part 3, `#heading-330`, go through all parents for each of the three. All engines do so: `1,00 russisk rubel` in Nynorsk, whose own name for it has no count |
| Part 3, `#Relations`, the fourth step | What is taken away from a number is the quotient, and not the quotient times the divisor | A remainder, as the sentence below the table has it |
| Part 3, `#Relations`, the third step | `within` turns the answer around for every number with a fraction, also for one that is in no range | With `within` such a number is in a range when it is between its ends (`#Operands`) |
| Part 3, `#RBNF_Syntax_Rule_Set`, the substitutions of a rule for fractions | A numerator is written with one sign, `<<` or `<%name<` | Nine rules of the data, those for fractions in Polish, end it with `<<` behind a name: then the zeros in front of the numerator are written, too, as the test files of CLDR have it |
| Part 3, `#RBNF_Syntax_Rule_Set`, the text in brackets | It is left out where a number is a multiple of the divisor, whichever rule it is | A rule for 0, and one whose base value is no multiple of its divisor, keep it for every number |
| Part 3, `#Collapsing_Number_Ranges`, the example `USD 2 – USD 5` | The shorter form is `USD 2 – 5`, with spaces beside the sign | The spaces of `#Range_Pattern_Processing` are for a number that ends or begins with something else than a digit, and neither does: `USD 2–5`, as the example `2 – 5 km` would be `2–5 km` |
| Part 3, `#Special_Pattern_Characters`, the table of placements, and `#sci` | A pattern with the sign for the currency in the place of the decimal separator, which no locale has | It is so in the grammar of the section alone |
| Part 4, `#Date_Field_Symbol_Table`, `zzzz` | Without a name the short form of the offset | The long one, as `#Time_Zone_Goals` has it |
| Part 4, `#Time_Zone_Goals`, the last example of the location formats | `PST8PDT` is "Unknown Location Time", in the format for regions | The offset, for the zone has no region: `#Time_Zone_Format_Terminology` says so of this very zone, and the list of what is taken for `VVVV` |
| Part 4, `#Interval_Format_Algorithm`, the two examples of step 3 | A date and a time in a range are joined by the pattern for a certain time, with "at" | The standard pattern, as `#dateTimeFormat` says for a range and shows with two examples of its own |
| Part 4, `#Interval_Format_Algorithm`, the numbers of its steps | There is no step 5 | The seven steps follow one another |
| Part 4, `#Format_Range_Separator_Patterns` | It counts three kinds of patterns, and names four | Four |
| Part 4, `#Date_Field_Symbol_Table`, `g` | It is called the modified Julian day number, which begins on November 17, 1858 elsewhere | The two regards in which the cell says that it differs from the Julian day number are others, and its example, 2451334, is June 4, 1999 by the count of Julian days |
| Part 4, `#Date_Format_Patterns`, the table of examples, the one with `K` | `0:00 PM`, for the time of the examples around it, whose minutes are 8 | `0:08 PM` |
| Part 5, `#Expansions`, the example with an extension | The string `az` stands before the new letter | The new letter is the `z` of that string, too, so `az` sorts elsewhere with these rules |
| Part 6, `#compute--regions`, step 1 | Without a keyword for a system of units a region is not used that nothing has set there | The system of units is not used |

**A program.**

```js
print(Intl.getCanonicalLocales(["en-t-d0-true", "en-u-kn-true", "en-t-de-k0-windows"]).join());
const zone = (locale, timeZone, timeZoneName) => new Intl.DateTimeFormat(locale, { timeZone, timeZoneName }).formatToParts(0).find((p) => p.type === "timeZoneName").value;
print(zone("en", "Etc/GMT+5", "long"), zone("en", "Etc/GMT+5", "short"));
print(new Intl.PluralRules("fr").select(1.5), new Intl.PluralRules("ru").select(21), new Intl.PluralRules("lt").select(1.1));
print(new Intl.NumberFormat("nn", { style: "currency", currency: "RUB", currencyDisplay: "name" }).format(1));
```

**What the transcription does.** The six productions of Parts 1 and 3 are generated as the last column says; `spec-data/uts35/49/grammars.txt` has them, and `spec-data/uts35/48/grammars.txt` the same for revision 76. Those of Part 2 are not generated, for ECMA-402 has a list of units (spec 017 DEC-4), and the rows about the best locale and about units behind a power are read and not run for the same reason. `true` stays in a key of `-t-` (`Intl.Locale.Extension.canonicalSyntax`). A remainder is a remainder, and `within` holds between the ends of a range (`Intl.Numbers.relationHolds`). `zzzz` has the long offset, and a zone without a region its offset for `VVVV` (`Intl.Dates.zoneText`). `Intl.Dates.CalendarData.inInterval` has the standard pattern in a range. `Unicode.Collation.listsAndStrings` has the example of Part 5 with `ay` in the place of `az`. The others are places that no run asks for.

**What engines do.** All three print `en-t-d0-true,en-u-kn,en-t-de-k0-windows`, `GMT-05:00 GMT-5`, `one one many` and `1,00 russisk rubel`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. The example of Part 5 has no program, for ECMA-402 takes no rules.

**Known elsewhere.** We found nothing about them, with a search by keyword on Dec 30 2026.
