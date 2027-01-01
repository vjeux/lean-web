// Add Likely Subtags takes `ZZ` and `Zzzz` for no region and no script (UTS #35 Part 1, `#Likely_Subtags`, step 1.2), so the maximal form of `en-Latn-ZZ` is `en-Latn-US`. V8 compares the lengths of the two to see whether anything was added, and these
// are equally long, so it gives the one that it was asked about.
for (const tag of ['en-Latn-ZZ', 'zh-Hant-ZZ', 'fa-Zzzz-AF', 'en-ZZ', 'und-ZZ', 'en-Zzzz', 'en-Latn-999']) log(tag, String(new Intl.Locale(tag).maximize()), String(new Intl.Locale(tag).minimize()));
/* v8:
"en-Latn-ZZ" "en-Latn-ZZ" "en"
"zh-Hant-ZZ" "zh-Hant-ZZ" "zh-TW"
"fa-Zzzz-AF" "fa-Zzzz-AF" "fa-AF"
"en-ZZ" "en-Latn-US" "en"
"und-ZZ" "en-Latn-US" "en"
"en-Zzzz" "en-Latn-US" "en"
"en-Latn-999" "en-Latn-ZZ" "en"
spidermonkey, test262:
"en-Latn-ZZ" "en-Latn-US" "en"
"zh-Hant-ZZ" "zh-Hant-TW" "zh-TW"
"fa-Zzzz-AF" "fa-Arab-AF" "fa-AF"
"en-ZZ" "en-Latn-US" "en"
"und-ZZ" "en-Latn-US" "en"
"en-Zzzz" "en-Latn-US" "en"
"en-Latn-999" "en-Latn-US" "en"
javascriptcore:
"en-Latn-ZZ" "en-Latn-US" "en"
"zh-Hant-ZZ" "zh-Hant-TW" "zh-TW"
"fa-Zzzz-AF" "fa-Arab-AF" "fa-AF"
"en-ZZ" "en-Latn-US" "en"
"und-ZZ" "en-Latn-US" "en"
"en-Zzzz" "en-Latn-US" "en"
"en-Latn-999" "en-Latn-999" "en-999"
*/
