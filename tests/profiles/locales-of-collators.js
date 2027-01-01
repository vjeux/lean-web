// Which locales Intl.Collator has (ECMA-402 §9.1 leaves that to the implementation): those in the list of ICU that its collations are made with, and with them every tag that begins with one of them. SpiderMonkey lacks three, and has `en-GB` besides.
for (const locale of ['dz', 'sa', 'wae', 'en-GB', 'en-AU', 'nb-NO', 'nb-SJ', 'sr-Latn-RS', 'zh-Hant-MO', 'zh-Hans-MY', 'vo', 'cu', 'sgs', 'ak']) {
  log(locale, Intl.Collator.supportedLocalesOf(locale).length, new Intl.Collator(locale).resolvedOptions().locale);
}
/* v8, javascriptcore, test262:
"dz" 1 "dz"
"sa" 1 "sa"
"wae" 1 "wae"
"en-GB" 1 "en"
"en-AU" 1 "en"
"nb-NO" 1 "nb-NO"
"nb-SJ" 1 "nb"
"sr-Latn-RS" 1 "sr-Latn-RS"
"zh-Hant-MO" 1 "zh-Hant-MO"
"zh-Hans-MY" 1 "zh-Hans"
"vo" 0 "en-US"
"cu" 0 "en-US"
"sgs" 0 "en-US"
"ak" 0 "en-US"
spidermonkey:
"dz" 0 "en-US"
"sa" 0 "en-US"
"wae" 0 "en-US"
"en-GB" 1 "en-GB"
"en-AU" 1 "en"
"nb-NO" 1 "nb-NO"
"nb-SJ" 1 "nb"
"sr-Latn-RS" 1 "sr-Latn-RS"
"zh-Hant-MO" 1 "zh-Hant-MO"
"zh-Hans-MY" 1 "zh-Hans"
"vo" 0 "en-US"
"cu" 0 "en-US"
"sgs" 0 "en-US"
"ak" 0 "en-US"
*/
