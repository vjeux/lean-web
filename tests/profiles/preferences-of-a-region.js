// What Intl.Locale says of a region (ECMA-402 §15.5.9 to §15.5.17). The hour cycles are those that are in use there, with the most common one first; the calendars are in their canonical names; and Azerbaijani in Arabic letters
// runs from right to left.
log(new Intl.Locale('en-US').getHourCycles().join());
log(new Intl.Locale('ar-SA').getCalendars().join());
log(['az-Arab', 'dv', 'he', 'en'].map((tag) => new Intl.Locale(tag).getTextInfo().direction).join());
// A key that nobody has a value for stays, and an old variant becomes a key.
log(Intl.getCanonicalLocales(['en-US-posix', 'en-t-de-m0-ungegn-m0-bgn']).join());
/* v8:
"h12"
"gregory,islamic-umalqura,islamic,islamic-rgsa"
"rtl,rtl,rtl,ltr"
"en-US-u-va-posix,en-t-de-m0-bgn-m0-ungegn"
spidermonkey, test262:
"h12,h23"
"gregory,islamic-umalqura"
"rtl,rtl,rtl,ltr"
"en-US-posix,en-t-de-m0-ungegn-m0-bgn"
javascriptcore:
"h12"
"gregory,islamic-umalqura,islamic,islamic-rgsa"
"ltr,ltr,rtl,ltr"
"en-US-u-va-posix,en-t-de-m0-ungegn-m0-bgn"
*/
