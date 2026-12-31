// not yet: v8, javascriptcore
// A year before the first one of an era goes on below 1, and only an era that counts backwards turns its years around (ECMA-402 §11.5.5 turns them all around, and no engine does: DIFFERENCES.md). The Islamic and the Coptic calendar have names of eras
// before their first years in some engines alone.
const format = (locale, calendar, y, options) => new Intl.DateTimeFormat(locale, { calendar, timeZone: 'UTC', ...options }).format(new Date(0).setUTCFullYear(y, 6, 1));
const year = (calendar, y) => format('en', calendar, y, { era: 'short', year: 'numeric' });
for (const [calendar, ...years] of [['persian', 0, 621, 622], ['indian', 0, 78, 79], ['buddhist', -600, -543, -542], ['hebrew', -3800, -3700], ['gregory', 0, 1], ['roc', 1911, 1912]]) log(calendar, ...years.map((y) => year(calendar, y)));
for (const [calendar, ...years] of [['islamic-civil', 0, 621, 623], ['coptic', 0, 283, 285]]) log(calendar, ...years.map((y) => year(calendar, y)));
// The parts of a text whose era has no name.
for (const calendar of ['islamic-civil', 'coptic']) log(calendar, new Intl.DateTimeFormat('en', { calendar, era: 'short', year: 'numeric', timeZone: 'UTC' }).formatToParts(new Date(0).setUTCFullYear(0, 6, 1)).map((part) => `${part.type} ${part.value}`).join('; '));
// Where these names stand, in which digits the year is, and what a text without an era has.
for (const calendar of ['islamic-civil', 'coptic']) for (const locale of ['en', 'bn', 'am']) log(locale, calendar, format(locale, calendar, 0, { era: 'short', year: 'numeric', month: 'numeric', day: 'numeric' }), format(locale, calendar, 0, { dateStyle: 'medium', timeStyle: 'short' }), format(locale, calendar, 0, { year: 'numeric' }));
/* v8:
"persian" "-621 AP" "0 AP" "1 AP"
"indian" "-78 Śaka" "0 Śaka" "1 Śaka"
"buddhist" "-57 BE" "0 BE" "1 BE"
"hebrew" "-40 AM" "60 AM"
"gregory" "1 BC" "1 AD"
"roc" "1 B.R.O.C." "1 Minguo"
"islamic-civil" "-641 AH" "-1 AH" "1 AH"
"coptic" "285 " "2 " "1 AM"
"islamic-civil" "year -641; literal  ; era AH"
"coptic" "year 285; literal  "
"en" "islamic-civil" "11/11/-641 AH" "Dhuʻl-Q. 11, -641 AH, 12:00 AM" "-641 AH"
"bn" "islamic-civil" "১১/১১/-৬৪১ যুগ" "১১ জ্বিলকদ, -৬৪১ যুগ, ১২:০০ AM" "-৬৪১ যুগ"
"am" "islamic-civil" "11/11/-641 AH" "11 Dhuʻl-Q. -641 AH 12:00 ጥዋት" "-641"
"en" "coptic" "11/9/285 " "Epep 9, 285 , 12:00 AM" "285 "
"bn" "coptic" "৯/১১/২৮৫ " "৯ এপেপ, ২৮৫ , ১২:০০ AM" "২৮৫ "
"am" "coptic" "11/9/285 " "9 Epep 285  12:00 ጥዋት" "285"
spidermonkey:
"persian" "-621 AP" "0 AP" "1 AP"
"indian" "-78 Śaka" "0 Śaka" "1 Śaka"
"buddhist" "-57 BE" "0 BE" "1 BE"
"hebrew" "-40 AM" "60 AM"
"gregory" "1 BC" "1 AD"
"roc" "1 B.R.O.C." "1 Minguo"
"islamic-civil" "-641 AH" "-1 AH" "1 AH"
"coptic" "-284 AM" "-1 AM" "1 AM"
"islamic-civil" "year -641; literal  ; era AH"
"coptic" "year -284; literal  ; era AM"
"en" "islamic-civil" "11/11/-641 AH" "Dhuʻl-Q. 11, -641 AH, 12:00 AM" "-641 AH"
"bn" "islamic-civil" "১১/১১/-৬৪১ যুগ" "১১ জ্বিলকদ, -৬৪১ যুগ, ১২:০০ AM" "-৬৪১ যুগ"
"am" "islamic-civil" "11/11/-641 AH" "11 Dhuʻl-Q. -641 AH 12:00 ጥዋት" "-641"
"en" "coptic" "11/9/-284 AM" "Epep 9, -284 AM, 12:00 AM" "-284 AM"
"bn" "coptic" "৯/১১/-২৮৪ AM" "৯ এপেপ, -২৮৪ AM, ১২:০০ AM" "-২৮৪ AM"
"am" "coptic" "11/9/-284 AM" "9 Epep -284 AM 12:00 ጥዋት" "-284"
javascriptcore:
"persian" "-621 AP" "0 AP" "1 AP"
"indian" "-78 Śaka" "0 Śaka" "1 Śaka"
"buddhist" "-57 BE" "0 BE" "1 BE"
"hebrew" "-40 AM" "60 AM"
"gregory" "1 BC" "1 AD"
"roc" "1 B.R.O.C." "1 Minguo"
"islamic-civil" "642 Before Hijra" "2 Before Hijra" "1 AH"
"coptic" "285 Anno Martyrum" "2 Anno Martyrum" "1 AM"
"islamic-civil" "year 642; literal  ; era Before Hijra"
"coptic" "year 285; literal  ; era Anno Martyrum"
"en" "islamic-civil" "11/11/642 Before Hijra" "Dhuʻl-Q. 11, 642 Before Hijra, 12:00 AM" "642 Before Hijra"
"bn" "islamic-civil" "১১/১১/642 Before Hijra" "১১ জ্বিলকদ, 642 Before Hijra, ১২:০০ AM" "642 Before Hijra"
"am" "islamic-civil" "11/11/642 Before Hijra" "11 Dhuʻl-Q. 642 Before Hijra 12:00 ጥዋት" "-641"
"en" "coptic" "11/9/285 Anno Martyrum" "Epep 9, 285 , 12:00 AM Anno Martyrum" "285 Anno Martyrum"
"bn" "coptic" "৯/১১/২৮৫ Anno Martyrum" "৯ এপেপ, ২৮৫ , ১২:০০ AM Anno Martyrum" "২৮৫ Anno Martyrum"
"am" "coptic" "11/9/285 Anno Martyrum" "9 Epep 285  12:00 ጥዋት Anno Martyrum" "285"
test262:
"persian" "-621 AP" "0 AP" "1 AP"
"indian" "-78 Śaka" "0 Śaka" "1 Śaka"
"buddhist" "-57 BE" "0 BE" "1 BE"
"hebrew" "-40 AM" "60 AM"
"gregory" "1 BC" "1 AD"
"roc" "1 B.R.O.C." "1 Minguo"
"islamic-civil" "642 BH" "2 BH" "1 AH"
"coptic" "-284 AM" "-1 AM" "1 AM"
"islamic-civil" "year 642; literal  ; era BH"
"coptic" "year -284; literal  ; era AM"
"en" "islamic-civil" "11/11/642 BH" "Dhuʻl-Q. 11, 642 BH, 12:00 AM" "642 BH"
"bn" "islamic-civil" "১১/১১/৬৪২ BH" "১১ জ্বিলকদ, ৬৪২ BH, ১২:০০ AM" "৬৪২ BH"
"am" "islamic-civil" "11/11/642 BH" "11 Dhuʻl-Q. 642 BH 12:00 ጥዋት" "642"
"en" "coptic" "11/9/-284 AM" "Epep 9, -284 AM, 12:00 AM" "-284 AM"
"bn" "coptic" "৯/১১/-২৮৪ AM" "৯ এপেপ, -২৮৪ AM, ১২:০০ AM" "-২৮৪ AM"
"am" "coptic" "11/9/-284 AM" "9 Epep -284 AM 12:00 ጥዋት" "-284"
*/
