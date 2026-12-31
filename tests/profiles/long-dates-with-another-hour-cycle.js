// not yet: v8
// A date style beside a time style is the pattern of the one, that of the other and what joins them, whatever the hour cycle is (ECMA-402 §11.5.1). With twelve hours in a locale that has twenty-four, the engines look for a format with the
// same fields instead, and a long date becomes a short one in some languages. V8 does so for `h24`, too.
const date = (locale, hourCycle) => new Intl.DateTimeFormat(locale, { dateStyle: 'long', timeStyle: 'short', hourCycle, timeZone: 'UTC' }).format(46800000);
for (const locale of ['zh', 'ja', 'yo', 'en', 'es']) log(locale, date(locale, 'h12'), date(locale, 'h23'), date(locale, 'h24'));
// It does so for `h11`, too, also in a locale that has `h12`.
for (const locale of ['zh', 'zh-Hant', 'en']) log(locale, date(locale, 'h11'), date(locale, 'h12'));
/* v8:
"zh" "1970/1/1 下午01:00" "1970年1月1日 13:00" "1970/1/1 13:00"
"ja" "1970/1/1 午後1:00" "1970年1月1日 13:00" "1970/1/1 13:00"
"yo" "1 Oṣù Ṣẹ́rẹ́ 1970, 1:00 Ọ̀sán" "1 Oṣù Ṣẹ́rẹ́ 1970 ní 13:0" "1 Oṣù Ṣẹ́rẹ́ 1970, 13:00"
"en" "January 1, 1970 at 1:00 PM" "January 1, 1970 at 13:00" "January 1, 1970 at 13:00"
"es" "1 de enero de 1970 a las 1:00 p. m." "1 de enero de 1970 a las 13:00" "1 de enero de 1970 a las 13:00"
"zh" "1970/1/1 下午01:00" "1970/1/1 下午01:00"
"zh-Hant" "1970/1/1 下午1:00" "1970年1月1日 下午1:00"
"en" "January 1, 1970 at 1:00 PM" "January 1, 1970 at 1:00 PM"
spidermonkey:
"zh" "1970/1/1 下午1:00" "1970年1月1日 13:00" "1970年1月1日 13:00"
"ja" "1970/1/1 午後1:00" "1970年1月1日 13:00" "1970年1月1日 13:00"
"yo" "1 Oṣù Ṣẹ́rẹ́ 1970, 1:00 Ọ̀sán" "1 Oṣù Ṣẹ́rẹ́ 1970 ní 13:0" "1 Oṣù Ṣẹ́rẹ́ 1970 ní 13:0"
"en" "January 1, 1970 at 1:00 PM" "January 1, 1970 at 13:00" "January 1, 1970 at 13:00"
"es" "1 de enero de 1970 a las 1:00 p. m." "1 de enero de 1970 a las 13:00" "1 de enero de 1970 a las 13:00"
"zh" "1970/1/1 下午1:00" "1970/1/1 下午1:00"
"zh-Hant" "1970年1月1日 下午1:00" "1970年1月1日 下午1:00"
"en" "January 1, 1970 at 1:00 PM" "January 1, 1970 at 1:00 PM"
javascriptcore:
"zh" "1970/1/1 下午01:00" "1970年1月1日 13:00" "1970年1月1日 13:00"
"ja" "1970/1/1 午後1:00" "1970年1月1日 13:00" "1970年1月1日 13:00"
"yo" "1 Oṣù Ṣẹ́rẹ́ 1970, 1:00 Ọ̀sán" "1 Oṣù Ṣẹ́rẹ́ 1970 ní 13:0" "1 Oṣù Ṣẹ́rẹ́ 1970 ní 13:0"
"en" "January 1, 1970 at 1:00 PM" "January 1, 1970 at 13:00" "January 1, 1970 at 13:00"
"es" "1 de enero de 1970 a las 1:00 p. m." "1 de enero de 1970 a las 13:00" "1 de enero de 1970 a las 13:00"
"zh" "1970/1/1 下午01:00" "1970/1/1 下午01:00"
"zh-Hant" "1970年1月1日 下午1:00" "1970年1月1日 下午1:00"
"en" "January 1, 1970 at 1:00 PM" "January 1, 1970 at 1:00 PM"
test262:
"zh" "1970年1月1日 下午01:00" "1970年1月1日 13:00" "1970年1月1日 13:00"
"ja" "1970年1月1日 午後1:00" "1970年1月1日 13:00" "1970年1月1日 13:00"
"yo" "1 Oṣù Ṣẹ́rẹ́ 1970 ní 1:00 Ọ̀sán" "1 Oṣù Ṣẹ́rẹ́ 1970 ní 13:0" "1 Oṣù Ṣẹ́rẹ́ 1970 ní 13:0"
"en" "January 1, 1970 at 1:00 PM" "January 1, 1970 at 13:00" "January 1, 1970 at 13:00"
"es" "1 de enero de 1970 a las 1:00 p. m." "1 de enero de 1970 a las 13:00" "1 de enero de 1970 a las 13:00"
"zh" "1970年1月1日 下午01:00" "1970年1月1日 下午01:00"
"zh-Hant" "1970年1月1日 下午1:00" "1970年1月1日 下午1:00"
"en" "January 1, 1970 at 1:00 PM" "January 1, 1970 at 1:00 PM"
*/
