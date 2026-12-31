// By which fields the pattern of a range is looked for (ECMA-402 §11.2.3 leaves the patterns to the implementation): by those of the pattern for one date, or by those that a program asked for.
const range = (locale, options, first, last) => new Intl.DateTimeFormat(locale, { ...options, timeZone: 'Europe/Paris' }).formatRange(first, last).replace(/[\u00A0\u2009\u202F]/g, ' ');
const [january, may, later] = [Date.UTC(2019, 0, 9), Date.UTC(2019, 4, 9), Date.UTC(2026, 0, 9)];
for (const locale of ['be', 'cs', 'ja', 'bg', 'en']) for (const month of ['long', 'short']) log(locale, range(locale, { month }, january, may), range(locale, { year: 'numeric', month }, january, may), range(locale, { month, day: 'numeric' }, january, later));
for (const timeZoneName of ['short', 'long', 'longOffset']) log(range('de', { hour: 'numeric', minute: 'numeric', timeZoneName }, 1e12, 1e12 + 36e5));
/* v8, javascriptcore, test262:
"be" "студзень – май" "студзень 2019 – май 2019" "9 студзеня 2019 – 9 студзеня 2026"
"be" "сту – май" "сту 2019 – май 2019" "9 сту 2019 – 9 сту 2026"
"cs" "leden – květen" "leden 2019 – květen 2019" "9. 1. 2019 – 9. 1. 2026"
"cs" "led – kvě" "leden 2019 – květen 2019" "09.01.2019 – 09.01.2026"
"ja" "1月～5月" "2019/01～2019/05" "2019/01/09～2026/01/09"
"ja" "1月～5月" "2019/01～2019/05" "2019/01/09～2026/01/09"
"bg" "януари – май" "януари – май 2019 г." "9 януари 2019 г. – 9 януари 2026 г."
"bg" "1 – 5" "01.2019 г. – 05.2019 г." "9.01.2019 г. – 9.01.2026 г."
"en" "January – May" "January – May 2019" "January 9, 2019 – January 9, 2026"
"en" "Jan – May" "Jan – May 2019" "Jan 9, 2019 – Jan 9, 2026"
"03:46–04:46 Uhr MESZ"
"03:46–04:46 Uhr MESZ"
"03:46–04:46 Uhr"
spidermonkey:
"be" "студзень–май" "студзень–май 2019" "9 студзеня 2019 – 9 студзеня 2026"
"be" "сту–май" "сту–май 2019" "9 сту 2019 – 9 сту 2026"
"cs" "leden–květen" "leden–květen 2019" "9. 1. 2019 – 9. 1. 2026"
"cs" "led–kvě" "led–kvě 2019" "9. 1. 2019 – 9. 1. 2026"
"ja" "1月～5月" "2019年1月～5月" "2019年1月9日～2026年1月9日"
"ja" "1月～5月" "2019年1月～5月" "2019年1月9日～2026年1月9日"
"bg" "януари – май" "януари – май 2019 г." "9 януари 2019 г. – 9 януари 2026 г."
"bg" "01 – 05" "01.2019 г. – 05.2019 г." "9.01.2019 г. – 9.01.2026 г."
"en" "January – May" "January – May 2019" "January 9, 2019 – January 9, 2026"
"en" "Jan – May" "Jan – May 2019" "Jan 9, 2019 – Jan 9, 2026"
"03:46–04:46 Uhr MESZ"
"03:46–04:46 Uhr Mitteleuropäische Sommerzeit"
"03:46–04:46 Uhr GMT+02:00"
*/
