// not yet: v8, spidermonkey, javascriptcore
// Dates in the calendar of ISO 8601, for which `root` alone has patterns in the locale data (ECMA-402 §11.2.3 leaves them to the implementation): which times stand beside them, whether the months have names, and whether the years have eras.
const date = (locale, options) => new Intl.DateTimeFormat(locale, { calendar: 'iso8601', timeZone: 'UTC', ...options }).format(1e12);
for (const locale of ['en', 'de', 'be']) log(locale, date(locale, { dateStyle: 'medium', timeStyle: 'full' }), date(locale, { dateStyle: 'full' }), date(locale, { dateStyle: 'short', timeStyle: 'short' }), date(locale, { year: 'numeric', month: 'long', day: 'numeric' }));
for (const locale of ['en', 'de', 'be']) log(locale, date(locale, { era: 'short', year: 'numeric' }), date(locale, { era: 'long', year: 'numeric', month: 'long', day: 'numeric' }));
/* v8:
"en" "2001 Sep 9, 01:46:40 AM Coordinated Universal Time" "2001 September 9, Sunday" "2001-09-09, 01:46 AM" "2001 September 9"
"de" "2001 Sept. 9, 01:46:40 Koordinierte Weltzeit" "2001 September 9, Sonntag" "2001-09-09, 01:46" "2001 September 9"
"be" "2001 вер 9, 01:46:40 Універсальны каардынаваны час" "2001 верасня 9, нядзеля" "2001-09-09, 01:46" "2001 верасня 9"
"en" " 2001" " 2001 September 9"
"de" " 2001" " 2001 September 9"
"be" " 2001" " 2001 верасня 9"
spidermonkey:
"en" "2001 Sep 9, 01:46:40 Coordinated Universal Time" "2001 September 9, Sunday" "2001-09-09, 01:46" "2001 September 9"
"de" "2001 Sept. 9, 01:46:40 Koordinierte Weltzeit" "2001 September 9, Sonntag" "2001-09-09, 01:46" "2001 September 9"
"be" "2001 вер 9, 01:46:40 Універсальны каардынаваны час" "2001 верасня 9, нядзеля" "2001-09-09, 01:46" "2001 верасня 9"
"en" "AD 2001" "Anno Domini 2001 September 9"
"de" "n. Chr. 2001" "n. Chr. 2001 September 9"
"be" "н.э. 2001" "ад нараджэння Хрыстова 2001 верасня 9"
javascriptcore:
"en" "2001  9, 01:46:40 Coordinated Universal Time" "2001  9, Sunday" "2001-09-09, 01:46" "2001  9"
"de" "2001  9, 01:46:40 Koordinierte Weltzeit" "2001  9, Sonntag" "2001-09-09, 01:46" "2001  9"
"be" "2001  9, 01:46:40 Універсальны каардынаваны час" "2001  9, нядзеля" "2001-09-09, 01:46" "2001  9"
"en" " 2001" " 2001  9"
"de" " 2001" " 2001  9"
"be" " 2001" " 2001  9"
test262:
"en" "2001 Sep 9, 01:46:40 AM Coordinated Universal Time" "2001 September 9, Sunday" "2001-09-09, 01:46 AM" "2001 September 9"
"de" "2001 Sept. 9, 01:46:40 Koordinierte Weltzeit" "2001 September 9, Sonntag" "2001-09-09, 01:46" "2001 September 9"
"be" "2001 вер 9, 01:46:40 Універсальны каардынаваны час" "2001 верасня 9, нядзеля" "2001-09-09, 01:46" "2001 верасня 9"
"en" "AD 2001" "Anno Domini 2001 September 9"
"de" "n. Chr. 2001" "n. Chr. 2001 September 9"
"be" "н.э. 2001" "ад нараджэння Хрыстова 2001 верасня 9"
*/
