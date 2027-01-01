// Patterns of dates can ask for the numerals of a language: Hebrew letters for the Hebrew calendar, the days of China's own calendar and Roman months in Hawaiian. ECMA-402 writes every number of a date with a NumberFormat (§11.5.5). V8 and SpiderMonkey have them, and
// JavaScriptCore has not. What all three do in Japanese is in `first-year-of-a-japanese-era.js`.
const date = (locale, options, ...day) => new Intl.DateTimeFormat(locale, { ...options, timeZone: 'UTC' }).format(new Date(0).setUTCFullYear(...day)).replace(/[\u200E\u200F]/g, '^');
for (const [locale, calendar] of [['he', 'hebrew'], ['zh', 'chinese'], ['ja', 'chinese'], ['haw', 'gregory']]) for (const dateStyle of ['long', 'short']) log(locale, dateStyle, date(locale, { calendar, dateStyle }, 2026, 1, 17), date(locale, { calendar, dateStyle }, 2025, 7, 13));
// Only styles have them, and not beside the hours that the locale has not.
log(date('he', { calendar: 'hebrew', year: 'numeric', month: 'long', day: 'numeric' }, 2026, 0, 1), date('he', { calendar: 'hebrew', dateStyle: 'long', timeStyle: 'short', hourCycle: 'h12' }, 2026, 0, 1));
// A year has its thousands but in the sixth millennium, and a numbering system that a program asks for changes nothing.
log([1240, 1239, 2240].map((year) => date('he', { calendar: 'hebrew', dateStyle: 'long' }, year, 9, 9)).join(', '), date('he', { calendar: 'hebrew', dateStyle: 'long', numberingSystem: 'arab' }, 2026, 1, 17), date('zh', { calendar: 'chinese', dateStyle: 'long', numberingSystem: 'arab' }, 2026, 1, 17));
/* v8, spidermonkey:
"he" "long" "ל׳ בשבט תשפ״ו" "י״ט באב תשפ״ה"
"he" "short" "ל׳ בשבט תשפ״ו" "י״ט באב תשפ״ה"
"zh" "long" "2026丙午年正月初一" "2025乙巳年闰六月二十"
"zh" "short" "2026/1/1" "2025/闰6/20"
"ja" "long" "丙午年正月一日" "乙巳年閏六月二〇日"
"ja" "short" "丙午-1-1" "乙巳-閏6-20"
"haw" "long" "17 Pepeluali 2026" "13 ʻAukake 2025"
"haw" "short" "17/ii/26" "13/viii/25"
"12 בטבת 5786" "12 בטבת 5786 בשעה 12:00 AM"
"ט״ו בתשרי א׳, ב׳ בחשוון ה׳ אלפים, כ״ג בתשרי ו׳א׳" "ל׳ בשבט תשפ״ו" "٢٠٢٦丙午年正月初一"
javascriptcore, test262:
"he" "long" "30 בשבט 5786" "19 באב 5785"
"he" "short" "30 בשבט 5786" "19 באב 5785"
"zh" "long" "2026丙午年正月1" "2025乙巳年闰六月20"
"zh" "short" "2026/1/1" "2025/闰6/20"
"ja" "long" "丙午年正月1日" "乙巳年閏六月20日"
"ja" "short" "丙午-1-1" "乙巳-閏6-20"
"haw" "long" "17 Pepeluali 2026" "13 ʻAukake 2025"
"haw" "short" "17/2/26" "13/8/25"
"12 בטבת 5786" "12 בטבת 5786 בשעה 12:00 AM"
"15 בתשרי 5001, 2 בחשוון 5000, 23 בתשרי 6001" "٣٠ בשבט ٥٧٨٦" "٢٠٢٦丙午年正月١"
*/
