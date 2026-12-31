// The calendars of China and Korea count years in cycles of sixty. Unicode's locale data have one era for all days of these calendars, with the number 0 and without a name (UTS #35 Part 4, `#Calendar_Data`). In every engine each cycle is an era,
// by its number in the digits of the locale, and the first one began in the year -2636 (DIFFERENCES.md, "Unicode's locale data as every engine reads them").
const day = (y, m, d) => new Date(0).setUTCFullYear(y, m - 1, d);
const format = (locale, calendar, options) => new Intl.DateTimeFormat(locale, { calendar, timeZone: 'UTC', ...options });
for (const calendar of ['chinese', 'dangi']) for (const [locale, era] of [['en', 'short'], ['fa', 'long'], ['sv', 'narrow'], ['zh', 'short']]) {
  log(calendar, locale, ...[1985, 1984, 1983, 1, -2636, -2700, -3000].map((y) => format(locale, calendar, { era, month: 'numeric' }).format(day(y, 6, 1))));
}
log(format('en', 'chinese', { era: 'short', month: 'long' }).formatToParts(day(1985, 6, 1)).map((part) => `${part.type} ${part.value}`).join('; '));
// Two dates in different cycles have different eras, and the data have no interval for that, so each date is as it is alone: 1983 and 1985 are in two cycles, 1985 and 1986 in one, and 1900 and 2020 have the same name in two. The spaces around the sign are `spaces-in-ranges-of-dates`.
for (const [locale, options] of [['en', { month: 'short', day: 'numeric' }], ['en', { day: 'numeric' }], ['cs', { dateStyle: 'medium' }], ['ko', { month: 'short', day: 'numeric' }]]) {
  log(locale, ...[[1983, 1985], [1985, 1986], [1900, 2020]].map(([first, last]) => format(locale, 'chinese', options).formatRange(day(first, 6, 1), day(last, 8, 1)).replace(/\u2009/g, ' ')));
}
/* all:
"chinese" "en" "78 (month: 4)" "78 (month: 5)" "77 (month: 4)" "44 (month: 4)" "1 (month: 4)" "-1 (month: 5)" "-6 (month: 4)"
"chinese" "fa" "۷۸ ۴" "۷۸ ۵" "۷۷ ۴" "۴۴ ۴" "۱ ۴" "‎−۱ ۵" "‎−۶ ۴"
"chinese" "sv" "78 4" "78 5" "77 4" "44 4" "1 4" "−1 5" "−6 4"
"chinese" "zh" "78 (月: 四月)" "78 (月: 五月)" "77 (月: 四月)" "44 (月: 四月)" "1 (月: 四月)" "-1 (月: 五月)" "-6 (月: 四月)"
"dangi" "en" "78 (month: 4)" "78 (month: 5)" "77 (month: 4)" "44 (month: 4)" "1 (month: 4)" "-1 (month: 5)" "-6 (month: 4)"
"dangi" "fa" "۷۸ ۴" "۷۸ ۵" "۷۷ ۴" "۴۴ ۴" "۱ ۴" "‎−۱ ۵" "‎−۶ ۴"
"dangi" "sv" "78 4" "78 5" "77 4" "44 4" "1 4" "−1 5" "−6 4"
"dangi" "zh" "78 (月: 四月)" "78 (月: 五月)" "77 (月: 四月)" "44 (月: 四月)" "1 (月: 四月)" "-1 (月: 五月)" "-6 (月: 四月)"
"era 78; literal  (month: ; month Fourth Month; literal )"
"en" "Mo4 20 – Mo6 15" "Mo4 13, yi-chou – Mo6 26, bing-yin" "Mo5 5 – Mo6 12"
"en" "20 – 15" "4/13/2 – 6/26/3" "5 – 12"
"cs" "20. 4. 60 – 15. 6. 2" "2-04-13 – 3-06-26" "5. 5. 37 – 12. 6. 37"
"ko" "4월 20일 – 6월 15일" "을축 4월 13 – 병인 6월 26" "5월 5일 – 6월 12일"
*/
