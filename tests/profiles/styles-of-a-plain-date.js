// not yet: v8, javascriptcore
// A date style is one pattern, whether a time value, an Instant or a plain date is formatted: it has a field for each part of the date, and Temporal's chapter takes another format only when one of these is not allowed (AdjustDateTimeStyleFormat). V8 looks for a
// format with the same fields instead, which is another pattern in many languages. In China's and Korea's calendar it loses the year there, and so does JavaScriptCore.
const day = Temporal.PlainDate.from('2019-06-01');
const both = (locale, calendar, dateStyle) => {
  const format = new Intl.DateTimeFormat(locale, { calendar, dateStyle, timeZone: 'UTC' });
  return [format.format(Date.UTC(2019, 5, 1)), format.format(day.withCalendar(calendar))];
};
log(...both('ja', 'gregory', 'long'), ...both('en-AU', 'gregory', 'full'), ...both('he', 'hebrew', 'long'));
log(...both('en', 'chinese', 'long'), ...both('zh', 'chinese', 'short'), ...both('ko', 'dangi', 'medium'));
/* v8:
"2019年6月1日" "2019/6/1" "Saturday, 1 June 2019" "Saturday 1 June 2019" "כ״ז באייר תשע״ט" "27 באייר 5779"
"Fourth Month 28, 2019(ji-hai)" "Fourth Month 28" "2019/4/28" "4-28" "36. 4. 28." "2019. 4. 28."
spidermonkey:
"2019年6月1日" "2019年6月1日" "Saturday, 1 June 2019" "Saturday, 1 June 2019" "כ״ז באייר תשע״ט" "כ״ז באייר תשע״ט"
"Fourth Month 28, 2019(ji-hai)" "Fourth Month 28, 2019(ji-hai)" "2019/4/28" "2019/4/28" "36. 4. 28." "36. 4. 28."
javascriptcore:
"2019年6月1日" "2019年6月1日" "Saturday, 1 June 2019" "Saturday, 1 June 2019" "27 באייר 5779" "27 באייר 5779"
"Fourth Month 28, 2019(ji-hai)" "Fourth Month 28" "2019/4/28" "4-28" "36. 4. 28." "36. 4. 28."
test262:
"2019年6月1日" "2019年6月1日" "Saturday, 1 June 2019" "Saturday, 1 June 2019" "27 באייר 5779" "27 באייר 5779"
"Fourth Month 28, 2019(ji-hai)" "Fourth Month 28, 2019(ji-hai)" "2019/4/28" "2019/4/28" "36. 4. 28." "36. 4. 28."
*/
