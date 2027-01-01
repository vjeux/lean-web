// The first year of an era of the Japanese calendar is `元年` in Japanese, and not `1年`, wherever the word for a year stands behind it: with styles, in single fields and in ranges. Every other such year has ASCII digits, whatever the numbering system is.
const at = (...day) => new Date(0).setUTCFullYear(...day);
const first = at(2019, 5, 1), second = at(2020, 5, 1);
const of = (locale, options) => new Intl.DateTimeFormat(locale, { calendar: 'japanese', timeZone: 'UTC', ...options });
const parts = (all) => all.map(({ type, value }) => `${type}=${value}`).join(' ');
log(parts(of('ja', { dateStyle: 'long' }).formatToParts(first)), of('ja', { dateStyle: 'full' }).format(second), of('ja-US', { dateStyle: 'medium' }).format(first));
log(parts(of('ja', { year: 'numeric' }).formatToParts(first)), parts(of('ja', { year: 'numeric' }).formatRangeToParts(first, second)), of('ja', { year: '2-digit', month: 'long' }).format(first));
log(of('ja', { year: 'numeric', month: 'long', day: 'numeric', numberingSystem: 'arab' }).format(first), of('ja', { year: 'numeric', numberingSystem: 'hanidec' }).format(second));
// Without the word there is a number, and so there is in other languages that have the word, and in other calendars.
log(of('ja', { dateStyle: 'short' }).format(first), of('zh', { dateStyle: 'long' }).format(first), of('yue', { year: 'numeric' }).format(first), new Intl.DateTimeFormat('ja', { calendar: 'roc', year: 'numeric', timeZone: 'UTC' }).format(at(1912, 5, 1)));
/* all:
"era=令和 year=元 literal=年 month=6 literal=月 day=1 literal=日" "令和2年6月1日月曜日" "令和元年6月1日"
"era=令和 year=元 literal=年" "era=令和 year=元 literal=年～ year=2 literal=年" "令和元年6月"
"令和元年٦月١日" "令和2年"
"R1/6/1" "令和1年6月1日" "令和1年" "民国1年"
*/
