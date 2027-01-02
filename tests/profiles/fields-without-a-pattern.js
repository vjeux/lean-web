// What a formatter writes for fields that no pattern of the locale has (ECMA-402 §11.2.3 leaves the patterns to the implementation). The locale data say how most of them are put behind another pattern (UTS #35 Part 4, `#Missing_Skeleton_Fields`), and nothing for
// a period of the day and for a fraction of a second. Every engine puts one pattern behind another one and no third, so that an era, a month and a day of the week have only two of them, and an hour with its seconds has no fraction of these.
const parts = (locale, options) => new Intl.DateTimeFormat(locale, { timeZone: 'UTC', ...options }).formatToParts(1e12 + 34).map(({ type, value }) => (type === 'literal' ? value.replace(/[\u00A0\u202F]/g, '_') : `[${value}]`)).join('');
for (const locale of ['en', 'de', 'zh-Hant']) {
  log(locale, parts(locale, { dayPeriod: 'short', minute: 'numeric' }), parts(locale, { hour: 'numeric', hour12: false, fractionalSecondDigits: 3 }), parts(locale, { dayPeriod: 'short', fractionalSecondDigits: 2 }));
  log(locale, parts(locale, { hour: 'numeric', hour12: true, second: 'numeric', fractionalSecondDigits: 2 }), parts(locale, { era: 'short', month: 'long', weekday: 'short' }), parts(locale, { era: 'short', month: 'numeric' }));
}
// Where the day period, the hour and the minute have a pattern, and where a zone stands behind a fraction, nothing is missing.
log(parts('en', { hour: 'numeric', hour12: true, minute: 'numeric', dayPeriod: 'short' }), parts('en', { fractionalSecondDigits: 1, timeZoneName: 'short' }), parts('en', { minute: 'numeric', second: 'numeric', fractionalSecondDigits: 3 }));
// Of two patterns that are as close, `MMMMdd` and `MMMd`, the one whose name is first in ASCII counts.
log(parts('bg', { month: 'short', day: '2-digit' }), parts('bg', { month: 'short', day: 'numeric' }));
// The fraction that stands in the pattern is among the options, and one that got lost is not.
log(...[{ dayPeriod: 'short' }, { second: 'numeric', hour: 'numeric' }].map((more) => new Intl.DateTimeFormat('en', { fractionalSecondDigits: 2, ...more }).resolvedOptions().fractionalSecondDigits));
/* v8, javascriptcore:
"en" "[46] ├AM/PM: [in the morning]┤" "[01] ├F14: [034]┤" "[03] ├AM/PM: [in the morning]┤"
"en" "[1] [AM] (second: [40])" "[AD] [Sun]" "[AD] (month: [9])"
"de" "[46] ├Tageshälfte: [nachts]┤" "[01] Uhr ├F14: [034]┤" "[03] ├Tageshälfte: [nachts]┤"
"de" "[1] [AM] (Sekunde: [40])" "[n. Chr.] [So]" "[n. Chr.] (Monat: [9])"
"zh-Hant" "[46] ├時段: [凌晨]┤" "[1]時 ├F14: [034]┤" "[03] ├時段: [凌晨]┤"
"zh-Hant" "[上午][1]時 (秒: [40])" "[西元] [週日]" "[西元] (月: [9]月)"
"[1]:[46] [in the morning]" "[0] [UTC]" "[46]:[40].[034]"
"[9] [сеп]" "[9].[09]"
2 undefined
spidermonkey:
"en" "[46] (AM/PM: [in the morning])" "[01] (Fractional Second: [034])" "[03] (AM/PM: [in the morning])"
"en" "[1] [AM] (second: [40])" "[AD] [Sun]" "[AD] (month: [9])"
"de" "[46] (Tageshälfte: [nachts])" "[01] Uhr (Fractional Second: [034])" "[03] (Tageshälfte: [nachts])"
"de" "[1] [AM] (Sekunde: [40])" "[n. Chr.] [So]" "[n. Chr.] (Monat: [9])"
"zh-Hant" "[46] (時段: [凌晨])" "[1]時 (Fractional Second: [034])" "[03] (時段: [凌晨])"
"zh-Hant" "[上午][1]時 (秒: [40])" "[西元] [週日]" "[西元] (月: [9]月)"
"[1]:[46] [in the morning]" "[0] [UTC]" "[46]:[40].[034]"
"[9] [сеп]" "[9].[09]"
2 undefined
test262:
"en" "[46] (AM/PM: [in the morning])" "[01] (second: [034])" "[03] (AM/PM: [in the morning])"
"en" "[1] [AM] (second: [40])" "[AD] [Sun]" "[AD] (month: [9])"
"de" "[46] (Tageshälfte: [nachts])" "[01] Uhr (Sekunde: [034])" "[03] (Tageshälfte: [nachts])"
"de" "[1] [AM] (Sekunde: [40])" "[n. Chr.] [So]" "[n. Chr.] (Monat: [9])"
"zh-Hant" "[46] (時段: [凌晨])" "[1]時 (秒: [034])" "[03] (時段: [凌晨])"
"zh-Hant" "[上午][1]時 (秒: [40])" "[西元] [週日]" "[西元] (月: [9]月)"
"[1]:[46] [in the morning]" "[0] [UTC]" "[46]:[40].[034]"
"[9] [сеп]" "[9].[09]"
2 undefined
*/
