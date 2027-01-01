// How ICU, and with it every engine, answers a request for the parts of a time otherwise than UTS #35 says (DIFFERENCES.md): a zone with its whole name has the pattern for a zone with a short one, for the letter and the width of a field
// count together; and hours up to 12 have the two halves of a day also where the locale has its own periods of a day in its pattern for them, as Chinese in traditional characters has.
const at = (locale, options) => new Intl.DateTimeFormat(locale, { timeZone: 'UTC', hour12: true, ...options }).format(Date.UTC(2026, 6, 1, 1, 30)).replace(/[\u00A0\u202F]/g, '_');
const time = { hour: 'numeric', minute: 'numeric', second: 'numeric' };
for (const timeZoneName of ['long', 'longGeneric', 'short']) log('es', timeZoneName, at('es', { ...time, timeZoneName, timeZone: 'Europe/Paris' }));
for (const hour of ['numeric', '2-digit']) log('zh-Hant', hour, at('zh-Hant', { hour }), at('zh-Hant', { hour, dayPeriod: 'short' }));
for (const options of [time, { ...time, timeZoneName: 'short' }, { weekday: 'long', hour: 'numeric' }]) log('zh-Hant', Object.keys(options).join(), at('zh-Hant', options));
/* all:
"es" "long" "3:30:00 a. m. hora de verano de Europa central"
"es" "longGeneric" "3:30:00 a. m. (hora de Europa central)"
"es" "short" "3:30:00 a. m. CEST"
"zh-Hant" "numeric" "上午1時" "凌晨1時"
"zh-Hant" "2-digit" "上午01時" "凌晨01時"
"zh-Hant" "hour,minute,second" "上午1:30:00"
"zh-Hant" "hour,minute,second,timeZoneName" "上午1:30:00 [UTC]"
"zh-Hant" "weekday,hour" "星期三上午1時"
*/
