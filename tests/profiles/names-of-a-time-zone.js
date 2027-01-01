// With Temporal, a formatter keeps the name of a time zone that it was given, in the letters of the time zone database (`sec-createdatetimeformat` of the
// proposal). ECMA-402 §11.1.2 alone takes the primary name of the zone: SpiderMonkey does so, and V8 takes the name that ICU has, which is that of the locale data.
const zone = (timeZone) => {
  try {
    return new Intl.DateTimeFormat('en', { timeZone }).resolvedOptions().timeZone;
  } catch (e) {
    return e.name;
  }
};
log(zone('asia/calcutta'), zone('Asia/Kolkata'), zone('Etc/UTC'), zone('US/Pacific'));
log(new Temporal.ZonedDateTime(0n, 'asia/calcutta').timeZoneId);
// The names of Greenwich, and zones with the rules of a federal law.
log(['GMT', 'Etc/GMT0', 'Greenwich', 'UCT', 'Zulu', 'Etc/GMT+5', '+00:00'].map(zone).join());
log(['EST5EDT', 'EST', 'MET', 'Europe/Belfast', 'Pacific/Yap', 'Atlantic/Jan_Mayen'].map(zone).join());
// Names that only ICU has. Temporal has two of them, in JavaScriptCore.
log(['PST', 'mit', 'SystemV/EST5EDT', 'Canada/East-Saskatchewan', 'US/Pacific-New', 'Etc/Unknown'].map(zone).join());
for (const name of ['PST', 'US/Pacific-New', 'Canada/East-Saskatchewan']) {
  try {
    log(new Temporal.ZonedDateTime(0n, name).toString());
  } catch (e) {
    log(e.name);
  }
}
log(new Temporal.ZonedDateTime(0n, 'GMT').toLocaleString('en', { timeZoneName: 'long' }));
log(new Intl.DateTimeFormat('en', { timeZone: 'EST5EDT', timeZoneName: 'long' }).format(0));
/* v8:
"Asia/Calcutta" "Asia/Calcutta" "UTC" "America/Los_Angeles"
"Asia/Calcutta"
"UTC,UTC,UTC,UTC,UTC,Etc/GMT+5,+00:00"
"EST5EDT,America/Panama,Europe/Brussels,Europe/London,Pacific/Truk,Arctic/Longyearbyen"
"America/Los_Angeles,Pacific/Apia,SystemV/EST5EDT,America/Regina,America/Los_Angeles,RangeError"
"RangeError"
"RangeError"
"RangeError"
"1/1/1970, 12:00:00 AM Coordinated Universal Time"
"12/31/1969, GMT-05:00"
spidermonkey:
"Asia/Kolkata" "Asia/Kolkata" "UTC" "America/Los_Angeles"
"Asia/Calcutta"
"UTC,UTC,UTC,UTC,UTC,Etc/GMT+5,+00:00"
"America/New_York,America/Panama,Europe/Brussels,Europe/London,Pacific/Chuuk,Arctic/Longyearbyen"
"RangeError,RangeError,RangeError,RangeError,RangeError,RangeError"
"RangeError"
"RangeError"
"RangeError"
"1/1/1970, 12:00:00 AM Greenwich Mean Time"
"12/31/1969, Eastern Standard Time"
javascriptcore:
"Asia/Calcutta" "Asia/Kolkata" "Etc/UTC" "US/Pacific"
"Asia/Calcutta"
"GMT,Etc/GMT0,Greenwich,UCT,Zulu,Etc/GMT+5,+00:00"
"EST5EDT,EST,MET,Europe/Belfast,Pacific/Yap,Atlantic/Jan_Mayen"
"RangeError,RangeError,RangeError,Canada/East-Saskatchewan,US/Pacific-New,RangeError"
"RangeError"
"1969-12-31T16:00:00-08:00[US/Pacific-New]"
"1969-12-31T18:00:00-06:00[Canada/East-Saskatchewan]"
"1/1/1970, 12:00:00 AM Greenwich Mean Time"
"12/31/1969, Eastern Standard Time"
test262:
"Asia/Calcutta" "Asia/Kolkata" "Etc/UTC" "US/Pacific"
"Asia/Calcutta"
"GMT,Etc/GMT0,Greenwich,UCT,Zulu,Etc/GMT+5,+00:00"
"EST5EDT,EST,MET,Europe/Belfast,Pacific/Yap,Atlantic/Jan_Mayen"
"RangeError,RangeError,RangeError,RangeError,RangeError,RangeError"
"RangeError"
"RangeError"
"RangeError"
"1/1/1970, 12:00:00 AM Greenwich Mean Time"
"12/31/1969, GMT-05:00"
*/
