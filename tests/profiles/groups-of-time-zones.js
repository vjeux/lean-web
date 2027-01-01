// When a time zone has the name of its group, and which of two times is the standard one (ECMA-402 §11.5.5 leaves the words to the implementation; UTS #35 Part 4, `#Metazone_Names`). ICU has a group from 1970 to the end of 9999 where the data don't say it,
// and a standard offset for each zone that no time is behind: Ireland has its winter time for the standard one, but for the three years before 1971.
const name = (timeZone, time, timeZoneName = 'long') => new Intl.DateTimeFormat('en', { timeZone, timeZoneName }).formatToParts(time).find((part) => part.type === 'timeZoneName').value;
for (const time of [-1, 0, 253402300739999, 253402300740000]) log(time, name('America/New_York', time), name('America/New_York', time, 'longGeneric'), name('Asia/Tokyo', time));
for (const day of ['1968-07-01', '1971-06-15', '1971-12-15', '1972-07-01', '2026-01-15', '2026-07-15']) log(day, name('Europe/Dublin', Date.parse(day)), name('Europe/Dublin', Date.parse(day), 'longGeneric'));
for (const [zone, day] of [['Africa/Casablanca', '2018-06-15'], ['Africa/Casablanca', '2018-12-15'], ['Africa/Windhoek', '2005-06-15'], ['Africa/Windhoek', '2005-12-15'], ['Europe/Prague', '1947-01-15']]) {
  log(zone, day, name(zone, Date.parse(day)), name(zone, Date.parse(day), 'longGeneric'));
}
// A standard name where a zone has no daylight saving time for half a year before and behind, and a place where its clocks show another time than those of the zone that stands for the group.
log(new Intl.DateTimeFormat('de', { timeZone: 'Europe/Paris', timeZoneName: 'longGeneric' }).format(Date.parse('1977-07-15')));
for (const [zone, day] of [['America/Noronha', '1999-07-09'], ['America/Noronha', '2003-07-09'], ['America/Winnipeg', '2025-01-15'], ['Africa/Algiers', '1971-07-09'], ['America/Punta_Arenas', '2017-03-01']]) {
  log(zone, day, name(zone, Date.parse(day), 'longGeneric'));
}
/* all:
-1 "GMT-05:00" "New York Time" "GMT+09:00"
0 "Eastern Standard Time" "Eastern Time" "Japan Standard Time"
253402300739999 "Eastern Standard Time" "Eastern Time" "Japan Standard Time"
253402300740000 "GMT-05:00" "New York Time" "GMT+09:00"
"1968-07-01" "Irish Standard Time" "Ireland Time"
"1971-06-15" "GMT+01:00" "Ireland Time"
"1971-12-15" "Greenwich Mean Time" "Ireland Time"
"1972-07-01" "Irish Standard Time" "Ireland Time"
"2026-01-15" "Greenwich Mean Time" "Ireland Time"
"2026-07-15" "Irish Standard Time" "Ireland Time"
"Africa/Casablanca" "2018-06-15" "Western European Standard Time" "Western European Time (Casablanca)"
"Africa/Casablanca" "2018-12-15" "GMT+01:00" "Morocco Time"
"Africa/Windhoek" "2005-06-15" "West Africa Time" "Namibia Time"
"Africa/Windhoek" "2005-12-15" "GMT+02:00" "Namibia Time"
"Europe/Prague" "1947-01-15" "GMT+00:00" "Czechia Time"
"15.7.1977, Mitteleuropäische Zeit (Frankreich)"
"America/Noronha" "1999-07-09" "Fernando de Noronha Time"
"America/Noronha" "2003-07-09" "Fernando de Noronha Standard Time"
"America/Winnipeg" "2025-01-15" "Central Time"
"Africa/Algiers" "1971-07-09" "Western European Time (Algiers)"
"America/Punta_Arenas" "2017-03-01" "Punta Arenas Time"
*/
