// The names of the zone of Greenwich, which the database has under many names (ECMA-402 §11.5.5 leaves the words to the implementation): UTC has a name of its own in the locale data, and Etc/GMT has another one.
const name = (timeZone, timeZoneName) => new Intl.DateTimeFormat('en', { timeZone, timeZoneName }).formatToParts(0).find((part) => part.type === 'timeZoneName').value;
for (const zone of ['UTC', 'Etc/GMT', 'GMT', 'Etc/GMT0', 'Africa/Abidjan', 'Europe/London']) log(zone, name(zone, 'long'), name(zone, 'short'), name(zone, 'longOffset'));
// An offset from UTC of nothing has the same names as that zone.
log(name('+00:00', 'long'), name('+01:00', 'long'));
/* v8:
"UTC" "Coordinated Universal Time" "UTC" "GMT+00:00"
"Etc/GMT" "Coordinated Universal Time" "UTC" "GMT+00:00"
"GMT" "Coordinated Universal Time" "UTC" "GMT+00:00"
"Etc/GMT0" "Greenwich Mean Time" "GMT" "GMT+00:00"
"Africa/Abidjan" "Greenwich Mean Time" "GMT" "GMT+00:00"
"Europe/London" "GMT+01:00" "GMT+1" "GMT+01:00"
"Greenwich Mean Time" "GMT+01:00"
spidermonkey:
"UTC" "Coordinated Universal Time" "UTC" "GMT+00:00"
"Etc/GMT" "Coordinated Universal Time" "UTC" "GMT+00:00"
"GMT" "Coordinated Universal Time" "UTC" "GMT+00:00"
"Etc/GMT0" "Coordinated Universal Time" "UTC" "GMT+00:00"
"Africa/Abidjan" "Greenwich Mean Time" "GMT" "GMT+00:00"
"Europe/London" "GMT+01:00" "GMT+1" "GMT+01:00"
"Greenwich Mean Time" "GMT+01:00"
javascriptcore, test262:
"UTC" "Coordinated Universal Time" "UTC" "GMT+00:00"
"Etc/GMT" "Greenwich Mean Time" "GMT" "GMT+00:00"
"GMT" "Greenwich Mean Time" "GMT" "GMT+00:00"
"Etc/GMT0" "Greenwich Mean Time" "GMT" "GMT+00:00"
"Africa/Abidjan" "Greenwich Mean Time" "GMT" "GMT+00:00"
"Europe/London" "GMT+01:00" "GMT+1" "GMT+01:00"
"Greenwich Mean Time" "GMT+01:00"
*/
