// Where a time zone has a name by its city, that is the city's name in the language of the locale (ECMA-402 §11.5.5 leaves it to the implementation, UTS #35 Part 4, `#Time_Zone_Goals`, says so).
const name = (locale, timeZone, timeZoneName) => new Intl.DateTimeFormat(locale, { timeZone, timeZoneName }).formatToParts(0).find((part) => part.type === 'timeZoneName').value;
for (const [locale, zone] of [['de', 'America/Mexico_City'], ['de', 'Europe/Moscow'], ['pl', 'America/New_York'], ['ja', 'Australia/Sydney'], ['en', 'America/Phoenix']]) log(locale, zone, name(locale, zone, 'shortGeneric'));
/* v8, javascriptcore, test262:
"de" "America/Mexico_City" "Mexiko-Stadt (Ortszeit)"
"de" "Europe/Moscow" "Moskau (Ortszeit)"
"pl" "America/New_York" "czas: Nowy Jork"
"ja" "Australia/Sydney" "シドニー時間"
"en" "America/Phoenix" "MST"
spidermonkey:
"de" "America/Mexico_City" "Mexico City (Ortszeit)"
"de" "Europe/Moscow" "Moscow (Ortszeit)"
"pl" "America/New_York" "czas: New York"
"ja" "Australia/Sydney" "Sydney時間"
"en" "America/Phoenix" "MST"
*/
