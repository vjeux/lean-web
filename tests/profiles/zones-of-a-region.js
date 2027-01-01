// The time zones of a region (ECMA-402 §15.5.14, which leaves them open): the primary names of those that `zone.tab` has there. V8 and JavaScriptCore have the names of ICU.
const zones = (region) => (new Intl.Locale('en', { region }).getTimeZones() ?? ['none']).join();
for (const region of ['IN', 'VN', 'UA', 'KI', 'FM', 'ER', 'SJ', 'AR', 'ZZ', 'EU', '840', 'BU']) log(region, zones(region));
log(new Intl.Locale('en').getTimeZones());
log(zones('001').split(',').slice(0, 6).join(), zones('001').split(',').filter((zone) => zone.startsWith('SystemV')).length);
/* v8:
"IN" "Asia/Calcutta"
"VN" "Asia/Saigon"
"UA" "Europe/Kiev,Europe/Simferopol"
"KI" "Pacific/Enderbury,Pacific/Kiritimati,Pacific/Tarawa"
"FM" "Pacific/Kosrae,Pacific/Ponape,Pacific/Truk"
"ER" "Africa/Asmera"
"SJ" "Arctic/Longyearbyen"
"AR" "America/Argentina/La_Rioja,America/Argentina/Rio_Gallegos,America/Argentina/Salta,America/Argentina/San_Juan,America/Argentina/San_Luis,America/Argentina/Tucuman,America/Argentina/Ushuaia,America/Buenos_Aires,America/Catamarca,America/Cordoba,America/Jujuy,America/Mendoza"
"ZZ" ""
"EU" ""
"840" "America/Adak,America/Anchorage,America/Boise,America/Chicago,America/Denver,America/Detroit,America/Indiana/Knox,America/Indiana/Marengo,America/Indiana/Petersburg,America/Indiana/Tell_City,America/Indiana/Vevay,America/Indiana/Vincennes,America/Indiana/Winamac,America/Indianapolis,America/Juneau,America/Kentucky/Monticello,America/Los_Angeles,America/Louisville,America/Menominee,America/Metlakatla,America/New_York,America/Nome,America/North_Dakota/Beulah,America/North_Dakota/Center,America/North_Dakota/New_Salem,America/Phoenix,America/Sitka,America/Yakutat,Pacific/Honolulu"
"BU" "Asia/Rangoon"
undefined
"CST6CDT,EST5EDT,Etc/GMT,Etc/GMT+1,Etc/GMT+10,Etc/GMT+11" 13
spidermonkey, test262:
"IN" "Asia/Kolkata"
"VN" "Asia/Ho_Chi_Minh"
"UA" "Europe/Kyiv,Europe/Simferopol"
"KI" "Pacific/Kanton,Pacific/Kiritimati,Pacific/Tarawa"
"FM" "Pacific/Chuuk,Pacific/Kosrae,Pacific/Pohnpei"
"ER" "Africa/Asmara"
"SJ" "Arctic/Longyearbyen"
"AR" "America/Argentina/Buenos_Aires,America/Argentina/Catamarca,America/Argentina/Cordoba,America/Argentina/Jujuy,America/Argentina/La_Rioja,America/Argentina/Mendoza,America/Argentina/Rio_Gallegos,America/Argentina/Salta,America/Argentina/San_Juan,America/Argentina/San_Luis,America/Argentina/Tucuman,America/Argentina/Ushuaia"
"ZZ" ""
"EU" ""
"840" "America/Adak,America/Anchorage,America/Boise,America/Chicago,America/Denver,America/Detroit,America/Indiana/Indianapolis,America/Indiana/Knox,America/Indiana/Marengo,America/Indiana/Petersburg,America/Indiana/Tell_City,America/Indiana/Vevay,America/Indiana/Vincennes,America/Indiana/Winamac,America/Juneau,America/Kentucky/Louisville,America/Kentucky/Monticello,America/Los_Angeles,America/Menominee,America/Metlakatla,America/New_York,America/Nome,America/North_Dakota/Beulah,America/North_Dakota/Center,America/North_Dakota/New_Salem,America/Phoenix,America/Sitka,America/Yakutat,Pacific/Honolulu"
"BU" "Asia/Yangon"
undefined
"" 0
javascriptcore:
"IN" "Asia/Calcutta"
"VN" "Asia/Saigon"
"UA" "Europe/Kiev,Europe/Simferopol"
"KI" "Pacific/Enderbury,Pacific/Kiritimati,Pacific/Tarawa"
"FM" "Pacific/Kosrae,Pacific/Ponape,Pacific/Truk"
"ER" "Africa/Asmera"
"SJ" "Arctic/Longyearbyen"
"AR" "America/Argentina/La_Rioja,America/Argentina/Rio_Gallegos,America/Argentina/Salta,America/Argentina/San_Juan,America/Argentina/San_Luis,America/Argentina/Tucuman,America/Argentina/Ushuaia,America/Buenos_Aires,America/Catamarca,America/Cordoba,America/Jujuy,America/Mendoza"
"ZZ" ""
"EU" ""
"840" ""
"BU" ""
undefined
"Etc/GMT,Etc/GMT+1,Etc/GMT+10,Etc/GMT+11,Etc/GMT+12,Etc/GMT+2" 13
*/
