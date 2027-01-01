// The zones that `Intl.supportedValuesOf` has (ECMA-402 §6.5.2): the primary names of all. V8 has those of ICU, and only of the zones that are in a country.
const zones = Intl.supportedValuesOf('timeZone');
log(zones.length, zones.join() === [...zones].sort().join());
log(['UTC', 'Etc/GMT+5', 'Asia/Kolkata', 'Asia/Calcutta', 'Europe/Kyiv', 'Europe/Kiev', 'EST5EDT', 'Africa/Asmara', 'PST', 'Pacific/Kanton', 'Pacific/Enderbury'].filter((zone) => zones.includes(zone)).join());
/* v8:
418 true
"Asia/Calcutta,Europe/Kiev,Pacific/Enderbury"
spidermonkey, javascriptcore:
445 true
"UTC,Etc/GMT+5,Asia/Kolkata,Europe/Kyiv,Africa/Asmara,Pacific/Kanton"
test262:
450 true
"UTC,Etc/GMT+5,Asia/Kolkata,Europe/Kyiv,EST5EDT,Africa/Asmara,Pacific/Kanton"
*/
