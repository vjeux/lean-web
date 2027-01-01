// The currencies that `Intl.supportedValuesOf` has (ECMA-402 §6.4, which leaves it to the implementation which ones have a name there): all that the locale data have a name for. V8 has those that ICU lists as common ones in use, and four others.
const currencies = Intl.supportedValuesOf('currency');
log(currencies.length, currencies.join() === [...currencies].sort().join());
log(['EUR', 'DEM', 'HRK', 'VEF', 'SVC', 'XDR', 'XSU', 'ZWL', 'XAU', 'XXX', 'USN', 'CLF', 'BYR', 'BGN', 'LSM', 'XCG'].filter((code) => currencies.includes(code)).join());
// One that is not in the list has its name all the same.
log(['DEM', 'XAU', 'VEF'].map((code) => new Intl.DisplayNames('en', { type: 'currency' }).of(code)).join());
/* v8:
162 true
"EUR,HRK,SVC,XDR,XSU,ZWL,BGN,XCG"
"German Mark,Gold,Venezuelan Bolívar (2008–2018)"
spidermonkey, javascriptcore, test262:
307 true
"EUR,DEM,HRK,VEF,SVC,XDR,XSU,ZWL,XAU,XXX,USN,CLF,BYR,BGN,XCG"
"German Mark,Gold,Venezuelan Bolívar (2008–2018)"
*/
