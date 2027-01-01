// How many digits an amount has behind its point (ECMA-402 §16.5.1, CurrencyDigits). The text leaves open how many where there is information about a currency; here it is what Unicode's locale data say, 0 for HUF, IQD, LUF and ITL,
// as in V8. SpiderMonkey and JavaScriptCore go by ISO 4217's list of currencies in use, where an old one has 2 as one has that nobody knows; JavaScriptCore has the list of an earlier year, with the old rouble of Belarus and without the
// digits of UYW.
const digits = (currency) => new Intl.NumberFormat('en', { style: 'currency', currency }).resolvedOptions().maximumFractionDigits;
log(...['EUR', 'JPY', 'KWD', 'CLF', 'HUF', 'IQD', 'LUF', 'ITL', 'BYR', 'UYW', 'XXX', 'AAA'].map((code) => `${code}:${digits(code)}`));
/* v8, test262:
"EUR:2" "JPY:0" "KWD:3" "CLF:4" "HUF:0" "IQD:0" "LUF:0" "ITL:0" "BYR:0" "UYW:4" "XXX:2" "AAA:2"
spidermonkey:
"EUR:2" "JPY:0" "KWD:3" "CLF:4" "HUF:2" "IQD:3" "LUF:2" "ITL:2" "BYR:2" "UYW:4" "XXX:2" "AAA:2"
javascriptcore:
"EUR:2" "JPY:0" "KWD:3" "CLF:4" "HUF:2" "IQD:3" "LUF:2" "ITL:2" "BYR:0" "UYW:2" "XXX:2" "AAA:2"
*/
