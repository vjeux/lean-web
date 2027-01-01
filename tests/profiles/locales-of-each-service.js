// Which locales a service has (ECMA-402 §9.1 leaves that to the implementation). All three engines have those that ICU takes from Unicode's locale data, which has 215 documents more, as for Haitian and Latin. V8 looks for each service whether
// the data have something of it, and has two names beside that stand for other locales. Its plural rules are those of a language, so that `en-US`, the default locale, is not among them, and some have no document.
const services = ['DateTimeFormat', 'DisplayNames', 'DurationFormat', 'ListFormat', 'NumberFormat', 'PluralRules', 'RelativeTimeFormat', 'Segmenter'];
const own = (service, tag) => new Intl[service](tag, { type: service === 'DisplayNames' ? 'region' : undefined }).resolvedOptions().locale;
for (const tag of ['ht', 'la-VA', 'az-Arab', 'mn-Mong-CN', 'ca-ES-valencia', 'ars', 'no-NO', 'nb-NO', 'lag-TZ', 'nds', 'guw', 'en-US', 'zh-TW', 'sr-ME']) {
  const by = new Map();
  for (const service of services) by.set(own(service, tag), [...(by.get(own(service, tag)) ?? []), service]);
  log(tag, [...by].map(([locale, some]) => `${locale}: ${some.length === services.length ? 'all' : some.join()}`).join('; '));
}
log(Intl.NumberFormat.supportedLocalesOf(['ht', 'la', 'ny', 'ts', 'bal', 'af', 'zu']).join());
log(new Intl.PluralRules().resolvedOptions().locale, Intl.getCanonicalLocales(['ars', 'no-NO']).join());
log(new Intl.NumberFormat('ars').format(1234.5), new Intl.DateTimeFormat('no-NO', { dateStyle: 'long', timeZone: 'UTC' }).format(0), new Intl.PluralRules('guw').select(0), new Intl.PluralRules('ht').select(1));
/* v8:
"ht" "en-US: all"
"la-VA" "en-US: all"
"az-Arab" "az: all"
"mn-Mong-CN" "mn: all"
"ca-ES-valencia" "ca-ES: DateTimeFormat,DisplayNames,DurationFormat,ListFormat,NumberFormat,RelativeTimeFormat,Segmenter; ca: PluralRules"
"ars" "ars: DateTimeFormat,DisplayNames,DurationFormat,NumberFormat,PluralRules,RelativeTimeFormat,Segmenter; en-US: ListFormat"
"no-NO" "no-NO: DateTimeFormat,DisplayNames,DurationFormat,ListFormat,NumberFormat,RelativeTimeFormat,Segmenter; no: PluralRules"
"nb-NO" "nb: DateTimeFormat,DisplayNames,DurationFormat,ListFormat,NumberFormat,PluralRules,RelativeTimeFormat; nb-NO: Segmenter"
"lag-TZ" "lag-TZ: DateTimeFormat,DisplayNames,RelativeTimeFormat,Segmenter; en-US: DurationFormat,ListFormat,NumberFormat; lag: PluralRules"
"nds" "nds: DateTimeFormat,DisplayNames,DurationFormat,NumberFormat,RelativeTimeFormat,Segmenter; en-US: ListFormat,PluralRules"
"guw" "en-US: DateTimeFormat,DisplayNames,DurationFormat,ListFormat,NumberFormat,RelativeTimeFormat,Segmenter; guw: PluralRules"
"en-US" "en-US: DateTimeFormat,DisplayNames,DurationFormat,ListFormat,NumberFormat,RelativeTimeFormat,Segmenter; en: PluralRules"
"zh-TW" "zh-TW: DateTimeFormat,DisplayNames,DurationFormat,ListFormat,NumberFormat,RelativeTimeFormat,Segmenter; zh: PluralRules"
"sr-ME" "sr-ME: DateTimeFormat,DisplayNames,DurationFormat,ListFormat,NumberFormat,RelativeTimeFormat,Segmenter; sr: PluralRules"
"af,zu"
"en-US" "ars,no-NO"
"١٬٢٣٤٫٥" "1. januar 1970" "one" "one"
spidermonkey, javascriptcore, test262:
"ht" "en-US: all"
"la-VA" "en-US: all"
"az-Arab" "az: all"
"mn-Mong-CN" "mn: all"
"ca-ES-valencia" "ca-ES: all"
"ars" "en-US: all"
"no-NO" "no: all"
"nb-NO" "nb-NO: all"
"lag-TZ" "lag-TZ: all"
"nds" "nds: all"
"guw" "en-US: all"
"en-US" "en-US: all"
"zh-TW" "zh-TW: all"
"sr-ME" "sr-ME: all"
"af,zu"
"en-US" "ars,no-NO"
"1,234.5" "1. januar 1970" "other" "one"
*/
