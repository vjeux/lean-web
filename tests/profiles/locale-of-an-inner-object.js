// An object makes another one for its locale (ECMA-402 §18.1.1 and §13.5.14): a relative time has plural rules, and a duration a list. In V8 a service can lack a locale that another one has, and the inner object has that of the outer one all the
// same: `nds` has no lists of its own there, and `sat-Olck` no plural rules.
const time = { hours: 1, minutes: 2, seconds: 3, milliseconds: 4 };
for (const tag of ['nds', 'sat-Olck', 'ars', 'no-NO', 'kl', 'prg', 'lij', 'yrl-CO', 'en-GB', 'dsb', 'pl-PL', 'ar-EG']) {
  const relative = new Intl.RelativeTimeFormat(tag);
  const duration = new Intl.DurationFormat(tag, { style: 'narrow' });
  log(tag, relative.resolvedOptions().locale, [1, 2, 0, 1234.5, -1].map((days) => relative.format(days, 'day')).join(' | '));
  log(tag, duration.resolvedOptions().locale, duration.format(time), new Intl.DurationFormat(tag, { style: 'long' }).format(time));
}
/* v8:
"nds" "nds" "+1 d | +2 d | +0 d | +1.234,5 d | -1 d"
"nds" "nds" "1 h, 2 min, 3 s, 4 ms" "1 Stünnen, 2 Minuten, 3 Sekunnen, 4 ms"
"sat-Olck" "sat-Olck" "+᱑ d | +᱒ d | +᱐ d | +᱑,᱒᱓᱔.᱕ d | -᱑ d"
"sat-Olck" "sat-Olck" "᱑ h, ᱒ min, ᱓ s, ᱔ ms" "᱑ h, ᱒ min, ᱓ s, ᱔ ms"
"ars" "ars" "خلال يوم واحد | خلال يومين | خلال ٠ يوم | خلال ١٬٢٣٤٫٥ يوم | قبل يوم واحد"
"ars" "ars" "١ س و٢ د و٣ ث و٤ ملي ث" "ساعة، ودقيقتان، و٣ ثوانٍ، و٤ ملي ثانية"
"no-NO" "no-NO" "om 1 døgn | om 2 døgn | om 0 døgn | om 1 234,5 døgn | for 1 døgn siden"
"no-NO" "no-NO" "1t, 2m, 3s, 4ms" "1 time, 2 minutter, 3 sekunder og 4 millisekunder"
"kl" "kl" "om 1 ulloq unnuarlu | om 2 ulloq unnuarlu | om 0 ulloq unnuarlu | om 1.234,5 ulloq unnuarlu | for 1 ulloq unnuarlu siden"
"kl" "kl" "1 h, 2 min, 3 s, 4 ms" "1 h, 2 min, 3 s, 4 ms"
"prg" "prg" "+1 d | +2 d | +0 d | +1 234,5 d | -1 d"
"prg" "prg" "1 h, 2 min, 3 s, 4 ms" "1 h, 2 min, 3 s, 4 ms"
"lij" "lij" "+1 d | +2 d | +0 d | +1.234,5 d | -1 d"
"lij" "lij" "1 h, 2 min, 3 s, 4 ms" "1 h, 2 min, 3 s, 4 ms"
"yrl-CO" "yrl-CO" "1 ara itá resê | 2 ara itá resê | 0 ara itá resê | 1.234,5 ara itá resê | aikué 1 ara itá"
"yrl-CO" "yrl-CO" "1 h 2 min 3 s 4 ms" "1 hura-ita, 2 minutu-ita, 3 segũdu-ita asuí 4 mirisegũdu rupi"
"en-GB" "en-GB" "in 1 day | in 2 days | in 0 days | in 1,234.5 days | 1 day ago"
"en-GB" "en-GB" "1h 2m 3s 4ms" "1 hour, 2 minutes, 3 seconds, 4 milliseconds"
"dsb" "dsb" "za 1 źeń | za 2 dnja | za 0 dnjow | za 1.234,5 dnjow | pśed 1 dnjom"
"dsb" "dsb" "1 g, 2 min, 3 s, 4 ms" "1 góźina, 2 minuśe, 3 sekundy a 4 milisekundy"
"pl-PL" "pl-PL" "za 1 dzień | za 2 dni | za 0 dni | za 1234,5 dnia | 1 dzień temu"
"pl-PL" "pl-PL" "1 h, 2 min, 3 s i 4 ms" "1 godzina, 2 minuty, 3 sekundy i 4 milisekundy"
"ar-EG" "ar-EG" "خلال يوم واحد | خلال يومين | خلال ٠ يوم | خلال ١٬٢٣٤٫٥ يوم | قبل يوم واحد"
"ar-EG" "ar-EG" "١ س و٢ د و٣ ث و٤ ملي ث" "ساعة، ودقيقتان، و٣ ثوان، و٤ ملي ثانية"
spidermonkey, javascriptcore, test262:
"nds" "nds" "+1 d | +2 d | +0 d | +1.234,5 d | -1 d"
"nds" "nds" "1 h, 2 min, 3 s, 4 ms" "1 Stünnen, 2 Minuten, 3 Sekunnen, 4 ms"
"sat-Olck" "sat-Olck" "+᱑ d | +᱒ d | +᱐ d | +᱑,᱒᱓᱔.᱕ d | -᱑ d"
"sat-Olck" "sat-Olck" "᱑ h, ᱒ min, ᱓ s, ᱔ ms" "᱑ h, ᱒ min, ᱓ s, ᱔ ms"
"ars" "en-US" "in 1 day | in 2 days | in 0 days | in 1,234.5 days | 1 day ago"
"ars" "en-US" "1h 2m 3s 4ms" "1 hour, 2 minutes, 3 seconds, 4 milliseconds"
"no-NO" "no" "om 1 døgn | om 2 døgn | om 0 døgn | om 1 234,5 døgn | for 1 døgn siden"
"no-NO" "no" "1t, 2m, 3s, 4ms" "1 time, 2 minutter, 3 sekunder og 4 millisekunder"
"kl" "kl" "om 1 ulloq unnuarlu | om 2 ulloq unnuarlu | om 0 ulloq unnuarlu | om 1.234,5 ulloq unnuarlu | for 1 ulloq unnuarlu siden"
"kl" "kl" "1 h, 2 min, 3 s, 4 ms" "1 h, 2 min, 3 s, 4 ms"
"prg" "prg" "+1 d | +2 d | +0 d | +1 234,5 d | -1 d"
"prg" "prg" "1 h, 2 min, 3 s, 4 ms" "1 h, 2 min, 3 s, 4 ms"
"lij" "lij" "+1 d | +2 d | +0 d | +1.234,5 d | -1 d"
"lij" "lij" "1 h, 2 min, 3 s, 4 ms" "1 h, 2 min, 3 s, 4 ms"
"yrl-CO" "yrl-CO" "1 ara itá resê | 2 ara itá resê | 0 ara itá resê | 1.234,5 ara itá resê | aikué 1 ara itá"
"yrl-CO" "yrl-CO" "1 h 2 min 3 s 4 ms" "1 hura-ita, 2 minutu-ita, 3 segũdu-ita asuí 4 mirisegũdu rupi"
"en-GB" "en-GB" "in 1 day | in 2 days | in 0 days | in 1,234.5 days | 1 day ago"
"en-GB" "en-GB" "1h 2m 3s 4ms" "1 hour, 2 minutes, 3 seconds, 4 milliseconds"
"dsb" "dsb" "za 1 źeń | za 2 dnja | za 0 dnjow | za 1.234,5 dnjow | pśed 1 dnjom"
"dsb" "dsb" "1 g, 2 min, 3 s, 4 ms" "1 góźina, 2 minuśe, 3 sekundy a 4 milisekundy"
"pl-PL" "pl-PL" "za 1 dzień | za 2 dni | za 0 dni | za 1234,5 dnia | 1 dzień temu"
"pl-PL" "pl-PL" "1 h, 2 min, 3 s i 4 ms" "1 godzina, 2 minuty, 3 sekundy i 4 milisekundy"
"ar-EG" "ar-EG" "خلال يوم واحد | خلال يومين | خلال ٠ يوم | خلال ١٬٢٣٤٫٥ يوم | قبل يوم واحد"
"ar-EG" "ar-EG" "١ س و٢ د و٣ ث و٤ ملي ث" "ساعة، ودقيقتان، و٣ ثوان، و٤ ملي ثانية"
*/
