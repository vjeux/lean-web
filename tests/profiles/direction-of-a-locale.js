// The direction of the text in a locale (ECMA-402 §15.5.16): that of its script, or of the likely one. V8 has `ltr` where that is not known. JavaScriptCore goes by the layout in the locale data that ICU opens for the locale.
const direction = (tag) => String(new Intl.Locale(tag).getTextInfo().direction);
for (const tags of ['he iw yi ji ar ars arb fa ur ps', 'dv bal sdh apc dv-MV', 'az az-Arab az-IR ku-Arab ku-IQ uz-AF uz-Arab pa-PK pa-Arab kk-CN kk-Arab ff-Adlm', 'ckb ckb-US ks ks-IN ks-Deva sd sd-Deva ug lrc nqo syr', 'en und xx xx-Arab en-Arab he-Latn und-Hebr und-IR en-Zzzz en-Brai', 'sh prs']) {
  log(tags.split(' ').map((tag) => `${tag} ${direction(tag)}`).join(', '));
}
/* v8:
"he rtl, iw rtl, yi rtl, ji rtl, ar rtl, ars rtl, arb rtl, fa rtl, ur rtl, ps rtl"
"dv rtl, bal rtl, sdh rtl, apc rtl, dv-MV rtl"
"az ltr, az-Arab rtl, az-IR rtl, ku-Arab rtl, ku-IQ rtl, uz-AF rtl, uz-Arab rtl, pa-PK rtl, pa-Arab rtl, kk-CN rtl, kk-Arab rtl, ff-Adlm rtl"
"ckb rtl, ckb-US rtl, ks rtl, ks-IN rtl, ks-Deva ltr, sd rtl, sd-Deva ltr, ug rtl, lrc rtl, nqo rtl, syr rtl"
"en ltr, und ltr, xx ltr, xx-Arab rtl, en-Arab rtl, he-Latn ltr, und-Hebr rtl, und-IR rtl, en-Zzzz ltr, en-Brai ltr"
"sh ltr, prs rtl"
spidermonkey, test262:
"he rtl, iw rtl, yi rtl, ji rtl, ar rtl, ars rtl, arb rtl, fa rtl, ur rtl, ps rtl"
"dv rtl, bal rtl, sdh rtl, apc rtl, dv-MV rtl"
"az ltr, az-Arab rtl, az-IR rtl, ku-Arab rtl, ku-IQ rtl, uz-AF rtl, uz-Arab rtl, pa-PK rtl, pa-Arab rtl, kk-CN rtl, kk-Arab rtl, ff-Adlm rtl"
"ckb rtl, ckb-US rtl, ks rtl, ks-IN rtl, ks-Deva ltr, sd rtl, sd-Deva ltr, ug rtl, lrc rtl, nqo rtl, syr rtl"
"en ltr, und ltr, xx undefined, xx-Arab rtl, en-Arab rtl, he-Latn ltr, und-Hebr rtl, und-IR rtl, en-Zzzz undefined, en-Brai undefined"
"sh ltr, prs rtl"
javascriptcore:
"he rtl, iw rtl, yi rtl, ji ltr, ar rtl, ars rtl, arb ltr, fa rtl, ur rtl, ps rtl"
"dv ltr, bal ltr, sdh ltr, apc ltr, dv-MV ltr"
"az ltr, az-Arab ltr, az-IR ltr, ku-Arab ltr, ku-IQ ltr, uz-AF rtl, uz-Arab rtl, pa-PK rtl, pa-Arab rtl, kk-CN rtl, kk-Arab rtl, ff-Adlm rtl"
"ckb rtl, ckb-US rtl, ks rtl, ks-IN rtl, ks-Deva ltr, sd rtl, sd-Deva ltr, ug rtl, lrc rtl, nqo rtl, syr rtl"
"en ltr, und ltr, xx ltr, xx-Arab ltr, en-Arab ltr, he-Latn ltr, und-Hebr ltr, und-IR ltr, en-Zzzz ltr, en-Brai ltr"
"sh ltr, prs ltr"
*/
