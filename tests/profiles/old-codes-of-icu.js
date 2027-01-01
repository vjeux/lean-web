// A language tag has one canonical form, by the aliases of the locale data (UTS #35 Part 1, Annex C; ECMA-402 §6.2.2), and an Intl.Locale keeps that. V8 and JavaScriptCore have it from ICU, which replaces some old codes by tables of its own when it reads a
// tag, and others when it writes one. V8 goes by the aliases, too. What an Intl.Locale keeps is what ICU has read, so in JavaScriptCore its parts can be old ones.
const parts = (locale) => [locale.toString(), locale.baseName, locale.language, locale.script, locale.region].join(' ');
// Old languages and regions, whole tags that stand for another one, and codes of three letters.
for (const tag of ['iw-FX', 'mo', 'drh', 'sh-YU', 'tl', 'cmn-CN', 'twi-GH', 'sgn-US', 'hy-arevela', 'hy-AM-arevela', 'en-840', 'en-Qaai', 'sgn-NO', 'jaw']) {
  const locale = new Intl.Locale(tag);
  log(tag, Intl.getCanonicalLocales(tag)[0], parts(locale), '|', String(locale.maximize()), String(locale.minimize()));
}
// The parts of an Intl.Locale that is made from another one are those of its tag, and an option is read as a tag is.
log(parts(new Intl.Locale(new Intl.Locale('iw-FX'))), '|', parts(new Intl.Locale('en-GB', { language: 'twi', region: 'BU' })));
// `posix` is a variant for ICU, and a key in a tag.
log(Intl.getCanonicalLocales(['en-US-posix', 'en-u-nu-thai-va-posix', 'en-1994-posix']).join(), String(new Intl.Locale('en-US-posix', { region: 'GB', numberingSystem: 'thai' })));
// Keys of `-u-` and `-t-`: subdivisions, time zones that were given up, `yes`, and another language.
log(Intl.getCanonicalLocales(['en-u-rg-cn11', 'en-u-tz-est5edt', 'en-u-tz-usnavajo', 'en-u-kf-yes', 'en-t-iw-su-m0-true-d0-ascii']).join());
// V8 does not ask ICU for a tag of two small letters, but for eight.
log(Intl.getCanonicalLocales(['tw', 'bh', 'sh', 'no']).join(), Intl.getCanonicalLocales('TW').join(), String(new Intl.Locale('tw')));
// A name is that of the code as it is, or that of the one in its place.
const name = new Intl.DisplayNames('en', { type: 'language', fallback: 'none' });
log(['cmn-Hant', 'prs', 'arb-EG', 'scc', 'en-SU', 'en-posix', 'hy-arevmda'].map((code) => name.of(code)).join(' | '));
/* v8:
"iw-FX" "he-FR" "he-FR he-FR he  FR" "|" "he-Hebr-FR" "he-FR"
"mo" "ro" "ro ro ro  " "|" "ro-Latn-RO" "ro"
"drh" "mn" "mn mn mn  " "|" "mn-Cyrl-MN" "mn"
"sh-YU" "sr-Latn-RS" "sr-Latn-RS sr-Latn-RS sr Latn RS" "|" "sr-Latn-RS" "sr-Latn"
"tl" "fil" "fil fil fil  " "|" "fil-Latn-PH" "fil"
"cmn-CN" "zh-CN" "zh-CN zh-CN zh  CN" "|" "zh-Hans-CN" "zh"
"twi-GH" "ak-GH" "ak-GH ak-GH ak  GH" "|" "ak-Latn-GH" "ak"
"sgn-US" "ase" "ase ase ase  " "|" "ase-Sgnw-US" "ase"
"hy-arevela" "hy" "hy hy hy  " "|" "hy-Armn-AM" "hy"
"hy-AM-arevela" "hy-AM" "hy-AM hy-AM hy  AM" "|" "hy-Armn-AM" "hy"
"en-840" "en-US" "en-US en-US en  US" "|" "en-Latn-US" "en"
"en-Qaai" "en-Zinh" "en-Zinh en-Zinh en Zinh " "|" "en-Zinh-US" "en-Zinh"
"sgn-NO" "nsl" "nsl nsl nsl  " "|" "nsl" "nsl"
"jaw" "jv" "jv jv jv  " "|" "jv-Latn-ID" "jv"
"he-FR he-FR he  FR" "|" "ak-MM ak-MM ak  MM"
"en-US-u-va-posix,en-u-nu-thai-va-posix,en-1994-posix" "en-GB-u-nu-thai-va-posix"
"en-u-rg-cnbj,en-u-tz-est5edt,en-u-tz-usden,en-u-kf,en-t-he-ru-d0-ascii-m0-true"
"tw,bh,sr-Latn,no" "ak" "ak"
"Traditional Chinese | Dari | Arabic (Egypt) | Serbian | English (Russia) | English (Computer) | "
spidermonkey, test262:
"iw-FX" "he-FR" "he-FR he-FR he  FR" "|" "he-Hebr-FR" "he-FR"
"mo" "ro" "ro ro ro  " "|" "ro-Latn-RO" "ro"
"drh" "mn" "mn mn mn  " "|" "mn-Cyrl-MN" "mn"
"sh-YU" "sr-Latn-RS" "sr-Latn-RS sr-Latn-RS sr Latn RS" "|" "sr-Latn-RS" "sr-Latn"
"tl" "fil" "fil fil fil  " "|" "fil-Latn-PH" "fil"
"cmn-CN" "zh-CN" "zh-CN zh-CN zh  CN" "|" "zh-Hans-CN" "zh"
"twi-GH" "ak-GH" "ak-GH ak-GH ak  GH" "|" "ak-Latn-GH" "ak"
"sgn-US" "ase" "ase ase ase  " "|" "ase-Sgnw-US" "ase"
"hy-arevela" "hy" "hy hy hy  " "|" "hy-Armn-AM" "hy"
"hy-AM-arevela" "hy-AM" "hy-AM hy-AM hy  AM" "|" "hy-Armn-AM" "hy"
"en-840" "en-US" "en-US en-US en  US" "|" "en-Latn-US" "en"
"en-Qaai" "en-Zinh" "en-Zinh en-Zinh en Zinh " "|" "en-Zinh-US" "en-Zinh"
"sgn-NO" "nsi" "nsi nsi nsi  " "|" "nsi" "nsi"
"jaw" "jaw" "jaw jaw jaw  " "|" "jv-Latn-ID" "jaw"
"he-FR he-FR he  FR" "|" "ak-MM ak-MM ak  MM"
"en-US-posix,en-u-nu-thai-va-posix,en-1994-posix" "en-GB-posix-u-nu-thai"
"en-u-rg-cnbj,en-u-tz-usnyc,en-u-tz-usden,en-u-kf-yes,en-t-he-ru-d0-ascii-m0-true"
"ak,bho,sr-Latn,no" "ak" "ak"
"Traditional Chinese | Dari | Arabic (Egypt) | Serbian | English (Russia) | English (Computer) | "
javascriptcore:
"iw-FX" "he-FR" "he-FR he-FR iw  FX" "|" "he-Hebr-FR" "he-FR"
"mo" "ro" "ro ro mo  " "|" "ro-Latn-RO" "ro"
"drh" "khk" "khk khk drh  " "|" "mn-Cyrl-MN" "khk"
"sh-YU" "sh-YU" "sh-YU sh-YU sh  YU" "|" "sh-YU" "sh-YU"
"tl" "tl" "tl tl tl  " "|" "fil-Latn-PH" "tl"
"cmn-CN" "cmn-CN" "cmn-CN cmn-CN cmn  CN" "|" "zh-Hans-CN" "cmn"
"twi-GH" "tw-GH" "tw-GH tw-GH tw  GH" "|" "ak-Latn-GH" "tw"
"sgn-US" "ase" "ase ase ase  " "|" "ase-Sgnw-US" "ase"
"hy-arevela" "hy" "hy hy hy  " "|" "hy-Armn-AM" "hy"
"hy-AM-arevela" "hy-AM-arevela" "hy-AM-arevela hy-AM-arevela hy  AM" "|" "hy-Armn-AM-arevela" "hy"
"en-840" "en-840" "en-840 en-840 en  840" "|" "en-Latn-840" "en-840"
"en-Qaai" "en-Qaai" "en-Qaai en-Qaai en Qaai " "|" "en-Qaai-US" "en-Qaai"
"sgn-NO" "nsl" "nsl nsl nsl  " "|" "nsl" "nsl"
"jaw" "jv" "jv jv jw  " "|" "jv-Latn-ID" "jv"
"he-FR he-FR he  FR" "|" "tw-MM tw-MM tw  BU"
"en-US-u-va-posix,en-u-nu-thai-va-posix,en-1994-posix" "en-GB-u-nu-thai-va-posix"
"en-u-rg-cn11,en-u-tz-usnyc,en-u-tz-usden,en-u-kf,en-t-iw-su-m0-true-d0-ascii"
"tw,bh,sh,no" "tw" "tw"
"Chinese (Traditional) | Dari | Arabic (Egypt) | Serbian | English (Russia) | English (Computer) | "
*/
