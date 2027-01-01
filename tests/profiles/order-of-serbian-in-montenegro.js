// Serbian in Montenegro, `sr-ME`, has Latin letters as the likely ones, in all texts, and ICU has the order of the Cyrillic ones for it in its list of collations. In the order of the Latin letters `č` comes before `ć` and `dž` behind all
// other words with `d`; in the other one Cyrillic letters come first.
for (const tag of ['sr-ME', 'sr-Latn-ME', 'sr-Cyrl-ME', 'sr', 'sr-BA']) {
  const collator = new Intl.Collator(tag);
  log(tag, collator.resolvedOptions().locale, ['c', 'č', 'ć', 'd', 'dž', 'dz', 'đ', 'б', 'я'].sort(collator.compare).join(' '));
}
log(new Intl.DateTimeFormat('sr-ME', { dateStyle: 'long', timeZone: 'UTC' }).format(0), ['ć', 'č', 'б'].sort((a, b) => a.localeCompare(b, 'sr-ME')).join(' '));
/* v8, javascriptcore:
"sr-ME" "sr-ME" "б я c ć č d đ dz dž"
"sr-Latn-ME" "sr-Latn" "c č ć d dz dž đ б я"
"sr-Cyrl-ME" "sr-Cyrl-ME" "б я c ć č d đ dz dž"
"sr" "sr" "б я c ć č d đ dz dž"
"sr-BA" "sr-BA" "б я c ć č d đ dz dž"
"1. januar 1970." "б ć č"
spidermonkey, test262:
"sr-ME" "sr-ME" "c č ć d dz dž đ б я"
"sr-Latn-ME" "sr-Latn" "c č ć d dz dž đ б я"
"sr-Cyrl-ME" "sr-Cyrl-ME" "б я c ć č d đ dz dž"
"sr" "sr" "б я c ć č d đ dz dž"
"sr-BA" "sr-BA" "б я c ć č d đ dz dž"
"1. januar 1970." "č ć б"
*/
