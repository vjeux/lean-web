// Which case comes first where nobody asks (ECMA-402 §10.1.1): the first value of `kf` that the locale data have for the locale. The rules of Danish and Maltese put capitals first. JavaScriptCore has `false` for every locale, and sorts so.
for (const locale of ['da', 'mt', 'en']) {
  const own = new Intl.Collator(locale), other = new Intl.Collator(locale, { caseFirst: 'false' });
  log(locale, own.resolvedOptions().caseFirst, own.compare('a', 'A'), other.resolvedOptions().caseFirst, other.compare('a', 'A'), new Intl.Collator(locale, { usage: 'search' }).resolvedOptions().caseFirst);
}
/* v8, spidermonkey, test262:
"da" "upper" 1 "false" -1 "false"
"mt" "upper" 1 "false" -1 "false"
"en" "false" -1 "false" -1 "false"
javascriptcore:
"da" "false" -1 "false" -1 "false"
"mt" "false" -1 "false" -1 "false"
"en" "false" -1 "false" -1 "false"
*/
