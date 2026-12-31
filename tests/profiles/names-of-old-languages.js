// not yet: javascriptcore
// The code of a language is put into its canonical form before its name is looked for (ECMA-402 §12.5.1): `tw` is `ak`, and `sh` is `sr-Latn`.
const name = (code) => new Intl.DisplayNames('en', { type: 'language', fallback: 'none' }).of(code);
log(['tw', 'fat', 'sh', 'tl', 'ak', 'iw', 'mo'].map(name).join(', '));
/* v8, spidermonkey, test262:
"Akan, Akan, Serbian (Latin), Filipino, Akan, Hebrew, Romanian"
javascriptcore:
"Twi, Fanti, Serbo-Croatian, Tagalog, Akan, Hebrew, Romanian"
*/
