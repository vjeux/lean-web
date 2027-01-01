// test262 wants more than the numbering system that a locale has by default (ECMA-402 §15.5): its native digits, too, where they are others.
const systems = (locale) => new Intl.Locale(locale).getNumberingSystems().join(' ');
log(['ar', 'ar-SA', 'ar-EG', 'en', 'hi', 'fa', 'zh', 'ta'].map(systems).join(', '));
// A tag that names one has that one alone, and so has a language that nobody knows.
log(systems('ar-u-nu-latn'), systems('hi-u-nu-deva'), systems('xx'));
/* v8, spidermonkey, javascriptcore:
"latn, arab, arab, latn, latn, arabext, latn, latn"
"latn" "deva" "latn"
test262:
"latn arab, arab, arab, latn, latn deva, arabext, latn hanidec, latn tamldec"
"latn" "deva" "latn"
*/
