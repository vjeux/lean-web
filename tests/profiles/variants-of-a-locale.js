// An Intl.Locale has an accessor for its variants, and its constructor an option (ECMA-402 §15.1.2, step 8, and §15.3.23). V8 has neither yet.
log('variants' in Intl.Locale.prototype, new Intl.Locale('sl-rozaj-1994').variants);
log(String(new Intl.Locale('de-1996', { variants: '1901' })), String(new Intl.Locale('en', { variants: 'POSIX' })));
const made = (variants) => { try { return String(new Intl.Locale('en', { variants })); } catch (error) { return error.name; } };
log(made('abc'), made('1994-1994'), made(''), made(undefined));
/* v8:
false undefined
"de-1996" "en"
"en" "en" "en" "en"
spidermonkey, test262:
true "1994-rozaj"
"de-1901" "en-posix"
"RangeError" "RangeError" "RangeError" "en"
javascriptcore:
true "1994-rozaj"
"de-1901" "en-u-va-posix"
"RangeError" "RangeError" "RangeError" "en"
*/
