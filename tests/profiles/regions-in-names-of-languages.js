// The name of a language with a region that is not in use any more (ECMA-402 §12.5.1, §12.3.3): that of the region in its place. JavaScriptCore keeps the old code (`names-of-old-languages`), and ICU then finds the region's name alone: no name for both together, as "British
// English" is for the new code.
const name = (code, languageDisplay, style) => new Intl.DisplayNames('en', { type: 'language', languageDisplay, style }).of(code);
for (const code of ['en-UK', 'en-GB', 'nl-AN', 'en-DD', 'sr-YU', 'zh-Hant-UK']) log(code, name(code, 'dialect', 'long'), name(code, 'dialect', 'short'), name(code, 'standard', 'short'));
/* v8, spidermonkey, test262:
"en-UK" "British English" "UK English" "English (UK)"
"en-GB" "British English" "UK English" "English (UK)"
"nl-AN" "Dutch (Curaçao)" "Dutch (Curaçao)" "Dutch (Curaçao)"
"en-DD" "English (Germany)" "English (Germany)" "English (Germany)"
"sr-YU" "Serbian (Serbia)" "Serbian (Serbia)" "Serbian (Serbia)"
"zh-Hant-UK" "Chinese (Traditional, United Kingdom)" "Chinese (Traditional, UK)" "Chinese (Traditional, UK)"
javascriptcore:
"en-UK" "English (United Kingdom)" "English (United Kingdom)" "English (United Kingdom)"
"en-GB" "British English" "UK English" "English (UK)"
"nl-AN" "Dutch (Curaçao)" "Dutch (Curaçao)" "Dutch (Curaçao)"
"en-DD" "English (Germany)" "English (Germany)" "English (Germany)"
"sr-YU" "Serbian (Serbia)" "Serbian (Serbia)" "Serbian (Serbia)"
"zh-Hant-UK" "Chinese (Traditional, United Kingdom)" "Chinese (Traditional, United Kingdom)" "Chinese (Traditional, United Kingdom)"
*/
