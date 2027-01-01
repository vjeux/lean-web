// With `ignorePunctuation`, strings that differ in their punctuation alone are equal by ECMA-402 §10.3.3.2. In all three engines punctuation is ignored after
// the letters are found: it still parts two characters that are one letter of the language, and a letter from its accent.
const compare = (locale, a, b) => new Intl.Collator(locale, { ignorePunctuation: true }).compare(a, b);
for (const locale of ['en', 'cs', 'sk']) log(locale, compare(locale, 'c-h', 'ch'));
log(compare('en', 'a-\u0301', 'a\u0301'), compare('en', 'a\u0301-', 'a\u0301'));
// U+00B7 is punctuation by its category, and with an l before it one letter of the table, for Catalan.
log(compare('en', 'a\u00B7a', 'aa'), compare('en', 'l\u00B7l', 'll'));
/* all:
"en" 0
"cs" -1
"sk" -1
-1 0
0 1
*/
