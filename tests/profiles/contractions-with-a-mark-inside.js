// not yet: spidermonkey
// A contraction can have a mark inside it: KA, virama and SSA are one letter of Assamese, Konkani, Marathi and Odia, which stands behind HA, and Tibetan has words of several syllables that are sorted as one (UTS #35 Part 5, `#Contractions`). SpiderMonkey doesn't find these.
// Neither does it find the one of U+FDD1 and a Korean syllable, which stands in front of all of these (`#File_Format_FractionalUCA_txt`), and it finds the same one of other scripts.
const sign = (locale, a, b) => new Intl.Collator(locale).compare(a, b);
log(sign('as', '\u0995\u09CD\u09B7', '\u09B9'), sign('kok', '\u0915\u094D\u0937', '\u0939'), sign('mr', '\u0915\u094D\u0937', '\u0939'), sign('or', '\u0B15\u0B4D\u0B37', '\u0B39'), sign('bo', '\u0F54\u0F74\u0F66\u0F9F\u0F72', '\u0F54\u0F74\u0F66\u0F0B'));
log(sign('en', '\uFDD1\uAC00', '\uAC00'), sign('en', '\uFDD1\u304B', '\u304B'));
// And it doesn't find the letter of pinyin with a circumflex and an acute when a dot below stands between its marks, as it does in canonical order.
log(sign('zh', '\u1EBF\u0323', '\u1EBF'));
// With capitals first, it also tells apart the apostrophes of Breton, which are the same in one letter of three characters.
log(["aC'hb", 'aC\u02BCHb', 'aC\u02BChb'].sort(new Intl.Collator('br', { caseFirst: 'upper' }).compare).join(' '));
/* v8, javascriptcore, test262:
1 1 1 1 1
-1 -1
-1
"aC'hb aCʼhb aCʼHb"
spidermonkey:
-1 -1 -1 -1 -1
1 -1
1
"aC'hb aCʼHb aCʼhb"
*/
