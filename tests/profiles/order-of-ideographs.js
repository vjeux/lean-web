// How an ideograph is sorted that no rule of a locale is about. The locale data have a list of them by radical and stroke (`FractionalUCA.txt`, UTS #35 Part 5), and UTS #10, §10.1.3, gives each a weight that is made from its code point, the
// 20,992 of the oldest block in front of the others. Both are right. SpiderMonkey does the second, and so all ideographs of the extensions stand behind those of the first block. The second line has ideographs from the beginning and the end of that
// list, in the locales whose rules place other ones: no rule changes how these stand to each other.
const order = (texts, locale = 'en') => [...texts].sort(new Intl.Collator(locale).compare).join('');
log(order('一丨㐀丁𠀀龥'), order('一丨㐀丁𠀀龥', 'ja'), order('一丨㐀丁𠀀龥', 'zh'));
log(...['zh', 'ja', 'ko'].map((locale) => Array.from(order('\u{2A6D6}\u{2CDC5}\u{2B814}\u{20000}', locale), (c) => c.codePointAt(0).toString(16)).join(' ')));
/* v8, javascriptcore, test262:
"一丁𠀀㐀丨龥" "一丁𠀀㐀丨龥" "丁丨一龥𠀀㐀"
"20000 2b814 2cdc5 2a6d6" "20000 2b814 2cdc5 2a6d6" "20000 2b814 2cdc5 2a6d6"
spidermonkey:
"一丁丨龥㐀𠀀" "一丁丨龥㐀𠀀" "丁丨一龥㐀𠀀"
"20000 2a6d6 2b814 2cdc5" "20000 2a6d6 2b814 2cdc5" "20000 2a6d6 2b814 2cdc5"
*/
