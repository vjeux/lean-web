// Numbers that are sorted by their value (UTS #35 Part 5, `#Setting_Options`), with more than 254 digits. The text says nothing of a limit. All three engines take what is behind 254 digits for another number, so 10²⁵⁴ stands in front of 9 with 253 more of them.
// SpiderMonkey counts from the first digit that differs, so of two numbers that begin alike the greater one is behind the other at any length. That is no order any more: in the last line each text is in front of the next one, and the first is behind the last.
const { compare } = new Intl.Collator('en', { numeric: true });
const ones = '1'.repeat(254), nines = '9'.repeat(254), zeros = '0'.repeat(254);
log(compare('1' + zeros, nines), compare('1' + zeros.slice(1), nines.slice(1)), compare(zeros + zeros + '2', '10'));
log(compare(ones + '05', ones + '5'), compare(ones + '9', ones + '10'), compare(ones + 'a', ones + '1'));
const texts = [nines + '4', '0' + nines + '99', nines + 'aa'];
log(compare(texts[0], texts[1]), compare(texts[1], texts[2]), compare(texts[0], texts[2]));
/* v8, javascriptcore:
-1 1 -1
0 -1 1
-1 -1 -1
spidermonkey:
-1 1 -1
1 -1 -1
-1 -1 1
test262:
1 1 -1
1 -1 -1
-1 1 1
*/
