# Where Adobe's two lists of characters differ

Adobe gives out two lists of what the characters of its collections are in Unicode. ISO 32000-2, 9.10.2, sends its readers to that of `mapping-resources-pdf`, and the library is made from it. The other one is in `cid2code.txt`, beside Adobe's CMaps: the codes that each character has in every encoding. `pdf/collections` holds the library to this one.

- **The codes:** each of the 452,412 codes that the other list has for the 59 maps of table 116 is the same character here.
- **Unicode:** of 102,850 characters 49 are other ones here, and 316 have none. 9.10.2 says which list counts, so these stay as they are. They are below, and in the expectations of the suite each with both values.

| Characters | Here, by `mapping-resources-pdf` | In `cid2code.txt` |
|---|---|---|
| Adobe-GB1, 30284 to 30571 | Nothing. This list ends with supplement 5, which ISO 32000-2, 9.7.5.2, asks for | The characters of supplement 6 |
| Adobe-KR, 11704 to 11730 | U+0000 for each, which is no character of a page, so they have none | U+1F100 and U+1F110 to U+1F129: a zero with a full stop, and the capital letters in parentheses |
| Adobe-Korea1, 8637 | Nothing | U+2756, a diamond with a white X in it |
| Adobe-GB1, 10013 | U+2025, two points | U+FE30, the same for a line from top to bottom |
| Adobe-Japan1, eight signs | Signs that look alike, such as U+2212, the minus sign, for 151, and U+25C7, a diamond, for 12244 | U+00AD, the soft hyphen, and U+1F79C, a diamond with a smaller one in it |
| Adobe-Korea1, 40 signs | Signs that look nearly the same, such as U+226A, much less than, for 176; and some that are another sign, such as U+2494, thirteen with a full stop, for 8792 | U+00AB, a quotation mark, and U+2470, seventeen in a circle. 9191 and 9192 are the arrows up and to the right there, and the other way round here |

**One character in two ways.** Unicode has some characters once more for an old form of them: 7651 of Adobe-Japan1 is U+FA36 in `cid2code.txt`. Here it is the character itself with a sign for its form, U+559D U+FE00. Unicode says that both are the same (`StandardizedVariants.txt`), so the suite takes either.
