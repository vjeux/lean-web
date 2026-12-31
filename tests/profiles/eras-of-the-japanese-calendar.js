// The Japanese calendar has the eras of the Gregorian one before its own ones (UTS #35 Part 4, `#Calendar_Data`), and each has the name and the years that it has there. ECMA-402 leaves the eras of a calendar to the implementation (§11.5.12).
const format = new Intl.DateTimeFormat('en', { calendar: 'japanese', era: 'short', year: 'numeric', timeZone: 'UTC' });
const year = (y) => format.format(new Date(0).setUTCFullYear(y, 6, 1));
log([-1, 0, 1, 100, 644].map(year).join('; '));
log([1500, 1800, 1867, 1869, 1913, 2026].map(year).join('; '));
// Where the long names are asked for.
log([100, 1869].map((y) => new Intl.DateTimeFormat('en', { calendar: 'japanese', era: 'long', year: 'numeric', timeZone: 'UTC' }).format(new Date(0).setUTCFullYear(y, 6, 1))).join('; '));
/* v8, javascriptcore:
"-645 Taika (645–650); -644 Taika (645–650); -643 Taika (645–650); -544 Taika (645–650); 0 Taika (645–650)"
"9 Meiō (1492–1501); 12 Kansei (1789–1801); 3 Keiō (1865–1868); 2 Meiji; 2 Taishō; 8 Reiwa"
"-544 Taika (645–650); 2 Meiji"
spidermonkey:
"2 BC; 1 BC; 1 AD; 100 AD; 644 AD"
"1500 AD; 1800 AD; 1867 AD; 2 Meiji; 2 Taishō; 8 Reiwa"
"100 AD; 2 Meiji"
test262:
"2 BC; 1 BC; 1 AD; 100 AD; 644 AD"
"9 Meiō (1492–1501); 12 Kansei (1789–1801); 3 Keiō (1865–1868); 2 Meiji; 2 Taishō; 8 Reiwa"
"100 Anno Domini; 2 Meiji"
*/
