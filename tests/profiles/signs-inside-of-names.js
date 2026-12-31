// A sign inside of the name of a power of ten: the hyphen of Nheengatu's "miliãu-ita" is not quoted in the locale data, so it is the minus sign of the locale (UTS #35 Part 3, `#Special_Pattern_Characters`), and the part for it says so
// (ECMA-402 §16.5.4). Some engines take the type of that part from the number.
const parts = (value, options) => new Intl.NumberFormat('yrl', { notation: 'compact', compactDisplay: 'long', ...options }).formatToParts(value).map((part) => `${part.type} ${part.value}`).join('; ');
for (const value of [99e6, -99e6]) for (const signDisplay of ['auto', 'always', 'never']) log(value, signDisplay, parts(value, { signDisplay }));
const range = (first, last, signDisplay) => new Intl.NumberFormat('yrl', { notation: 'compact', compactDisplay: 'long', signDisplay }).formatRangeToParts(first, last).map((part) => `${part.source} ${part.type} ${part.value}`).join('; ');
log(range(2e6, 5e6));
log(range(-5e6, 5e6));
// The name is there once for two numbers of which only one is negative, where no sign is shown.
log(range(-5e6, 5e6, 'never'));
log(range(5e6, -5e6, 'never'));
/* v8, test262:
99000000 "auto" "integer 99; literal  ; compact miliãu; minusSign -; compact ita"
99000000 "always" "plusSign +; integer 99; literal  ; compact miliãu; plusSign +; compact ita"
99000000 "never" "integer 99; literal  ; compact miliãu; minusSign -; compact ita"
-99000000 "auto" "minusSign -; integer 99; literal  ; compact miliãu; minusSign -; compact ita"
-99000000 "always" "minusSign -; integer 99; literal  ; compact miliãu; minusSign -; compact ita"
-99000000 "never" "integer 99; literal  ; compact miliãu; minusSign -; compact ita"
"startRange integer 2; shared literal –; endRange integer 5; shared literal  ; shared compact miliãu; shared minusSign -; shared compact ita"
"startRange minusSign -; startRange integer 5; startRange literal  ; startRange compact miliãu; startRange minusSign -; startRange compact ita; shared literal  – ; endRange integer 5; endRange literal  ; endRange compact miliãu; endRange minusSign -; endRange compact ita"
"startRange integer 5; shared literal –; endRange integer 5; shared literal  ; shared compact miliãu; shared minusSign -; shared compact ita"
"startRange integer 5; shared literal –; endRange integer 5; shared literal  ; shared compact miliãu; shared minusSign -; shared compact ita"
spidermonkey, javascriptcore:
99000000 "auto" "integer 99; literal  ; compact miliãu; plusSign -; compact ita"
99000000 "always" "plusSign +; integer 99; literal  ; compact miliãu; plusSign +; compact ita"
99000000 "never" "integer 99; literal  ; compact miliãu; plusSign -; compact ita"
-99000000 "auto" "minusSign -; integer 99; literal  ; compact miliãu; minusSign -; compact ita"
-99000000 "always" "minusSign -; integer 99; literal  ; compact miliãu; minusSign -; compact ita"
-99000000 "never" "integer 99; literal  ; compact miliãu; minusSign -; compact ita"
"startRange integer 2; shared literal –; endRange integer 5; shared literal  ; shared compact miliãu; shared plusSign -; shared compact ita"
"startRange minusSign -; startRange integer 5; startRange literal  ; startRange compact miliãu; startRange minusSign -; startRange compact ita; shared literal  – ; endRange integer 5; endRange literal  ; endRange compact miliãu; endRange plusSign -; endRange compact ita"
"startRange integer 5; shared literal –; endRange integer 5; shared literal  ; shared compact miliãu; shared plusSign -; shared compact ita"
"startRange integer 5; shared literal –; endRange integer 5; shared literal  ; shared compact miliãu; shared minusSign -; shared compact ita"
*/
