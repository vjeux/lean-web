// Places where UAX #15 says something else than its own definitions and the data of its version (docs/spec-issues/uax15-slips.md).
const points = (text) => [...text].map((c) => c.codePointAt(0).toString(16).toUpperCase().padStart(4, '0')).join(' ');
const form = (name, text) => points(text.normalize(name));
// §1.1: the signs of ohm, and what stands between the digits of a fraction.
log(form('NFC', '\u2126'), form('NFKC', '\u00BC'));
// §1.2 and §7: NFC composes two characters that only the compatibility mappings decompose, and NFD keeps them.
log(form('NFC', '\u017F\u0307'), form('NFC', '\u00A8\u0301'), form('NFD', '\u017F\u0307'));
// §6: a Hangul syllable in the four forms.
log(form('NFD', '\uAC03'), form('NFC', '\uAC03'), form('NFKD', '\uAC03'), form('NFKC', '\uAC03'));
// §7: two characters that are no marks and no exclusions.
log(/\p{M}/u.test('\u1100\u1161'), form('NFC', '\u1100\u1161'));
// §9.1: an a with a breve, before an acute accent and before an ogonek.
log(form('NFC', '\u0103'), form('NFC', '\u0103\u0301'), form('NFC', '\u0103\u0328'), form('NFC', '\u0105\u0306'));
// §9.2: a vowel sign of Kirat Rai that is its own NFC and another one behind a second vowel sign.
log(form('NFC', '\u{16D68}'), form('NFC', '\u{16D63}\u{16D68}'), form('NFC', '\u{16D69}\u{16D68}'));
/* all:
"03A9" "0031 2044 0034"
"1E9B" "0385" "017F 0307"
"1100 1161 11AA" "AC03" "1100 1161 11AA" "AC03"
false "AC00"
"0103" "1EAF" "0105 0306" "0105 0306"
"16D68" "16D6A" "16D6A 16D67"
*/
