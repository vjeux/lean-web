// mode: strict
// not yet: javascriptcore
// A class with the flag `v` tries its strings by their length: those of several characters, then single characters, and the empty one last (§22.2.2.7). JavaScriptCore tries the empty one before the single characters.
const first = (pattern, text) => log(pattern.source, text, pattern.exec(text)[0]);
first(/[\q{|a}]/v, 'a');
first(/[a\q{}]/v, 'a');
first(/[\q{a|bc|}]/v, 'bc');
first(/[\q{a|bc|}]/v, 'a');
first(/^[a\q{}]b/v, 'ab');
first(/(?<=[a\q{}])b/v, 'ab');
log('abcab'.match(/[\q{abc|a|}x]/gv).join('|'));
/* v8, spidermonkey, test262:
"[\\q{|a}]" "a" "a"
"[a\\q{}]" "a" "a"
"[\\q{a|bc|}]" "bc" "bc"
"[\\q{a|bc|}]" "a" "a"
"^[a\\q{}]b" "ab" "ab"
"(?<=[a\\q{}])b" "ab" "b"
"abc|a||"
javascriptcore:
"[\\q{|a}]" "a" ""
"[a\\q{}]" "a" ""
"[\\q{a|bc|}]" "bc" "bc"
"[\\q{a|bc|}]" "a" ""
"^[a\\q{}]b" "ab" "ab"
"(?<=[a\\q{}])b" "ab" "b"
"abc|||"
*/
