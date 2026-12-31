// not yet: spidermonkey
// A statement that has no value of its own and is not empty says undefined (§14.6.2, §14.7.1.2, §14.12.4, §14.15.3, §14.11.2), and SpiderMonkey keeps the value before it: for an `if`, a loop, a `switch`, a `try` and a
// `with` in which nothing has one. A block, a declaration and an empty statement have none, and there the one before it stays everywhere (§14.2.2, §6.2.4.4).
for (const code of ['1; if (0) 2;', '1; if (1) { }', 'l: { 1; if (0) break l; }', '1; while (0) 2;', '1; switch (0) { }', '1; try { } finally { }', '1; with ({}) { }', '1; { }', '1; var x;', '1; ;', '1; if (1) 2;']) log(code, eval(code));
/* v8, javascriptcore, test262:
"1; if (0) 2;" undefined
"1; if (1) { }" undefined
"l: { 1; if (0) break l; }" undefined
"1; while (0) 2;" undefined
"1; switch (0) { }" undefined
"1; try { } finally { }" undefined
"1; with ({}) { }" undefined
"1; { }" 1
"1; var x;" 1
"1; ;" 1
"1; if (1) 2;" 2
spidermonkey:
"1; if (0) 2;" 1
"1; if (1) { }" 1
"l: { 1; if (0) break l; }" 1
"1; while (0) 2;" 1
"1; switch (0) { }" 1
"1; try { } finally { }" 1
"1; with ({}) { }" 1
"1; { }" 1
"1; var x;" 1
"1; ;" 1
"1; if (1) 2;" 2
*/
