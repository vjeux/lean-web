// mode: strict
// parse
// not yet: javascriptcore
// Between the name of a label and its colon there can be a comment, as between any two tokens (§14.13, §12.4). JavaScriptCore takes no label there then, and the text is no program. White space and line
// breaks it takes.
// also: a//⏎:a
// also in sloppy code: a//⏎:a
// beside: a?b/**/:c
// beside: ({a/**/:b})
b /* a comment */ : while (true) break b;
/* v8, spidermonkey, test262:
is a program
javascriptcore:
is no program
*/
