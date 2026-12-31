// mode: strict
// parse
// not yet: javascriptcore
// A comment can stand between any two tokens (§5.1.2, §B.1.1). JavaScriptCore refuses it between the name of a label and its colon. After `continue`,
// `break` and `return` it takes one that ends a line for the end of the statement: it refuses a semicolon in the next line where something has to
// follow it, and what comes after these words, or after `throw`, where they are the name of a property.
// also: a/**/:a
// also in a module: a/**/:a
// also: a//⏎:a
// also: do continue//⏎;while(a)
// also: do break//⏎;while(a)
// also: function a(){do return//⏎;while(a)}
// also: function a(){if(a)return//⏎;else a}
// also: class a{continue//⏎=a}
// also: ({break//⏎:a})
// also: ({break//⏎(){}})
// also: ({throw//⏎:a})
// also: class a{break//⏎(){}}
// also: class a{break//⏎=a}
// also: a<!--⏎:a
// also: a⏎-->⏎:a
// also: do continue⏎-->⏎;while(a)
// also: do break⏎-->⏎;while(a)
// also: function a(){do return<!--⏎;while(a)}
// also: function a(){do return⏎-->⏎;while(a)}
// also: do break<!--⏎;while(a)
// also: do continue<!--⏎;while(a)
// beside: a?b/**/:c
// beside: ({break/**/:a})
// beside: ({get break//⏎(){}})
// beside: class a{break//⏎}
// beside: ({a/**/:b})
a // a line
--> and another
: 1;
/* v8, spidermonkey, test262:
is a program
javascriptcore:
is no program
*/
