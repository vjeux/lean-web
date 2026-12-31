// not yet: javascriptcore
// A `switch` has its value before it looks at a case (§14.12.4), so a case that assigns to the variable changes nothing about it. JavaScriptCore looks at the variable again for each case, also when the value is
// that of an assignment to it. It keeps the value when a function uses the variable, and when it is computed or read from a property.
for (const code of ['let u = 0; switch (u) { case (u++): return "first"; default: return "none"; }', 'let u = 0; switch (u) { case (u = 5, 0): return "first"; case 5: return "second"; }',
  'let u = 0; switch (u) { case 7: case (u = 5): return "second"; default: return "none"; }', 'let u; switch (u = 0) { case (u++): return "first"; default: return "none"; }',
  'let u = 0; const f = () => u; switch (u) { case (u++): return "first"; default: return "none"; }', 'let u = 0; switch (+u) { case (u++): return "first"; default: return "none"; }',
  'const o = { u: 0 }; switch (o.u) { case (o.u++): return "first"; default: return "none"; }', 'let u = 0; switch (u) { case 0: u = 1; case 1: return u; }']) log(code, new Function(code)());
/* v8, spidermonkey, test262:
"let u = 0; switch (u) { case (u++): return \"first\"; default: return \"none\"; }" "first"
"let u = 0; switch (u) { case (u = 5, 0): return \"first\"; case 5: return \"second\"; }" "first"
"let u = 0; switch (u) { case 7: case (u = 5): return \"second\"; default: return \"none\"; }" "none"
"let u; switch (u = 0) { case (u++): return \"first\"; default: return \"none\"; }" "first"
"let u = 0; const f = () => u; switch (u) { case (u++): return \"first\"; default: return \"none\"; }" "first"
"let u = 0; switch (+u) { case (u++): return \"first\"; default: return \"none\"; }" "first"
"const o = { u: 0 }; switch (o.u) { case (o.u++): return \"first\"; default: return \"none\"; }" "first"
"let u = 0; switch (u) { case 0: u = 1; case 1: return u; }" 1
javascriptcore:
"let u = 0; switch (u) { case (u++): return \"first\"; default: return \"none\"; }" "none"
"let u = 0; switch (u) { case (u = 5, 0): return \"first\"; case 5: return \"second\"; }" "second"
"let u = 0; switch (u) { case 7: case (u = 5): return \"second\"; default: return \"none\"; }" "second"
"let u; switch (u = 0) { case (u++): return \"first\"; default: return \"none\"; }" "none"
"let u = 0; const f = () => u; switch (u) { case (u++): return \"first\"; default: return \"none\"; }" "first"
"let u = 0; switch (+u) { case (u++): return \"first\"; default: return \"none\"; }" "first"
"const o = { u: 0 }; switch (o.u) { case (o.u++): return \"first\"; default: return \"none\"; }" "first"
"let u = 0; switch (u) { case 0: u = 1; case 1: return u; }" 1
*/
