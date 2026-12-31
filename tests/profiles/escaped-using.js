// parse
// not yet: v8
// A word of the syntax has no escape (§5.1.5, §12.7.2), and `using` is one where it begins a declaration (§14.3.1 of the
// draft after ES2026). V8 takes it with an escape, there and behind `await`, and takes an escape in that `await`, too.
// also: for(\u0075sing a of a)a
// also: for(\u0075sing a=a;;)a
// also: async function a(){aw\u0061it using a=a}
// also: async function a(){await \u0075sing a=a}
// also in strict code: {\u0075sing a=a}
// also in strict code: for(\u0075sing a of a)a
// also in strict code: for(\u0075sing a=a;;)a
// also in strict code: async function a(){aw\u0061it using a=a}
// also in strict code: async function a(){await \u0075sing a=a}
// beside: { using a=b }
// beside: { \u0075sing=a }
// beside: { \u0075sing.a }
{ \u0075sing a = a }
/* v8:
is a program
spidermonkey, javascriptcore, test262:
is no program
*/
