// parse
// not yet: javascriptcore
// `let` and `yield` are names in sloppy code, and `await` in any script, also written with an escape (§13.1).
// JavaScriptCore refuses that in a pattern where the name stands for the property and the variable; without the escape
// it takes it.
// also: var{l\u0065t}=a
// also in strict code: var{\u0061wait}=a
// also: var{\u0079ield}=a
// also: var{l\u0065t=a}=a
// also: ({l\u0065t}=a)
// also: a={l\u0065t}=a
// also: [{l\u0065t}]=a
// also: [{yi\u0065ld}]=a
// also: [{aw\u0061it}]=a
// also in strict code: [{aw\u0061it}]=a
// also in strict code: ({aw\u0061it}=a)
// also in strict code: [{aw\u0061it=1}]=a
// also in strict code: [{aw\u0061it},b]=a
// also in strict code: [[{aw\u0061it}]]=a
// also in strict code: [...{aw\u0061it}]=a
// also in strict code: [{a,aw\u0061it}]=a
// also in strict code: ({a:{aw\u0061it}}=a)
// also in strict code: var[{aw\u0061it}]=a
// also in strict code: for([{aw\u0061it}]of a);
// also: [...{l\u0065t}]=a
// also: ({a:{l\u0065t}}=a)
// also in strict code: a={aw\u0061it}=a
// also: for({l\u0065t}=a;;)a
// also in strict code: for({aw\u0061it}=a;;)a
// also: for({l\u0065t}in a)a
// also: for({l\u0065t}of a)a
// also in strict code: for({aw\u0061it}in a)a
// also in strict code: for({aw\u0061it}of a)a
// also: try{}catch({aw\u0061it}){}
// also: try{}catch({yi\u0065ld}){}
// also in strict code: try{}catch({aw\u0061it}){}
// also: function a({yi\u0065ld}){}
// also in strict code: function a({a:{aw\u0061it}}){}
// also: ({l\u0065t})=>a
// also: function a({l\u0065t}){}
// also in strict code: function a({\u0061wait}){}
// beside: var{let}=a
// beside: var{a:l\u0065t}=a
// beside: ({l\u0065t})
// beside: [l\u0065t]=a
// beside in strict code: var{l\u0065t}=a
const f = ({ l\u0065t }) => 1;
/* v8, spidermonkey, test262:
is a program
javascriptcore:
is no program
*/
