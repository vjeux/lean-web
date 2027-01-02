// parse
// not yet: v8
// Strict code has no number that begins with a zero and another digit, and no string with `\0` and a digit or `\8` and `\9` in it (§12.9.3.1, §12.9.4.1), and all parts of a class are strict code (§11.2.2).
// V8 keeps the place of the last one that it has read, and asks for it when a class has ended and the token behind it is read: if that is one, too, those inside are not seen.
// also: class a{02}08
// also: class a{02}02
// also: class a{08}010
// also: class a{02}'\01'
// also: class a{02}'\08'
// also: class a{'\01'}010
// also: class a{'\01'}'\01'
// also: class a{02;}010
// also: class a{02;}08
// also: class a{02}⏎010
// also: class a{02}⏎08
// also: class a{a;02}010
// also: class a{02=1}010
// also: class a{a=02}010
// also: class a{a=08}010
// also: class a{a=02}08
// also: class a{static 02}010
// also: class a{[02]}010
// also: class a{static{02}}010
// also: class a{02(){}}010
// also: class a{02(){}}08
// also: class a{get 02(){}}010
// also: class a{set 02(a){}}010
// also: class a extends(02,b){}010
// also: a=class{02}⏎010
// also: a=class{02}⏎08
// beside: class a{02}
// beside: class a{02}1
// beside: class a{02}''
// beside: class a{02};010
// beside: class a{02}⏎;010
// beside: class a{a(){02}}010
// beside: function a(){'use strict';02}010
// beside: a=()=>{'use strict';02}⏎010
class a { 02 }
010;
/* v8:
is a program
spidermonkey, javascriptcore, test262:
is no program
*/
