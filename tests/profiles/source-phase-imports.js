// mode: module
// parse
// not yet: v8
// Source Phase Imports, which SpiderMonkey has: a module is imported for its source, before it is linked. Node has them too, and V8 as Chromium has it does not.
// also in a module: import source source from 'm';
// also in a module: import source from from 'm';
// also in a module: import source as from 'm';
// also in a module: import.source('m');
// also in sloppy code: () => import.source('m');
// also in strict code: import.source(a)
// also in sloppy code: import.source(a)
// also in a module: import.source(a)
// also in sloppy code: async () => await import.source(x);
// beside in a module: import a, { b } from 'm';
// beside in sloppy code: import('m')
import source s from 'm';
/* v8, spidermonkey, test262:
is a program
javascriptcore:
is no program
*/
