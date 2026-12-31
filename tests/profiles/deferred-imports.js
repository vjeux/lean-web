// mode: module
// parse
// Deferred Imports Evaluation, which JavaScriptCore alone has: a module is evaluated when something is read of its namespace.
// also in a module: import.defer('m');
// also in sloppy code: () => import.defer('m', {});
// beside in sloppy code: import('m')
// beside in sloppy code: import.defer
import defer * as ns from 'm';
/* v8, spidermonkey:
is no program
javascriptcore, test262:
is a program
*/
