// A `debugger` statement does nothing where no debugger is there, and its value is empty (§14.16.1).
log(eval('1; debugger;'), eval('debugger'));
debugger;
const goesOn = () => { debugger; return 'on'; };
log(goesOn());
(async () => { debugger; log(await 'in a job'); debugger; })();
/* all:
1 undefined
"on"
"in a job"
*/
