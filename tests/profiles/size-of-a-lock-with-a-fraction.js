// not yet: v8
// `Atomics.isLockFree` makes an integer of the size (§25.4.8), so that 4.5 is as good as 4. In V8 no such number has a lock-free size.
for (const size of [4, 4.5, '4.5', -4.5, 3.9]) log(size, Atomics.isLockFree(size));
/* v8:
4 true
4.5 false
"4.5" false
-4.5 false
3.9 false
spidermonkey, javascriptcore, test262:
4 true
4.5 true
"4.5" true
-4.5 false
3.9 false
*/
