// A program that ends itself: what waits doesn't run any more, and the listeners of `exit` do.
setTimeout(() => console.log('never'), 1000);
process.on('exit', (code) => { console.log('exit', code); process.stderr.write('to stderr\n'); });
process.stdout.write('before\n');
process.exit(7);
console.log('never');
