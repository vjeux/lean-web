// `node:events`: the order of listeners, those that run once, and an error that nobody listens for.
const { EventEmitter } = require('node:events');
const one = new EventEmitter();
one.on('a', (x) => console.log('on', x));
one.once('a', (x) => console.log('once', x));
one.prependListener('a', (x) => console.log('before', x));
console.log(one.emit('a', 1), one.emit('a', 2), one.emit('b'), one.listenerCount('a'), one.eventNames());
try { one.emit('error', new Error('nobody listens')); } catch (e) { console.log(e.message); }
const two = new EventTarget();
two.addEventListener('x', (e) => console.log(e.type, e.target === two, e.defaultPrevented), { once: true });
console.log(two.dispatchEvent(new Event('x')), two.dispatchEvent(new Event('x')));
