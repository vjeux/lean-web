// In which order Node runs what waits: ticks, jobs of promises, timers and immediates.
const order = [];
const say = (word) => () => order.push(word);
setTimeout(say('timer'), 1);
setImmediate(say('immediate'));
process.nextTick(say('tick'));
Promise.resolve().then(say('promise')).then(say('promise again'));
queueMicrotask(say('microtask'));
process.nextTick(() => Promise.resolve().then(say('promise of a tick')));
say('first')();
const often = setInterval(() => { order.push('interval'); if (order.filter((word) => word === 'interval').length === 3) clearInterval(often); }, 2);
process.on('exit', (code) => console.log(code, order.filter((word) => word !== 'timer' && word !== 'immediate').join(', '), order.includes('timer'), order.includes('immediate')));
