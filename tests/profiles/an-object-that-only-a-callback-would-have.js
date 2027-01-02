// An object goes that only the callback of its own registry could still get to, while what is registered there stays. By the
// letter of §9.9.2 it is live as long as that callback can come, and the note of §9.9.3 says that it need not be. A registry
// that something else leads to calls back, and keeps what it holds.
var seen = [], target = {}, refs = [], kept;
[0, 1].forEach((k) => {
  const object = {};
  object.registry = new FinalizationRegistry((held) => { seen.push(k, held === refs[k].deref()); });
  object.registry.register(target, object);
  refs.push(new WeakRef(object));
  if (k === 1) kept = object.registry;
});
// later
$262.gc();
// later
log(refs.map((ref) => ref.deref() !== undefined).join(), typeof target);
target = undefined;
// later
$262.gc();
// later
log(seen.join());
/* all:
"false,true" "object"
"1,true"
*/
