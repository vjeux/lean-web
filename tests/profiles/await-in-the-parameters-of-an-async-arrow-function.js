// parse
// The parameters of an async arrow function have no `await` that waits, also where the arguments of a call, which they are read as first, have a variable with this name (§15.9.1, corrected). In a function
// inside of the parameters it is a name again, and so it is in the arguments of a call.
// also: async(a=await-a)=>a
// also: async(a=await(a))=>a
// also: async(a=await[a])=>a
// also: async(a=await`a`)=>a
// also: async(a=await/r/g)=>a
// also: async({a=await+a})=>a
// also: async({[await+a]:a})=>a
// also: async(...[a=await+a])=>a
// also: async(a,b=await+a)=>{}
// also: async(a=(b=await+a)=>b)=>a
// also: async(a=async(b=await+a)=>b)=>a
// also: async(a={[await+a]:1})=>a
// also: async(a=class{[await+a](){}})=>a
// also: async(a=class extends(await+a){})=>a
// also: async(a=`${await+a}`)=>a
// also: async(a=await a)=>a
// also: async(a=await)=>a
// also: class a{b=async(a=await+a)=>a}
// also: async function f(){async(a=await+a)=>a}
// also in strict code: async(a=await+a)=>a
async(a=await+a)=>a
/* all:
is no program
*/
