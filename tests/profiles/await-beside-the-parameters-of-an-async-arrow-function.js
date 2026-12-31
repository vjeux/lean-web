// parse
// In a script `await` is a name (§13.1), and so it is in a function or an arrow function among the parameters of an async arrow function, in the arguments of a call and in the parameters of a function that is not
// async (await-in-the-parameters-of-an-async-arrow-function).
// also: async(a=()=>await)=>a
// also: async(a=function(){return await+a})=>a
// also: async(a={m(){await+a}})=>a
// also: async(a={m(b=await+a){}})=>a
// also: async(a=b.await)=>a
// also: async({await:a})=>a
// also: async(a=await+a)
// also: async(a=await+a);async=>1
// also: (a=await+a)=>a
// also: function f(a=await+a){}
// also: async(a)=>await+a
async(a=()=>await+a)=>a
/* all:
is a program
*/
