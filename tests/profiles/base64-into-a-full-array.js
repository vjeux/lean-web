// not yet: v8, javascriptcore
// `setFromBase64` stops when the array is full, before it looks at what comes next (§23.3.5.3, §23.3.4.3): what is left is no error, whatever `lastChunkHandling` says. V8 and JavaScriptCore look at the rest with `"strict"`.
for (const lastChunkHandling of ['loose', 'strict', 'stop-before-partial']) {
  for (const text of ['Zm9vYm', 'Zm9vYmE=', 'Zm9vY', 'Zm9v?']) {
    const array = new Uint8Array(3);
    try { const { read, written } = array.setFromBase64(text, { lastChunkHandling }); log(lastChunkHandling, text, read, written); } catch (error) { log(lastChunkHandling, text, error.name); }
  }
}
/* v8, javascriptcore:
"loose" "Zm9vYm" 4 3
"loose" "Zm9vYmE=" 4 3
"loose" "Zm9vY" "SyntaxError"
"loose" "Zm9v?" "SyntaxError"
"strict" "Zm9vYm" "SyntaxError"
"strict" "Zm9vYmE=" 4 3
"strict" "Zm9vY" "SyntaxError"
"strict" "Zm9v?" "SyntaxError"
"stop-before-partial" "Zm9vYm" 4 3
"stop-before-partial" "Zm9vYmE=" 4 3
"stop-before-partial" "Zm9vY" 4 3
"stop-before-partial" "Zm9v?" "SyntaxError"
spidermonkey, test262:
"loose" "Zm9vYm" 4 3
"loose" "Zm9vYmE=" 4 3
"loose" "Zm9vY" 4 3
"loose" "Zm9v?" 4 3
"strict" "Zm9vYm" 4 3
"strict" "Zm9vYmE=" 4 3
"strict" "Zm9vY" 4 3
"strict" "Zm9v?" 4 3
"stop-before-partial" "Zm9vYm" 4 3
"stop-before-partial" "Zm9vYmE=" 4 3
"stop-before-partial" "Zm9vY" 4 3
"stop-before-partial" "Zm9v?" 4 3
*/
