# An address that parses is no type mismatch

**Section**: HTML (Review Draft of July 2026) §4.10.5.1.4, the `input` element in the URL state.

**What the text says.** “While the value of the element is neither the empty string nor a valid absolute URL, the element is suffering from a type mismatch.”

**The problem.** No browser asks whether an address is *valid* (URL §4.3, “URL writing”). They ask whether it parses.

**A program.**

```js
const input = document.createElement("input");
input.type = "url";
for (const value of ["http:a", "http://a/ b", "http://a/%zz", "http:\\\\a", "http://a/<"]) {
  input.value = value;
  console.log(input.validity.typeMismatch);
}
```

None of these is a valid URL string, and Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `false` for each. Of 34 values they agree about 33; `http://a b` is no mismatch in Chromium alone. Run on Jan 2 2027.

**What the transcription does.** As the browsers: `IsSufferingFromATypeMismatch` asks the URL parser.

**Known elsewhere.** Not looked for yet.
