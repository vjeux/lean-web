# Slips in the steps that fetch scripts and modules

**Section**: HTML (Review Draft of July 2026) §8.1.4.2 Fetching scripts, §8.1.5.3 Import map processing model and §8.1.6.7 Module-related host hooks.

**What the text says, and what is read.**

| Where | What is there | The problem | What is read |
|---|---|---|---|
| §8.1.4.2, fetch a classic worker script, step 1, and fetch a classic worker-imported script, step 3 | “parser metadata is *"not parser-inserted"*” | A request's parser metadata is the empty string, *"parser-inserted"* or *"not-parser-inserted"* (Fetch §2.2.5) | *"not-parser-inserted"* |
| §8.1.4.2, fetch a classic worker-imported script, step 4 | “run _performFetch_ with _request_, _isTopLevel_, and with _processResponseConsumeBody_” | No step says what _isTopLevel_ is. “_isTopLevel_ will be true for all classic script fetches” stands above | true |
| §8.1.5.3, normalize a module integrity map, step 2.1 | “resolving a URL-like module specifier given _key_ and _baseURL_” | The algorithm is given no _baseURL_, and who calls it gives one | a second parameter |
| §8.1.6.7.1, HostGetImportMetaProperties, step 5 | “! CreateBuiltinFunction(_steps_, 1, *"resolve"*, « »)” | It returns a function object and no Completion Record (ECMA-262 §10.3.4) | without the `!` |
| §8.1.6.7.3, HostLoadImportedModule, steps 2, 7, 9, 13 and 14 | “_loadState_ is undefined” for a dynamic `import()` | ECMA-262 gives ~empty~ there (§13.3.10.2 EvaluateImportCall, step 13, and §16.2.1.6.1.1 LoadRequestedModules, step 1) | undefined in its place |
| §8.1.4.3, creating a text module script, step 5 | “Let _result_ be CreateTextModule(_text_)” | It returns a normal completion, and the next step makes _result_ the script's record (Import Text, CreateTextModule) | with a `!` |
| §8.1.4.2, fetch the descendants of and link a module script, step 2.1 | “_moduleScript_'s parse error” with a link to the parser's parse errors | The words are those of an item of a script, and the link is not | the item |

**What browsers do.** None of the seven can be told apart in a page: each reading that is written here is the only one with which a page has an answer at all. `import("a")` in a classic script, `import.meta.resolve("./a")` and a map with `integrity` work in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, and so does `import("./a.txt", { with: { type: "text" } })`, run on Jan 2.

**What the transcription does.** Each place has its correction in `spec-data/html/2026-07/corrections.txt` under the name of this page, but for the link, which nothing runs. [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** On Jan 1 2027 the living standard has the first three repaired: the metadata by [whatwg/html#13142](https://github.com/whatwg/html/pull/13142), and _isTopLevel_ by [whatwg/html#13141](https://github.com/whatwg/html/pull/13141). It has three others as they are, and a search of whatwg/html by keyword found no report of them. The one about a text module was not looked for yet.
