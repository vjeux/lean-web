# Two import maps together are not in the order that one alone has

**Section**: HTML (Review Draft of July 2026) §8.1.5.3 Import map processing model, to merge module specifier maps, step 3, and to merge existing and new import maps, steps 4.2, 4.3 and 7.

**What the text says.** To sort and normalize a module specifier map gives its entries in descending order of their names, and to sort and normalize scopes does the same for their prefixes. Resolving goes through them in this order and takes the first that fits, so the longest folder counts and the innermost scope (§8.1.5.1). A second map is merged into the first by setting its entries there one by one.

**The problem.** A new entry of an ordered map goes to the end (Infra §5.2). Behind a shorter folder of the first map, a longer one of the second is never asked: with `"a/"` in the first and `"a/b/"` in the second, `a/b/c` is a file of the first folder. The same happens to a scope.

**A program.**

```html
<script type="importmap">{ "imports": { "a/": "/1/" } }</script>
<script type="importmap">{ "imports": { "a/b/": "/2/" } }</script>
<script type="module">console.log(new URL(import.meta.resolve("a/b/c")).pathname);</script>
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `/2/c`, run on Jan 1 2027. For two scopes WebKit keeps the order in which they came, and the other two sort them as well.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `import-maps-out-of-order`). What was merged is sorted again, the names and the scopes. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported: a search of whatwg/html by keyword found nothing. The living standard has the same words on Jan 1 2027.
