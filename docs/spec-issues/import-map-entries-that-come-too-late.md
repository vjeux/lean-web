# The names of a new import map are compared the wrong way round

**Section**: HTML (Review Draft of July 2026) §8.1.5.3 Import map processing model, to merge existing and new import maps, step 6.1.1.

**What the text says.** A document can get several import maps, and a later one must not change what a module specifier stands for that was resolved before it. Step 6.1.1 takes those entries out of the new map: “If _specifier_ starts with _record_'s specifier”, where _specifier_ is a name of the new map and _record_ is something that was resolved.

**The problem.** An entry says something of a longer name when it ends with a slash, so it is the resolved one that has to start with it. As it is written, a folder of what was resolved stays and changes it, and a name that only begins with what was resolved goes, though it says nothing of it. The steps for the scopes (4.1.1.1.1) have all three conditions as they have to be: the entry is the resolved name itself, or it ends with a slash, is a code unit prefix of it, and the name is no URL or one with a special scheme.

**A program.**

```html
<script type="module">
import.meta.resolve("https://a.test/d/e");
const map = document.createElement("script");
map.type = "importmap";
map.textContent = '{ "imports": { "https://a.test/d/": "/z/" } }';
document.head.append(map);
console.log(import.meta.resolve("https://a.test/d/e"), import.meta.resolve("https://a.test/d/f"));
</script>
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log both names unchanged: the entry is gone. Run on Jan 1 2027. They differ for an entry without a slash that the resolved name begins with, `a` after `ab`: Firefox takes it out, and the two others keep it, as the steps for the scopes do.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `import-map-entries-that-come-too-late`). The step has the first two conditions of step 4.1.1.1.1. The third one cannot be told from outside: a folder whose scheme is not special never counts for a name below it, and both browsers that were asked about the entry itself drop it. [DIFFERENCES.md](../../DIFFERENCES.md) lists the correction.

**Known elsewhere.** Reported as [whatwg/html#11875](https://github.com/whatwg/html/issues/11875) on Nov 3 2025, and repaired by [whatwg/html#12167](https://github.com/whatwg/html/pull/12167), which is open on Jan 1 2027; the living standard still has these words. A comment there of Dec 25 2026 asks for the three conditions of the scopes.
