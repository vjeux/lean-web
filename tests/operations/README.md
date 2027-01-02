# What the web's texts about drawings give, beside three browsers

Cases that go through the operations of Selectors 4, CSS Nesting 1, CSS Namespaces 3, CSS Cascade 5 and 6, SVG 2, SVG 1.1 (`viewspec.js`), SVG Paths, SVG Animations, SMIL Animation, CSS Transforms 1 and 2, CSS Color 4, Compositing, Filter Effects, CSS Masking, Geometry Interfaces and HTML (the canvas, markup, what a document gives of its tree, scripts with import maps, and speculation rules), held against what Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 show for the same scripts (spec 023 FR10 to FR14; spec 065 FR3 to FR11).

- `<name>.js` is a script of cases. It calls `test("<name>", <a function>)`, and what the function returns is shown as text. `internal(…)` is a case for our own steps, which no browser has: it asks an operation by its name, `ask("TheUnionOf", …)`, and is right when it comes to its end. Where a text says what has to come out, the case throws when something else does, and then it is wrong (`speculation.js`).
- `answers/<name>.txt` is what the browsers show, one line for all where they agree. A word that comes several times has its number behind it, and `-` is a pixel without a color.
- `page.html` and `page.js` run the scripts in a browser. They give them the functions that `lean-web-operations` gives them: `svg(markup)`, `picture(element, width, height)`, `color(text)`, `hit(root, x, y)`, `focusable(element)`, `activate(link)`, `style(element, property)`, `stacks(around, tag, style)`, which says whether an element of HTML with a style is a stacking context, `languageOf(element)` and `directionOf(element)`, `cascaded(css, markup, name)`, which gives a property of each element with an attribute `t` in the markup, `computed(css, markup, names)`, which gives the computed values of several, and `later(steps, read)`, which takes one step after the other, each in a frame of its own, and reads after each.

The suite has cases `held/<name>`, too: what has to be so of the steps and that no browser is asked, by its name in the tests beside `lean/Run/OperationsMain.lean`. One of them holds when a step that is wrong on purpose is noticed.

## Run them

```sh
cargo xtask conformance operations
```

asks the Lean program `lean-web-operations`, which runs the generated steps of these texts on the machine of `Ecma`. A case is right when it shows what one of the browsers does: a pixel within 3 of 255 with its color multiplied by its opacity, another number to four digits, and a text word for word (`crates/operations-tests/src/same.rs`). What is wrong stands in `tests/expectations/operations/latest.txt`.

```sh
.lake/build/bin/lean-web-operations --case "a rect" tests/operations/shapes.js
.lake/build/bin/lean-web-operations --texts svg2,css-masking --list tests/operations/*.js
```

shows one case, and says of each operation of a text whether a case entered it, whether it stopped there, and which ones no case entered.

## Ask a browser again

`page.html?files=shapes,strokes` posts an answer for each case, a line each with the script, the case and what it shows. `text.js` writes in Ahem, so it needs that font beside the page: `resources/fonts/ahem.ttf` of Skia, as `ahem.ttf`. With what each of the three has posted in one folder as `chromium.txt`, `firefox.txt` and `webkit.txt`,

```sh
cargo run -p operations-tests -- answers <the folder>
```

writes `answers/` anew. Chromium was started with `--use-angle=swiftshader --enable-unsafe-swiftshader`, without a graphics card, and with `--accept-lang=en-US,en`, so that all three have the same user languages (`switches.js`).

Three answers of WebKit change from run to run: in `animation.js` with `a begin="1s;2s" dur="4s"` and `b begin="a.begin"` or `b begin="a.end-3s"`, and with `a begin="1s;4s" dur="2s"`, `b begin="a.end"` and a clock that goes back. Of 13 runs on Jan 1 2027 six to eight gave the one that stands in `answers/`, and the others another one for the second animation.

Eight answers of WebKit to `sandwich.js` change, too: those with a `use` whose `href` and `xlink:href` are both animated. Of eight runs on Jan 1 2027, five or six gave the one that stands in `answers/`.

Chromium and WebKit draw a picture at 45 times its size, and `page.js` takes the middle of each pixel, so that a case says what a drawing covers and not how an engine smooths its edges. The pictures of filters are drawn at their size.
A picture of SVG has only the fonts that are in it, so `page.js` puts Ahem into those that have a `text`.
