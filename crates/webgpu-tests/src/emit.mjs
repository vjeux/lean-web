// Writes what the suite needs in JavaScript, and prints the names of its cases, one on each line.
//
//   node emit.mjs <suite> <source of node> <directory>
//
// The suite is written in TypeScript. Node has a transformer for that, whose source is `deps/amaro`: it takes the types away, and makes JavaScript of the enums and of the parameters that are
// fields. What comes of each file is in the directory under the name that the others import it by.
import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { pathToFileURL } from "node:url";

const [suite, nodeSource, out] = process.argv.slice(2).map((name) => path.resolve(name));
const { transformSync } = createRequire(import.meta.url)(path.join(nodeSource, "deps/amaro/dist/index.js"));
// Of what a file imports, only the values are there when it runs.
const options = { mode: "transform", transform: { verbatimModuleSyntax: false } };

const source = path.join(suite, "src");
for (const name of fs.readdirSync(source, { recursive: true })) {
  const file = path.join(out, name.replace(/\.ts$/, ".js"));
  const isTypeScript = name.endsWith(".ts") && !name.endsWith(".d.ts");
  if (!isTypeScript && !name.endsWith(".js")) continue;
  fs.mkdirSync(path.dirname(file), { recursive: true });
  const text = fs.readFileSync(path.join(source, name), "utf8");
  fs.writeFileSync(file, isTypeScript ? transformSync(text, { ...options, filename: name }).code : text);
}

/** The files with tests below a directory of `webgpu`. */
function filesBelow(directory) {
  const found = [];
  for (const entry of fs.readdirSync(path.join(out, "webgpu", directory), { withFileTypes: true })) {
    const name = `${directory}/${entry.name}`;
    if (entry.isDirectory()) found.push(...filesBelow(name));
    else if (name.endsWith(".spec.js")) found.push(name.slice(0, -".spec.js".length));
  }
  return found.sort();
}

fs.writeFileSync(path.join(out, "package.json"), '{ "type": "module" }');
const load = (name) => import(pathToFileURL(path.join(out, name)).href);
const { TestQuerySingleCase } = await load("common/internal/query/query.js");
const lines = [];
for (const directory of ["api", "compat", "idl", "web_platform"]) {
  for (const file of filesBelow(directory)) {
    const { g } = await load(`webgpu/${file}.spec.js`);
    for (const test of g.iterate()) {
      for (const { id } of test.iterate(null)) lines.push(`${file}\t${new TestQuerySingleCase("webgpu", file.split("/"), test.testPath, id.params)}`);
    }
  }
}
// What a test has to do with the system of Node is none of its cases, and keeps Node from ending.
fs.writeSync(1, lines.join("\n") + "\n");
process.exit(0);
