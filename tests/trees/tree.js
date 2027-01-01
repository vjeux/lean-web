// What the suite `trees` runs in a window before it asks for a case: `treeOf` parses a text, and gives its tree in the form that the files of html5lib-tests have.
"use strict";

const NAMESPACES = {
  html: "http://www.w3.org/1999/xhtml",
  math: "http://www.w3.org/1998/Math/MathML",
  svg: "http://www.w3.org/2000/svg",
  xlink: "http://www.w3.org/1999/xlink",
  xml: "http://www.w3.org/XML/1998/namespace",
  xmlns: "http://www.w3.org/2000/xmlns/",
};

/** The prefix by which a tree names a namespace: HTML's elements and attributes without one have none. */
const prefixOf = (namespace) => {
  if (namespace === null || namespace === NAMESPACES.html) return "";
  for (const prefix in NAMESPACES) if (NAMESPACES[prefix] === namespace) return `${prefix} `;
  return `${namespace} `;
};

/** What a shell shows of a value: a String with its quotes. */
const shown = (value) => (typeof value === "string" ? JSON.stringify(value) : String(value));

/** The lines of a node and of everything in it. */
const linesOf = (node, depth) => {
  const pad = `|${" ".repeat(2 * depth - 1)}`;
  const inner = `|${" ".repeat(2 * depth + 1)}`;
  const lines = [];
  switch (node.nodeType) {
    case 1: {
      lines.push(`${pad}<${prefixOf(node.namespaceURI)}${node.localName}>`);
      const own = [];
      for (let i = 0; i < node.attributes.length; i++) {
        const one = node.attributes[i];
        own.push([`${prefixOf(one.namespaceURI)}${one.localName}`, one.value]);
      }
      own.sort((a, b) => (a[0] === b[0] ? 0 : a[0] > b[0] ? 1 : -1));
      for (const [name, value] of own) lines.push(`${inner}${name}="${value}"`);
      if (node.namespaceURI === NAMESPACES.html && node.localName === "template") lines.push(`${inner}content`, ...linesIn(node.content, depth + 2));
      break;
    }
    case 3:
      lines.push(`${pad}"${node.data}"`);
      break;
    case 7:
      lines.push(`${pad}<?${node.target} ${node.data}?>`);
      break;
    case 8:
      lines.push(`${pad}<!-- ${node.data} -->`);
      break;
    case 10:
      lines.push(`${pad}<!DOCTYPE ${node.name}${node.publicId || node.systemId ? ` "${node.publicId}" "${node.systemId}"` : ""}>`);
      break;
  }
  return [...lines, ...linesIn(node, depth + 1)];
};

const linesIn = (node, depth) => {
  const lines = [];
  for (let child = node.firstChild; child !== null; child = child.nextSibling) lines.push(...linesOf(child, depth));
  return lines;
};

/** The tree of a text: of the document that it is, or of what `innerHTML` of an element makes of it, `div` or `svg path`. An element where no script runs is one of a document without a window. */
const treeOf = (text, context, scripting) => {
  let root;
  if (context === null) root = new DOMParser().parseFromString(text, "text/html");
  else {
    const own = scripting ? document : document.implementation.createHTMLDocument("");
    const [namespace, name] = context.includes(" ") ? context.split(" ") : ["html", context];
    const element = own.createElementNS(NAMESPACES[namespace], name);
    element.innerHTML = text;
    root = namespace === "html" && name === "template" ? element.content : element;
  }
  root.normalize();
  return linesIn(root, 1).join("\n");
};
