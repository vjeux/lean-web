// Speculation rules (HTML §7.6, §8.1.4.9): which text is a set of rules, which of its rules count, which links a predicate takes, and what becomes of the candidates. A page is told nothing of all this, so each case asks our steps and
// holds what they give against what the text asks for, which the case says.
const url = (path) => ({ $: "URL", scheme: "https", username: "", password: "", host: "a.test", port: null, path, query: null, fragment: null });
const rules = (text) => ask("ParseASpeculationRuleSetString", typeof text === "string" ? text : JSON.stringify(text), document, url(["b", "c"]));
const is = (name, body, wanted) => internal(name, () => { const got = body(); if (got !== wanted) throw new Error(`${name} gives ${got}, and not ${wanted}`); return got; });
const HINT = `{"no-vary params": [], "vary params": ~wildcard~, "vary on key order": true}`;
const urlShown = (path) => `{"scheme": "https", "username": "", "password": "", "host": "a.test", "port": null, "path": [${path.map((part) => `"${part}"`).join(", ")}], "query": null, "fragment": null, "blob URL entry": null}`;
const rule = ({ urls = [["b", "x"]], predicate = "null", eagerness = "immediate", policy = "", tags = "null", requirements = "" } = {}) =>
  `{"URLs": [${urls.map(urlShown).join(", ")}], "predicate": ${predicate}, "eagerness": "${eagerness}", "referrer policy": "${policy}", "tags": [${tags}], "requirements": [${requirements}], "no-Vary-Search hint": ${HINT}}`;
const set = (...all) => `{"prefetch rules": [${all.join(", ")}]}`;

// The text as a whole (§7.6.1.2).
is("no JSON", () => rules("{"), "throw SyntaxError");
for (const [what, text] of [["a number", "1"], ["a list", "[]"], ["null", "null"], ["a String", `"a"`]]) is(`${what} is no set of rules`, () => rules(text), "throw TypeError");
is("an object without rules", () => rules({}), set());
is("keys that nobody knows", () => rules({ foo: 1, prefetch: [] }), set());
for (const [what, tag] of [["a number", 1], ["a list", []], ["an object", {}], ["a letter that is not of ASCII", "é"], ["a line feed", "a\n"], ["U+007F", "\x7F"]]) is(`a tag that is none: ${what}`, () => rules({ tag }), "throw TypeError");
for (const [what, tag] of [["null", null], ["an empty one", ""], ["the last character that it can have", "a b~"]]) is(`a tag: ${what}`, () => rules({ tag }), set());
is("rules that are no list", () => rules({ prefetch: { urls: ["x"] } }), set());
is("rules for prerendering are others", () => rules({ prerender: [{ urls: ["x"] }] }), set());

// A rule.
is("a list of URLs", () => rules({ prefetch: [{ urls: ["x", "/y", "https://a.test/z"] }] }), set(rule({ urls: [["b", "x"], ["y"], ["z"]] })));
is("a source that is said", () => rules({ prefetch: [{ source: "list", urls: ["x"] }, { source: "document" }, { source: "document", where: { and: [] } }] }),
  set(rule(), ...Array(2).fill(rule({ urls: [], predicate: `{"clauses": []}`, eagerness: "conservative" }))));
is("a rule that is skipped, between two that count", () => rules({ prefetch: [{ urls: ["x"] }, 1, { urls: ["x"] }] }), set(rule(), rule()));
for (const [why, one] of Object.entries({
  "it is no object": "a", "it has a key that nobody knows": { urls: ["x"], foo: 1 }, "it has neither URLs nor a predicate": { eagerness: "eager" }, "it has both": { urls: ["x"], where: { and: [] } }, "its source is none": { source: "x", urls: ["x"] },
  "its source is a list, and it has a predicate": { source: "list", where: { and: [] } }, "its source is a list, and it has no URLs": { source: "list" }, "its source is the document, and it has URLs": { source: "document", urls: ["x"] },
  "its source is the document, and its URLs are relative to something": { source: "document", relative_to: "document" }, "its URLs are no list": { urls: "x" }, "one of its URLs is no String": { urls: ["x", 1] }, "its URLs are relative to what is none": { urls: ["x"], relative_to: "x" },
  "it has no such eagerness": { urls: ["x"], eagerness: "Eager" }, "its eagerness is null": { urls: ["x"], eagerness: null }, "it has no such policy": { urls: ["x"], referrer_policy: "x" }, "its tag is none": { urls: ["x"], tag: 1 }, "its requirements are no list": { urls: ["x"], requires: "x" },
  "one of its requirements is unknown": { urls: ["x"], requires: ["anonymous-client-ip-when-cross-origin", "x"] }, "its hint is no String": { urls: ["x"], expects_no_vary_search: 1 }, "its predicate is none": { where: {} },
})) is(`a rule does not count: ${why}`, () => rules({ prefetch: [one] }), set());
is("a target hint changes nothing", () => rules({ prefetch: [{ urls: ["x"], target_hint: 1 }] }), set(rule()));
is("URLs that are none, or not of HTTP, are left out", () => rules({ prefetch: [{ urls: ["https://", "data:a", "x", "ftp://a.test/"] }] }), set(rule()));
is("URLs relative to the rules", () => rules({ prefetch: [{ urls: ["x"], relative_to: "ruleset" }] }), set(rule()));
for (const eagerness of ["immediate", "eager", "moderate", "conservative"]) is(`eagerness ${eagerness}`, () => rules({ prefetch: [{ urls: ["x"], eagerness }] }), set(rule({ eagerness })));
for (const policy of ["", "no-referrer", "unsafe-url"]) is(`policy ${JSON.stringify(policy)}`, () => rules({ prefetch: [{ urls: ["x"], referrer_policy: policy }] }), set(rule({ policy })));
is("tags", () => rules({ tag: "a", prefetch: [{ urls: ["x"] }, { urls: ["x"], tag: "b" }, { urls: ["x"], tag: "a" }, { urls: ["x"], tag: null }] }), set(rule({ tags: `"a"` }), rule({ tags: `"a", "b"` }), rule({ tags: `"a"` }), rule({ tags: `"a", null` })));
is("requirements", () => rules({ prefetch: [{ urls: ["x"], requires: ["anonymous-client-ip-when-cross-origin", "anonymous-client-ip-when-cross-origin"] }, { urls: ["x"], requires: [] }] }), set(rule({ requirements: `"anonymous-client-ip-when-cross-origin"` }), rule()));

// A predicate.
const where = (predicate) => rules({ prefetch: [{ where: predicate }] });
const found = (predicate) => set(rule({ urls: [], predicate, eagerness: "conservative" }));
is("all of none", () => where({ and: [] }), found(`{"clauses": []}`));
is("predicates in each other", () => ask("ParseADocumentRulePredicate", { $: "ordered map", entries: [{ $: "map entry", key: "not", value: { $: "ordered map", entries: [{ $: "map entry", key: "or", value: [{ $: "ordered map", entries: [{ $: "map entry", key: "and", value: [] }] }] }] } }] }, document, url(["b"])),
  `{"clause": {"clauses": [{"clauses": []}]}}`);
for (const [why, one] of Object.entries({ "it is a list": [], "two in one": { and: [], or: [] }, "a key that nobody knows": { and: [], foo: 1 }, "a list that is none": { and: {} }, "one in it is none": { and: [{ and: [] }, {}] }, "what it denies is none": { not: {} }, "it is relative to something": { and: [], relative_to: "document" },
  "its pattern is relative to what is none": { href_matches: "x", relative_to: "x" }, "a selector that is no String": { selector_matches: 1 }, "one of its selectors is no String": { selector_matches: [1] } })) is(`a predicate is none: ${why}`, () => where(one), set());
const link = () => { const a = document.createElement("a"); a.setAttribute("href", "https://a.test/"); return a; };
const all = (...clauses) => ({ $: "document rule conjunction", clauses }), any = (...clauses) => ({ $: "document rule disjunction", clauses }), not = (clause) => ({ $: "document rule negation", clause });
for (const [name, predicate, wanted] of [["all of none", all(), true], ["one of none", any(), false], ["not one of none", not(any()), true], ["all of two", all(all(), any()), false], ["one of two", any(any(), all()), true], ["not all of two", not(all(all(), not(all()))), true]]) {
  is(`a link is taken by ${name}: ${wanted}`, () => ask("DoesThePredicateMatch", predicate, link()), String(wanted));
}

// What is more eager, and the tags that are sent.
const words = ["immediate", "eager", "moderate", "conservative"];
is("at least as eager", () => words.map((a) => words.filter((b) => ask("IsAtLeastAsEagerAs", a, b) === "true").length).join(), "4,3,2,1");
is("tags in their order", () => ask("CollectTagsFromSpeculativeLoadCandidates", [{ tags: ["b", null] }, { tags: ["a", "b"] }, { tags: ["B"] }]), `[null, "B", "a", "b"]`);
is("the same items in another order", () => { const [a, b, c] = ["a", "b", "c"]; return [[[a, b], [b, a]], [[a, b], [a, c]], [[a], [a, b]]].map(([x, y]) => ask("HaveTheSameItems", x, y)).join(); }, "true,false,false");
for (const [rel, policy, wanted] of [["", "origin", `"origin"`], ["noreferrer", "origin", `"no-referrer"`], ["a NoReferrer", "", `"no-referrer"`], ["", "x", `""`]]) {
  is(`the policy of a link with ${JSON.stringify(rel)} and ${JSON.stringify(policy)}`, () => { const a = link(); a.setAttribute("rel", rel); a.setAttribute("referrerpolicy", policy); return ask("ComputeASpeculativeLoadReferrerPolicy", { "referrer policy": "" }, a) + ask("ComputeASpeculativeLoadReferrerPolicy", { "referrer policy": "unsafe-url" }, a); }, `${wanted}"unsafe-url"`);
}

// The result of a `script` element (§8.1.4.9).
is("rules in a script", () => ask("CreateASpeculationRulesParseResult", `{"prefetch": []}`, document), `{"speculation rule set": {"prefetch rules": []}, "error to rethrow": null}`);
is("no rules in a script", () => ask("CreateASpeculationRulesParseResult", "1", document).replace(/"error to rethrow": .*/, ""), `{"speculation rule set": null, `);
