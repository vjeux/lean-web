//! How much of a source file is read whole: each function that a program reaches in it, with what in it is not known.

use std::collections::BTreeSet;
use std::fmt::Write;

use anyhow::Result;

use super::json::Tree;
use super::lower::Lowering;
use super::program::Program;

/// The name of a function as the tree has it: one for all variants of a constructor or a destructor.
pub fn one_of_variants(name: &str) -> String {
    let b = name.as_bytes();
    let mut out = name.as_bytes().to_vec();
    for i in 0..b.len().saturating_sub(2) {
        // `C2E`, `D0Ev`: behind a name or the arguments of a template.
        if matches!(b[i], b'C' | b'D')
            && b[i + 1].is_ascii_digit()
            && matches!(b[i + 2], b'E' | b'I' | b'B')
            && i > 2
            && !b[i - 1].is_ascii_digit()
        {
            out[i + 1] = b'1';
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| name.to_string())
}

/// The functions that stand at a place `file.cc:12`, node by node.
pub fn show(tree: Vec<u8>, place: &str, most: usize) -> Result<bool> {
    let tree = Tree::read_all(std::iter::once(Ok(tree)))?;
    let p = Program::of(&tree);
    if let Some(name) = place.strip_prefix("class ") {
        for (i, n) in
            tree.nodes.iter().enumerate().filter(|(_, n)| n.name == name && n.kind != "InjectedClassNameType")
        {
            let args: Vec<String> = n
                .inner
                .iter()
                .map(|c| p.node(*c))
                .filter(|c| c.kind == "TemplateArgument")
                .map(|c| format!("{}|{}|{:?}", c.whole_type(), c.say("value").unwrap_or(""), c.refers))
                .collect();
            let up = p.parent[i];
            let of = if up == super::program::NONE {
                String::new()
            } else {
                format!("{} {}", p.node(up).kind, p.node(up).name)
            };
            println!(
                "{} {} parts {} whole {} at {} in [{of}] {:?} args {args:?}",
                n.kind,
                n.name,
                n.inner.len(),
                n.is("completeDefinition"),
                p.place(n),
                n.refers
            );
        }
        return Ok(true);
    }
    if let Some((at, text)) = place.split_once(" type ") {
        let from = p.defined.values().copied().find(|id| p.place(p.node(*id)).ends_with(at));
        println!("{:?}", p.ty(text, from.unwrap_or(0)));
        if let Ok(id) = text.trim_start_matches('#').parse::<u32>() {
            let n = p.node(id);
            println!("{} {} {} {:?} {:?}", n.kind, n.name, p.place(n), n.types, p.qualified.get(&id));
        }
        println!("{:?}", p.arguments_from(text, from.unwrap_or(0)));
        p.candidates(text);
        return Ok(true);
    }
    let mut ids: Vec<u32> =
        p.defined.values().copied().filter(|id| p.place(p.node(*id)).ends_with(place)).collect();
    ids.sort_unstable();
    let mut left: Vec<(u32, usize)> = ids.into_iter().rev().map(|id| (id, 0)).collect();
    while let Some((id, depth)) = left.pop() {
        let n = p.node(id);
        println!(
            "{}{} {} {} [{}]{} {:?} {:?} {:?} :{} {:x}",
            "  ".repeat(depth),
            n.kind,
            n.name,
            n.mangled,
            n.ty,
            if n.desugared.is_empty() { String::new() } else { format!(" = [{}]", n.desugared) },
            n.says,
            n.types,
            n.refers.iter().map(|(k, a)| format!("{k}:{a:x}")).collect::<Vec<_>>(),
            n.line,
            n.at
        );
        if depth < most {
            left.extend(n.inner.iter().rev().map(|c| (*c, depth + 1)));
        }
    }
    Ok(true)
}

pub fn survey(tree: Vec<u8>, file: &str, roots: &BTreeSet<String>) -> Result<String> {
    let start = std::time::Instant::now();
    let bytes = tree.len();
    let tree = Tree::read_all(std::iter::once(Ok(tree)))?;
    let read = start.elapsed();
    let mut l = Lowering::of(Program::of(&tree));
    (l.has_outside, l.is_whole, l.has_through) = (true, true, true);
    let hands = std::rc::Rc::new(super::hand::Hands::read()?);
    (l.hands, l.p.has_streams) = (Some(hands.clone()), true);
    let roots: BTreeSet<String> = roots.iter().map(|n| one_of_variants(n)).collect();
    let mut known: Vec<(String, u32)> =
        l.p.defined
            .iter()
            .filter(|(n, _)| roots.contains(&one_of_variants(n.split('@').next().unwrap_or(n))))
            .map(|(n, id)| (n.clone(), *id))
            .collect();
    // What the library does inside is nothing that anybody asks for.
    known.retain(|(_, id)| l.p.qualified.get(id).is_none_or(|q| !q.starts_with("std::")));
    known.sort_by_key(|(_, id)| *id);
    let found: BTreeSet<String> =
        known.iter().map(|(n, _)| one_of_variants(n.split('@').next().unwrap_or(n))).collect();
    let mut out = String::new();
    for (_, id) in &known {
        l.function(*id);
    }
    l.run();
    let lowered = start.elapsed();
    writeln!(
        out,
        "#file\t{file}\t{bytes}\t{}\t{}\t{}\t{}\t{:?}\t{:?}",
        tree.nodes.len(),
        roots.len(),
        known.len(),
        l.done.len(),
        read,
        lowered
    )?;
    let names: BTreeSet<String> = l.done.iter().map(|f| f.name.clone()).collect();
    let key_of: std::collections::HashMap<String, String> =
        l.names.iter().map(|(k, n)| (n.clone(), k.clone())).collect();
    let is_root: BTreeSet<String> = known.iter().filter_map(|(n, _)| l.names.get(n).cloned()).collect();
    for f in &l.done {
        let text = f.text();
        let stops: BTreeSet<String> = text
            .match_indices("missing \"")
            .map(|(i, _)| {
                let rest = text[i + 9..].lines().next().unwrap_or("");
                let (why, line) = rest.split_once('"').unwrap_or((rest, ""));
                format!("{why} @{}", line.trim().trim_start_matches("-- :"))
            })
            .collect();
        let calls: Vec<String> =
            f.calls(&names).into_iter().map(|n| key_of.get(&n).cloned().unwrap_or(n)).collect();
        writeln!(
            out,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}",
            if is_root.contains(&f.name) { "own" } else { "more" },
            f.place,
            f.of,
            key_of.get(&f.name).cloned().unwrap_or_else(|| f.name.clone()),
            text.len(),
            stops.into_iter().collect::<Vec<_>>().join(" ;; "),
            calls.join(" ")
        )?;
    }
    for f in &l.done {
        let text = f.text();
        let mut asked: BTreeSet<&str> = BTreeSet::new();
        for (i, _) in text.match_indices("outside.") {
            let word = text[i + 8..]
                .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
                .next()
                .unwrap_or("");
            asked.insert(l.outside.get(word).map_or(word, |o| if o.of.is_empty() { word } else { &o.of }));
        }
        if !asked.is_empty() {
            let key = key_of.get(&f.name).cloned().unwrap_or_else(|| f.name.clone());
            writeln!(out, "asks\t{key}\t{}", asked.into_iter().collect::<Vec<_>>().join(" "))?;
        }
    }
    for name in roots.iter().filter(|n| !found.contains(*n)) {
        writeln!(out, "gone\t{name}")?;
    }
    for (name, id) in l.p.defined.iter().filter(|(n, _)| l.names.contains_key(*n)) {
        if let Some(keys) = super::hand::keys(&l.p, *id) {
            let by_hand = keys.iter().find_map(|k| hands.functions.get(k)?.first()).map_or("-", |h| &h.lean);
            writeln!(out, "library\t{name}\t{}\t{by_hand}", keys.join(" | "))?;
        }
    }
    if let Some(to) = std::env::var_os("SHOW") {
        let mut all = String::new();
        for f in &l.done {
            writeln!(
                all,
                "/-- {} {} {:?} : {} -/\n{} :=\n{}",
                f.of,
                f.place,
                f.params,
                f.ret,
                f.name,
                f.text()
            )?;
        }
        std::fs::write(std::path::Path::new(&to).join(format!("{}.lean", file.replace('/', "_"))), all)?;
    }
    Ok(out)
}
