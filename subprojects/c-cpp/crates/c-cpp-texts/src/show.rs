//! What was read, for somebody who reads it beside the text.

use std::fmt::Write as _;

use crate::text::{Block, Rule, Symbol, What, marked};

pub fn symbol(symbol: &Symbol) -> String {
    match symbol {
        Symbol::Terminal(text) => format!("`{text}`"),
        Symbol::Rule(name) => name.clone(),
        Symbol::Optional(inner) => format!("{}?", self::symbol(inner)),
        Symbol::Words(words) => format!("<{words}>"),
    }
}

pub fn rule(rule: &Rule) -> String {
    let way = |way: &Vec<Symbol>| way.iter().map(symbol).collect::<Vec<_>>().join(" ");
    if rule.is_one_of {
        return format!(
            "{}: one of {}\n",
            rule.name,
            rule.ways.iter().map(way).collect::<Vec<_>>().join(" | ")
        );
    }
    let ways: String = rule.ways.iter().map(|own| format!("    {}\n", way(own))).collect();
    format!("{}:\n{ways}", rule.name)
}

/// A block with its place in front.
pub fn block(block: &Block) -> String {
    let mut place = format!("p{}", block.paragraph);
    for item in &block.item {
        let _ = write!(place, ".{item}");
    }
    if let Some(beside) = block.beside {
        let _ = write!(place, " {beside}");
    }
    if let Some(element) = &block.element {
        let _ = write!(place, " {element}");
    }
    let what = match &block.what {
        What::Words(line) => marked(line),
        What::Code(code) => format!("code\n{}", crate::text::plain(code, &crate::text::by_label)),
        What::Declaration(code) => {
            format!("declaration\n{}", crate::text::plain(code, &crate::text::by_label))
        }
        What::Grammar(rules) => format!("grammar\n{}", rules.iter().map(rule).collect::<String>()),
        What::Forms(lines) => format!("forms\n{}", marked(lines)),
        What::Table(table) => {
            let row = |row: &Vec<Vec<crate::text::Piece>>| {
                row.iter().map(|cell| marked(cell).replace('\n', " / ")).collect::<Vec<_>>().join(" | ")
            };
            let mut out = format!("table {} {}\n", table.label, marked(&table.title));
            for head in &table.heads {
                let _ = writeln!(out, "  = {}", row(head));
            }
            for own in &table.rows {
                let _ = writeln!(out, "  {}", row(own));
            }
            out
        }
        What::Formula(line) => format!("formula {}", marked(line)),
        What::Figure(label) => format!("figure {label}"),
    };
    format!("{place}: {}\n", what.trim_end())
}
