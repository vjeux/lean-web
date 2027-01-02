//! The parser of §3.1 for a grammar: “Parsing uses a LALR(1) parser (one token of lookahead) [DeRemer1969]”.
//!
//! What §1.2 abbreviates is written out first. `x *` is a list of its own, `L : | L x`, and so are `x +`, `x ?` and a group; the same
//! abbreviation is the same list wherever it stands. The states are those of the LR(0) automaton, and what can follow in each is
//! merged over all ways that lead to it: that is what LALR(1) is, and the text's tokens depend on it, for a token is the longest one
//! “that is also a valid lookahead token for the current parser state”.

use std::collections::BTreeMap;

pub use ::lalr::{Action, Production, State, Symbol};
use anyhow::Result;

use crate::grammar::{Grammar, Item};

/// A list of alternatives: a rule, or what an abbreviation stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Of {
    /// The rule with this number.
    Rule(usize),
    Item(Item),
}

/// The grammar without abbreviations. Token 0 is the end of the text, list 0 the first rule.
#[derive(Clone, Debug)]
pub struct Plain {
    /// The tokens, each as the item that names it.
    pub tokens: Vec<Item>,
    pub lists: Vec<Of>,
    pub productions: Vec<Production>,
}

impl Plain {
    pub fn new(grammar: &Grammar) -> Plain {
        let mut out = Plain {
            tokens: vec![],
            lists: (0..grammar.rules.len()).map(Of::Rule).collect(),
            productions: vec![],
        };
        let rules: BTreeMap<&str, usize> =
            grammar.rules.iter().enumerate().map(|(i, rule)| (rule.name.as_str(), i)).collect();
        for (list, rule) in grammar.rules.iter().enumerate() {
            for alternative in &rule.alternatives {
                let symbols = out.symbols(alternative, &rules);
                out.productions.push(Production { list, symbols });
            }
        }
        // An abbreviation can have others in it, so the list grows while it is gone through.
        let mut at = grammar.rules.len();
        while let Some(Of::Item(item)) = out.lists.get(at).cloned() {
            let own = Symbol::List(at);
            let all: Vec<Vec<Symbol>> = match &item {
                Item::Group(alternatives) => {
                    alternatives.iter().map(|one| out.symbols(one, &rules)).collect()
                }
                Item::Optional(inner) => vec![vec![], out.symbols(std::slice::from_ref(inner), &rules)],
                Item::Many(inner) => {
                    let inner = out.symbols(std::slice::from_ref(inner), &rules);
                    vec![vec![], [vec![own], inner].concat()]
                }
                Item::Some(inner) => {
                    let inner = out.symbols(std::slice::from_ref(inner), &rules);
                    vec![inner.clone(), [vec![own], inner].concat()]
                }
                _ => vec![],
            };
            out.productions.extend(all.into_iter().map(|symbols| Production { list: at, symbols }));
            at += 1;
        }
        out
    }

    fn symbols(&mut self, items: &[Item], rules: &BTreeMap<&str, usize>) -> Vec<Symbol> {
        let mut out = Vec::new();
        for item in items {
            out.push(match item {
                Item::Rule(name) => Symbol::List(rules[name.as_str()]),
                // §3.1: “A parser using the standard approach can either ignore the synthetic token, or equivalently, always
                // successfully match it to an empty string.”
                Item::Named(name) if name == "_disambiguate_template" => continue,
                Item::Word(_) | Item::Named(_) | Item::Pattern(_) => {
                    let known = self.tokens.iter().position(|token| token == item);
                    let place = known.unwrap_or_else(|| {
                        self.tokens.push(item.clone());
                        self.tokens.len() - 1
                    });
                    Symbol::Token(place + 1)
                }
                item => {
                    let is_same = |of: &Of| matches!(of, Of::Item(other) if other == item);
                    let known = self.lists.iter().position(is_same);
                    Symbol::List(known.unwrap_or_else(|| {
                        self.lists.push(Of::Item(item.clone()));
                        self.lists.len() - 1
                    }))
                }
            });
        }
        out
    }
}

/// The states of the parser, the first one first.
pub fn states(plain: &Plain) -> Result<Vec<State>> {
    ::lalr::states(plain.lists.len(), &plain.productions, &[])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grammar::Rule;

    fn plain(rules: &[&str]) -> Plain {
        Plain::new(&Grammar::new(rules.iter().map(|rule| Rule::parse(rule).unwrap()).collect()).unwrap())
    }

    /// Whether a parser with these states takes a text, whose tokens are its words.
    fn takes(plain: &Plain, states: &[State], text: &str) -> bool {
        let number = |word: &str| {
            1 + plain.tokens.iter().position(|token| token.to_string() == format!("'{word}'")).unwrap()
        };
        let mut tokens: Vec<usize> = text.split_whitespace().map(number).collect();
        tokens.push(0);
        let (mut stack, mut at) = (vec![0], 0);
        loop {
            match states[stack[stack.len() - 1]].actions.get(&tokens[at]) {
                Some(Action::Shift(to)) => {
                    stack.push(*to);
                    at += 1;
                }
                Some(Action::Reduce(production)) => {
                    let production = &plain.productions[*production];
                    stack.truncate(stack.len() - production.symbols.len());
                    stack.push(states[stack[stack.len() - 1]].after[&production.list]);
                }
                Some(Action::Accept) => return true,
                None => return false,
            }
        }
    }

    /// spec 067 FR1: the states take what the grammar has and nothing else, for a grammar whose tokens can follow only in some states (it
    /// is LALR(1), and not SLR(1)).
    #[test]
    fn states_take_what_the_grammar_has() {
        let plain = plain(&["s : l '=' r | r", "l : '*' r | 'x'", "r : l"]);
        let states = states(&plain).unwrap();
        for (text, is_one) in [
            ("x", true),
            ("x = * x", true),
            ("* * x = x", true),
            ("x = x = x", false),
            ("= x", false),
            ("*", false),
            ("", false),
        ] {
            assert_eq!(takes(&plain, &states, text), is_one, "{text}");
        }
    }

    /// spec 067 FR1: what the notation abbreviates is there none, one or several times.
    #[test]
    fn abbreviations_are_lists() {
        let plain = plain(&["s : 'a' ( ',' 'a' | '-' ) * ',' ? 'b' + _disambiguate_template"]);
        assert_eq!((plain.lists.len(), plain.productions.len()), (5, 9));
        let states = states(&plain).unwrap();
        for (text, is_one) in [
            ("a b", true),
            ("a , a - , a , b b b", true),
            ("a ,", false),
            ("a , , b", false),
            ("a - a b", false),
        ] {
            assert_eq!(takes(&plain, &states, text), is_one, "{text}");
        }
    }

    /// spec 067 FR1: a grammar that is not LALR(1) has no states: one with two trees for a text, and one that is LR(1).
    #[test]
    fn a_conflict_is_refused() {
        let ambiguous = plain(&["s : s '+' s | 'x'"]);
        assert!(states(&ambiguous).is_err());
        let merged = plain(&["s : 'a' e 'a' | 'b' e 'b' | 'a' f 'b' | 'b' f 'a'", "e : 'x'", "f : 'x'"]);
        assert!(states(&merged).is_err());
    }
}
