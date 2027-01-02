#![forbid(unsafe_code)]
//! The states of a parser with one token of lookahead, for a grammar without abbreviations: those of the LR(0) automaton, and what can follow in each is merged over all ways that lead
//! to it: that is what LALR(1) is [DeRemer1969].

use std::collections::{BTreeMap, BTreeSet, HashMap};

use anyhow::{Result, ensure};

/// A token or a list of alternatives, by its number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Symbol {
    Token(usize),
    List(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    pub list: usize,
    pub symbols: Vec<Symbol>,
}

/// What a state does with a token.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Action {
    /// Take the token and go to this state.
    Shift(usize),
    /// What has been read last is what this production says.
    Reduce(usize),
    /// The text is a whole module.
    Accept,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    /// By the number of the token.
    pub actions: BTreeMap<usize, Action>,
    /// Where to go from here after a list of alternatives.
    pub after: BTreeMap<usize, usize>,
}

/// A production with a place in it: what is before the place has been read.
type Dotted = (usize, usize);

type Tokens = BTreeSet<usize>;

struct Automaton<'a> {
    productions: &'a [Production],
    /// The tokens that a state takes where it could also see a production as read whole: the `else` behind two conditions belongs to the last one.
    takes: &'a [usize],
    /// The productions of each list.
    of: Vec<Vec<usize>>,
    /// The tokens that what a list stands for can begin with, and whether it can be nothing.
    first: Vec<(Tokens, bool)>,
}

/// The states of a parser for so many lists, the first state first. Token 0 is the end of the text, and list 0 what a whole text is. A state that could do two things with a token makes the grammar none of
/// this kind, unless one of them is to take the token and `takes` has it.
pub fn states(lists: usize, productions: &[Production], takes: &[usize]) -> Result<Vec<State>> {
    let mut of = vec![Vec::new(); lists];
    productions.iter().enumerate().for_each(|(i, production)| of[production.list].push(i));
    ensure!(of.iter().all(|all| !all.is_empty()), "a list without an alternative");
    let mut automaton = Automaton { productions, takes, of, first: vec![(Tokens::new(), false); lists] };
    automaton.find_first();
    automaton.states()
}

impl Automaton<'_> {
    /// One more production than there are: the module, and then the end.
    fn symbols(&self, production: usize) -> &[Symbol] {
        const START: &[Symbol] = &[Symbol::List(0)];
        self.productions.get(production).map_or(START, |production| &production.symbols)
    }

    fn start(&self) -> usize {
        self.productions.len()
    }

    fn find_first(&mut self) {
        loop {
            let mut has_grown = false;
            for production in self.productions {
                let (tokens, can_be_nothing) = self.first_of(&production.symbols);
                let own = &mut self.first[production.list];
                let before = (own.0.len(), own.1);
                own.0.extend(tokens);
                own.1 |= can_be_nothing;
                has_grown |= before != (own.0.len(), own.1);
            }
            if !has_grown {
                return;
            }
        }
    }

    fn first_of(&self, symbols: &[Symbol]) -> (Tokens, bool) {
        let mut out = Tokens::new();
        for symbol in symbols {
            match symbol {
                Symbol::Token(token) => {
                    out.insert(*token);
                    return (out, false);
                }
                Symbol::List(list) => {
                    let (tokens, can_be_nothing) = &self.first[*list];
                    out.extend(tokens);
                    if !can_be_nothing {
                        return (out, false);
                    }
                }
            }
        }
        (out, true)
    }

    /// Everything that can come next where these can, each with what can follow it. `None` in `follow` stands for what follows the
    /// item that all of this is from.
    fn closure(&self, kernel: &BTreeMap<Dotted, Tokens>) -> BTreeMap<Dotted, Tokens> {
        let mut out = kernel.clone();
        let mut open: Vec<Dotted> = kernel.keys().copied().collect();
        while let Some((production, place)) = open.pop() {
            let symbols = self.symbols(production);
            let Some(Symbol::List(list)) = symbols.get(place) else { continue };
            let (mut follow, can_be_nothing) = self.first_of(&symbols[place + 1..]);
            if can_be_nothing {
                follow.extend(&out[&(production, place)]);
            }
            for next in &self.of[*list] {
                let is_new = !out.contains_key(&(*next, 0));
                let own = out.entry((*next, 0)).or_default();
                let before = own.len();
                own.extend(&follow);
                if is_new || own.len() > before {
                    open.push((*next, 0));
                }
            }
        }
        out
    }

    /// The items after each symbol that can come next.
    fn after(&self, items: &BTreeMap<Dotted, Tokens>) -> BTreeMap<Symbol, BTreeMap<Dotted, Tokens>> {
        let mut out: BTreeMap<Symbol, BTreeMap<Dotted, Tokens>> = BTreeMap::new();
        for ((production, place), follow) in items {
            if let Some(symbol) = self.symbols(*production).get(*place) {
                out.entry(*symbol).or_default().insert((*production, place + 1), follow.clone());
            }
        }
        out
    }

    fn states(&self) -> Result<Vec<State>> {
        // The states by what has been read in them, whatever follows. What follows is added as it is found, and a state that gets
        // more is gone through again.
        let mut numbers: HashMap<Vec<Dotted>, usize> = HashMap::new();
        let mut kernels = vec![BTreeMap::from([((self.start(), 0), Tokens::from([0]))])];
        numbers.insert(kernels[0].keys().copied().collect(), 0);
        let mut open = BTreeSet::from([0]);
        while let Some(at) = open.pop_first() {
            for (_, kernel) in self.after(&self.closure(&kernels[at])) {
                let key: Vec<Dotted> = kernel.keys().copied().collect();
                match numbers.get(&key) {
                    None => {
                        numbers.insert(key, kernels.len());
                        open.insert(kernels.len());
                        kernels.push(kernel);
                    }
                    Some(place) => {
                        for (item, follow) in kernel {
                            let own = kernels[*place].entry(item).or_default();
                            let before = own.len();
                            own.extend(follow);
                            if own.len() > before {
                                open.insert(*place);
                            }
                        }
                    }
                }
            }
        }
        let mut out = Vec::new();
        for (at, kernel) in kernels.iter().enumerate() {
            let items = self.closure(kernel);
            let mut state = State::default();
            for (symbol, kernel) in self.after(&items) {
                let key: Vec<Dotted> = kernel.keys().copied().collect();
                match symbol {
                    Symbol::Token(token) => state.set(token, Action::Shift(numbers[&key]), at)?,
                    Symbol::List(list) => {
                        state.after.insert(list, numbers[&key]);
                    }
                }
            }
            for ((production, place), follow) in &items {
                if *place == self.symbols(*production).len() {
                    let action = if *production == self.start() {
                        Action::Accept
                    } else {
                        Action::Reduce(*production)
                    };
                    for token in follow {
                        let is_taken = matches!(state.actions.get(token), Some(Action::Shift(_)));
                        if !(is_taken && self.takes.contains(token)) {
                            state.set(*token, action, at)?;
                        }
                    }
                }
            }
            out.push(state);
        }
        Ok(out)
    }
}

impl State {
    /// A grammar for which a state could do two things with a token is not LALR(1).
    fn set(&mut self, token: usize, action: Action, at: usize) -> Result<()> {
        let before = self.actions.insert(token, action);
        ensure!(
            before.is_none_or(|before| before == action),
            "state {at} could do two things with token {token}: {before:?} and {action:?}"
        );
        Ok(())
    }
}
