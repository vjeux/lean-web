//! What is known on the way through the steps.

use std::hash::{Hash as _, Hasher as _};
use std::rc::Rc;

use super::super::engine::Quick;
use super::super::value::*;

/// An alias, or a field of one: `x`, `x.[[a]].[[b]]`; with a number for it, since paths are compared more often than anything else.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Path {
    number: u64,
    names: Rc<[Name]>,
}

impl Path {
    pub fn of(names: &[Name]) -> Path {
        Path { number: number(names), names: names.into() }
    }

    /// This one's field.
    pub fn field(&self, name: Name) -> Path {
        Path::of(&[self, &[name][..]].concat())
    }
}

impl std::ops::Deref for Path {
    type Target = [Name];

    fn deref(&self) -> &[Name] {
        &self.names
    }
}

fn number(names: &[Name]) -> u64 {
    let mut number = Quick::default();
    names.hash(&mut number);
    number.finish()
}

/// What each alias can be, and what conditions say of its fields. Each condition makes two of it, and nearly all that is in them stays the same: they are one until one of them gets something else, and after that they have the same values. With copies, one
/// algorithm of Fetch that is followed 45,000 times took 21 s of a landing (Jan 1 2027).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Known(Rc<Vec<(Path, Rc<Value>)>>);

impl Known {
    fn place(&self, number: u64, names: &[Name]) -> Result<usize, usize> {
        self.0.binary_search_by(|(path, _)| path.number.cmp(&number).then_with(|| path.names[..].cmp(names)))
    }

    pub fn get(&self, names: &[Name]) -> Option<&Value> {
        self.place(number(names), names).ok().map(|at| &*self.0[at].1)
    }

    pub fn insert(&mut self, path: Path, value: Value) {
        match self.place(path.number, &path.names) {
            Ok(at) if *self.0[at].1 == value => {}
            Ok(at) => Rc::make_mut(&mut self.0)[at].1 = Rc::new(value),
            Err(at) => Rc::make_mut(&mut self.0).insert(at, (path, Rc::new(value))),
        }
    }

    pub fn retain(&mut self, stays: impl Fn(&Path) -> bool) {
        if !self.0.iter().all(|(path, _)| stays(path)) {
            Rc::make_mut(&mut self.0).retain(|(path, _)| stays(path));
        }
    }

    /// What is known where two ways meet. What only one of them says of a field is not known afterwards; an alias that only one has is absent on the other.
    pub fn join(self, other: Known) -> Known {
        if Rc::ptr_eq(&self.0, &other.0) {
            return self;
        }
        let absent = Value::of(ABSENT);
        let with = |value: &Rc<Value>, other: &Value| match **value == *other {
            true => Rc::clone(value),
            false => Rc::new((**value).clone().with(other)),
        };
        let mut all = Vec::with_capacity(self.0.len().max(other.0.len()));
        let (mut own, mut others) = (self.0.iter().peekable(), other.0.iter().peekable());
        loop {
            let order = match (own.peek(), others.peek()) {
                (None, None) => return Known(Rc::new(all)),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (Some((path, _)), Some((other, _))) => path.cmp(other),
            };
            if order.is_eq() {
                let (Some((path, value)), Some((_, other))) = (own.next(), others.next()) else { continue };
                let both = if Rc::ptr_eq(value, other) { Rc::clone(value) } else { with(value, other) };
                all.push((path.clone(), both));
                continue;
            }
            let alone = if order.is_lt() { own.next() } else { others.next() };
            if let Some((path, value)) = alone.filter(|(path, _)| path.len() == 1) {
                all.push((path.clone(), with(value, &absent)));
            }
        }
    }
}

impl FromIterator<(Path, Value)> for Known {
    fn from_iter<T: IntoIterator<Item = (Path, Value)>>(all: T) -> Known {
        let mut known = Known::default();
        all.into_iter().for_each(|(path, value)| known.insert(path, value));
        known
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    /// The same as a map from paths to values, each of its own.
    #[derive(Clone, Default, PartialEq, Debug)]
    struct Plain(BTreeMap<Vec<Name>, Value>);

    impl Plain {
        fn join(mut self, other: Plain) -> Plain {
            self.0.retain(|path, _| path.len() == 1 || other.0.contains_key(path));
            for (path, value) in &mut self.0 {
                value.join(other.0.get(path).unwrap_or(&Value::of(ABSENT)));
            }
            for (path, value) in other.0 {
                if path.len() == 1 && !self.0.contains_key(&path) {
                    self.0.insert(path, value.with(&Value::of(ABSENT)));
                }
            }
            self
        }

        fn is(&self, known: &Known) -> bool {
            self.0.len() == known.0.len() && self.0.iter().all(|(path, value)| known.get(path) == Some(value))
        }
    }

    /// spec 020 FR1: what is known on a way is what a map with values of its own would have, whatever is put into it, taken out and joined, and one way changes nothing for another that it was one with.
    #[test]
    fn ways_share_what_is_the_same() {
        const NAMES: [Name; 6] = ["a", "b", "c", "d", "e", "f"];
        let mut number = 7u64;
        let mut next = |most: usize| {
            number = number.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (number >> 33) as usize % most
        };
        let mut ways = vec![(Plain::default(), Known::default()); 4];
        let mut joined = 0;
        for _ in 0..20_000 {
            let (at, name) = (next(4), NAMES[next(6)]);
            let path = [&[name][..], &[NAMES[next(6)]][..next(2)]].concat();
            match next(8) {
                0..=3 => {
                    let value = match next(3) {
                        0 => Value::of([UNDEFINED, NULL, STRING, ABSENT][next(4)]),
                        1 => Value::one(Ref::Text(NAMES[next(6)])),
                        _ => Value::one(Ref::Int(next(3) as u32)),
                    };
                    ways[at].0.0.insert(path.clone(), value.clone());
                    ways[at].1.insert(Path::of(&path), value);
                }
                4 => {
                    ways[at].0.0.retain(|path, _| path[0] != name);
                    ways[at].1.retain(|path| path[0] != name);
                }
                5 => ways[at] = ways[next(4)].clone(),
                _ => {
                    let other = ways[next(4)].clone();
                    let (plain, known) = std::mem::take(&mut ways[at]);
                    ways[at] = (plain.join(other.0), known.join(other.1));
                    joined += 1;
                }
            }
            assert!(ways.iter().all(|(plain, known)| plain.is(known)), "{ways:?}");
        }
        assert!(joined > 1_000 && ways.iter().any(|(_, known)| known.0.len() > 2));
        let path = Path::of(&["a"]).field("b");
        assert_eq!(path, Path::of(&["a", "b"]));
    }
}
