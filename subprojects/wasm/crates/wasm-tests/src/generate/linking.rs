//! What a module takes from the one before it: whatever that exports, in either of the ways to write an import.

use super::writing::Parts;
use super::{Gen, Room};
use crate::binary::{Def, Heap, Ty, u};

/// What a module exports, for the next one. Its types come along, so that each type has the same index there.
pub struct Made {
    defs: Vec<Def>,
    groups: Vec<usize>,
    funcs: Vec<(String, u32)>,
    globals: Vec<(Ty, bool)>,
    memories: Vec<Room>,
    tables: Vec<Option<(Room, Ty)>>,
    tags: Vec<u32>,
}

/// How many of each kind a module imports, and the entries of its import section.
#[derive(Default)]
pub struct Imports {
    pub funcs: usize,
    pub globals: usize,
    pub memories: usize,
    pub tables: usize,
    pub tags: usize,
    pub written: Vec<Vec<u8>>,
}

/// An entry of the import section: where it is from, which is always the same, its name, and its type with the kind in front.
struct Item {
    name: String,
    of: Vec<u8>,
}

fn name(text: &str, out: &mut Vec<u8>) {
    u(text.len() as u64, out);
    out.extend(text.bytes());
}

impl Item {
    fn write(&self) -> Vec<u8> {
        let mut out = vec![];
        name("", &mut out);
        name(&self.name, &mut out);
        out.extend(&self.of);
        out
    }
}

/// Whether JavaScript can look at the entries of a table.
pub fn can_be_seen(t: Ty) -> bool {
    !matches!(t, Ty::Ref { heap: Heap::Exn | Heap::NoExn, .. })
}

impl Gen<'_> {
    /// What this module has for the next one.
    pub fn made(&self, parts: &Parts) -> Made {
        let mut funcs: Vec<(String, u32)> =
            (0..self.inner).map(|f| (format!("f{f}"), self.funcs[f])).collect();
        funcs.extend(parts.names.iter().map(|(name, f)| (name.clone(), self.funcs[*f])));
        Made {
            defs: self.defs.clone(),
            groups: self.groups.clone(),
            funcs,
            globals: self.globals.clone(),
            memories: self.memories.clone(),
            tables: self.tables.iter().map(|(room, t)| can_be_seen(*t).then_some((*room, *t))).collect(),
            tags: self.tags.clone(),
        }
    }

    /// Some of what the module before has, and always its counter, which is then the one of both.
    pub fn import(&mut self, before: &Made) {
        self.defs.clone_from(&before.defs);
        self.groups.clone_from(&before.groups);
        let mut items = vec![];
        let typed = |kind: u8, x: u32| {
            let mut of = vec![kind];
            if kind == 4 {
                of.push(0);
            }
            u(u64::from(x), &mut of);
            of
        };
        for (name, x) in &before.funcs {
            // A function for JavaScript fills the counter, so with a loop around it nothing would end.
            if name.starts_with('f') && self.random.percent(60) {
                self.funcs.push(*x);
                items.push(Item { name: name.clone(), of: typed(0, *x) });
            }
        }
        self.imports.funcs = self.funcs.len();
        for (i, (t, is_mutable)) in before.globals.iter().enumerate() {
            if i == 0 || self.random.percent(60) {
                self.globals.push((*t, *is_mutable));
                let mut of = vec![3];
                t.write(&mut of);
                of.push(u8::from(*is_mutable));
                items.push(Item { name: format!("g{i}"), of });
            }
        }
        self.imports.globals = self.globals.len();
        for (i, room) in before.memories.iter().enumerate() {
            if self.random.percent(70) {
                self.memories.push(*room);
                let mut of = vec![2];
                room.write(&mut of);
                items.push(Item { name: format!("m{i}"), of });
            }
        }
        self.imports.memories = self.memories.len();
        for (i, table) in before.tables.iter().enumerate() {
            if let Some((room, t)) = table
                && self.random.percent(70)
            {
                self.tables.push((*room, *t));
                let mut of = vec![1];
                t.write(&mut of);
                room.write(&mut of);
                items.push(Item { name: format!("t{i}"), of });
            }
        }
        self.imports.tables = self.tables.len();
        for (i, x) in before.tags.iter().enumerate() {
            if self.random.percent(70) {
                self.tags.push(*x);
                items.push(Item { name: format!("e{i}"), of: typed(4, *x) });
            }
        }
        self.imports.tags = self.tags.len();
        self.imports.written = if self.features.compact {
            self.compact(&items)
        } else {
            items.iter().map(Item::write).collect()
        };
    }

    /// The entries in groups: with a type for each name, or with one type for all of them.
    fn compact(&mut self, items: &[Item]) -> Vec<Vec<u8>> {
        let mut all = vec![];
        let mut rest = items;
        while let Some(first) = rest.first() {
            let same = rest.iter().take_while(|item| item.of == first.of).count();
            let count = match self.random.below(3) {
                0 => {
                    all.push(first.write());
                    1
                }
                1 => {
                    let mut out = vec![0, 0, 0x7E];
                    out.extend(&first.of);
                    u(same as u64, &mut out);
                    rest[..same].iter().for_each(|item| name(&item.name, &mut out));
                    all.push(out);
                    same
                }
                _ => {
                    let count = 1 + self.random.below(rest.len());
                    let mut out = vec![0, 0, 0x7F];
                    u(count as u64, &mut out);
                    for item in &rest[..count] {
                        name(&item.name, &mut out);
                        out.extend(&item.of);
                    }
                    all.push(out);
                    count
                }
            };
            rest = &rest[count..];
        }
        all
    }
}
