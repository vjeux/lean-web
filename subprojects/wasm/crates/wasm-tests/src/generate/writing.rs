//! The sections of a module, once it is known what it has.

use super::code::zero;
use super::linking::can_be_seen;
use super::{FUNC, Gen};
use crate::binary::{section, u, whole};

/// An entry of a segment of functions: one of them, or null.
type Entry = Option<usize>;

/// What is written behind the types of what a module has.
#[derive(Default)]
pub struct Parts {
    /// What each global of its own begins with, and each table of its own that says so.
    pub globals: Vec<Vec<u8>>,
    pub tables: Vec<Option<Vec<u8>>>,
    /// The passive segments of functions.
    pub elems: Vec<Vec<Entry>>,
    /// The active segments, each with its memory or table, and the expression of its place there.
    pub active_datas: Vec<(usize, Vec<u8>, Vec<u8>)>,
    pub active_elems: Vec<(usize, Vec<u8>, Vec<Entry>)>,
    pub bodies: Vec<Vec<u8>>,
    /// The functions that JavaScript calls.
    pub names: Vec<(String, usize)>,
    pub start: Option<usize>,
}

const END: u8 = 0x0B;

fn part(write: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
    let mut out = Vec::new();
    write(&mut out);
    out
}

fn sized(bytes: &[u8]) -> Vec<u8> {
    part(|out| {
        u(bytes.len() as u64, out);
        out.extend(bytes);
    })
}

fn entries(all: &[Entry], out: &mut Vec<u8>) {
    u(all.len() as u64, out);
    for entry in all {
        match entry {
            Some(x) => {
                out.push(0xD2);
                u(*x as u64, out);
            }
            None => zero(FUNC, out),
        }
        out.push(END);
    }
}

impl Gen<'_> {
    pub fn write(&self, parts: &Parts) -> Vec<u8> {
        let mut out = b"\0asm\x01\0\0\0".to_vec();
        section(1, &self.groups_written(), &mut out);
        section(2, &self.imports.written, &mut out);
        let index = |x: &u32| part(|out| u(u64::from(*x), out));
        section(3, &self.funcs[self.imports.funcs..].iter().map(index).collect::<Vec<_>>(), &mut out);
        let tables = self.tables[self.imports.tables..].iter().zip(&parts.tables);
        let tables = tables.map(|((room, t), value)| {
            part(|out| {
                if value.is_some() {
                    out.extend([0x40, 0]);
                }
                t.write(out);
                room.write(out);
                if let Some(value) = value {
                    out.extend(value);
                    out.push(END);
                }
            })
        });
        section(4, &tables.collect::<Vec<_>>(), &mut out);
        let memories = self.memories[self.imports.memories..].iter().map(|room| part(|out| room.write(out)));
        section(5, &memories.collect::<Vec<_>>(), &mut out);
        let tags = self.tags[self.imports.tags..].iter().map(|x| {
            part(|out| {
                out.push(0);
                u(u64::from(*x), out);
            })
        });
        section(13, &tags.collect::<Vec<_>>(), &mut out);
        let globals = self.globals[self.imports.globals..].iter().zip(&parts.globals);
        let globals = globals.map(|((t, is_mutable), value)| {
            part(|out| {
                t.write(out);
                out.push(u8::from(*is_mutable));
                out.extend(value);
                out.push(END);
            })
        });
        section(6, &globals.collect::<Vec<_>>(), &mut out);
        section(7, &self.exports(parts), &mut out);
        if let Some(start) = parts.start {
            whole(8, &part(|out| u(start as u64, out)), &mut out);
        }
        section(9, &self.elements(parts), &mut out);
        let datas = self.datas.iter().map(|bytes| {
            part(|out| {
                out.push(1);
                out.extend(sized(bytes));
            })
        });
        let active = parts.active_datas.iter().map(|(memory, offset, bytes)| {
            part(|out| {
                out.push(if *memory == 0 { 0 } else { 2 });
                if *memory != 0 {
                    u(*memory as u64, out);
                }
                out.extend(offset);
                out.push(END);
                out.extend(sized(bytes));
            })
        });
        let datas: Vec<Vec<u8>> = datas.chain(active).collect();
        if !datas.is_empty() {
            whole(12, &part(|out| u(datas.len() as u64, out)), &mut out);
        }
        section(10, &parts.bodies.iter().map(|body| sized(body)).collect::<Vec<_>>(), &mut out);
        section(11, &datas, &mut out);
        out
    }

    fn groups_written(&self) -> Vec<Vec<u8>> {
        let mut first = 0;
        let groups = self.groups.iter().map(|count| {
            let defs = &self.defs[first..first + count];
            first += count;
            part(|out| {
                if *count != 1 {
                    out.push(0x4E);
                    u(*count as u64, out);
                }
                defs.iter().for_each(|def| def.write(out));
            })
        });
        groups.collect()
    }

    /// Everything is exported, for the next module: the functions that JavaScript does not call, too.
    fn exports(&self, parts: &Parts) -> Vec<Vec<u8>> {
        let mut exports: Vec<Vec<u8>> = Vec::new();
        let mut export = |name: &str, kind: u8, index: usize| {
            exports.push(part(|out| {
                out.extend(sized(name.as_bytes()));
                out.push(kind);
                u(index as u64, out);
            }));
        };
        (0..self.inner).for_each(|i| export(&format!("f{i}"), 0, i));
        parts.names.iter().for_each(|(name, index)| export(name, 0, *index));
        (0..self.globals.len()).for_each(|i| export(&format!("g{i}"), 3, i));
        (0..self.memories.len()).for_each(|i| export(&format!("m{i}"), 2, i));
        let seen = |i: &usize| can_be_seen(self.tables[*i].1);
        (0..self.tables.len()).filter(seen).for_each(|i| export(&format!("t{i}"), 1, i));
        (0..self.tags.len()).for_each(|i| export(&format!("e{i}"), 4, i));
        exports
    }

    /// The passive segments, the active ones, and one that declares all functions, so that each can be named in the code.
    fn elements(&self, parts: &Parts) -> Vec<Vec<u8>> {
        let passive = parts.elems.iter().map(|elem| {
            part(|out| {
                out.push(5);
                FUNC.write(out);
                entries(elem, out);
            })
        });
        let active = parts.active_elems.iter().map(|(table, offset, elem)| {
            part(|out| {
                // The short form has no type, which is then the one of functions.
                let is_short = *table == 0 && self.tables[0].1 == FUNC;
                out.push(if is_short { 4 } else { 6 });
                if !is_short {
                    u(*table as u64, out);
                }
                out.extend(offset);
                out.push(END);
                if !is_short {
                    FUNC.write(out);
                }
                entries(elem, out);
            })
        });
        let declared = part(|out| {
            out.extend([3, 0]);
            u(self.inner as u64, out);
            (0..self.inner).for_each(|x| u(x as u64, out));
        });
        passive.chain(active).chain([declared]).collect()
    }
}
