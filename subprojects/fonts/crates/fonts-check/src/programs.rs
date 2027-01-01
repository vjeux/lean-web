//! Programs of TrueType instructions that nobody made (spec 064 FR4): every instruction that there is, in any order, mostly with numbers that name something, and sometimes with others. What an instruction
//! gives is used by another one, so that a wrong number ends in a wrong place. A program is the same for a seed.

use crate::engines::Random;

/// What a font has for its programs.
#[derive(Clone, Debug)]
pub struct Programs {
    pub values: usize,
    pub storage: usize,
    pub twilight: usize,
    /// The numbers of the functions that the font program defines, and the codes of its own instructions.
    pub functions: Vec<i64>,
    pub instructions: Vec<u8>,
    pub axes: usize,
    /// How seldom something is broken: once in so many times.
    pub seldom: usize,
}

/// Which program it is: one of a glyph has points and contours.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Font,
    Values,
    Glyph { points: usize, contours: usize },
}

struct Maker<'a> {
    r: &'a mut Random,
    font: &'a Programs,
    kind: Kind,
    out: Vec<u8>,
    /// How deep the parts are that the next one is in, and whether it can call functions: seldom inside of one.
    depth: usize,
    can_call: bool,
}

/// The codes that no page has.
pub const FREE: &[u8] = &[0x28, 0x7B, 0x83, 0x84, 0x8F, 0x90, 0x93, 0x9A, 0xA0, 0xAF];

pub fn program(r: &mut Random, font: &Programs, kind: Kind) -> Vec<u8> {
    let steps = match kind {
        // mostly it only defines functions
        Kind::Font => [0, 0, 0, r.below(10)][r.below(4)],
        Kind::Values => r.below(12),
        Kind::Glyph { .. } => 1 + r.below(30),
    };
    let mut maker = Maker { r, font, kind, out: Vec::new(), depth: 0, can_call: true };
    if kind == Kind::Font {
        maker.definitions();
    }
    (0..steps).for_each(|_| maker.step());
    if let Kind::Glyph { .. } = kind {
        // what the instructions have touched takes the others along
        if maker.r.below(3) > 0 {
            maker.out.extend([0x30 + maker.r.below(2) as u8]);
        }
        if maker.r.below(3) > 0 {
            maker.out.extend([0x30 + maker.r.below(2) as u8]);
        }
        if maker.r.below(4) == 0 {
            maker.step();
        }
    }
    maker.out
}

impl Maker<'_> {
    fn code(&mut self, code: u8) {
        self.out.push(code);
    }

    /// Numbers onto the stack, the last one on top, by one instruction or more.
    fn push(&mut self, numbers: &[i64]) {
        let mut left = numbers;
        while !left.is_empty() {
            let count =
                if self.r.below(3) == 0 { 1 + self.r.below(left.len().min(8)) } else { left.len().min(255) };
            let (some, rest) = left.split_at(count);
            left = rest;
            let is_small = some.iter().all(|n| (0..256).contains(n));
            let (few, many) = if is_small { (0xB0, 0x40) } else { (0xB8, 0x41) };
            if count <= 8 && self.r.below(4) > 0 {
                self.code(few + (count - 1) as u8);
            } else {
                self.out.extend([many, count as u8]);
            }
            for n in some {
                if is_small { self.out.push(*n as u8) } else { self.out.extend((*n as i16).to_be_bytes()) }
            }
        }
    }

    fn is_broken(&mut self) -> bool {
        self.r.below(self.font.seldom) == 0
    }

    /// The number of a point, which both zones have more often than not.
    fn point(&mut self) -> i64 {
        if self.is_broken() {
            return [-1, 30000, 300, self.r.signed(40)][self.r.below(4)];
        }
        let own = match self.kind {
            Kind::Glyph { points, .. } => points + 4,
            _ => 0,
        };
        let twilight = self.font.twilight + 4;
        let most = match self.r.below(8) {
            0 => own.max(1),
            1 => twilight,
            _ => own.min(twilight).max(1),
        };
        self.r.below(most) as i64
    }

    fn points(&mut self, count: usize) -> Vec<i64> {
        (0..count).map(|_| self.point()).collect()
    }

    fn entry(&mut self) -> i64 {
        if self.is_broken() {
            [-1, 1000, self.r.signed(50)][self.r.below(3)]
        } else {
            self.r.below(self.font.values.max(1)) as i64
        }
    }

    fn place(&mut self) -> i64 {
        if self.is_broken() {
            [-1, 1000, self.r.signed(50)][self.r.below(3)]
        } else {
            self.r.below(self.font.storage.max(1)) as i64
        }
    }

    fn distance(&mut self) -> i64 {
        let far = [64, 200, 1000, 20000][[0, 0, 0, 1, 1, 1, 2, 3][self.r.below(8)]];
        if self.r.below(6) == 0 { 32 * self.r.signed(20) } else { self.r.signed(far) }
    }

    /// One number that an instruction gives.
    fn value(&mut self) {
        match self.r.below(if self.depth > 3 { 10 } else { 20 }) {
            0..=3 => {
                let n = self.distance();
                self.push(&[n]);
            }
            4 => {
                let n = self.entry();
                self.push(&[n]);
                self.code(0x45);
            }
            5 => {
                let n = self.place();
                self.push(&[n]);
                self.code(0x43);
            }
            6 => {
                let n = self.point();
                self.push(&[n]);
                let code = 0x46 + self.r.below(2) as u8;
                self.code(code);
            }
            7 => {
                let all = self.points(2);
                self.push(&all);
                let code = 0x49 + self.r.below(2) as u8;
                self.code(code);
            }
            8 => {
                let code = 0x4B + self.r.below(2) as u8;
                self.code(code);
            }
            9 => {
                let n =
                    if self.r.below(2) == 0 { self.r.below(0x2000) as i64 } else { 1 << self.r.below(13) };
                self.push(&[n]);
                self.code(0x88);
            }
            10..=12 => {
                // a number from another one
                self.depth += 1;
                self.value();
                self.depth -= 1;
                let code = [0x56, 0x57, 0x5C, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6A, 0x6B, 0x6C, 0x6F]
                    [self.r.below(13)];
                self.code(code);
            }
            13..=17 => {
                self.depth += 1;
                self.value();
                self.value();
                self.depth -= 1;
                let code =
                    [0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x5A, 0x5B, 0x60, 0x61, 0x62, 0x63, 0x8B, 0x8C]
                        [self.r.below(14)];
                // nothing is divided by 0 but seldom
                if code == 0x62 && !self.is_broken() {
                    self.code(0x64);
                    self.push(&[1]);
                    self.code(0x60);
                }
                self.code(code);
            }
            18 => {
                // one of a few on the stack
                let count = 2 + self.r.below(4);
                let all: Vec<i64> = (0..count).map(|_| self.distance()).collect();
                self.push(&all);
                match self.r.below(6) {
                    0 => self.code(0x23),
                    5 => self.code(0x20),
                    1 if count > 2 => self.code(0x8A),
                    2 => self.code(0x24),
                    k => {
                        let n =
                            if self.is_broken() { self.r.signed(9) } else { 1 + self.r.below(count) as i64 };
                        self.push(&[n]);
                        self.code(if k == 3 { 0x25 } else { 0x26 });
                    }
                }
            }
            _ => {
                // a part of a vector, or a place on the axes
                if self.font.axes > 0 && self.r.below(2) == 0 {
                    self.code(0x91);
                    (1..self.font.axes).for_each(|_| self.out.push(0x21));
                } else {
                    let code = 0x0C + self.r.below(2) as u8;
                    self.out.extend([code, 0x21]);
                }
            }
        }
    }

    /// Points for an instruction that is repeated.
    fn repeated(&mut self, code: u8, amount: bool) {
        let count = if self.r.below(2) == 0 { 1 } else { 1 + self.r.below(5) };
        let there = if self.is_broken() { self.r.below(3) } else { count };
        let all = self.points(there);
        if !all.is_empty() {
            self.push(&all);
        }
        if count != 1 || self.r.below(8) == 0 {
            self.push(&[count as i64]);
            self.code(0x17);
        }
        if amount {
            self.value();
        }
        self.code(code);
    }

    /// Some steps, and how long they are.
    fn part(&mut self) -> Vec<u8> {
        let before = std::mem::take(&mut self.out);
        self.depth += 1;
        (0..1 + self.r.below(4)).for_each(|_| self.step());
        self.depth -= 1;
        std::mem::replace(&mut self.out, before)
    }

    fn definitions(&mut self) {
        let (functions, instructions) = (self.font.functions.clone(), self.font.instructions.clone());
        for (number, is_function) in functions
            .into_iter()
            .map(|n| (n, true))
            .chain(instructions.into_iter().map(|n| (i64::from(n), false)))
        {
            self.push(&[number]);
            self.code(if is_function { 0x2C } else { 0x89 });
            // it has no points to name but those that a glyph has as well
            self.can_call = self.r.below(20) == 0;
            let body = self.part();
            self.can_call = true;
            self.out.extend(body);
            self.code(0x2D);
        }
    }

    fn step(&mut self) {
        let is_glyph = matches!(self.kind, Kind::Glyph { .. }) || self.kind == Kind::Font;
        match self.r.below(if is_glyph { 64 } else { 30 }) {
            // vectors
            0..=3 => {
                let code = self.r.below(6) as u8;
                self.code(code);
            }
            4 => {
                let all = self.points(2);
                self.push(&all);
                let code = [0x06, 0x07, 0x08, 0x09, 0x86, 0x87][self.r.below(6)];
                self.code(code);
            }
            5 => {
                let all =
                    [self.r.signed(0x7FFF), if self.r.below(3) == 0 { 0 } else { self.r.signed(0x7FFF) }];
                self.push(&all);
                let code = 0x0A + self.r.below(2) as u8;
                self.code(code);
            }
            6 => self.code(0x0E),
            // reference points and zones
            7 | 8 => {
                let n = self.point();
                self.push(&[n]);
                let code = 0x10 + self.r.below(3) as u8;
                self.code(code);
            }
            9 => {
                let n = if self.is_broken() { 2 } else { i64::from(self.r.below(3) > 0) };
                self.push(&[n]);
                let code = 0x13 + self.r.below(4) as u8;
                self.code(code);
            }
            // rounding
            10 | 11 => {
                let code = [0x18, 0x19, 0x3D, 0x7A, 0x7C, 0x7D, 0x76, 0x77][self.r.below(8)];
                if code == 0x76 || code == 0x77 {
                    let n = self.r.below(256) as i64;
                    self.push(&[n]);
                }
                self.code(code);
            }
            // the rest of the graphics state
            12 => {
                let n = [64, 32, 0, self.r.signed(200)][self.r.below(4)];
                self.push(&[n]);
                let code = [0x1A, 0x1D, 0x1E][self.r.below(3)];
                self.code(code);
            }
            13 => {
                let n = self.r.signed(500);
                self.push(&[n]);
                self.code(0x1F);
            }
            14 => {
                let code = 0x4D + self.r.below(2) as u8;
                self.code(code);
            }
            15 => {
                let is_broken = self.is_broken();
                if self.r.below(2) == 0 {
                    let n = 8 + self.r.below(20) as i64;
                    self.push(&[n]);
                    self.code(0x5E);
                } else {
                    let n = self.r.below(if is_broken { 9 } else { 7 }) as i64;
                    self.push(&[n]);
                    self.code(0x5F);
                }
            }
            16 => {
                let selector = 1 + self.r.below(3) as i64;
                // a font that never fits its glyphs says little
                let selector = if selector == 1 && self.r.below(6) > 0 { 3 } else { selector };
                let value = if self.r.below(3) == 0 { 0 } else { 1 << (selector - 1) };
                let value = if self.is_broken() { self.r.below(6) as i64 } else { value };
                self.push(&[value, selector]);
                self.code(0x8E);
            }
            17 => {
                let n = [0x1FF, 0, 0xFF, self.r.below(0x4000) as i64][self.r.below(4)];
                self.push(&[n]);
                let code = [0x85, 0x8D, 0x7E, 0x7F][self.r.below(4)];
                self.code(code);
            }
            // control values and storage
            18 | 19 => {
                let n = self.entry();
                self.push(&[n]);
                self.value();
                let code = if self.r.below(3) == 0 { 0x70 } else { 0x44 };
                self.code(code);
            }
            20 | 21 => {
                let n = self.place();
                self.push(&[n]);
                self.value();
                self.code(0x42);
            }
            22 => self.exceptions(&[0x73, 0x74, 0x75], false),
            // the order
            23 | 24 if self.depth < 4 => {
                self.value();
                self.code(0x58);
                let yes = self.part();
                self.out.extend(yes);
                if self.r.below(2) == 0 {
                    self.code(0x1B);
                    let no = self.part();
                    self.out.extend(no);
                }
                self.code(0x59);
            }
            25 if self.depth < 4 => {
                // over a part, if it is so
                let own = self.part();
                let over = own.len() as i64 + 1;
                match self.r.below(3) {
                    0 => {
                        self.push(&[over]);
                        self.code(0x1C);
                    }
                    k => {
                        self.push(&[over]);
                        self.value();
                        self.code(if k == 1 { 0x78 } else { 0x79 });
                    }
                }
                self.out.extend(own);
            }
            // functions of the font
            26..=28 if self.can_call && !self.font.functions.is_empty() => {
                let n = self.font.functions[self.r.below(self.font.functions.len())];
                let n = if self.is_broken() { self.r.below(80) as i64 } else { n };
                if self.r.below(2) == 0 {
                    self.push(&[n]);
                    self.code(0x2B);
                } else {
                    let count = if self.is_broken() { self.r.signed(200) } else { self.r.below(4) as i64 };
                    self.push(&[count, n]);
                    self.code(0x2A);
                }
            }
            29 if self.can_call && !self.font.instructions.is_empty() => {
                let code = self.font.instructions[self.r.below(self.font.instructions.len())];
                let code = if self.is_broken() { FREE[self.r.below(FREE.len())] } else { code };
                self.code(code);
            }
            // moves
            30..=33 => {
                let n = self.point();
                self.push(&[n]);
                let code = 0x2E + self.r.below(2) as u8;
                self.code(code);
            }
            34..=37 => {
                let all = [self.point(), self.entry()];
                self.push(&all);
                let code = 0x3E + self.r.below(2) as u8;
                self.code(code);
            }
            38..=42 => {
                let n = self.point();
                self.push(&[n]);
                let code = 0xC0 + self.r.below(32) as u8;
                self.code(code);
            }
            43..=47 => {
                let all = [self.point(), self.entry()];
                self.push(&all);
                let code = 0xE0 + self.r.below(32) as u8;
                self.code(code);
            }
            48 => {
                let n = self.point();
                self.push(&[n]);
                self.value();
                let code = [0x3A, 0x3B, 0x48][self.r.below(3)];
                self.code(code);
            }
            49 | 50 => self.repeated(0x39, false),
            51 => self.repeated(0x3C, false),
            52 => {
                let code = 0x32 + self.r.below(2) as u8;
                self.repeated(code, false);
            }
            53 | 54 => self.repeated(0x38, true),
            55 => {
                let contours = if let Kind::Glyph { contours, .. } = self.kind { contours } else { 1 };
                let n =
                    if self.is_broken() { self.r.signed(9) } else { self.r.below(contours.max(1)) as i64 };
                self.push(&[n]);
                let code = 0x34 + self.r.below(2) as u8;
                self.code(code);
            }
            56 => {
                let n = if self.is_broken() { 2 } else { self.r.below(2) as i64 };
                self.push(&[n]);
                let code = 0x36 + self.r.below(2) as u8;
                self.code(code);
            }
            57 => {
                let all = self.points(5);
                self.push(&all);
                self.code(0x0F);
            }
            58 => {
                let all = self.points(2);
                self.push(&all);
                self.code(0x27);
            }
            59 => {
                let n = self.point();
                self.push(&[n]);
                self.code(0x29);
            }
            60 => {
                let code = 0x30 + self.r.below(2) as u8;
                self.code(code);
            }
            61 => {
                if self.r.below(2) == 0 {
                    self.repeated(0x80, false);
                } else {
                    let mut all = self.points(2);
                    all.sort_unstable();
                    self.push(&all);
                    let code = 0x81 + self.r.below(2) as u8;
                    self.code(code);
                }
            }
            62 => self.exceptions(&[0x5D, 0x71, 0x72], true),
            _ => {
                let code = [0x22, 0x21, 0x92, 0x4F][self.r.below(4)];
                if self.is_broken() || code == 0x22 {
                    self.code(code);
                }
            }
        }
    }

    /// Exceptions for sizes, most of them for sizes that are asked for.
    fn exceptions(&mut self, codes: &[u8], is_of_points: bool) {
        let count = 1 + self.r.below(6);
        let mut all = Vec::new();
        for _ in 0..count {
            all.push(self.r.below(256) as i64);
            all.push(if is_of_points { self.point() } else { self.entry() });
        }
        all.push(if self.is_broken() { self.r.signed(20) } else { count as i64 });
        self.push(&all);
        let code = codes[self.r.below(3)];
        self.code(code);
    }
}

/// Changes some bytes of the programs of a font, of its control values, and of the programs of some glyphs, and nothing of what else a font has.
pub fn mutate(r: &mut Random, data: &mut [u8], glyphs: std::ops::Range<usize>) -> Option<()> {
    let u16_at =
        |data: &[u8], at: usize| data.get(at..at + 2).map(|b| usize::from(u16::from_be_bytes([b[0], b[1]])));
    let u32_at = |data: &[u8], at: usize| Some(u16_at(data, at)? << 16 | u16_at(data, at + 2)?);
    let count = u16_at(data, 4)?;
    let table = |data: &[u8], tag: &[u8]| {
        let at = (0..count).map(|k| 12 + 16 * k).find(|&at| data.get(at..at + 4) == Some(tag))?;
        Some((u32_at(data, at + 8)?, u32_at(data, at + 12)?))
    };
    let mut places: Vec<(usize, usize)> = Vec::new();
    places.extend([b"fpgm", b"prep", b"cvt "].iter().filter_map(|tag| table(data, *tag)));
    let (head, loca, glyf) = (table(data, b"head")?.0, table(data, b"loca")?.0, table(data, b"glyf")?.0);
    let is_long = u16_at(data, head + 50)? != 0;
    let place = |data: &[u8], k: usize| {
        if is_long { u32_at(data, loca + 4 * k) } else { Some(2 * u16_at(data, loca + 2 * k)?) }
    };
    for k in glyphs {
        let (start, end) = (glyf + place(data, k)?, glyf + place(data, k + 1)?);
        if start == end {
            continue;
        }
        let contours = u16_at(data, start)?;
        let mut at = start + 10 + 2 * contours;
        if contours >= 0x8000 {
            at = start + 10;
            let flags = loop {
                let flags = u16_at(data, at)?;
                at += 4 + if flags & 1 != 0 { 4 } else { 2 };
                at += if flags & 0x08 != 0 {
                    2
                } else if flags & 0x40 != 0 {
                    4
                } else if flags & 0x80 != 0 {
                    8
                } else {
                    0
                };
                if flags & 0x20 == 0 {
                    break flags;
                }
            };
            if flags & 0x100 == 0 {
                continue;
            }
        }
        places.push((at + 2, u16_at(data, at)?));
    }
    places.retain(|(at, length)| *length > 0 && at + length <= data.len());
    if places.is_empty() {
        return None;
    }
    for _ in 0..1 + r.below(6) {
        let (start, length) = places[r.below(places.len())];
        let at = start + r.below(length);
        data[at] = match r.below(4) {
            0 => r.below(256) as u8,
            1 => data[at].wrapping_add([1, 255][r.below(2)]),
            2 => data[start + r.below(length)],
            _ => data[at] ^ (1 << r.below(8)),
        };
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn some() -> Programs {
        Programs {
            values: 20,
            storage: 10,
            twilight: 6,
            functions: vec![0, 1, 7],
            instructions: vec![0x28],
            axes: 1,
            seldom: 50,
        }
    }

    /// spec 064 FR4: a program is the same for a seed, and a font program defines what the font says that it has.
    #[test]
    fn programs_of_seeds() {
        let make = |seed: u64, kind: Kind| program(&mut Random::new(seed), &some(), kind);
        let glyph = Kind::Glyph { points: 10, contours: 2 };
        assert_eq!(make(3, glyph), make(3, glyph));
        assert_ne!(make(3, glyph), make(4, glyph));
        let all = make(5, Kind::Font);
        assert!(all.iter().filter(|b| **b == 0x2D).count() >= 4);
    }

    /// spec 064 FR4: among some hundred programs there is every instruction but those that do nothing for a glyph.
    #[test]
    fn every_instruction_is_there() {
        let mut seen = [false; 256];
        for seed in 0..3000 {
            let all = program(&mut Random::new(seed), &some(), Kind::Glyph { points: 10, contours: 2 });
            let mut at = 0;
            while at < all.len() {
                let code = all[at];
                seen[usize::from(code)] = true;
                at += 1 + match code {
                    0x40 => 1 + usize::from(all[at + 1]),
                    0x41 => 1 + 2 * usize::from(all[at + 1]),
                    0xB0..=0xB7 => usize::from(code - 0xAF),
                    0xB8..=0xBF => 2 * usize::from(code - 0xB7),
                    _ => 0,
                };
            }
        }
        let none: Vec<String> = (0..256)
            .filter(|&k| !seen[k] && !FREE.contains(&(k as u8)))
            .map(|k| format!("{k:02X}"))
            .collect();
        // the two that define, the end of a definition, two that no page has, and codes without an instruction
        let codes = |from: u32, to: u32| (from..to).map(|k| format!("{k:02X}"));
        let mut expected: Vec<String> = ["2C", "2D", "6D", "6E", "89"].map(String::from).to_vec();
        expected.extend(codes(0x94, 0x9A).chain(codes(0x9B, 0xA0)).chain(codes(0xA1, 0xAF)));
        assert_eq!(none, expected);
    }
}
