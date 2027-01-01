//! Fonts that nobody made, with charstrings (spec 064 FR2, FR3): `CFF ` and `CFF2`, for one list of subroutines or for several (`FDArray`), with every operator of the Type 2 format that draws or counts, every way to
//! write a number, both kinds of subroutines, hints and masks, and in `CFF2` numbers that vary. A font is the same for a seed.
//!
//! `random` isn't here, as nobody says what it gives, and no charstring is broken.

use crate::engines::{Random, sfnt, u16s, u32s};
use crate::made::{avar, axes_of, hvar, longs, peak, words};

/// How many glyphs a font has: some have the numbers of the standard encoding's first characters, which `endchar` can put together.
const GLYPHS: usize = 18;

/// The operators by their numbers, those behind an escape with 0x0C00.
const HSTEM: u16 = 1;
const VSTEM: u16 = 3;
const VMOVETO: u16 = 4;
const RLINETO: u16 = 5;
const HLINETO: u16 = 6;
const VLINETO: u16 = 7;
const RRCURVETO: u16 = 8;
const CALLSUBR: u16 = 10;
const RETURN: u16 = 11;
const ENDCHAR: u16 = 14;
const VSINDEX: u16 = 15;
const BLEND: u16 = 16;
const HSTEMHM: u16 = 18;
const HINTMASK: u16 = 19;
const CNTRMASK: u16 = 20;
const RMOVETO: u16 = 21;
const HMOVETO: u16 = 22;
const VSTEMHM: u16 = 23;
const RCURVELINE: u16 = 24;
const RLINECURVE: u16 = 25;
const VVCURVETO: u16 = 26;
const HHCURVETO: u16 = 27;
const CALLGSUBR: u16 = 29;
const VHCURVETO: u16 = 30;
const HVCURVETO: u16 = 31;
const AND: u16 = 0x0C03;
const OR: u16 = 0x0C04;
const NOT: u16 = 0x0C05;
const ABS: u16 = 0x0C09;
const ADD: u16 = 0x0C0A;
const SUB: u16 = 0x0C0B;
const DIV: u16 = 0x0C0C;
const NEG: u16 = 0x0C0E;
const EQ: u16 = 0x0C0F;
const DROP: u16 = 0x0C12;
const PUT: u16 = 0x0C14;
const GET: u16 = 0x0C15;
const IFELSE: u16 = 0x0C16;
const MUL: u16 = 0x0C18;
const SQRT: u16 = 0x0C1A;
const DUP: u16 = 0x0C1B;
const EXCH: u16 = 0x0C1C;
const INDEX: u16 = 0x0C1D;
const ROLL: u16 = 0x0C1E;
const HFLEX: u16 = 0x0C22;
const FLEX: u16 = 0x0C23;
const HFLEX1: u16 = 0x0C24;
const FLEX1: u16 = 0x0C25;

/// What a subroutine does: it draws, it leaves so many numbers, or it draws and ends the glyph.
#[derive(Clone, Copy, PartialEq)]
enum Does {
    Draw,
    Leave(usize),
    End,
}

/// Subroutines, each with what it does and how deep its calls go.
#[derive(Clone, Default)]
struct Subroutines {
    codes: Vec<Vec<u8>>,
    does: Vec<(Does, usize)>,
}

/// An INDEX, whose count has 32 bits in `CFF2`.
fn index(items: &[Vec<u8>], is_cff2: bool) -> Vec<u8> {
    let mut out = Vec::new();
    if is_cff2 {
        u32s(&mut out, &[items.len() as i64])
    } else {
        u16s(&mut out, &[items.len() as i64])
    }
    if items.is_empty() {
        return out;
    }
    let most = 1 + items.iter().map(Vec::len).sum::<usize>();
    let size = (1..4).find(|size| most < 1 << (8 * size)).unwrap_or(4);
    out.push(size as u8);
    let mut at = 1;
    for length in std::iter::once(0).chain(items.iter().map(Vec::len)) {
        at += length;
        out.extend(&(at as u32).to_be_bytes()[4 - size..]);
    }
    items.iter().for_each(|item| out.extend(item));
    out
}

/// A number of a DICT with 32 bits, so that it is as long whatever it is.
fn long(n: usize) -> Vec<u8> {
    [&[29u8][..], &(n as u32).to_be_bytes()].concat()
}

/// A decimal number of a DICT, `digits` times a power of ten, in one of the ways to write it. It has no zeros at its end: FreeType and skrifa are more precise with them, which the value does not tell.
fn decimal(r: &mut Random, mut digits: i64, mut power: i32) -> Vec<u8> {
    while digits != 0 && digits % 10 == 0 {
        (digits, power) = (digits / 10, power + 1);
    }
    let size = digits.unsigned_abs().to_string();
    let mut text = if digits < 0 { "-".to_string() } else { String::new() };
    let behind = -power;
    if digits == 0 || behind <= 0 || r.below(4) == 0 {
        // a power of ten behind it, if it is not 1
        text += &size;
        if digits != 0 && power != 0 {
            text += &format!("{}{}", if power < 0 { 'c' } else { 'b' }, power.abs());
        }
    } else if size.len() as i32 > behind {
        let (whole, rest) = size.split_at(size.len() - behind as usize);
        text += &format!("{whole}a{rest}");
    } else {
        text += if r.below(2) == 0 { "a" } else { "0a" };
        text += &"0".repeat(behind as usize - size.len());
        text += &size;
    }
    let mut nibbles: Vec<u8> = text
        .chars()
        .map(|c| match c {
            '-' => 14,
            'a'..='c' => c as u8 - b'a' + 10,
            _ => c as u8 - b'0',
        })
        .collect();
    nibbles.push(15);
    if nibbles.len() % 2 == 1 {
        nibbles.push(15);
    }
    std::iter::once(30).chain(nibbles.chunks(2).map(|pair| pair[0] << 4 | pair[1])).collect()
}

/// A FontMatrix with its operator. It scales, mostly as 1,000 units to an em do, or leaves that to another one; and that of `CFF ` can do all else, too.
fn matrix(r: &mut Random, is_cff2: bool, scales: bool) -> Vec<u8> {
    if !scales && r.below(2) == 0 {
        return [vec![140, 139, 139, 140, 139, 139], vec![12, 7]].concat();
    }
    let digits = if scales { [3, 4, 5, 6, 8, 9][r.below(6)] } else { [0, 1, 2, 3][r.below(4)] };
    let one = 10i64.pow(if scales { digits - 3 } else { digits });
    let most = if scales { 3250 } else { 1000 };
    let size = one * [1000, 1000, 500, most, 488, 250 + r.below(most - 250)][r.below(6)] as i64 / 1000;
    let size = size.max(1);
    // never so much that it makes nearly a line of everything, which both engines refuse
    let part = |r: &mut Random| size * r.signed(500) / 1000;
    let mut numbers = [size, 0, 0, size, 0, 0];
    if !is_cff2 {
        if r.below(2) == 0 {
            numbers[2] = part(r);
        }
        if r.below(4) == 0 {
            numbers[1] = part(r);
        }
        if r.below(4) == 0 {
            numbers[0] = (size * (500 + r.below(1500) as i64) / 1000).max(1);
        }
        if r.below(8) == 0 {
            numbers[3] = -size;
        }
    }
    let mut out: Vec<u8> = numbers.iter().flat_map(|&n| decimal(r, n, -(digits as i32))).collect::<Vec<u8>>();
    if !is_cff2 && r.below(4) == 0 {
        // so many hundredths of an em to one side and up
        out = numbers[..4].iter().flat_map(|&n| decimal(r, n, -(digits as i32))).collect();
        for _ in 0..2 {
            let by = r.signed(40);
            out.extend(decimal(r, by, -2));
        }
    }
    out.extend([12, 7]);
    out
}

/// A whole number of a DICT or of a charstring, which write the small ones alike.
fn short(r: &mut Random, n: i64, out: &mut Vec<u8>) {
    match n {
        -107..=107 if r.below(8) > 0 => out.push((n + 139) as u8),
        108..=1131 if r.below(8) > 0 => {
            out.extend([(247 + ((n - 108) >> 8)) as u8, (n - 108) as u8]);
        }
        -1131..=-108 if r.below(8) > 0 => {
            out.extend([(251 + ((-n - 108) >> 8)) as u8, (-n - 108) as u8]);
        }
        _ => {
            out.push(28);
            u16s(out, &[n]);
        }
    }
}

struct Maker<'a> {
    r: &'a mut Random,
    is_cff2: bool,
    /// Whether there are operators that count, which `CFF2` has not.
    counts: bool,
    /// How many regions each part of the variation store has, and which part counts.
    regions: &'a [usize],
    part: usize,
    global: &'a Subroutines,
    local: &'a Subroutines,
    out: Vec<u8>,
    depth: usize,
}

impl Maker<'_> {
    fn op(&mut self, op: u16) {
        if op >= 0x0C00 {
            self.out.push(0x0C);
        }
        self.out.push(op as u8);
    }

    /// A number with 16 bits behind the point.
    fn number(&mut self, n: i64) {
        if n & 0xFFFF == 0 && self.r.below(20) > 0 {
            short(self.r, n >> 16, &mut self.out);
        } else {
            self.out.push(255);
            u32s(&mut self.out, &[n]);
        }
    }

    /// A number that says how many or which one, and has to be written as a whole one.
    fn whole(&mut self, n: i64) {
        short(self.r, n, &mut self.out);
    }

    /// Some distance, and seldom one with a fraction or one that is far.
    fn some(&mut self) -> i64 {
        match self.r.below(12) {
            0 => self.r.signed(200 << 16),
            1 => self.r.signed(2000) << 16,
            2 => 0,
            _ => self.r.signed(200) << 16,
        }
    }

    /// One number on the stack, by way of an operator or two.
    fn value(&mut self) {
        let (a, b) = (self.some(), self.some());
        if !self.counts || self.r.below(4) > 0 {
            return self.number(a);
        }
        match self.r.below(17) {
            0 => self.with(&[a, b], &[ADD]),
            1 => self.with(&[a, b], &[SUB]),
            2 => {
                let b = [1, 2, 3, 7, -4, 100][self.r.below(6)] << 16;
                self.with(&[a, b], &[DIV]);
            }
            3 => {
                let b = [0, 1 << 16, 3 << 16, 0x8000, -0x4000, 0x5555][self.r.below(6)];
                self.with(&[a, b], &[MUL]);
            }
            4 => self.with(&[a], &[NEG]),
            5 => self.with(&[a], &[ABS]),
            6 => self.with(&[a.abs()], &[SQRT]),
            7 => self.with(&[a, b], &[EXCH, DROP]),
            8 => self.with(&[a], &[DUP, DROP]),
            9 => {
                let k = self.r.below(2) as i64;
                self.with(&[a, b], &[]);
                self.whole(k);
                self.with(&[], &[INDEX, EXCH, DROP, EXCH, DROP]);
            }
            10 => {
                let c = self.some();
                let by = self.r.signed(4);
                self.with(&[a, b, c], &[]);
                self.whole(3);
                self.whole(by);
                self.with(&[], &[ROLL, DROP, DROP]);
            }
            11 => {
                let k = self.r.below(32) as i64;
                self.number(a);
                self.whole(k);
                self.op(PUT);
                self.whole(k);
                self.op(GET);
            }
            12 => {
                let (x, y) = (self.some(), if self.r.below(3) == 0 { a } else { b });
                self.with(&[a, b, x, y], &[IFELSE]);
            }
            13 => {
                let b = if self.r.below(2) == 0 { a } else { b };
                self.with(&[a, b], &[EQ]);
            }
            14 => self.with(&[a, b], &[AND]),
            15 => self.with(&[a, b], &[OR]),
            _ => self.with(&[a], &[NOT]),
        }
    }

    fn with(&mut self, numbers: &[i64], ops: &[u16]) {
        numbers.iter().for_each(|&n| self.number(n));
        ops.iter().for_each(|&op| self.op(op));
    }

    /// So many numbers on the stack: one after the other, some of them by a subroutine, or in `CFF2` with what they vary by.
    fn values(&mut self, count: usize) {
        let mut left = count;
        while left > 0 {
            let regions = self.regions.get(self.part).copied().unwrap_or(0);
            if regions > 0 && self.r.below(3) == 0 {
                let n = 1 + self.r.below(left.min(4));
                (0..n).for_each(|_| {
                    let base = self.some();
                    self.number(base);
                });
                (0..n * regions).for_each(|_| {
                    let delta = self.some() / 4;
                    // most of them are whole
                    let mask = if self.r.below(4) == 0 { !0 } else { !0xFFFF };
                    self.number(delta & mask);
                });
                self.whole(n as i64);
                self.op(BLEND);
                left -= n;
            } else if self.r.below(10) == 0
                && let Some(n) = self.call(|does| matches!(does, Does::Leave(n) if n <= left))
            {
                let Does::Leave(n) = n else { unreachable!("it was asked for") };
                left -= n;
            } else {
                self.value();
                left -= 1;
            }
        }
    }

    /// A call of a subroutine that does what is asked for, if there is one.
    fn call(&mut self, isit: impl Fn(Does) -> bool) -> Option<Does> {
        // their numbers vary by the first part of the variation store
        if self.regions.get(self.part) != self.regions.first() {
            return None;
        }
        let is_global = self.r.below(2) == 0;
        let all = if is_global { self.global } else { self.local };
        let of: Vec<usize> =
            (0..all.does.len()).filter(|&k| isit(all.does[k].0) && all.does[k].1 < 9).collect();
        if of.is_empty() {
            return None;
        }
        let k = of[self.r.below(of.len())];
        let (does, depth) = all.does[k];
        let bias = match all.codes.len() {
            0..1240 => 107,
            1240..33900 => 1131,
            _ => 32768,
        };
        self.whole(k as i64 - bias);
        self.op(if is_global { CALLGSUBR } else { CALLSUBR });
        self.depth = self.depth.max(depth + 1);
        Some(does)
    }

    /// Where the pen goes without a line, with `more` numbers before that.
    fn jump(&mut self, more: usize) {
        let (op, n) = [(RMOVETO, 2), (HMOVETO, 1), (VMOVETO, 1)][self.r.below(3)];
        self.values(more + n);
        self.op(op);
    }

    /// Lines and curves, or a subroutine with some.
    fn draw(&mut self) {
        let few = 1 + self.r.below(3);
        let (op, n) = match self.r.below(20) {
            0 | 1 => (RLINETO, 2 * (1 + self.r.below(6))),
            2 => (HLINETO, 1 + self.r.below(7)),
            3 => (VLINETO, 1 + self.r.below(7)),
            4 | 5 => (RRCURVETO, 6 * few),
            6 => (HHCURVETO, 4 * few + self.r.below(2)),
            7 => (VVCURVETO, 4 * few + self.r.below(2)),
            8 => (HVCURVETO, 4 * few + self.r.below(2)),
            9 => (VHCURVETO, 4 * few + self.r.below(2)),
            10 => (RCURVELINE, 6 * few + 2),
            11 => (RLINECURVE, 2 * few + 6),
            12 => (HFLEX, 7),
            13 => (FLEX, 13),
            14 => (HFLEX1, 9),
            15 => (FLEX1, 11),
            16..=18 => {
                if self.call(|does| does == Does::Draw).is_some() {
                    return;
                }
                (RLINETO, 2)
            }
            _ => return self.jump(0),
        };
        self.values(n);
        self.op(op);
    }

    /// Stems, and how many there are. `more` is 1 when the width of the glyph comes first.
    fn stems(&mut self, more: usize) -> usize {
        let mut all = 0;
        let has_masks = self.r.below(2) == 0;
        let (h, v) = (1 + self.r.below(4), 1 + self.r.below(4));
        self.values(more + 2 * h);
        self.op(if has_masks { HSTEMHM } else { HSTEM });
        all += h;
        self.values(2 * v);
        all += v;
        if !has_masks {
            self.op(VSTEM);
            return 0;
        }
        // in front of a mask the operator can be left out
        if self.r.below(2) == 0 {
            self.op(VSTEMHM);
        }
        let op = if self.r.below(4) == 0 { CNTRMASK } else { HINTMASK };
        self.mask(op, all);
        all
    }

    fn mask(&mut self, op: u16, stems: usize) {
        self.op(op);
        let bits: Vec<u8> = (0..stems.div_ceil(8)).map(|_| self.r.below(256) as u8).collect();
        self.out.extend(bits);
    }

    fn glyph(&mut self, can_join: bool) {
        // the other part of the variation store has to be chosen before any number varies
        if self.regions.len() > 1 && self.r.below(2) == 0 {
            self.part = self.r.below(self.regions.len());
            self.whole(self.part as i64);
            self.op(VSINDEX);
        }
        let mut width = usize::from(!self.is_cff2 && self.r.below(2) == 0);
        if can_join && self.r.below(12) == 0 {
            // one of the first glyphs with another one over it, by their characters in the standard encoding
            self.values(width);
            for _ in 0..2 {
                let d = self.r.signed(300);
                self.whole(d);
            }
            for _ in 0..2 {
                let character = 32 + self.r.below(8) as i64;
                self.whole(character);
            }
            return self.op(ENDCHAR);
        }
        let mut stems = 0;
        if self.r.below(3) == 0 {
            stems = self.stems(width);
            width = 0;
        }
        let parts = self.r.below(4);
        for k in 0..parts {
            self.jump(if k == 0 { width } else { 0 });
            width = 0;
            for _ in 0..1 + self.r.below(5) {
                self.draw();
                if stems > 0 && self.r.below(6) == 0 {
                    self.mask(HINTMASK, stems);
                }
            }
        }
        if self.is_cff2
            || parts > 0
                && width == 0
                && self.r.below(6) == 0
                && self.call(|does| does == Does::End).is_some()
        {
            return;
        }
        self.values(width);
        self.op(ENDCHAR);
    }
}

/// Subroutines. One can call those before it, and the local ones of a font all global ones.
fn subroutines(
    r: &mut Random,
    [is_cff2, counts]: [bool; 2],
    regions: &[usize],
    global: Option<&Subroutines>,
) -> Subroutines {
    let mut all = Subroutines::default();
    let none = Subroutines::default();
    // seldom so many that their numbers begin elsewhere
    let many = if r.below(40) == 0 { 1240 + r.below(100) } else { 0 };
    for k in 0..r.below(8) {
        let does = match r.below(6) {
            0..=2 => Does::Draw,
            3 | 4 => Does::Leave(1 + r.below(4)),
            _ if is_cff2 => Does::Draw,
            _ => Does::End,
        };
        let (global, local) = if let Some(global) = global { (global, &all) } else { (&all, &none) };
        let mut maker =
            Maker { r, is_cff2, counts, regions, part: 0, global, local, out: Vec::new(), depth: 0 };
        match does {
            Does::Draw => (0..1 + maker.r.below(3)).for_each(|_| maker.draw()),
            Does::Leave(n) => maker.values(n),
            Does::End => {
                maker.draw();
                maker.op(ENDCHAR);
            }
        }
        if !is_cff2 && does != Does::End {
            maker.op(RETURN);
        }
        let (code, depth) = (maker.out, maker.depth);
        // the numbers between are of subroutines that nobody calls
        if k == 0 {
            all.codes.extend((0..many).map(|_| vec![RETURN as u8]));
            all.does.extend((0..many).map(|_| (Does::Leave(0), 9)));
        }
        all.codes.push(code);
        all.does.push((does, depth));
    }
    all
}

/// The variation store of `CFF2`: regions, and parts that name some of them each. With it how many each part names.
fn store(r: &mut Random, axes: usize) -> (Vec<u8>, Vec<usize>) {
    if axes == 0 {
        return (Vec::new(), Vec::new());
    }
    let regions = 1 + r.below(4);
    let mut list = words(&[axes as i64, regions as i64]);
    for _ in 0..regions {
        for p in peak(r, axes) {
            u16s(&mut list, &[p.min(0), p, p.max(0)]);
        }
    }
    let parts: Vec<Vec<i64>> = (0..1 + r.below(3))
        .map(|_| {
            let n = 1 + r.below(regions);
            (0..n).map(|k| ((k + r.below(regions)) % regions) as i64).collect()
        })
        .collect();
    let mut own = [words(&[1]), longs(&[8 + 4 * parts.len() as i64]), words(&[parts.len() as i64])].concat();
    let mut at = 8 + 4 * parts.len() + list.len();
    for part in &parts {
        u32s(&mut own, &[at as i64]);
        at += 6 + 2 * part.len();
    }
    own.extend(list);
    for part in &parts {
        u16s(&mut own, &[0, 0, part.len() as i64]);
        u16s(&mut own, part);
    }
    ([words(&[own.len() as i64]), own].concat(), parts.iter().map(Vec::len).collect())
}

/// A DICT with offsets, each written with 32 bits behind its operator's numbers.
fn dict(entries: &[(&[usize], u16)]) -> Vec<u8> {
    let mut out = Vec::new();
    for (numbers, op) in entries {
        numbers.iter().for_each(|&n| out.extend(long(n)));
        if *op >= 0x0C00 {
            out.push(0x0C);
        }
        out.push(*op as u8);
    }
    out
}

/// A table `CFF ` or `CFF2`.
fn table(r: &mut Random, [is_cff2, counts, has_matrices]: [bool; 3], axes: usize) -> (Vec<u8>, bool) {
    let (store, regions) = if is_cff2 { store(r, axes) } else { Default::default() };
    // in `CFF2` the glyphs are always in groups with a Private DICT each, and in `CFF ` only with CIDs
    let has_groups = is_cff2 || r.below(3) == 0;
    let groups = if has_groups { 1 + r.below(3) } else { 1 };
    let global = subroutines(r, [is_cff2, counts], &regions, None);
    let local: Vec<Subroutines> =
        (0..groups).map(|_| subroutines(r, [is_cff2, counts], &regions, Some(&global))).collect();
    let group_of: Vec<usize> = (0..GLYPHS).map(|_| r.below(groups)).collect();
    let glyphs: Vec<Vec<u8>> = (0..GLYPHS)
        .map(|k| {
            let local = &local[group_of[k]];
            let mut maker = Maker {
                r,
                is_cff2,
                counts,
                regions: &regions,
                part: 0,
                global: &global,
                local,
                out: Vec::new(),
                depth: 0,
            };
            // the glyphs of the characters that `endchar` names are not made of others themselves
            if k > 0 {
                maker.glyph(!has_groups && k > 8)
            } else if !is_cff2 {
                maker.op(ENDCHAR)
            }
            maker.out
        })
        .collect();
    let (global, glyphs) = (index(&global.codes, is_cff2), index(&glyphs, is_cff2));
    // one for all glyphs, some for those of a Font DICT, or both
    let (of_all, of_some) =
        if has_matrices { [(true, false), (false, true), (true, true)][r.below(3)] } else { (false, false) };
    let of_some = of_some && has_groups;
    // where there are two, one of them scales
    let scales = !(of_all && of_some) || r.below(2) == 0;
    let first = if of_all { matrix(r, is_cff2, scales) } else { Vec::new() };
    let matrices: Vec<Vec<u8>> = (0..groups)
        .map(|_| {
            let has_own = of_some && (!scales || r.below(4) > 0);
            if has_own { matrix(r, is_cff2, !(of_all && scales)) } else { Vec::new() }
        })
        .collect();
    let select = if groups == 1 && is_cff2 {
        Vec::new()
    } else if is_cff2 && r.below(8) == 0 {
        let first: Vec<usize> = (0..GLYPHS).filter(|&k| k == 0 || group_of[k] != group_of[k - 1]).collect();
        let mut out = vec![4];
        u32s(&mut out, &[first.len() as i64]);
        for k in first {
            u32s(&mut out, &[k as i64]);
            u16s(&mut out, &[group_of[k] as i64]);
        }
        u32s(&mut out, &[GLYPHS as i64]);
        out
    } else if r.below(2) == 0 {
        [vec![0], group_of.iter().map(|&k| k as u8).collect()].concat()
    } else {
        let first: Vec<usize> = (0..GLYPHS).filter(|&k| k == 0 || group_of[k] != group_of[k - 1]).collect();
        let mut out = vec![3];
        u16s(&mut out, &[first.len() as i64]);
        for k in first {
            u16s(&mut out, &[k as i64]);
            out.push(group_of[k] as u8);
        }
        u16s(&mut out, &[GLYPHS as i64]);
        out
    };
    // each Private DICT with its subroutines behind it, if it has any
    let privates: Vec<(usize, Vec<u8>)> = local
        .iter()
        .map(|own| {
            let mut all = Vec::new();
            if !is_cff2 {
                for op in [20, 21] {
                    let width = r.signed(600);
                    short(r, width, &mut all);
                    all.push(op);
                }
            }
            if own.codes.is_empty() {
                return (all.len(), all);
            }
            let size = all.len() + 6;
            all.extend(long(size));
            all.push(19);
            all.extend(index(&own.codes, is_cff2));
            (size, all)
        })
        .collect();
    // the offsets are as long whatever they are, so the second time everything is where the first time said
    let (mut at, mut out) = ([0; 6], Vec::new());
    for _ in 0..2 {
        let [charstrings, charset, fdselect, fdarray, private, variations] = at;
        let mut entries: Vec<(&[usize], u16)> = Vec::new();
        let (size_and_place, one) =
            ([privates[0].0, private], [[charstrings], [charset], [fdselect], [fdarray], [variations]]);
        if !is_cff2 && has_groups {
            entries.extend([(&[391, 392, 0][..], 0x0C1E), (&[GLYPHS][..], 0x0C22), (&one[1][..], 15)]);
        }
        entries.push((&one[0], 17));
        if has_groups {
            entries.push((&one[3], 0x0C24));
            if !select.is_empty() {
                entries.push((&one[2], 0x0C25));
            }
        } else {
            entries.push((&size_and_place, 18));
        }
        if !store.is_empty() {
            entries.push((&one[4], 24));
        }
        let top = [dict(&entries), first.clone()].concat();
        out = if is_cff2 {
            [vec![2, 0, 5], words(&[top.len() as i64]), top, global.clone()].concat()
        } else {
            let strings: Vec<Vec<u8>> = vec![b"Adobe".to_vec(), b"Identity".to_vec()];
            let parts = [index(&[b"Made".to_vec()], false), index(&[top], false), index(&strings, false)];
            [vec![1, 0, 4, 4], parts.concat(), global.clone()].concat()
        };
        at[0] = out.len();
        out.extend(&glyphs);
        at[1] = out.len();
        if !is_cff2 && has_groups {
            out.push(2);
            u16s(&mut out, &[1, GLYPHS as i64 - 2]);
        }
        at[2] = out.len();
        out.extend(&select);
        at[5] = out.len();
        out.extend(&store);
        let fonts = |from: usize| {
            let mut from = from;
            let all: Vec<Vec<u8>> = privates
                .iter()
                .zip(&matrices)
                .map(|((size, data), matrix)| {
                    let own = [matrix.clone(), dict(&[(&[*size, from], 18)])].concat();
                    from += data.len();
                    own
                })
                .collect();
            index(&all, is_cff2)
        };
        at[3] = out.len();
        if has_groups {
            let size = fonts(0).len();
            out.extend(fonts(out.len() + size));
        }
        at[4] = out.len();
        privates.iter().for_each(|(_, data)| out.extend(data));
    }
    (out, select.first() == Some(&4))
}

/// A font, and what of it an engine does not know.
#[derive(Clone, Debug, Default)]
pub struct Made {
    pub data: Vec<u8>,
    /// Whether it has a FontMatrix.
    pub has_matrices: bool,
    /// HarfBuzz: whether its charstrings count, and whether a FontMatrix can do more than scale, as in `CFF `.
    pub counts: bool,
    pub can_turn: bool,
    /// FreeType: whether ranges of 32 bits say which Font DICT a glyph has.
    pub has_long_ranges: bool,
}

pub fn font(seed: u64) -> Made {
    let r = &mut Random::new(seed);
    let is_cff2 = r.below(2) == 0;
    let axes = if is_cff2 { r.below(4) } else { 0 };
    let counts = !is_cff2 && r.below(2) == 0;
    let has_matrices = r.below(3) == 0;
    let (own, has_long_ranges) = table(r, [is_cff2, counts, has_matrices], axes);
    let mut hmtx = Vec::new();
    for _ in 0..GLYPHS {
        u16s(&mut hmtx, &[r.below(1500) as i64, r.signed(50)]);
    }
    let units = [1000, 1000, 2048, 500 + r.below(3000) as i64][r.below(4)];
    let mut head = words(&[1, 0, 0, 0, 0, 0, 0x5F0F, 0x3CF5, 0, units]);
    u16s(&mut head, &[0, 0, 0, 0, 0, 0, 0, 0, -4000, -4000, 4000, 4000, 0, 8, 2, 1, 0]);
    let hhea = words(&[1, 0, 800, -200, 0, 1500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, GLYPHS as i64]);
    let mut tables = vec![
        (if is_cff2 { "CFF2" } else { "CFF " }, own),
        ("head", head),
        ("hhea", hhea),
        ("hmtx", hmtx),
        ("maxp", words(&[0, 0x5000, GLYPHS as i64])),
    ];
    if axes > 0 {
        tables.push(("fvar", axes_of(r, axes)));
        if r.below(2) == 0 {
            tables.push(("HVAR", hvar(r, axes, GLYPHS)));
        }
        if r.below(2) == 0 {
            tables.push(("avar", avar(r, axes)));
        }
    }
    let mut out = sfnt(&mut tables);
    out[..4].copy_from_slice(b"OTTO");
    Made { data: out, counts, has_matrices, can_turn: has_matrices && !is_cff2, has_long_ranges }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR2: a font with charstrings is the same for a seed.
    #[test]
    fn charstrings_of_seeds() {
        assert_eq!(font(7).data, font(7).data);
        assert_ne!(font(7).data, font(8).data);
    }

    /// The operators of a charstring, which are behind masks that are as long as there are stems: so it counts the numbers that are left.
    fn operators(code: &[u8], regions: &[usize], global: &Subroutines, local: &Subroutines) -> Vec<u16> {
        let (mut at, mut left, mut stems, mut last, mut part) = (0, 0usize, 0, 0i64, 0);
        let mut all = Vec::new();
        while at < code.len() {
            let b = i64::from(code[at]);
            let next = |k: usize| i64::from(code[at + k]);
            let number = match b {
                32..=246 => Some((b - 139, 1)),
                247..=250 => Some(((b - 247) * 256 + next(1) + 108, 2)),
                251..=254 => Some((-(b - 251) * 256 - next(1) - 108, 2)),
                28 => Some((i64::from(i16::from_be_bytes([code[at + 1], code[at + 2]])), 3)),
                255 => Some((0, 5)),
                _ => None,
            };
            if let Some((value, size)) = number {
                (at, left, last) = (at + size, left + 1, value);
                continue;
            }
            let op = if b == 12 { 0x0C00 | next(1) as u16 } else { b as u16 };
            at += if b == 12 { 2 } else { 1 };
            all.push(op);
            if op == VSINDEX {
                part = last as usize;
            }
            if [HSTEM, VSTEM, HSTEMHM, VSTEMHM, HINTMASK, CNTRMASK].contains(&op) {
                stems += left / 2;
            }
            if [HINTMASK, CNTRMASK].contains(&op) {
                at += stems.div_ceil(8);
            }
            left = match op {
                ADD | SUB | DIV | MUL | AND | OR | EQ | DROP => left - 1,
                NEG | ABS | SQRT | NOT | GET | EXCH | INDEX => left,
                PUT | ROLL => left - 2,
                IFELSE => left - 3,
                DUP => left + 1,
                BLEND => left - 1 - last as usize * regions[part],
                CALLSUBR | CALLGSUBR => {
                    let of = if op == CALLSUBR { local } else { global };
                    match of.does[(last + 107) as usize].0 {
                        Does::Leave(n) => left - 1 + n,
                        _ => 0,
                    }
                }
                _ => 0,
            };
        }
        all
    }

    /// spec 064 FR2: among some hundred glyphs there is every operator that `Maker` can write, and the glyphs of `CFF2` have only those that it knows.
    #[test]
    fn every_operator_is_there() {
        let mut of = [std::collections::BTreeSet::new(), std::collections::BTreeSet::new()];
        for seed in 0..600 {
            let r = &mut Random::new(seed);
            let is_cff2 = seed % 2 == 1;
            let regions: &[usize] = if is_cff2 { &[2, 1] } else { &[] };
            let global = subroutines(r, [is_cff2, !is_cff2], regions, None);
            let local = subroutines(r, [is_cff2, !is_cff2], regions, Some(&global));
            if global.codes.len().max(local.codes.len()) >= 1240 {
                continue;
            }
            let mut maker = Maker {
                r,
                is_cff2,
                counts: !is_cff2,
                regions,
                part: 0,
                global: &global,
                local: &local,
                out: Vec::new(),
                depth: 0,
            };
            maker.glyph(!is_cff2);
            of[usize::from(is_cff2)].extend(operators(&maker.out, regions, &global, &local));
            for code in &global.codes {
                of[usize::from(is_cff2)].extend(operators(code, regions, &global, &Subroutines::default()));
            }
        }
        let path = [
            HSTEM, VSTEM, VMOVETO, RLINETO, HLINETO, VLINETO, RRCURVETO, CALLSUBR, HSTEMHM, HINTMASK,
            CNTRMASK, RMOVETO, HMOVETO, VSTEMHM, RCURVELINE, RLINECURVE, VVCURVETO, HHCURVETO, CALLGSUBR,
            VHCURVETO, HVCURVETO, HFLEX, FLEX, HFLEX1, FLEX1,
        ];
        let counting = [
            RETURN, ENDCHAR, AND, OR, NOT, ABS, ADD, SUB, DIV, NEG, EQ, DROP, PUT, GET, IFELSE, MUL, SQRT,
            DUP, EXCH, INDEX, ROLL,
        ];
        assert_eq!(of[0], path.iter().chain(&counting).copied().collect());
        assert_eq!(of[1], path.iter().chain(&[VSINDEX, BLEND]).copied().collect());
    }
}
