//! The binary format, written: types, sections and the operators with their operands. It is written from the document and not from the decoder of
//! Lean, so that the two are held to each other (spec 016 FR8).

/// The choices of a generator. They are kept, so that the same module can be made from them again, and a smaller one from fewer of them: where none
/// is left, each is 0, which has to be the simplest one everywhere.
pub struct Random {
    pub tape: Vec<u64>,
    at: usize,
    /// The state of a generator of pseudo-random numbers (SplitMix64), for more choices than there are.
    seed: Option<u64>,
}

impl Random {
    pub fn new(seed: u64) -> Random {
        Random { tape: Vec::new(), at: 0, seed: Some(seed) }
    }

    pub fn again(tape: Vec<u64>) -> Random {
        Random { tape, at: 0, seed: None }
    }

    pub fn next(&mut self) -> u64 {
        let at = self.at;
        self.at += 1;
        if let Some(known) = self.tape.get(at) {
            return *known;
        }
        let Some(seed) = &mut self.seed else { return 0 };
        *seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (*seed ^ (*seed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        self.tape.push(z ^ (z >> 31));
        z ^ (z >> 31)
    }

    /// A number below `end`.
    pub fn below(&mut self, end: usize) -> usize {
        usize::try_from(self.next() % (end.max(1) as u64)).unwrap_or(0)
    }

    /// True so many times out of a hundred.
    pub fn percent(&mut self, times: usize) -> bool {
        self.below(100) < times
    }

    pub fn pick<'a, T>(&mut self, of: &'a [T]) -> &'a T {
        &of[self.below(of.len())]
    }

    /// Bits of a number, which are often those at an edge of a type.
    pub fn bits(&mut self) -> u64 {
        const EDGES: &[u64] = &[
            0,
            1,
            2,
            7,
            8,
            31,
            32,
            63,
            64,
            0x7F,
            0x80,
            0xFF,
            0x7FFF,
            0x8000,
            0xFFFF,
            0x7FFF_FFFF,
            0x8000_0000,
            0xFFFF_FFFF,
            0x1_0000_0000,
            0x7FFF_FFFF_FFFF_FFFF,
            0x8000_0000_0000_0000,
            0xFFFF_FFFF_FFFF_FFFF,
            0x3F80_0000,
            0xBF80_0000,
            0x7F80_0000,
            0xFF80_0000,
            0x7FC0_0000,
            0xFFC0_0000,
            0x7FA0_0000,
            0x7F7F_FFFF,
            0x0080_0000,
            0x007F_FFFF,
            0x4F00_0000,
            0xCF00_0000,
            0x4F80_0000,
            0x5F00_0000,
            0x5F80_0000,
            0x3F00_0000,
            0x4020_0000,
            0x4B00_0001,
            0x3FF0_0000_0000_0000,
            0xBFF0_0000_0000_0000,
            0x7FF0_0000_0000_0000,
            0xFFF0_0000_0000_0000,
            0x7FF8_0000_0000_0000,
            0xFFF8_0000_0000_0000,
            0x7FF4_0000_0000_0000,
            0x7FEF_FFFF_FFFF_FFFF,
            0x0010_0000_0000_0000,
            0x000F_FFFF_FFFF_FFFF,
            0x41DF_FFFF_FFC0_0000,
            0x41E0_0000_0000_0000,
            0xC1E0_0000_0020_0000,
            0x41EF_FFFF_FFE0_0000,
            0x43E0_0000_0000_0000,
            0xC3E0_0000_0000_0000,
            0x43F0_0000_0000_0000,
            0x3FE0_0000_0000_0000,
            0x4004_0000_0000_0000,
            0x4330_0000_0000_0001,
            0x36A0_0000_0000_0000,
            0x3690_0000_0000_0000,
            0x47EF_FFFF_E000_0000,
            0x47EF_FFFF_F000_0000,
        ];
        match self.below(10) {
            0..=4 => *self.pick(EDGES),
            5 => self.pick(EDGES).wrapping_add(1),
            6 => self.pick(EDGES).wrapping_neg(),
            7 => self.next() >> self.below(64),
            _ => self.next(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Heap {
    Func,
    Extern,
    Any,
    Eq,
    I31,
    Struct,
    Array,
    Exn,
    None,
    NoFunc,
    NoExtern,
    NoExn,
    Type(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    I32,
    I64,
    F32,
    F64,
    V128,
    Ref { null: bool, heap: Heap },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Storage {
    Val(Ty),
    I8,
    I16,
}

impl Storage {
    /// The type of what is read.
    pub fn unpacked(self) -> Ty {
        match self {
            Storage::Val(t) => t,
            _ => Ty::I32,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Field {
    pub mutable: bool,
    pub storage: Storage,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Shape {
    Func(Vec<Ty>, Vec<Ty>),
    Struct(Vec<Field>),
    Array(Field),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Def {
    pub supertype: Option<u32>,
    pub is_final: bool,
    pub shape: Shape,
}

/// An unsigned number, seven bits in each byte.
pub fn u(mut n: u64, out: &mut Vec<u8>) {
    while n >= 0x80 {
        out.push(n as u8 | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

/// A number with a sign.
pub fn s(mut n: i64, out: &mut Vec<u8>) {
    loop {
        let byte = n as u8 & 0x7F;
        n >>= 7;
        if n == 0 && byte & 0x40 == 0 || n == -1 && byte & 0x40 != 0 {
            return out.push(byte);
        }
        out.push(byte | 0x80);
    }
}

impl Heap {
    pub fn write(self, out: &mut Vec<u8>) {
        out.push(match self {
            Heap::Func => 0x70,
            Heap::Extern => 0x6F,
            Heap::Any => 0x6E,
            Heap::Eq => 0x6D,
            Heap::I31 => 0x6C,
            Heap::Struct => 0x6B,
            Heap::Array => 0x6A,
            Heap::Exn => 0x69,
            Heap::NoExn => 0x74,
            Heap::NoFunc => 0x73,
            Heap::NoExtern => 0x72,
            Heap::None => 0x71,
            Heap::Type(x) => return s(i64::from(x), out),
        });
    }
}

impl Ty {
    pub fn write(self, out: &mut Vec<u8>) {
        match self {
            Ty::I32 => out.push(0x7F),
            Ty::I64 => out.push(0x7E),
            Ty::F32 => out.push(0x7D),
            Ty::F64 => out.push(0x7C),
            Ty::V128 => out.push(0x7B),
            Ty::Ref { null, heap } => {
                out.push(if null { 0x63 } else { 0x64 });
                heap.write(out);
            }
        }
    }

    pub fn is_ref(self) -> bool {
        matches!(self, Ty::Ref { .. })
    }

    /// Whether a local of this type has a value before anybody gives it one.
    pub fn has_default(self) -> bool {
        !matches!(self, Ty::Ref { null: false, .. })
    }
}

impl Field {
    fn write(self, out: &mut Vec<u8>) {
        match self.storage {
            Storage::Val(t) => t.write(out),
            Storage::I8 => out.push(0x78),
            Storage::I16 => out.push(0x77),
        }
        out.push(u8::from(self.mutable));
    }
}

fn list<T>(all: &[T], out: &mut Vec<u8>, mut write: impl FnMut(&T, &mut Vec<u8>)) {
    u(all.len() as u64, out);
    all.iter().for_each(|item| write(item, out));
}

impl Def {
    pub fn write(&self, out: &mut Vec<u8>) {
        if self.supertype.is_some() || !self.is_final {
            out.push(if self.is_final { 0x4F } else { 0x50 });
            list(self.supertype.as_slice(), out, |x, out| u(u64::from(*x), out));
        }
        match &self.shape {
            Shape::Func(params, results) => {
                out.push(0x60);
                list(params, out, |t, out| t.write(out));
                list(results, out, |t, out| t.write(out));
            }
            Shape::Struct(fields) => {
                out.push(0x5F);
                list(fields, out, |field, out| field.write(out));
            }
            Shape::Array(field) => {
                out.push(0x5E);
                field.write(out);
            }
        }
    }
}

/// A section with so many parts.
pub fn section(id: u8, parts: &[Vec<u8>], out: &mut Vec<u8>) {
    if parts.is_empty() {
        return;
    }
    let mut inside = Vec::new();
    list(parts, &mut inside, |part, out| out.extend(part));
    whole(id, &inside, out);
}

/// A section with these contents.
pub fn whole(id: u8, inside: &[u8], out: &mut Vec<u8>) {
    out.push(id);
    u(inside.len() as u64, out);
    out.extend(inside);
}

/// Which NaN an operator gives is left open in lanes of this size.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Nans {
    None,
    F32,
    F64,
    F32x4,
    F64x2,
}

/// An operator on numbers or vectors, with the number of lanes that its operand can name.
#[derive(Clone, Debug)]
pub struct Op {
    pub code: Vec<u8>,
    pub params: &'static [Ty],
    pub result: Ty,
    pub nans: Nans,
    pub lanes: u8,
}

/// Every operator on numbers and vectors, but for the relaxed ones and those on a memory.
#[allow(clippy::single_range_in_vec_init)] // several rows have one range of codes
pub fn operators() -> Vec<Op> {
    use Nans as N;
    use Ty::{F32, F64, I32, I64, V128 as V};
    let mut all = Vec::new();
    let mut plain =
        |codes: &[std::ops::RangeInclusive<u8>], params: &'static [Ty], result: Ty, nans: Nans| {
            all.extend(codes.iter().cloned().flatten().map(|code| Op {
                code: vec![code],
                params,
                result,
                nans,
                lanes: 0,
            }));
        };
    plain(&[0x45..=0x45, 0x67..=0x69, 0xC0..=0xC1], &[I32], I32, N::None);
    plain(&[0x46..=0x4F, 0x6A..=0x78], &[I32, I32], I32, N::None);
    plain(&[0x50..=0x50, 0xA7..=0xA7], &[I64], I32, N::None);
    plain(&[0x51..=0x5A], &[I64, I64], I32, N::None);
    plain(&[0x5B..=0x60], &[F32, F32], I32, N::None);
    plain(&[0x61..=0x66], &[F64, F64], I32, N::None);
    plain(&[0x79..=0x7B, 0xC2..=0xC4], &[I64], I64, N::None);
    plain(&[0x7C..=0x8A], &[I64, I64], I64, N::None);
    plain(&[0x8B..=0x8C], &[F32], F32, N::None);
    plain(&[0x8D..=0x91], &[F32], F32, N::F32);
    plain(&[0x92..=0x97], &[F32, F32], F32, N::F32);
    plain(&[0x98..=0x98], &[F32, F32], F32, N::None);
    plain(&[0x99..=0x9A], &[F64], F64, N::None);
    plain(&[0x9B..=0x9F], &[F64], F64, N::F64);
    plain(&[0xA0..=0xA5], &[F64, F64], F64, N::F64);
    plain(&[0xA6..=0xA6], &[F64, F64], F64, N::None);
    plain(&[0xA8..=0xA9, 0xBC..=0xBC], &[F32], I32, N::None);
    plain(&[0xAA..=0xAB], &[F64], I32, N::None);
    plain(&[0xAC..=0xAD], &[I32], I64, N::None);
    plain(&[0xAE..=0xAF], &[F32], I64, N::None);
    plain(&[0xB0..=0xB1, 0xBD..=0xBD], &[F64], I64, N::None);
    plain(&[0xB2..=0xB3, 0xBE..=0xBE], &[I32], F32, N::None);
    plain(&[0xB4..=0xB5], &[I64], F32, N::None);
    plain(&[0xB6..=0xB6], &[F64], F32, N::F32);
    plain(&[0xB7..=0xB8], &[I32], F64, N::None);
    plain(&[0xB9..=0xBA, 0xBF..=0xBF], &[I64], F64, N::None);
    plain(&[0xBB..=0xBB], &[F32], F64, N::F64);
    let mut behind = |prefix: u8,
                      codes: &[std::ops::RangeInclusive<u16>],
                      params: &'static [Ty],
                      result: Ty,
                      nans: Nans,
                      lanes: u8| {
        all.extend(codes.iter().cloned().flatten().map(|number| {
            let mut code = vec![prefix];
            u(u64::from(number), &mut code);
            Op { code, params, result, nans, lanes }
        }));
    };
    behind(0xFC, &[0..=1], &[F32], I32, N::None, 0);
    behind(0xFC, &[2..=3], &[F64], I32, N::None, 0);
    behind(0xFC, &[4..=5], &[F32], I64, N::None, 0);
    behind(0xFC, &[6..=7], &[F64], I64, N::None, 0);
    behind(0xFD, &[15..=17], &[I32], V, N::None, 0);
    behind(0xFD, &[18..=18], &[I64], V, N::None, 0);
    behind(0xFD, &[19..=19], &[F32], V, N::None, 0);
    behind(0xFD, &[20..=20], &[F64], V, N::None, 0);
    behind(0xFD, &[21..=22], &[V], I32, N::None, 16);
    behind(0xFD, &[23..=23], &[V, I32], V, N::None, 16);
    behind(0xFD, &[24..=25], &[V], I32, N::None, 8);
    behind(0xFD, &[26..=26], &[V, I32], V, N::None, 8);
    behind(0xFD, &[27..=27], &[V], I32, N::None, 4);
    behind(0xFD, &[28..=28], &[V, I32], V, N::None, 4);
    behind(0xFD, &[29..=29], &[V], I64, N::None, 2);
    behind(0xFD, &[30..=30], &[V, I64], V, N::None, 2);
    behind(0xFD, &[31..=31], &[V], F32, N::None, 4);
    behind(0xFD, &[32..=32], &[V, F32], V, N::None, 4);
    behind(0xFD, &[33..=33], &[V], F64, N::None, 2);
    behind(0xFD, &[34..=34], &[V, F64], V, N::None, 2);
    behind(0xFD, &[82..=82], &[V, V, V], V, N::None, 0);
    behind(0xFD, &[83..=83, 99..=100, 131..=132, 163..=164, 195..=196], &[V], I32, N::None, 0);
    behind(0xFD, &[107..=109, 139..=141, 171..=173, 203..=205], &[V, I32], V, N::None, 0);
    let unary = [
        77..=77,
        96..=98,
        124..=129,
        135..=138,
        160..=161,
        167..=170,
        192..=193,
        199..=202,
        224..=225,
        236..=237,
        248..=255,
    ];
    behind(0xFD, &unary, &[V], V, N::None, 0);
    behind(0xFD, &[94..=94, 103..=106, 227..=227], &[V], V, N::F32x4, 0);
    behind(0xFD, &[95..=95, 116..=117, 122..=122, 148..=148, 239..=239], &[V], V, N::F64x2, 0);
    let binary = [
        14..=14,
        35..=76,
        78..=81,
        101..=102,
        110..=115,
        118..=121,
        123..=123,
        130..=130,
        133..=134,
        142..=147,
        149..=153,
        155..=159,
        174..=174,
        177..=177,
        181..=186,
        188..=191,
        206..=206,
        209..=209,
        213..=223,
    ];
    behind(0xFD, &binary, &[V, V], V, N::None, 0);
    behind(0xFD, &[228..=233], &[V, V], V, N::F32x4, 0);
    behind(0xFD, &[240..=245], &[V, V], V, N::F64x2, 0);
    // What `pmin` and `pmax` give is one of their operands, bit by bit.
    behind(0xFD, &[234..=235, 246..=247], &[V, V], V, N::None, 0);
    all
}

/// The operators whose results the specification leaves open.
pub fn relaxed() -> Vec<Op> {
    use Ty::V128 as V;
    let of = |number: u16, params: &'static [Ty], nans: Nans| {
        let mut code = vec![0xFD];
        u(u64::from(number), &mut code);
        Op { code, params, result: V, nans, lanes: 0 }
    };
    let mut all = vec![of(256, &[V, V], Nans::None)];
    all.extend((257..=260).map(|n| of(n, &[V], Nans::None)));
    all.extend((261..=262).map(|n| of(n, &[V, V, V], Nans::F32x4)));
    all.extend((263..=264).map(|n| of(n, &[V, V, V], Nans::F64x2)));
    all.extend((265..=268).map(|n| of(n, &[V, V, V], Nans::None)));
    all.extend((269..=270).map(|n| of(n, &[V, V], Nans::F32x4)));
    all.extend((271..=272).map(|n| of(n, &[V, V], Nans::F64x2)));
    all.extend((273..=274).map(|n| of(n, &[V, V], Nans::None)));
    all.push(of(275, &[V, V, V], Nans::None));
    all
}
