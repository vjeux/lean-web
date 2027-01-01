//! Choices that are the same for the same seed (SplitMix64).

pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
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

    pub fn pick<T: Clone>(&mut self, of: &[T]) -> T {
        of[self.below(of.len())].clone()
    }

    pub fn bytes(&mut self, size: usize) -> Vec<u8> {
        (0..size).map(|_| self.next().to_be_bytes()[0]).collect()
    }

    /// Some of these, in another order at times: all of them, or each with a chance of its own.
    pub fn some<T: Clone>(&mut self, of: &[T]) -> Vec<T> {
        let chance = self.pick(&[15, 40, 80, 100]);
        let mut own: Vec<T> = of.iter().filter(|_| self.percent(chance)).cloned().collect();
        if own.is_empty() {
            own.push(self.pick(of));
        }
        if self.percent(40) {
            for i in (1..own.len()).rev() {
                own.swap(i, self.below(i + 1));
            }
        }
        own
    }

    /// Bytes cut at a few places, or at every one, or at none. Behind the first 200 pieces they are longer: a head ends there and its content begins, and each piece is a question to both programs.
    pub fn pieces(&mut self, bytes: &[u8]) -> Vec<Vec<u8>> {
        let most = self.pick(&[1, 5, 40, bytes.len()]).max(1);
        let mut left = bytes;
        let mut out = Vec::new();
        while !left.is_empty() {
            let most = if out.len() < 200 { most } else { most.max(bytes.len() / 200) };
            let (piece, more) = left.split_at((1 + self.below(most)).min(left.len()));
            out.push(piece.to_vec());
            left = more;
        }
        out
    }
}
