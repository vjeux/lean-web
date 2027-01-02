/-!
# The strings of a shader

The first phases of compilation (GLSL ES 3.00 §3.1, 1 to 6): from several strings of bytes to lines that still know where each of their characters comes from. The units are those of
GLSL ES 3.00 wherever no other text is named.
-/

namespace Shaders.Glsl

/-- Which version of the language a shader is written in. -/
inductive Version where
  | es100
  | es300
deriving DecidableEq, Repr, Inhabited

/-- Where a character comes from: its line, and the number of its string. -/
structure Place where
  line : Int
  file : Int
deriving DecidableEq, Repr, Inhabited

/-- A character with its place. A byte that is no character of UTF-8 stands as the code point with its value, and `isStray`. -/
structure Letter where
  is : Char
  place : Place
  isStray : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- What stands at the start of some bytes: a character of UTF-8 with the number of its bytes, or a byte that is none. “Invalid byte sequences” stay as they are [3.1/11]. -/
def nextLetter (b : ByteArray) (i : Nat) : Char × Nat × Bool :=
  let at_ (k : Nat) : Nat := if h : i + k < b.size then b[i + k].toNat else 0
  let tail (k : Nat) : Bool := at_ k / 64 = 2
  let first := at_ 0
  let code (count : Nat) (start : Nat) : Nat := (List.range count).foldl (fun n k => n * 64 + at_ (k + 1) % 64) start
  let whole (count low : Nat) (start : Nat) : Char × Nat × Bool :=
    let n := code count start
    if (List.range count).all (fun k => tail (k + 1)) ∧ low ≤ n ∧ n.isValidChar then (Char.ofNat n, count + 1, false) else (Char.ofNat first, 1, true)
  if first < 0x80 then (Char.ofNat first, 1, false)
  else if first / 32 = 6 then whole 1 0x80 (first % 32)
  else if first / 16 = 14 then whole 2 0x800 (first % 16)
  else if first / 8 = 30 then whole 3 0x10000 (first % 8)
  else (Char.ofNat first, 1, true)

/-- The bytes of a string up to its end: a byte that is 0 ends it [3.1/6; 3.2/4]. -/
def untilZero (b : ByteArray) : ByteArray := b.extract 0 ((b.data.findIdx? (· = 0)).getD b.size)

/-- All strings behind each other, with nothing between them [3.1/8, 9; 3.3/2, 5], each byte with the number of its string: the first one is string 0 [3.3/7]. -/
def together (strings : List ByteArray) : ByteArray × List (Nat × Nat) :=
  strings.zipIdx.foldl (init := (.empty, [])) fun (all, ends) (s, i) =>
    let all := all ++ untilZero s
    (all, ends ++ [(all.size, i)])

/-- The letters from a place in the bytes on. A line ends with a carriage return, a line feed, or both in either order, which then are one newline [3.1/13, 14; 3.2/18, 19], and the number of
a line is one more than that of the newlines in front of it [3.1/16; 3.3/8], counted in its own string. -/
def lettersFrom (b : ByteArray) (ends : List (Nat × Nat)) : (fuel i : Nat) → (line : Int) → (file : Nat) → List Letter → List Letter
  | 0, _, _, _, done => done.reverse
  | fuel + 1, i, line, file, done =>
    if b.size ≤ i then done.reverse
    else
      -- Which string it is in: the first one that ends behind it.
      let own := ((ends.find? fun (e, _) => i < e).map (·.2)).getD file
      let line := if own = file then line else 1
      let (c, count, isStray) := nextLetter b i
      let next := (nextLetter b (i + 1)).1
      let place : Place := ⟨line, own⟩
      if c = '\r' ∨ c = '\n' then
        let count := if i + 1 < b.size ∧ (c = '\r' ∧ next = '\n' ∨ c = '\n' ∧ next = '\r') then 2 else 1
        lettersFrom b ends fuel (i + count) (line + 1) own ({ is := '\n', place } :: done)
      else lettersFrom b ends fuel (i + count) line own ({ is := c, place, isStray } :: done)

/-- The letters of a shader's strings. -/
def letters (strings : List ByteArray) : List Letter :=
  let (all, ends) := together strings
  lettersFrom all ends (all.size + 1) 0 1 0 []

/-- A backslash right before a newline goes with it [3.1/19; 3.2/5], with nothing in its place [3.1/20; 3.3/10, 11], and what stands beside each other then is not looked at again [3.1/21]. It comes
before comments and everything else [3.3/9]. -/
def joinLines : List Letter → List Letter
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a.is = '\\' ∧ b.is = '\n' then joinLines rest else a :: joinLines (b :: rest)

end Shaders.Glsl
