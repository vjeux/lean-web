import IsoC.Library.Multibyte

/-!
# <string.h>

C23 7.26. Each function looks at its arrays as at characters of the type `unsigned char` (C23 7.26.1p4).
-/

namespace IsoC.Library.Strings

/-! ## Storage for copies -/

/-- C23 7.24.4.1p1: storage for an object of that size, aligned for every type, whose place, neighbors and success nobody knows (C23 7.24.4.1p1/1 to 7.24.4.1p1/7). -/
def allocate (size alignment : Nat) (bytes : List Byte) : Lib (Option Pointer) := do
  let types ← types
  -- It may fail at any time, and an object of no bytes need not be one (C23 7.24.4.1p1/8).
  if size = 0 && types.profile.library.zeroIsNull then return none
  if (← ask "7.24.4.1" 1 2) = 1 then return none
  let number ← inMemory (Memory.allocate types bytes.toArray alignment { address := 0, bytes := #[], duration := .allocated, isFreeable := true })
  inMemory (Memory.getAgain number)
  return some (← inMemory (Memory.start number))

/-! ## Copying -/

/-- The effective type of what is copied comes along, where the other object has no declared one (C23 6.5.1p6/3). -/
def copyTypes (to from_ : Pointer) (count : Nat) : Lib Unit := do
  let (source, offset) ← inMemory (Memory.locate from_ count)
  let (target, place) ← inMemory (Memory.locate to count)
  let some own := (← get).memory.storages[source]? | return
  let found : List (Nat × Nat × Ty) := match own.declared with
    | some type => if offset = 0 && count = own.bytes.size then [(0, count, type.unqualified)] else []
    | none => (Memory.touching own.effective offset count).filterMap fun (start, length, type) => if offset ≤ start && start + length ≤ offset + count then some (start - offset, length, type) else none
  modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify target fun own =>
    if own.declared.isSome then own else { own with effective := found.foldl (fun all (start, length, type) => all.insert (place + start) (length, type)) own.effective } } }

/-- C23 7.26.2.1. What is copied is the representation, so that also a part that nobody has set, or a pointer, comes along as it is (C23 7.26.2.1p2/1, 7.26.2.1p3, F.3p1/48). -/
def memcpy (s1 s2 : Pointer) (n : Nat) : Lib Pointer := do
  let bytes ← readArray s2 n
  if 0 < n && overlap s1 s2 n n then undefined "7.26.2.1" 2
  writeArray s1 bytes
  copyTypes s1 s2 n
  return s1

/-- C23 7.26.2.2, 7.26.2.2p2/1, 7.26.2.2p2/2, 7.26.2.2p3 -/
def memccpy (s1 s2 : Pointer) (c : Int) (n : Nat) : Lib (Option Pointer) := do
  let wanted := UInt8.ofNat (c % 256).toNat
  let all ← readArray s2 (min n (← room s2))
  let rec go : List Byte → Nat → Lib (Option Nat)
    | [], _ => return none
    | byte :: rest, at_ => do if (← numbersOf [byte]) = [wanted] then return some at_ else go rest (at_ + 1)
  let found ← go all 0
  if found.isNone && all.length < n then undefined "7.26.1" 1
  -- The bytes come along as they are, so that what was a pointer is one.
  let count := (found.map (· + 1)).getD n
  if 0 < count && overlap s1 s2 count count then undefined "7.26.2.2" 2
  writeArray s1 (all.take count)
  copyTypes s1 s2 count
  return ← found.mapM fun at_ => inMemory (Memory.move s1 (at_ + 1))

/-- C23 7.26.2.3, 7.26.2.3p2/1, 7.26.2.3p2/2, 7.26.2.3p3: as if all had been read before anything is written. -/
def memmove (s1 s2 : Pointer) (n : Nat) : Lib Pointer := do
  writeArray s1 (← readArray s2 n)
  copyTypes s1 s2 n
  return s1

/-- C23 7.26.2.4, 7.26.2.4p2/1, 7.26.2.4p2/2, 7.26.2.4p3 -/
def strcpy (s1 s2 : Pointer) : Lib Pointer := do
  let text ← stringAt s2
  if overlap s1 s2 (text.length + 1) (text.length + 1) then undefined "7.26.2.4" 2
  writeString s1 text
  return s1

/-- C23 7.26.2.5: behind a string that is shorter there are null characters, and behind one that isn't there is none (C23 7.26.2.5p2/1, 7.26.2.5p2/2, 7.26.2.5p3, 7.26.2.5p4). -/
def strncpy (s1 s2 : Pointer) (n : Nat) : Lib Pointer := do
  let text ← stringAt s2 (some n)
  if 0 < n && overlap s1 s2 n (min n (text.length + 1)) then undefined "7.26.2.5" 2
  writeCharacters s1 (text ++ List.replicate (n - text.length) 0)
  return s1

/-- C23 7.26.2.6, 7.26.2.6p2, 7.26.2.6p3/1 to 7.26.2.6p3/3 -/
def strdup (s : Pointer) : Lib (Option Pointer) := do
  let text ← stringAt s
  allocate (text.length + 1) (← profile).storage.greatestAlignment ((text ++ [0]).map .value)

/-- C23 7.26.2.7, 7.26.2.7p2/1, 7.26.2.7p2/2, 7.26.2.7p3/1 to 7.26.2.7p3/3 -/
def strndup (s : Pointer) (n : Nat) : Lib (Option Pointer) := do
  let text ← stringAt s (some n)
  allocate (text.length + 1) (← profile).storage.greatestAlignment ((text ++ [0]).map .value)

/-! ## Concatenation -/

/-- C23 7.26.3.1, 7.26.3.1p2/1 to 7.26.3.1p2/3, 7.26.3.1p3 -/
def strcat (s1 s2 : Pointer) : Lib Pointer := do
  let (front, back) := (← stringAt s1, ← stringAt s2)
  if overlap s1 s2 (front.length + back.length + 1) (back.length + 1) then undefined "7.26.3.1" 2
  writeString (← inMemory (Memory.move s1 front.length)) back
  return s1

/-- C23 7.26.3.2, 7.26.3.2p2/1 to 7.26.3.2p2/4, 7.26.3.2p3 -/
def strncat (s1 s2 : Pointer) (n : Nat) : Lib Pointer := do
  let (front, back) := (← stringAt s1, ← stringAt s2 (some n))
  if overlap s1 s2 (front.length + back.length + 1) (min n (back.length + 1)) && 0 < n then undefined "7.26.3.2" 2
  writeString (← inMemory (Memory.move s1 front.length)) back
  return s1

/-! ## Comparison -/

/-- The sign is that of the difference of the first two characters that differ, and which number it is, nobody knows (C23 7.26.4.1p1). A string that is the beginning of another one is less than it. -/
def signOf (a b : List UInt8) : Lib Int := do
  let rec go : List UInt8 → List UInt8 → Int
    | [], [] => 0
    | [], _ => -1
    | _, [] => 1
    | x :: a, y :: b => if x = y then go a b else if x < y then -1 else 1
  let sign := go a b
  if sign = 0 then return 0
  return sign * (1 + (← ask "7.26.4.1" 1 (2 ^ 31 - 1)))

/-- C23 7.26.4.2, 7.26.4.2p2, 7.26.4.2p3 -/
def memcmp (s1 s2 : Pointer) (n : Nat) : Lib Int := do
  signOf (← readCharacters s1 n) (← readCharacters s2 n)

/-- C23 7.26.4.3, 7.26.4.3p2, 7.26.4.3p3 -/
def strcmp (s1 s2 : Pointer) : Lib Int := do signOf (← stringAt s1) (← stringAt s2)

/-- What a string is compared by in the order of the locale: its key as multibyte characters, and its bytes where it is none of these (C23 7.26.4.4p2/1). -/
def keyOf (text : List UInt8) : Lib (List UInt8) := do
  let (order, locale) := (← localeOf .collate, ← localeOf .ctype)
  match decodeAll locale text with
  | some units =>
    match (order.key units).mapM locale.encode with
    | some bytes => return bytes.flatten
    | none => return text
  | none => return text

/-- C23 7.26.4.4, 7.26.4.4p3 -/
def strcoll (s1 s2 : Pointer) : Lib Int := do signOf (← keyOf (← stringAt s1)) (← keyOf (← stringAt s2))

/-- C23 7.26.4.5, 7.26.4.5p2, 7.26.4.5p3 -/
def strncmp (s1 s2 : Pointer) (n : Nat) : Lib Int := do signOf (← stringAt s1 (some n)) (← stringAt s2 (some n))

/-- C23 7.26.4.6: what `strcmp` compares as `strcoll` does the other one, and that is the string itself, as both have the same order. Without room for all of it, the array has nothing that one could count on (C23 7.26.4.6p2/1 to
7.26.4.6p2/5, 7.26.4.6p3/1, 7.26.4.6p3/2). -/
def strxfrm (s1 s2 : Pointer) (n : Nat) : Lib Nat := do
  let whole ← stringAt s2
  let text ← keyOf whole
  if n = 0 then return text.length
  if overlap s1 s2 (min n (text.length + 1)) (whole.length + 1) then undefined "7.26.4.6" 2
  if text.length < n then writeString s1 text else writeArray s1 (List.replicate n .indeterminate)
  return text.length

/-! ## Search -/

/-- The pointer to the character with a number. -/
def at? (s : Pointer) (found : Option Nat) : Lib (Option Pointer) := do
  match found with
  | some number => return some (← inMemory (Memory.move s number))
  | none => return none

/-- C23 7.26.5.2: nothing behind the first occurrence is looked at, so that the array can be shorter than `n` (C23 7.26.5.2p2, 7.26.5.2p3). -/
def memchr (s : Pointer) (c : Int) (n : Nat) : Lib (Option Pointer) := do
  let wanted := UInt8.ofNat (c % 256).toNat
  let count ← room s
  let rec go : List Byte → Nat → Lib (Option Nat)
    | [], _ => if n ≤ count then pure none else undefined "7.26.1" 1
    | byte :: rest, at_ => do if (← numbersOf [byte]) = [wanted] then return some at_ else go rest (at_ + 1)
  at? s (← go (← readArray s (min n count)) 0)

/-- C23 7.26.5.3. The null character at the end is a part of the string (C23 7.26.5.3p2, 7.26.5.3p3). -/
def strchr (s : Pointer) (c : Int) : Lib (Option Pointer) := do
  at? s (((← stringAt s) ++ [0]).findIdx? (· = UInt8.ofNat (c % 256).toNat))

/-- C23 7.26.5.4, 7.26.5.4p2, 7.26.5.4p3 -/
def strcspn (s1 s2 : Pointer) : Lib Nat := do
  let others ← stringAt s2
  return ((← stringAt s1).takeWhile fun c => !others.contains c).length

/-- C23 7.26.5.5, 7.26.5.5p2, 7.26.5.5p3 -/
def strpbrk (s1 s2 : Pointer) : Lib (Option Pointer) := do
  let others ← stringAt s2
  at? s1 ((← stringAt s1).findIdx? others.contains)

/-- C23 7.26.5.6, 7.26.5.6p2, 7.26.5.6p3 -/
def strrchr (s : Pointer) (c : Int) : Lib (Option Pointer) := do
  let text := (← stringAt s) ++ [0]
  at? s ((text.reverse.findIdx? (· = UInt8.ofNat (c % 256).toNat)).map fun at_ => text.length - 1 - at_)

/-- C23 7.26.5.7, 7.26.5.7p2, 7.26.5.7p3 -/
def strspn (s1 s2 : Pointer) : Lib Nat := do
  let others ← stringAt s2
  return ((← stringAt s1).takeWhile others.contains).length

/-- Where some text stands in another one for the first time. -/
def firstIn {α : Type} [BEq α] (wanted : List α) : List α → (at_ : Nat) → Option Nat
  | [], at_ => if wanted.isEmpty then some at_ else none
  | c :: rest, at_ => if wanted.isPrefixOf (c :: rest) then some at_ else firstIn wanted rest (at_ + 1)

/-- C23 7.26.5.8. An empty string stands at the beginning (C23 7.26.5.8p2, 7.26.5.8p3/1, 7.26.5.8p3/2). -/
def strstr (s1 s2 : Pointer) : Lib (Option Pointer) := do
  at? s1 (firstIn (← stringAt s2) (← stringAt s1) 0)

/-- C23 7.26.5.9, 7.26.5.9p2/1, 7.26.5.9p2/4, 7.26.5.9p3/1 to 7.26.5.9p3/3, 7.26.5.9p4/1 to 7.26.5.9p4/3, 7.26.5.9p5, 7.26.5.9p6/1, 7.26.5.9p7: a call with a null pointer goes on behind the token that the one before has found. -/
def strtok (s1 s2 : Pointer) : Lib (Option Pointer) := do
  alone "strtok" "7.26.5.9" 6
  let separators ← stringAt s2
  let current := (← get).current
  let start ← if ← isNull s1 then do
      -- C23 7.26.5.9p2/3
      if (← data).tokenThread.any (· ≠ current) then undefined "7.26.5.9" 2
      -- No sequence begins with a null pointer (C23 7.26.5.9p2/2).
      if (← data).tokenThread.isNone then undefined "7.26.5.9" 2
      pure (← data).token
    else do
      modifyData fun data => { data with tokenThread := some current }
      pure (some s1)
  let some start := start | return none
  let text ← stringAt start
  let skipped := (text.takeWhile separators.contains).length
  let rest := text.drop skipped
  if rest.isEmpty then
    modifyData fun data => { data with token := none }
    return none
  let token := rest.takeWhile fun c => !separators.contains c
  let first ← inMemory (Memory.move start skipped)
  if token.length = rest.length then modifyData fun data => { data with token := none }
  else
    let stop ← inMemory (Memory.move first token.length)
    writeCharacters stop [0]
    let next ← inMemory (Memory.move stop 1)
    modifyData fun data => { data with token := some next }
  return some first

/-! ## Miscellaneous -/

/-- C23 7.26.6.1, 7.26.6.1p2, 7.26.6.1p3 -/
def memset (s : Pointer) (c : Int) (n : Nat) : Lib Pointer := do
  writeCharacters s (List.replicate n (UInt8.ofNat (c % 256).toNat))
  return s

/-- C23 7.26.6.2. That nobody can find again what was there, no program can see (C23 7.26.6.2p2, 7.26.6.2p3). -/
def memset_explicit (s : Pointer) (c : Int) (n : Nat) : Lib Pointer := memset s c n

/-- The message for a number (C23 7.26.6.3p2/1, 7.26.6.3p2/2, K.3.7.5.2p4/1, K.3.7.5.2p4/2): that of the profile, or one that says the number. -/
def messageOf (n : Int) : Lib String := do
  return (((← profile).library.errors.find? fun (_, number, _) => (number : Int) = n).map fun (_, _, text) => text).getD (if n = 0 then "Success" else s!"Unknown error {n}")

/-- C23 7.26.6.3. The string of the call before is over (C23 7.26.6.3p3/1, 7.26.6.3p4/1, 7.26.6.3p4/2). -/
def strerror (n : Int) : Lib Pointer := do
  alone "strerror" "7.26.6.3" 3
  let own ← ownString "strerror" (bytesOfText (← messageOf n)) ⟨"7.26.6.3", 4⟩
  untilEnd own "7.26.6.3" 4
  makeReadOnly own "7.26.6.3" 4
  return own

/-- C23 7.26.6.4, 7.26.6.4p2, 7.26.6.4p3 -/
def strlen (s : Pointer) : Lib Nat := return (← stringAt s).length

/-- The functions of <string.h> by their names (C23 7.26). -/
def entries : List Entry :=
  [entry "memcpy" memcpy, entry "memccpy" memccpy, entry "memmove" memmove, entry "strcpy" strcpy, entry "strncpy" strncpy, entry "strdup" strdup, entry "strndup" strndup, entry "strcat" strcat,
    entry "strncat" strncat, entry "memcmp" memcmp, entry "strcmp" strcmp, entry "strcoll" strcoll, entry "strncmp" strncmp, entry "strxfrm" strxfrm, entry "memchr" memchr, entry "strchr" strchr,
    entry "strcspn" strcspn, entry "strpbrk" strpbrk, entry "strrchr" strrchr, entry "strspn" strspn, entry "strstr" strstr, entry "strtok" strtok, entry "memset" memset,
    entry "memset_explicit" memset_explicit, entry "strerror" strerror, entry "strlen" strlen]

end IsoC.Library.Strings
