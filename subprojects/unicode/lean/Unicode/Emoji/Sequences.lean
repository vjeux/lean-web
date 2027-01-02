import Unicode.Database

/-!
# Emoji of one and of more characters (UTS #51 §1.4)

Which texts the annex's grammar calls emoji, of what kind, and which of them are written with every selector that they need. The lists of `emoji-sequences.txt` and its neighbors are `Database.emojiSequence?` and `Database.variation?`: they have the emoji
that are recommended, and here is what may be one at all. Definitions are cited by their numbers, `ED-13`.

For flags of parts of countries the annex leaves it to the locale data which parts there are (Annex C.1), and for those of countries too (Annex B): that is an argument.
-/

namespace Unicode

/-- ED-8, UTS #51 §1.4.3/prose-1 and §1.4.3/prose-2. [UTS #51: 1.4.3/prose-1/1; explains: 1.4.3/prose-1/2] -/
def textPresentationSelector : Nat := 0xFE0E

/-- ED-9, UTS #51 §1.4.3/prose-6 and §1.4.3/prose-7. [UTS #51: 1.4.3/prose-6/1; explains: 1.4.3/prose-6/2] -/
def emojiPresentationSelector : Nat := 0xFE0F

/-- What a tag is made of, `tag_spec` (§1.4.5/prose-7): U+E0020 to U+E007E. [UTS #51: 1.4.5/prose-8/1; explains: 1.4.5/prose-8/2] -/
def isTag (c : Nat) : Bool := Nat.ble 0xE0020 c && Nat.ble c 0xE007E

/-- What a keycap is put around (§1.4.5/prose-13): a digit, `#` or `*`. -/
def isKeycapBase (c : Nat) : Bool := Nat.beq c 0x23 || Nat.beq c 0x2A || (Nat.ble 0x30 c && Nat.ble c 0x39)

/-- `tag_end`, §1.4.5/requirement-1. -/
def cancelTag : Nat := 0xE007F

/-- The kinds of emoji that a text can be: a character, and the sequences. -/
inductive EmojiForm where
  /-- ED-3. -/
  | character
  /-- ED-9a. -/
  | presentation
  /-- ED-14c. -/
  | keycap
  /-- ED-13. -/
  | modifier
  /-- ED-14. -/
  | flag
  /-- ED-14a. -/
  | tag
  /-- ED-16. -/
  | zwj
deriving Repr, DecidableEq, Inhabited

/-- How an emoji is written: the values of RGI_Emoji_Qualification (§1.4.6/table-1, §1.4.6/prose-15). -/
inductive EmojiQualification where
  /-- A component by itself. -/
  | component
  /-- ED-18, but for components. -/
  | full
  /-- ED-18a. -/
  | minimal
  /-- ED-19. -/
  | none
deriving Repr, DecidableEq, Inhabited

/-- How emoji are to be shown where nothing in the text says it: as the character is by default, as emoji, or as text (§4.2/requirement-1). -/
inductive EmojiStyle where
  | default
  | emoji
  | text
deriving Repr, DecidableEq, Inhabited

/-- §4.2/table-1, the values of a locale's key `em`. [UTS #51: 4.2/requirement-1/1, 2, table-1] -/
def EmojiStyle.ofKey? : String → Option EmojiStyle
  | "default" => some .default
  | "emoji" => some .emoji
  | "text" => some .text
  | _ => none

/-- §4.3/prose-2 and §4.3/prose-3, the two codes of scripts that ask for a style, for whoever takes such codes, and not for a language with a script (§4.3/prose-5). [UTS #51: 4.3/prose-2, prose-3, requirement-2] -/
def EmojiStyle.ofScript? : String → Option EmojiStyle
  | "Zsye" => some .emoji
  | "Zsym" => some .text
  | _ => none

namespace Database

variable (db : Database)

/-- ED-8a and ED-9a, §1.4.3/prose-3, §1.4.3/prose-4, §1.4.3/prose-8 and §1.4.3/prose-9: an emoji with one of the two selectors. Which of them are valid is `variation?` (§1.4.3/prose-5, §1.4.3/prose-10). -/
def isPresentationSequence (selector : Nat) : (text : List Nat) → Bool
  | [c, s] => db.isEmoji c && Nat.beq s selector
  | _ => false

/-- An emoji that is no sequence of tags and none with joiners at the beginning of a text, and what comes after it: `emoji_core_sequence` (ED-15, §1.4.5/prose-15 and §1.4.5/prose-16), the longest one. The definitions of its kinds are ED-3, ED-9a, ED-14c, ED-13 and ED-14:
§1.4.4/prose-8, §1.4.4/prose-9, §1.4.5/prose-1 to §1.4.5/prose-3, §1.4.5/prose-12 and §1.4.5/prose-13. A single regional indicator is no flag (§1.4.5/prose-5), but it has the property Emoji, and so it is a character. [UTS #51: 1.4.5/prose-2; 2.4.1/requirement-1/1, 2; explains: 2.4.1/requirement-1/3] -/
def coreEmoji? : (text : List Nat) → Option (EmojiForm × List Nat)
  | c :: 0xFE0F :: 0x20E3 :: rest => match isKeycapBase c, db.isEmoji c with
    | true, _ => some (.keycap, rest)
    | false, true => some (.presentation, 0x20E3 :: rest)
    | false, false => none
  | c :: d :: rest =>
    if db.isRegionalIndicator c && db.isRegionalIndicator d then some (.flag, rest)
    else if db.isEmojiModifierBase c && db.isEmojiModifier d then some (.modifier, rest)
    else if db.isEmoji c && Nat.beq d emojiPresentationSelector then some (.presentation, rest)
    else if db.isEmoji c then some (.character, d :: rest) else none
  | [c] => if db.isEmoji c then some (.character, []) else none
  | [] => none

/-- `emoji_zwj_element` at the beginning of a text, and what comes after it (ED-15a, §1.4.5/prose-17 and §1.4.5/prose-18): a core sequence, or one of tags (ED-14a, §1.4.5/prose-6 to §1.4.5/prose-9): a character, one with a modifier or one with the selector as its base, one tag or more, and the end. Without the end, and without a base, tags are
no part of an emoji. [UTS #51: 2.4/requirement-2/2, requirement-5/1, 2, prose-6/1, 2; explains: 2.4/requirement-5/3, 6] -/
def emojiElement? (text : List Nat) : Option (EmojiForm × List Nat) := match db.coreEmoji? text with
  | none => none
  | some (form, rest) =>
    let tags := rest.takeWhile isTag
    let behind := rest.drop tags.length
    match [EmojiForm.character, .modifier, .presentation].contains form && !tags.isEmpty, behind with
    | true, end' :: behind => if Nat.beq end' cancelTag then some (.tag, behind) else some (form, rest)
    | _, _ => some (form, rest)

/-- Each element of a sequence with joiners, and of any other emoji the emoji itself: its form and its characters. There is none unless the whole text is an emoji: what stands behind an element is another one behind U+200D (ED-16, §1.4.5/prose-19 to §1.4.5/prose-21). `depth` is how many more elements are read. [UTS #51: 1.4.5/prose-20; 2.5/requirement-1/1, 2, requirement-2/1; explains: 2.5/requirement-1/3, requirement-2/2] -/
def emojiElements? : (depth : Nat) → (text : List Nat) → Option (List (EmojiForm × List Nat))
  | 0, _ => none
  | depth + 1, text => match db.emojiElement? text with
    | none => none
    | some (form, rest) =>
      let own := (form, text.take (text.length - rest.length))
      match rest with
      | [] => some [own]
      | 0x200D :: rest => (emojiElements? depth rest).map (own :: ·)
      | _ => none

/-- Which kind of emoji a text is, if it is one: an emoji character (ED-3) or an emoji sequence (ED-17, §1.4.5/prose-22 and §1.4.5/prose-23). -/
def emojiForm? (text : List Nat) : Option EmojiForm := match db.emojiElements? text.length text with
  | none => none
  | some [(form, _)] => some form
  | some _ => some .zwj

/-- ED-17a, §1.4.5/prose-25, of each emoji character in an element of an emoji: whether it is shown as one without more: by itself, by a modifier, or by the selector behind it. A digit, `#` or `*` with its keycap has the selector as well. Regional indicators and modifiers have Emoji_Presentation; what tags are behind is as without them. -/
def qualifiedInElement : (text : List Nat) → List Bool
  | [] => []
  | c :: rest =>
    let own := db.isEmojiPresentation c || (match rest with
      | d :: _ => (db.isEmojiModifierBase c && db.isEmojiModifier d) || Nat.beq d emojiPresentationSelector
      | [] => false)
    match db.isEmoji c with
    | true => own :: qualifiedInElement rest
    | false => qualifiedInElement rest

/-- ED-18, ED-18a and ED-19, §1.4.5/prose-26 to §1.4.5/prose-28: whether all emoji characters of an emoji are qualified, or the first one, or not even that. §1.4.6/prose-14 has emoji that miss a selector as well: without it every one is still an emoji but for a keycap, which ED-14c doesn't have so. [UTS #51: 1.4.5/prose-27; 1.4.6/prose-14/3, 4; explains: 1.4.6/prose-14/1, 2] -/
def emojiQualification? : (text : List Nat) → Option EmojiQualification
  | [c, 0x20E3] => if isKeycapBase c then some .none else none
  | text => (db.emojiElements? text.length text).map fun elements =>
    let all := elements.flatMap fun (_, own) => db.qualifiedInElement own
    if text.length == 1 && text.all db.isEmojiComponent then .component else if all.all id then .full else if all.headD false then .minimal else .none

/-- Whether an emoji by itself is shown as one, and not as text: a selector that makes a valid sequence with it decides (§1.4.3/prose-5, §1.4.3/prose-10); then the style that is asked for, where the character has both (§4/requirement-2, §4.2/table-1); and then its own (ED-6, ED-7). Of any other sequence it is the emoji that is shown
(§2.7.1/table-1). [UTS #51: 2.4/requirement-2/1; 2.7.1/table-1; 4/requirement-2/1; 4.2/table-1] -/
def isShownAsEmoji (style : EmojiStyle) (text : List Nat) : Bool := match text with
  | [] => false
  | c :: rest => match rest, rest.head?.bind (db.variation? c) with
    | [_], some .textStyle => false
    | [_], some .emojiStyle => true
    | _, _ => match db.emojiForm? text, style with
      | none, _ => false
      | some .character, .text | some .presentation, .text => db.isEmojiPresentation c && (db.variation? c textPresentationSelector).isNone
      | some .character, .default | some .presentation, .default => db.isEmojiPresentation c
      | some _, _ => true

/-- Annex B, §annex-b/prose-1 and §annex-b/prose-2: a flag is valid when its two letters are a region that there is, which the locale data say. `isRegion` is asked with the two letters, A to Z as U+41 to U+5A. [UTS #51: 1.4.5/prose-4/1; 1.5/requirement-5/2; annex-b/prose-2/1, 2; explains: 1.4.5/prose-4/2] -/
def isValidFlag (isRegion : List Nat → Bool) (text : List Nat) : Bool := db.emojiForm? text == some .flag && isRegion (text.map (· - 0x1F1E6 + 0x41))

/-- Annex C and §C.1/1: a flag by tags is valid when its base is U+1F3F4, its tags are digits and small letters, which are a part of a country that the locale data have, and all of it has no more than 32 characters (§annex-c/prose-1, §annex-c/requirement-1). `isSubdivision` is asked with the tags as ASCII. [UTS #51: c.1/1/1 to 3; 1.5/requirement-5/2; annex-c/prose-1/1, 2, requirement-1/1; c.1.2/requirement-1/1; explains: 1.5/requirement-5/1; annex-c/prose-1/3, requirement-1/2; c.1.2/requirement-1/2, 3] -/
def isValidTagged (isSubdivision : List Nat → Bool) (text : List Nat) : Bool :=
  let tags := (text.drop 1).dropLast.map (· - 0xE0000)
  db.emojiForm? text == some .tag && text.head? == some 0x1F3F4 && tags.all (fun c => (Nat.ble 0x30 c && Nat.ble c 0x39) || (Nat.ble 0x61 c && Nat.ble c 0x7A)) && Nat.ble text.length 32 && isSubdivision tags

end Database

end Unicode
