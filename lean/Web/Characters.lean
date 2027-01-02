import Ecma.Machine.Prim.Text
import Unicode.Casing.Mappings

/-!
# What CSS Text asks of a character

CSS Text 4 rests on the Unicode Character Database (Appendix E) and on Unicode's case mappings (§2.1.1). The sub-project `unicode` has both; here they are with the arguments and the results that the steps of the standard have: a character is a
code point, and a value of a property the name that the database has for it.
-/

namespace Web.Characters

open Unicode (reference)

/-- The short name of a general category, as `PropertyValueAliases.txt` has it. -/
def nameOfCategory : Unicode.GeneralCategory → Ecma.Name
  | .C => n%"C" | .Cc => n%"Cc" | .Cf => n%"Cf" | .Cn => n%"Cn" | .Co => n%"Co" | .Cs => n%"Cs" | .L => n%"L" | .LC => n%"LC" | .Ll => n%"Ll" | .Lm => n%"Lm" | .Lo => n%"Lo" | .Lt => n%"Lt" | .Lu => n%"Lu"
  | .M => n%"M" | .Mc => n%"Mc" | .Me => n%"Me" | .Mn => n%"Mn" | .N => n%"N" | .Nd => n%"Nd" | .Nl => n%"Nl" | .No => n%"No" | .P => n%"P" | .Pc => n%"Pc" | .Pd => n%"Pd" | .Pe => n%"Pe" | .Pf => n%"Pf"
  | .Pi => n%"Pi" | .Po => n%"Po" | .Ps => n%"Ps" | .S => n%"S" | .Sc => n%"Sc" | .Sk => n%"Sk" | .Sm => n%"Sm" | .So => n%"So" | .Z => n%"Z" | .Zl => n%"Zl" | .Zp => n%"Zp" | .Zs => n%"Zs"

/-- The short name of an East Asian width, as `PropertyValueAliases.txt` has it. -/
def nameOfWidth : Unicode.EastAsianWidth → Ecma.Name
  | .A => n%"A" | .F => n%"F" | .H => n%"H" | .N => n%"N" | .Na => n%"Na" | .W => n%"W"

/-- The name of ISO 15924 for a script, as `PropertyValueAliases.txt` has it. -/
def nameOfScript : Unicode.Script → Ecma.Name
  | .Adlam => n%"Adlm" | .Caucasian_Albanian => n%"Aghb" | .Ahom => n%"Ahom" | .Arabic => n%"Arab" | .Imperial_Aramaic => n%"Armi" | .Armenian => n%"Armn" | .Avestan => n%"Avst" | .Balinese => n%"Bali"
  | .Bamum => n%"Bamu" | .Bassa_Vah => n%"Bass" | .Batak => n%"Batk" | .Bengali => n%"Beng" | .Beria_Erfe => n%"Berf" | .Bhaiksuki => n%"Bhks" | .Bopomofo => n%"Bopo" | .Brahmi => n%"Brah" | .Braille => n%"Brai"
  | .Buginese => n%"Bugi" | .Buhid => n%"Buhd" | .Chakma => n%"Cakm" | .Canadian_Aboriginal => n%"Cans" | .Carian => n%"Cari" | .Cham => n%"Cham" | .Cherokee => n%"Cher" | .Chorasmian => n%"Chrs" | .Coptic => n%"Copt"
  | .Cypro_Minoan => n%"Cpmn" | .Cypriot => n%"Cprt" | .Cyrillic => n%"Cyrl" | .Devanagari => n%"Deva" | .Dives_Akuru => n%"Diak" | .Dogra => n%"Dogr" | .Deseret => n%"Dsrt" | .Duployan => n%"Dupl"
  | .Egyptian_Hieroglyphs => n%"Egyp" | .Elbasan => n%"Elba" | .Elymaic => n%"Elym" | .Ethiopic => n%"Ethi" | .Garay => n%"Gara" | .Georgian => n%"Geor" | .Glagolitic => n%"Glag" | .Gunjala_Gondi => n%"Gong"
  | .Masaram_Gondi => n%"Gonm" | .Gothic => n%"Goth" | .Grantha => n%"Gran" | .Greek => n%"Grek" | .Gujarati => n%"Gujr" | .Gurung_Khema => n%"Gukh" | .Gurmukhi => n%"Guru" | .Hangul => n%"Hang" | .Han => n%"Hani"
  | .Hanunoo => n%"Hano" | .Hatran => n%"Hatr" | .Hebrew => n%"Hebr" | .Hiragana => n%"Hira" | .Anatolian_Hieroglyphs => n%"Hluw" | .Pahawh_Hmong => n%"Hmng" | .Nyiakeng_Puachue_Hmong => n%"Hmnp"
  | .Katakana_Or_Hiragana => n%"Hrkt" | .Old_Hungarian => n%"Hung" | .Old_Italic => n%"Ital" | .Javanese => n%"Java" | .Jurchen => n%"Jurc" | .Kayah_Li => n%"Kali" | .Katakana => n%"Kana" | .Kawi => n%"Kawi"
  | .Kharoshthi => n%"Khar" | .Khmer => n%"Khmr" | .Khojki => n%"Khoj" | .Khitan_Small_Script => n%"Kits" | .Kannada => n%"Knda" | .Kirat_Rai => n%"Krai" | .Kaithi => n%"Kthi" | .Tai_Tham => n%"Lana" | .Lao => n%"Laoo"
  | .Latin => n%"Latn" | .Lepcha => n%"Lepc" | .Limbu => n%"Limb" | .Linear_A => n%"Lina" | .Linear_B => n%"Linb" | .Lisu => n%"Lisu" | .Lycian => n%"Lyci" | .Lydian => n%"Lydi" | .Mahajani => n%"Mahj"
  | .Makasar => n%"Maka" | .Mandaic => n%"Mand" | .Manichaean => n%"Mani" | .Marchen => n%"Marc" | .Medefaidrin => n%"Medf" | .Mende_Kikakui => n%"Mend" | .Meroitic_Cursive => n%"Merc"
  | .Meroitic_Hieroglyphs => n%"Mero" | .Malayalam => n%"Mlym" | .Modi => n%"Modi" | .Mongolian => n%"Mong" | .Mro => n%"Mroo" | .Meetei_Mayek => n%"Mtei" | .Multani => n%"Mult" | .Myanmar => n%"Mymr"
  | .Nag_Mundari => n%"Nagm" | .Nandinagari => n%"Nand" | .Old_North_Arabian => n%"Narb" | .Nabataean => n%"Nbat" | .Newa => n%"Newa" | .Nko => n%"Nkoo" | .Nushu => n%"Nshu" | .Ogham => n%"Ogam" | .Ol_Chiki => n%"Olck"
  | .Ol_Onal => n%"Onao" | .Old_Turkic => n%"Orkh" | .Oriya => n%"Orya" | .Osage => n%"Osge" | .Osmanya => n%"Osma" | .Old_Uyghur => n%"Ougr" | .Palmyrene => n%"Palm" | .Pau_Cin_Hau => n%"Pauc"
  | .Proto_Cuneiform => n%"Pcun" | .Old_Permic => n%"Perm" | .Phags_Pa => n%"Phag" | .Inscriptional_Pahlavi => n%"Phli" | .Psalter_Pahlavi => n%"Phlp" | .Phoenician => n%"Phnx" | .Miao => n%"Plrd"
  | .Inscriptional_Parthian => n%"Prti" | .Rejang => n%"Rjng" | .Hanifi_Rohingya => n%"Rohg" | .Runic => n%"Runr" | .Samaritan => n%"Samr" | .Old_South_Arabian => n%"Sarb" | .Saurashtra => n%"Saur" | .Seal => n%"Seal"
  | .SignWriting => n%"Sgnw" | .Shavian => n%"Shaw" | .Sharada => n%"Shrd" | .Siddham => n%"Sidd" | .Sidetic => n%"Sidt" | .Khudawadi => n%"Sind" | .Sinhala => n%"Sinh" | .Sogdian => n%"Sogd" | .Old_Sogdian => n%"Sogo"
  | .Sora_Sompeng => n%"Sora" | .Soyombo => n%"Soyo" | .Sundanese => n%"Sund" | .Sunuwar => n%"Sunu" | .Syloti_Nagri => n%"Sylo" | .Syriac => n%"Syrc" | .Tagbanwa => n%"Tagb" | .Takri => n%"Takr" | .Tai_Le => n%"Tale"
  | .New_Tai_Lue => n%"Talu" | .Tamil => n%"Taml" | .Tangut => n%"Tang" | .Tai_Viet => n%"Tavt" | .Tai_Yo => n%"Tayo" | .Telugu => n%"Telu" | .Tifinagh => n%"Tfng" | .Tagalog => n%"Tglg" | .Thaana => n%"Thaa"
  | .Thai => n%"Thai" | .Tibetan => n%"Tibt" | .Tirhuta => n%"Tirh" | .Tangsa => n%"Tnsa" | .Todhri => n%"Todr" | .Tolong_Siki => n%"Tols" | .Toto => n%"Toto" | .Tulu_Tigalari => n%"Tutg" | .Ugaritic => n%"Ugar"
  | .Vai => n%"Vaii" | .Vithkuqi => n%"Vith" | .Warang_Citi => n%"Wara" | .Wancho => n%"Wcho" | .Old_Persian => n%"Xpeo" | .Cuneiform => n%"Xsux" | .Yezidi => n%"Yezi" | .Yi => n%"Yiii" | .Zanabazar_Square => n%"Zanb"
  | .Inherited => n%"Zinh" | .Common => n%"Zyyy" | .Unknown => n%"Zzzz"

/-- The general category of a code point. -/
def categoryOf (c : Nat) : Ecma.Name := nameOfCategory (reference.generalCategory c)

/-- Its script: “UAs must also include any ScriptExtensions.txt assignments in this mapping”, so that one which several scripts share and that has exactly one in its extensions is of that one. -/
def scriptOf (c : Nat) : Ecma.Name := match reference.scriptExtensions c with
  | [only] => nameOfScript only
  | _ => nameOfScript (reference.script c)

/-- Its East Asian width. -/
def widthOf (c : Nat) : Ecma.Name := nameOfWidth (reference.eastAsianWidth c)

/-- Whether it has the property `Default_Ignorable_Code_Point`. -/
def isIgnorable (c : Nat) : Bool := reference.isDefaultIgnorableCodePoint c

/-- What a code point of a text becomes in upper, lower or title case where it stands: “the full case mappings for Unicode characters, including any conditional casing rules”. Unicode has own ones for Lithuanian, Turkish and Azeri. -/
def mapped (text : List Nat) (index : Nat) (to : Unicode.LetterCase) (language : List Nat) : List Nat :=
  let small (unit : Nat) : Nat := if Nat.ble 0x41 unit && Nat.ble unit 0x5A then unit + 0x20 else unit
  let known : Option String := match (language.takeWhile fun unit => !Nat.beq unit 0x2D).map small with
    | [0x6C, 0x74] => some "lt"
    | [0x74, 0x72] => some "tr"
    | [0x61, 0x7A] => some "az"
    | _ => none
  match text.drop index with
  | c :: rest => reference.mapped to known (text.take index).reverse c rest
  | [] => []

/-- The full-width form of a code point: one whose `Decomposition_Mapping` is `<wide>` and this code point, or, for one with the tag `<narrow>`, its decomposition. A space becomes U+3000. Without one it stays. -/
def fullWidth (c : Nat) : Nat :=
  if c == 0x20 then 0x3000
  else if 0x21 ≤ c && c ≤ 0x7E then c + 0xFEE0
  else match reference.decompositionType c, reference.decompositionMapping c with
    | .Narrow, [wide] => wide
    | _, _ => match [0xFF5F, 0xFF60, 0xFFE0, 0xFFE1, 0xFFE2, 0xFFE3, 0xFFE4, 0xFFE5, 0xFFE6].find? fun wide => reference.decompositionType wide == .Wide && reference.decompositionMapping wide == [c] with
      | some wide => wide
      | none => c

end Web.Characters
