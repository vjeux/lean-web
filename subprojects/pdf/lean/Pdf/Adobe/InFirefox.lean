import Pdf.Adobe.Fonts

/-!
# The widths that Firefox's viewer has for a font without `Widths` (spec 070 FR17)

pdf.js 7.0.182 takes those of one of the 14 standard fonts, which are Adobe's, for a font with any name:
[`standard_fonts.js`](https://github.com/mozilla/pdf.js/blob/fc0822a07/src/core/standard_fonts.js) has the names that stand for one of them and the families with serifs, and
`getBaseFontMetrics` in [`evaluator.js`](https://github.com/mozilla/pdf.js/blob/fc0822a07/src/core/evaluator.js) chooses.
-/

namespace Pdf.Adobe

/-- Other names of the standard fonts. -/
def alsoKnownAs : Std.HashMap String String := .ofList <| ("ArialNarrow=Helvetica;ArialNarrow-Bold=Helvetica-Bold;ArialNarrow-BoldItalic=Helvetica-BoldOblique;\
  ArialNarrow-Italic=Helvetica-Oblique;ArialBlack=Helvetica;ArialBlack-Bold=Helvetica-Bold;ArialBlack-BoldItalic=Helvetica-BoldOblique;ArialBlack-Italic=Helvetica-Oblique;\
  Arial-Black=Helvetica;Arial-Black-Bold=Helvetica-Bold;Arial-Black-BoldItalic=Helvetica-BoldOblique;Arial-Black-Italic=Helvetica-Oblique;Arial=Helvetica;\
  Arial-Bold=Helvetica-Bold;Arial-BoldItalic=Helvetica-BoldOblique;Arial-Italic=Helvetica-Oblique;ArialMT=Helvetica;Arial-BoldItalicMT=Helvetica-BoldOblique;\
  Arial-BoldMT=Helvetica-Bold;Arial-ItalicMT=Helvetica-Oblique;Arial-BoldItalicMT-BoldItalic=Helvetica-BoldOblique;Arial-BoldMT-Bold=Helvetica-Bold;\
  Arial-ItalicMT-Italic=Helvetica-Oblique;ArialUnicodeMS=Helvetica;ArialUnicodeMS-Bold=Helvetica-Bold;ArialUnicodeMS-BoldItalic=Helvetica-BoldOblique;\
  ArialUnicodeMS-Italic=Helvetica-Oblique;Courier-BoldItalic=Courier-BoldOblique;Courier-Italic=Courier-Oblique;CourierNew=Courier;CourierNew-Bold=Courier-Bold;\
  CourierNew-BoldItalic=Courier-BoldOblique;CourierNew-Italic=Courier-Oblique;CourierNewPS-BoldItalicMT=Courier-BoldOblique;CourierNewPS-BoldMT=Courier-Bold;\
  CourierNewPS-ItalicMT=Courier-Oblique;CourierNewPSMT=Courier;Helvetica-BoldItalic=Helvetica-BoldOblique;Helvetica-Italic=Helvetica-Oblique;HelveticaLTStd-Bold=Helvetica-Bold;\
  Symbol-Bold=Symbol;Symbol-BoldItalic=Symbol;Symbol-Italic=Symbol;TimesNewRoman=Times-Roman;TimesNewRoman-Bold=Times-Bold;TimesNewRoman-BoldItalic=Times-BoldItalic;\
  TimesNewRoman-Italic=Times-Italic;TimesNewRomanPS=Times-Roman;TimesNewRomanPS-Bold=Times-Bold;TimesNewRomanPS-BoldItalic=Times-BoldItalic;\
  TimesNewRomanPS-BoldItalicMT=Times-BoldItalic;TimesNewRomanPS-BoldMT=Times-Bold;TimesNewRomanPS-Italic=Times-Italic;TimesNewRomanPS-ItalicMT=Times-Italic;\
  TimesNewRomanPSMT=Times-Roman;TimesNewRomanPSMT-Bold=Times-Bold;TimesNewRomanPSMT-BoldItalic=Times-BoldItalic;TimesNewRomanPSMT-Italic=Times-Italic".splitOn ";").filterMap fun pair => match pair.splitOn "=" with
  | [name, font] => some (name, font)
  | _ => none

def serifs : Std.HashSet String := .ofList ("Adobe Jenson;Adobe Text;Albertus;Aldus;Alexandria;Algerian;American Typewriter;Antiqua;Apex;Arno;Aster;Aurora;Baskerville;Bell;Bembo;\
  Bembo Schoolbook;Benguiat;Berkeley Old Style;Bernhard Modern;Berthold City;Bodoni;Bauer Bodoni;Book Antiqua;Bookman;Bordeaux Roman;Californian FB;Calisto;Calvert;Capitals;\
  Cambria;Cartier;Caslon;Catull;Centaur;Century Old Style;Century Schoolbook;Chaparral;Charis SIL;Cheltenham;Cholla Slab;Clarendon;Clearface;Cochin;Colonna;Computer Modern;\
  Concrete Roman;Constantia;Cooper Black;Corona;Ecotype;Egyptienne;Elephant;Excelsior;Fairfield;FF Scala;Folkard;Footlight;FreeSerif;Friz Quadrata;Garamond;Gentium;Georgia;\
  Gloucester;Goudy Old Style;Goudy Schoolbook;Goudy Pro Font;Granjon;Guardian Egyptian;Heather;Hercules;High Tower Text;Hiroshige;Hoefler Text;Humana Serif;Imprint;Ionic No. 5;\
  Janson;Joanna;Korinna;Lexicon;LiberationSerif;Liberation Serif;Linux Libertine;Literaturnaya;Lucida;Lucida Bright;Melior;Memphis;Miller;Minion;Modern;Mona Lisa;Mrs Eaves;\
  MS Serif;Museo Slab;New York;Nimbus Roman;NPS Rawlinson Roadway;NuptialScript;Palatino;Perpetua;Plantin;Plantin Schoolbook;Playbill;Poor Richard;Rawlinson Roadway;Renault;\
  Requiem;Rockwell;Roman;Rotis Serif;Sabon;Scala;Seagull;Sistina;Souvenir;STIX;Stone Informal;Stone Serif;Sylfaen;Times;Trajan;Trinité;Trump Mediaeval;Utopia;Vale Type;\
  Bitstream Vera;Vera Serif;Versailles;Wanted;Weiss;Wide Latin;Windsor;XITS".splitOn ";")

/-- The width of a glyph by its name in the font that stands for one with a name; in the fonts of a typewriter also of one without a name. -/
def widthInFirefox? (font name : String) : Option Nat :=
  let family := (font.splitOn "-").headD ""
  let plain := String.ofList ((font.toList.map fun c => if c == ',' || c == '_' then '-' else c).filter fun c => !c.isWhitespace)
  let plain := alsoKnownAs.getD plain plain
  let chosen := if isStandard plain then plain
    else if serifs.contains family || ((family.toLower).splitOn "serif").length > 1 then "Times-Roman" else "Helvetica"
  if chosen.startsWith "Courier" then some 600 else (standard? chosen).bind fun font => font.numbers[name]?.bind (font.widths[·]?)
where
  isStandard (name : String) : Bool := Font.isStandard name

/-- spec 070 FR17: names, families and a font of a typewriter. -/
def names_lead_to_widths : Bool :=
  widthInFirefox? "ArialMT" "a" == some 556 && widthInFirefox? "Times New Roman,Bold" "a" == some 500 && widthInFirefox? "Georgia" "a" == some 444
    && widthInFirefox? "OwnSerif" "a" == some 444 && widthInFirefox? "Anything" "a" == some 556 && widthInFirefox? "Courier New" "" == some 600 && widthInFirefox? "Symbol" "alpha" == some 631 && widthInFirefox? "Arial" "nothing" == none

#guard names_lead_to_widths

end Pdf.Adobe
