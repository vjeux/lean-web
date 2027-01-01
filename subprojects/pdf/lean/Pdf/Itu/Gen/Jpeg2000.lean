namespace Pdf.Jpeg2000.Gen

/-- The markers by their symbols (T.800, table A.2). -/
inductive Marker where
  | SOC | SOT | SOD | EOC | SIZ | PRF | CAP | COD | COC | RGN | QCD | QCC | POC | TLM | PLM | PLT | PPM | PPT | SOP | EPH | CRG | COM
deriving Repr, DecidableEq, Inhabited

/-- Whether a header has to have a marker, can have it, or can't. -/
inductive Need where
  | required
  | optional
  | notAllowed
deriving Repr, DecidableEq, Inhabited

/-- The code of each marker, and whether the main header and that of a tile-part have it (T.800, table A.2). -/
def markers : List (Marker × Nat × Need × Need) := [
  (.SOC, 0xFF4F, .required, .notAllowed), (.SOT, 0xFF90, .notAllowed, .required), (.SOD, 0xFF93, .notAllowed, .required),
  (.EOC, 0xFFD9, .notAllowed, .notAllowed), (.SIZ, 0xFF51, .required, .notAllowed), (.PRF, 0xFF56, .optional, .notAllowed),
  (.CAP, 0xFF50, .optional, .notAllowed), (.COD, 0xFF52, .required, .optional), (.COC, 0xFF53, .optional, .optional),
  (.RGN, 0xFF5E, .optional, .optional), (.QCD, 0xFF5C, .required, .optional), (.QCC, 0xFF5D, .optional, .optional),
  (.POC, 0xFF5F, .optional, .optional), (.TLM, 0xFF55, .optional, .notAllowed), (.PLM, 0xFF57, .optional, .notAllowed),
  (.PLT, 0xFF58, .notAllowed, .optional), (.PPM, 0xFF60, .optional, .notAllowed), (.PPT, 0xFF61, .notAllowed, .optional),
  (.SOP, 0xFF91, .notAllowed, .notAllowed), (.EPH, 0xFF92, .notAllowed, .notAllowed), (.CRG, 0xFF63, .optional, .notAllowed),
  (.COM, 0xFF64, .optional, .optional)]

/-- The parameters of marker segments and boxes whose values are ranges, by their names (T.800, tables A.5 to A.43 and I.1 to I.25). -/
inductive Parameter where
  | Lsot | Isot | Psot | TPsot | Lsiz | Xsiz | Ysiz | XOsiz | YOsiz | XTsiz | YTsiz | XTOsiz | YTOsiz | Csiz | XRsiz | YRsiz
  | Lcod | Lcoc | Ccoc | Lrgn | Crgn | Lqcd | Lqcc | Cqcc | Lpoc | RSpoc | CSpoc | LYEpoc | Ltlm | Ztlm | Lplm | Zplm
  | Nplm | Lplt | Zplt | Lppm | Zppm | Nppm | Lppt | Zppt | Lsop | Nsop | Lcrg | Xcrg | Ycrg | Lcom | Ccom | Lcap
  | Lprf | N | Cn | Typ | Asoc | NU | VERS | FLAG | LBox | BR | MinV | CL | HEIGHT | WIDTH | NC | C
  | Unk | IPR | METH | PREC | APPROX | NE | NPC | CMP | MTYP | PCOL | VRcN | VRcD | HRcN | HRcD | VRdN | VRdD
  | HRdN | HRdD
deriving Repr, DecidableEq, Inhabited

/-- The least and the largest value of each range. -/
def Parameter.ranges : Parameter → List (Nat × Nat)
  | .Lsot => [(10, 10)]
  | .Isot => [(0, 65534)]
  | .Psot => [(0, 0), (14, 4294967295)]
  | .TPsot => [(0, 254)]
  | .Lsiz => [(41, 49190)]
  | .Xsiz => [(1, 4294967295)]
  | .Ysiz => [(1, 4294967295)]
  | .XOsiz => [(0, 4294967294)]
  | .YOsiz => [(0, 4294967294)]
  | .XTsiz => [(1, 4294967295)]
  | .YTsiz => [(1, 4294967295)]
  | .XTOsiz => [(0, 4294967294)]
  | .YTOsiz => [(0, 4294967294)]
  | .Csiz => [(1, 16384)]
  | .XRsiz => [(1, 255)]
  | .YRsiz => [(1, 255)]
  | .Lcod => [(12, 45)]
  | .Lcoc => [(9, 43)]
  | .Ccoc => [(0, 255)]
  | .Lrgn => [(5, 6)]
  | .Crgn => [(0, 255)]
  | .Lqcd => [(4, 197)]
  | .Lqcc => [(5, 199)]
  | .Cqcc => [(0, 255)]
  | .Lpoc => [(9, 65535)]
  | .RSpoc => [(0, 32)]
  | .CSpoc => [(0, 255)]
  | .LYEpoc => [(1, 65535)]
  | .Ltlm => [(6, 65535)]
  | .Ztlm => [(0, 255)]
  | .Lplm => [(4, 65535)]
  | .Zplm => [(0, 255)]
  | .Nplm => [(0, 255)]
  | .Lplt => [(4, 65535)]
  | .Zplt => [(0, 255)]
  | .Lppm => [(7, 65535)]
  | .Zppm => [(0, 255)]
  | .Nppm => [(0, 4294967295)]
  | .Lppt => [(4, 65535)]
  | .Zppt => [(0, 255)]
  | .Lsop => [(4, 4)]
  | .Nsop => [(0, 65535)]
  | .Lcrg => [(6, 65534)]
  | .Xcrg => [(0, 65535)]
  | .Ycrg => [(0, 65535)]
  | .Lcom => [(5, 65535)]
  | .Ccom => [(0, 255)]
  | .Lcap => [(8, 70)]
  | .Lprf => [(4, 65534)]
  | .N => [(1, 65535)]
  | .Cn => [(0, 65535)]
  | .Typ => [(0, 65535)]
  | .Asoc => [(0, 65535)]
  | .NU => [(0, 65535)]
  | .VERS => [(0, 0)]
  | .FLAG => [(0, 0)]
  | .LBox => [(0, 0), (1, 1), (8, 4294967295)]
  | .BR => [(0, 4294967295)]
  | .MinV => [(0, 0)]
  | .CL => [(0, 4294967295)]
  | .HEIGHT => [(1, 4294967295)]
  | .WIDTH => [(1, 4294967295)]
  | .NC => [(1, 16384)]
  | .C => [(7, 7)]
  | .Unk => [(0, 1)]
  | .IPR => [(0, 1)]
  | .METH => [(1, 2)]
  | .PREC => [(0, 0)]
  | .APPROX => [(0, 0)]
  | .NE => [(1, 1024)]
  | .NPC => [(1, 255)]
  | .CMP => [(0, 16384)]
  | .MTYP => [(0, 1)]
  | .PCOL => [(0, 255)]
  | .VRcN => [(1, 65535)]
  | .VRcD => [(1, 65535)]
  | .HRcN => [(1, 65535)]
  | .HRcD => [(1, 65535)]
  | .VRdN => [(1, 65535)]
  | .VRdD => [(1, 65535)]
  | .HRdN => [(1, 65535)]
  | .HRdD => [(1, 65535)]

/-- The four kinds of sub-bands (F.3.1): how each was filtered from left to right, and then from top to bottom. -/
inductive Kind where
  | LL
  | HL
  | LH
  | HH
deriving Repr, DecidableEq, Inhabited

/-- Where the coefficients of a kind stand among those of all four (T.800, table B.1), and the exponent of their gain (table E.1). -/
def kinds : List (Kind × Nat × Nat × Nat) := [(.LL, 0, 0, 0), (.HL, 1, 0, 1), (.LH, 0, 1, 1), (.HH, 1, 1, 2)]

/-- The words for a number of coding passes: from which number on and up to which, how many bits say so, these bits, and how many follow that count on
(T.800, table B.4). -/
def passes : List (Nat × Nat × Nat × Nat × Nat) := [
  (1, 1, 1, 0b0, 0), (2, 2, 2, 0b10, 0), (3, 3, 4, 0b1100, 0), (4, 4, 4, 0b1101, 0),
  (5, 5, 4, 0b1110, 0), (6, 36, 4, 0b1111, 5), (37, 164, 9, 0b111111111, 7)]

/-- The labels of the contexts for significance (T.800, table D.1): the first line that fits. Each has the least and the largest sum of the significant
neighbors to the sides, above and below, and at the corners: for LL and LH, for HL, and for HH, where the first two sums are one. -/
def significance : List (Nat × ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat))) := [
  (8, ((2, 2), (0, 9), (0, 9)), ((0, 9), (2, 2), (0, 9)), ((0, 9), (3, 9))),
  (7, ((1, 1), (1, 9), (0, 9)), ((1, 9), (1, 1), (0, 9)), ((1, 9), (2, 2))),
  (6, ((1, 1), (0, 0), (1, 9)), ((0, 0), (1, 1), (1, 9)), ((0, 0), (2, 2))),
  (5, ((1, 1), (0, 0), (0, 0)), ((0, 0), (1, 1), (0, 0)), ((2, 9), (1, 1))),
  (4, ((0, 0), (2, 2), (0, 9)), ((2, 2), (0, 0), (0, 9)), ((1, 1), (1, 1))),
  (3, ((0, 0), (1, 1), (0, 9)), ((1, 1), (0, 0), (0, 9)), ((0, 0), (1, 1))),
  (2, ((0, 0), (0, 0), (2, 9)), ((0, 0), (0, 0), (2, 9)), ((2, 9), (0, 0))),
  (1, ((0, 0), (0, 0), (1, 1)), ((0, 0), (0, 0), (1, 1)), ((1, 1), (0, 0))),
  (0, ((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0)))]

/-- What two neighbors on both sides give together, by the signs of those that are significant (T.800, table D.2). -/
def contributions : List (Int × Int × Int) := [
  (1, 1, 1), ((-1), 1, 0), (0, 1, 1), (1, (-1), 0), ((-1), (-1), (-1)),
  (0, (-1), (-1)), (1, 0, 1), ((-1), 0, (-1)), (0, 0, 0)]

/-- The label of the context for a sign, and the bit that turns it round, by what the neighbors to the sides and those above and below give
(T.800, table D.3). -/
def signs : List (Int × Int × Nat × Nat) := [
  (1, 1, 13, 0), (1, 0, 12, 0), (1, (-1), 11, 0), (0, 1, 10, 0), (0, 0, 9, 0),
  (0, (-1), 10, 1), ((-1), 1, 11, 1), ((-1), 0, 12, 1), ((-1), (-1), 13, 1)]

/-- The label of the context for a further bit: by the sum of all significant neighbors, and by whether it is the first such bit (T.800, table D.4). -/
def refinement : List ((Nat × Nat) × Bool × Nat) := [((0, 9), false, 16), ((1, 9), true, 15), ((0, 0), true, 14)]

/-- The first estimates (T.800, table D.7), for each of which 0 is more probable: of the context for equal chances, of that for runs, of the label 0, and of
all others. -/
def firstUniform : Nat := 46
def firstRun : Nat := 3
def firstZero : Nat := 4
def firstOther : Nat := 0

/-- The parameters of the 9-7 filter, as whole numbers of 10^-15 (T.800, table F.4). -/
def alpha : Int := -1586134342059924
def beta : Int := -52980118572961
def gamma : Int := 882911075530934
def delta : Int := 443506852043971
def K : Int := 1230174104914001

/-- By how many values at least a signal goes on, to the left and to the right, with an even end and with an odd one, for the 5-3 and for the 9-7 filter:
for the inverse transform (T.800, tables F.2, F.3) and for the other one (tables F.8, F.9). -/
def inverseExtension : ((Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat)) := (((1, 3), (2, 4)), ((2, 4), (1, 3)))
def forwardExtension : ((Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat)) := (((2, 4), (1, 3)), ((1, 3), (2, 4)))

/-- The irreversible transform of three components, a row for each that comes out (T.800, equations G-9 to G-11), and its inverse (G-12 to G-14). -/
def forwardComponents : List (Rat × Rat × Rat) := [(0.299, 0.587, 0.114), (-0.16875, -0.331260, 0.5), (0.5, -0.41869, -0.08131)]
def inverseComponents : List (Rat × Rat × Rat) := [(1, 0, 1.402), (1, -0.34413, -0.71414), (1, 1.772, 0)]

/-- The boxes by their types (T.800, table I.2). -/
inductive Box where
  | jP | ftyp | jp2h | ihdr | bpcc | colr | pclr | cmap | cdef | res | resc | resd | jp2c | jp2i | xml | uuid | uinf | ulst | url
deriving Repr, DecidableEq, Inhabited

/-- The four characters of each type as a number. -/
def boxes : List (Box × Nat) := [
  (.jP, 0x6A502020), (.ftyp, 0x66747970), (.jp2h, 0x6A703268), (.ihdr, 0x69686472), (.bpcc, 0x62706363), (.colr, 0x636F6C72),
  (.pclr, 0x70636C72), (.cmap, 0x636D6170), (.cdef, 0x63646566), (.res, 0x72657320), (.resc, 0x72657363), (.resd, 0x72657364),
  (.jp2c, 0x6A703263), (.jp2i, 0x6A703269), (.xml, 0x786D6C20), (.uuid, 0x75756964), (.uinf, 0x75696E66), (.ulst, 0x756C7374),
  (.url, 0x75726C20)]

/-! ## What T.801 adds -/

/-- The markers that it adds, by their symbols (T.801, table A.19). -/
inductive Extension where
  | DCO | VMS | DFS | ADS | ATK | CBD | MCT | MCC | MCO | NLT | QPD | QPC | RLT
deriving Repr, DecidableEq, Inhabited

/-- The code of each, and whether the main header and that of a tile-part can have it (T.801, table A.19). -/
def extensions : List (Extension × Nat × Need × Need) := [
  (.DCO, 0xFF70, .optional, .optional), (.VMS, 0xFF71, .optional, .optional), (.DFS, 0xFF72, .optional, .optional),
  (.ADS, 0xFF73, .optional, .optional), (.ATK, 0xFF79, .optional, .optional), (.CBD, 0xFF78, .optional, .optional),
  (.MCT, 0xFF74, .optional, .optional), (.MCC, 0xFF75, .optional, .optional), (.MCO, 0xFF77, .optional, .optional),
  (.NLT, 0xFF76, .optional, .optional), (.QPD, 0xFF5A, .optional, .optional), (.QPC, 0xFF5B, .optional, .optional),
  (.RLT, 0xFF94, .notAllowed, .optional)]

/-- The parameters of its marker segments for arrays and curves whose values are ranges, by their names (T.801, tables A.29 to A.41). -/
inductive MoreParameter where
  | Lcbd | Lmct | Zmct | Lmcc | Zmcc | Imcc | Omcc | Lmco | Nmco | Imco | Lnlt
deriving Repr, DecidableEq, Inhabited

/-- The least and the largest value of each range. -/
def MoreParameter.ranges : MoreParameter → List (Nat × Nat)
  | .Lcbd => [(5, 16388)]
  | .Lmct => [(6, 65535)]
  | .Zmct => [(0, 65535)]
  | .Lmcc => [(5, 65535)]
  | .Zmcc => [(0, 65535)]
  | .Imcc => [(0, 255)]
  | .Omcc => [(0, 4294967295)]
  | .Lmco => [(3, 258)]
  | .Nmco => [(0, 255)]
  | .Imco => [(0, 255)]
  | .Lnlt => [(12, 65535)]

/-- The boxes that it adds and that say what an image is, by their types (T.801, table M.13). -/
inductive MoreBox where
  | jpch | jplh | cgrp | opct | creg | ftbl | flst | cref | mdat
deriving Repr, DecidableEq, Inhabited

/-- The four characters of each type as a number. -/
def moreBoxes : List (MoreBox × Nat) := [
  (.jpch, 0x6A706368), (.jplh, 0x6A706C68), (.cgrp, 0x63677270), (.opct, 0x6F706374), (.creg, 0x63726567), (.ftbl, 0x6674626C),
  (.flst, 0x666C7374), (.cref, 0x63726566), (.mdat, 0x6D646174)]

/-- The illuminants that a color in CIELab can be measured under, and the four bytes that stand for each (T.801, table M.29). -/
def illuminants : List (String × Nat) := [
  ("D50", 0x00443530), ("D65", 0x00443635), ("D75", 0x00443735), ("SA", 0x00005341), ("SC", 0x00005343), ("F2", 0x00004632),
  ("F7", 0x00004637), ("F11", 0x00463131)]

end Pdf.Jpeg2000.Gen
