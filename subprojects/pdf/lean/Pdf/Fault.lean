import Images.Jpeg.State

/-!
# What is wrong with a file

Reading by the standard ends at the first thing that the standard doesn't allow and that leaves open what is meant. What viewers do with
such a file is their own, and is not here yet (spec 070 FR4).
-/

namespace Pdf

/-- Why the filter for JPEG does not take an image (7.4.8). -/
inductive JpegRefusal where
  /-- It has no frame, or several. -/
  | frames
  /-- A frame of another kind than the filter takes: its process, its precision, its components or its number of lines. -/
  | frame
  /-- Several scans of a frame that is not progressive. -/
  | scans
  /-- A marker that the filter doesn't know. -/
  | marker (marker : Images.Gen.Jpeg.Marker)
  /-- What ended its decoding by ITU-T T.81, or what else is wrong with it there. -/
  | stop (why : Images.Jpeg.Stop)
  | problem (what : Images.Jpeg.Problem)
deriving Repr, DecidableEq

/-- What the text doesn't allow, with its clause. -/
inductive Wrong where
  /-- A literal string without its last parenthesis (7.3.4.2). -/
  | openString
  /-- `)` without its other half. -/
  | parenthesis
  /-- A character that is no digit in a hexadecimal string, or no end of it (7.3.4.3). -/
  | hexadecimal
  /-- `#` in a name without two hexadecimal digits behind it (7.3.5). -/
  | nameEscape
  /-- The character 0 in a name (7.3.5). -/
  | nullInName
  /-- `>` that closes nothing. -/
  | angle
  /-- An array or a dictionary that is not closed (7.3.6, 7.3.7), at the place where it begins. -/
  | openArray
  | openDictionary
  /-- `]` or `>>` that closes something else, or nothing. -/
  | bracket
  /-- A key that is no name, or one without a value (7.3.7). -/
  | key
  /-- Two entries with one key (7.3.7). -/
  | keyTwice (key : String)
  /-- A word that means nothing there. -/
  | word (word : String)
  /-- No object where one has to be, or several (7.3.10). -/
  | object
  /-- A file without its first line (7.5.2), or without its last three (7.5.5). -/
  | header
  | fileEnd
  /-- An object that is not where a section says that this one is (7.5.4). -/
  | otherNumber (number : Nat)
  /-- An object stream that is none (7.5.7). -/
  | objectStream
  /-- A node of a tree that is none, or is there twice (7.7.3, 7.9.6). -/
  | node
  /-- A stream whose data are not as long as its dictionary says (7.3.8.2). -/
  | length
  /-- A cross-reference section, which is not where it has to be or is none (7.5.4, 7.5.8). -/
  | section
  /-- An entry of one, or the line before some of them. -/
  | entry
  /-- Two entries for one object in a section. -/
  | numberTwice (number : Nat)
  /-- A trailer that is none (7.5.5). -/
  | trailer
  /-- An entry of a trailer that is not there and has to be, or that is of another type than it has to be (tables 15 and 19). -/
  | trailerEntry (key : String)
  /-- A section that leads back to one that led to it. -/
  | circle
  /-- What a filter can't decode (7.4). The place is one in the data of the stream. -/
  | data
  /-- Data that end before they say so (7.4). -/
  | dataEnd
  /-- An image in JPEG that the filter doesn't take, or that is none (7.4.8). -/
  | jpeg (why : JpegRefusal)
  /-- What ITU-T T.88 doesn't allow in the data of JBIG2 (7.4.7), with its section. -/
  | jbig2 (part : String)
  /-- What ITU-T T.800 doesn't allow in the data of JPEG 2000 (7.4.9), with its section. -/
  | jpeg2000 (part : String)
  /-- A filter that the standard does not have (table 6). -/
  | filter (name : String)
  /-- An encryption dictionary that is none, or data that are encrypted otherwise than it says (7.6). -/
  | encryption
  /-- Permissions that are not the ones that the file was encrypted with (7.6.4.4.12). -/
  | permissions
  /-- A dictionary that is none of a function (7.10). -/
  | function
  /-- A program of a function that is none (7.10.5). -/
  | program
  /-- What stands for a color space and is none (8.6). -/
  | colorSpace
  /-- A name that the resources of a content stream do not have (7.8.3). -/
  | resource (name : String)
  /-- An operator that no content stream has (7.8.2), or one with other operands than it takes. -/
  | operator (name : String)
  | operands (operator : String)
  /-- An operator that can't stand where it does (8.2, Figure 9), and a pair of them without its other half. -/
  | misplaced (operator : String)
  /-- Fewer numbers than a color space has components (8.6.8). -/
  | fewNumbers (operator : String)
  | unbalanced (operator : String)
  /-- A pattern (8.7), a shading (8.7.4), an image (8.9), a form (8.10) or a soft mask (11.6.5) that is none. -/
  | pattern
  | shading
  | image
  | form
  | softMask
  /-- Optional content that is none (8.11). -/
  | optionalContent
  /-- A font that is none, or a part of one (clause 9). -/
  | font
  /-- This in the data of a stream, by its number. The place is one in its data, behind its filters. -/
  | inStream (stream : Nat) (wrong : Wrong)
  /-- This in an object, by its number. -/
  | inObject (number : Nat) (wrong : Wrong)
deriving Repr, DecidableEq, Inhabited

structure Fault where
  /-- Which byte, counted from 0. -/
  place : Nat
  wrong : Wrong
deriving Repr, DecidableEq, Inhabited

/-- What a part of a file is, and the place behind it. -/
abbrev Read (α : Type) := Except Fault (α × Nat)

/-- Why there is no answer. -/
inductive Stop where
  /-- The file is wrong. -/
  | wrong (fault : Fault)
  /-- Nobody has built that yet, by its name and its clause. -/
  | unsupported (what : String)
  /-- It would need more than whoever asked allows. -/
  | limit (what : String)
  /-- The file opens with a password only, and there was none, or none of its own (7.6.4.1). -/
  | password
deriving Repr, DecidableEq, Inhabited

instance : MonadLift (Except Fault) (Except Stop) := ⟨Except.mapError .wrong⟩

/-- What whoever reads a file allows it to need. The standard has no such limits (C.1: 0xa9177df5), and says that every reader has some
(0xc291345c, 0x71d9a1b0). -/
structure Limits where
  /-- How many bytes a stream can have when a filter of it is undone. -/
  data : Nat := 2 ^ 30
  /-- How many arrays and dictionaries can be in each other, and how many functions, and expressions of one. -/
  depth : Nat := 1000
  /-- How many functions a function can have in it. -/
  functions : Nat := 10000
  /-- How many operators a page can run across all of its content streams together. -/
  operators : Nat := 10000000
  /-- How many things there can be that are in each other, such as the elements of a structure, beyond the number of objects that the file
  has: one that stands at several places is there as often. -/
  parts : Nat := 10000000
deriving Repr, DecidableEq

end Pdf
