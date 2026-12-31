# Bitmaps that show something else

`images/bmp` has 357 files with what somebody says of them, and 41 more of which nobody says anything. BMP Suite 2.8 has a picture for each of its files that is not broken on purpose, Firefox 162.0.2 has one for each file of its reference tests, the crate `image` has one or says that a file is broken, and Wuffs has a sum. All but the following do as each of these says, by the rules of whoever says it: Microsoft's pages, or the pinned browser.

## Forms that no page and no browser has (3)

| File | What it has | Who shows it |
|---|---|---|
| `bmpsuite/q/pal1huffmsb.bmp` | rows in the coding of fax machines (Huffman 1D), from OS/2 | none of the three pinned browsers |
| `bmpsuite/q/rgba64.bmp` | 64 bits for a pixel, from GDI+ | none of them |
| `bmpsuite/x/ba-bm.bmp` | an array of bitmaps, which begins with `BA`, from OS/2 | none of them |

Microsoft's pages on bitmaps have none of them, and spec 066 FR6 asks for what browsers show.

## Numbers that a file does not have (1)

`bmpsuite/q/rgb32-111110.bmp` has 11, 11 and 10 bits for the colors. BMP Suite shows the picture beside it that has 8 bits for each, from which both were made. In 128 of 8,128 pixels the nearest number with 8 bits to the one in the file is another one than there, by 1: 357 of 2,047 is 44.47 of 255, and that picture has 45. Firefox's own list allows 1,408 pixels to be off by 1 there.
