/* What FreeType makes of the embedded bitmaps of a font (spec 064 FR21), for `fonts-check compare bitmaps`: compiled with the pinned sources of FreeType by `bitmaps.rs`,
 * with the modules of `modules.h`. Each line that it reads is a string of JSON, `"<path>|<pixels per em>|<glyphs>|<1 for colors>"`, and each answer a line with a value for each
 * glyph from 0 on: null where FreeType has no bitmap, or its size, where it is for text across and down, and its pixels from the top, each as the strike has it: 0 or 1, of 4 or of
 * 16 grays, of 256, or red, green, blue and alpha in one number. FreeType's own way of choosing a strike is what it is compared as: the size of the strike itself. */

#include <ft2build.h>
#include FT_FREETYPE_H

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned long pixel(const FT_Bitmap *b, unsigned row, unsigned column) {
  const unsigned char *line = b->buffer + (long)row * b->pitch;
  switch (b->pixel_mode) {
  case FT_PIXEL_MODE_MONO: return (line[column / 8] >> (7 - column % 8)) & 1;
  case FT_PIXEL_MODE_GRAY2: return (line[column / 4] >> (6 - 2 * (column % 4))) & 3;
  case FT_PIXEL_MODE_GRAY4: return (line[column / 2] >> (4 - 4 * (column % 2))) & 15;
  case FT_PIXEL_MODE_BGRA: {
    const unsigned char *p = line + 4 * column;
    return ((unsigned long)p[2] << 24) | ((unsigned long)p[1] << 16) | ((unsigned long)p[0] << 8) | p[3];
  }
  default: return line[column];
  }
}

int main(void) {
  FT_Library library;
  if (FT_Init_FreeType(&library)) return 2;
  static char line[1 << 16];
  while (fgets(line, sizeof line, stdin)) {
    char *start = strchr(line, '"'), *end = strrchr(line, '"');
    if (!start || end == start) return 2;
    *end = 0;
    char *path = strtok(start + 1, "|");
    char *size = strtok(NULL, "|"), *count = strtok(NULL, "|"), *color = strtok(NULL, "|");
    if (!path || !size || !count || !color) return 2;
    unsigned glyphs = (unsigned)atoi(count);
    FT_Face face;
    int is_there = FT_New_Face(library, path, 0, &face) == 0;
    if (is_there && FT_Set_Pixel_Sizes(face, (FT_UInt)atoi(size), (FT_UInt)atoi(size))) {
      FT_Done_Face(face);
      is_there = 0;
    }
    putchar('[');
    for (unsigned g = 0; g < glyphs; g++) {
      if (g) putchar(',');
      if (!is_there || FT_Load_Glyph(face, g, atoi(color) ? FT_LOAD_COLOR : FT_LOAD_DEFAULT) || face->glyph->format != FT_GLYPH_FORMAT_BITMAP) {
        printf("null");
        continue;
      }
      const FT_Bitmap *b = &face->glyph->bitmap;
      const FT_Glyph_Metrics *m = &face->glyph->metrics;
      printf("{\"size\":[%u,%u],\"across\":[%ld,%ld,%ld],\"down\":[%ld,%ld,%ld],\"pixels\":[", b->width, b->rows, m->horiBearingX / 64, m->horiBearingY / 64,
             m->horiAdvance / 64, m->vertBearingX / 64, m->vertBearingY / 64, m->vertAdvance / 64);
      for (unsigned row = 0; row < b->rows; row++)
        for (unsigned column = 0; column < b->width; column++) printf(row || column ? ",%lu" : "%lu", pixel(b, row, column));
      printf("]}");
    }
    printf("]\n");
    fflush(stdout);
    if (is_there) FT_Done_Face(face);
  }
  FT_Done_FreeType(library);
  return 0;
}
