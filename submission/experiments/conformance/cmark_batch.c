/* Batch driver for libcmark: one Base64 UTF-8 document per stdin line, one
 * Base64 HTML per stdout line (the protocol of `cli/Main.scala --batch`).
 * Raw HTML and every link destination are kept (CMARK_OPT_UNSAFE). */
#define _GNU_SOURCE
#include <cmark.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char ALPHABET[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static int value(int c) {
  const char *p = c ? strchr(ALPHABET, c) : NULL;
  return p ? (int)(p - ALPHABET) : -1;
}

static size_t decode(const char *in, size_t len, char *out) {
  size_t n = 0;
  unsigned long acc = 0;
  int bits = 0;
  for (size_t i = 0; i < len; i++) {
    int v = value((unsigned char)in[i]);
    if (v < 0)
      break;
    acc = ((acc << 6) | (unsigned long)v) & 0xffffff;
    bits += 6;
    if (bits >= 8) {
      bits -= 8;
      out[n++] = (char)((acc >> bits) & 0xff);
    }
  }
  return n;
}

static void encode(const unsigned char *in, size_t len) {
  for (size_t i = 0; i < len; i += 3) {
    unsigned long a = (unsigned long)in[i] << 16;
    if (i + 1 < len)
      a |= (unsigned long)in[i + 1] << 8;
    if (i + 2 < len)
      a |= in[i + 2];
    putchar(ALPHABET[(a >> 18) & 63]);
    putchar(ALPHABET[(a >> 12) & 63]);
    putchar(i + 1 < len ? ALPHABET[(a >> 6) & 63] : '=');
    putchar(i + 2 < len ? ALPHABET[a & 63] : '=');
  }
  putchar('\n');
}

int main(void) {
  char *line = NULL;
  size_t cap = 0;
  ssize_t got;
  if (strcmp(cmark_version_string(), "0.31.2") != 0) {
    fprintf(stderr, "unexpected libcmark %s\n", cmark_version_string());
    return 1;
  }
  while ((got = getline(&line, &cap, stdin)) != -1) {
    char *doc = malloc((size_t)got + 1);
    size_t n = decode(line, (size_t)got, doc);
    char *html = cmark_markdown_to_html(doc, n, CMARK_OPT_UNSAFE);
    encode((const unsigned char *)html, strlen(html));
    free(html);
    free(doc);
  }
  free(line);
  return 0;
}
