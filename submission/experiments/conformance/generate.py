"""Deterministic seeded generators of Markdown documents for differential testing.

Every document is a pure function of (seed, generator, index): its random source
is `random.Random(f"{seed}:{generator}:{index}")`, so any document of a run can be
regenerated on its own (`python3 generate.py SEED GENERATOR INDEX`)."""
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[3]
SPEC = ROOT / "test/spec.json"
MAX_CHARS = 200

# (a) Markdown-significant fragments.
TOKENS = [
    "a", "b", "c", "x", "foo", "bar", "A", "1", "2", "10", "0",
    " ", " ", " ", " ", "  ", "   ", "    ", "\t", "\n", "\n", "\n", "\n\n", "\r\n", "\r", "\0",
    "*", "*", "**", "***", "_", "_", "__", "`", "`", "``", "```", "~", "~~~",
    "[", "[", "]", "]", "(", ")", "<", ">", "> ", "!", "![", "](", "][", "[]",
    "#", "# ", "## ", "######", "#######", "-", "- ", "+", "+ ", "* ", "=", "===", "---", "___",
    "1.", "1. ", "2) ", "10. ", "0. ", "123456789. ", "1234567890. ",
    "\\", "\\\\", "\\*", "\\[", "\\`", "\\\n", ":", ": ", ".", ",", "\"", "'", "{", "}", "|", "^", "$", "%", "%20", "%zz", "?", "/", ";", "@",
    "&", "&amp;", "&lt;", "&copy;", "&nbsp;", "&ouml;", "&ngE;", "&AElig", "&x;", "&#", "&#35;", "&#x41;", "&#X22;", "&#0;",
    "&#9;", "&#10;", "&#13;", "&#32;", "&#xD800;", "&#x110000;", "&#1234567;", "&#12345678;",
    "http://x.y", "<http://a.b?c&d>", "<a+b:c>", "<a@b.com>", "<x@y>", "mailto:", "/url", "<u v>", "\"t\"", "'t'", "(t)",
    "[a]: ", "[a]: /u", "[a]", "[A]", "[b]", "[foo]", "[^a]",
    "<a>", "</a>", "<a href=\"x\">", "<b c='d' e>", "<br/>", "<!--", "-->", "<!-->", "<!--->", "<?", "?>", "<![CDATA[", "]]>",
    "<!X", "<!x", "<div>", "</div>", "<div", "<pre>", "</pre>", "<script>", "</script>", "<style>", "<textarea>", "<p>",
    "<search>", "<source>", "<h1>", "<table>", "<x-y>", "<a b=c>", "<a/b>", "<33>",
    "é", "α", "Α", "ß", "ẞ", "İ", "Σ", "σ", "ς", "ﬁ", "K", "あ", "漢", "😀", "𠮷",
    "\u00a0", "\u2003", "\u3000", "\u2028", "\u0085", "\u000b", "\u000c", "\u200b", "\ufeff", "\ufffd", "\x01", "\x7f",
    "。", "「", "€", "£", "§", "±", "©", "—", "“", "”", "𐄀",
]


def soup(rng, _spec):
    return "".join(rng.choice(TOKENS) for _ in range(rng.randint(1, 30)))


# (b) Mutation and splicing of the specification examples.
PREFIXES = ["> ", ">", "- ", "  ", "   ", "    ", "\t", "1. ", "* ", "# ", "\\", " "]


def mutate(rng, spec):
    doc = rng.choice(spec)
    for _ in range(rng.randint(1, 4)):
        op = rng.randrange(11)
        lines = doc.split("\n")
        at = rng.randrange(len(doc) + 1)
        width = rng.choice([1, 1, 1, 2, 3, 5, 10])
        if op == 0:
            doc = doc[:at] + doc[at + width:]
        elif op == 1:
            doc = doc[:at] + rng.choice(TOKENS) + doc[at:]
        elif op == 2:
            doc = doc[:at] + rng.choice(TOKENS) + doc[at + width:]
        elif op == 3:
            doc = doc[:at] + doc[at:at + width] * 2 + doc[at + width:]
        elif op == 4:
            other = rng.choice(spec)
            doc = doc[:at] + other[rng.randrange(len(other) + 1):]
        elif op == 5:
            other = rng.choice(spec).split("\n")
            i = rng.randrange(len(lines) + 1)
            lines[i:i] = other[:rng.randint(1, 4)]
            doc = "\n".join(lines)
        elif op == 6:
            prefix = rng.choice(PREFIXES)
            doc = "\n".join(prefix + l if l and rng.random() < 0.85 else l for l in lines)
        elif op == 7:
            i = rng.randrange(len(lines))
            lines[i] = rng.choice(PREFIXES) + lines[i]
            doc = "\n".join(lines)
        elif op == 8:
            rng.shuffle(lines)
            doc = "\n".join(lines)
        elif op == 9:
            doc = doc.replace("\n", rng.choice(["\r\n", "\r", "  \n", "\\\n", "\n\n", " \n"]))
        else:
            doc = doc.replace(" ", rng.choice(["\t", "  ", "\u00a0", ""]), rng.randint(1, 3))
    return doc


# (c) Structured nesting of blocks and inlines.
WORDS = ["a", "b", "foo", "bar", "1", "é", "α", "ß", "あ", "😀", "a.b", "x_y", "(z)", "\"q\"", "。"]
LABELS = ["a", "A", "foo", "Foo  Bar", "ß", "SS", "ẞ", "αγω", "ΑΓΩ", "İ", "a\\]", "*b*", "`c`", "a\nb", "1"]
ENTITIES = ["&amp;", "&copy;", "&nbsp;", "&#x41;", "&#0;", "&ouml;", "&quot;", "&#42;", "&#91;", "&unknown;", "&amp", "&#10;"]
DESTINATIONS = ["/u", "<a b>", "<>", "", "http://x.y/z?q=1&r=2", "a(b)c", "a\\)b", "/é α", "<a>b>", "%20%zz", "/\"'", "&ouml;",
                "[]", "`", "a\\\\b", "\\<", "<\\>>", "#f", "x|y^z{}"]
TITLES = ["", "", " \"t\"", " 't'", " (t)", " \"a &amp; <b>\"", " \"a\nb\"", " \"\\\"\"", "\n\"t\""]


def inline(rng, depth):
    if depth <= 0:
        return rng.choice(WORDS)
    kind = rng.randrange(17)
    inner = lambda: inlines(rng, depth - 1)
    if kind == 0:
        d = rng.choice(["*", "_"])
        return d + inner() + d
    if kind == 1:
        d = rng.choice(["**", "__"])
        return d + inner() + d
    if kind == 2:
        d = rng.choice(["*", "_"]) * rng.randint(1, 4)
        return d + inner() + rng.choice(["*", "_"]) * rng.randint(1, 4)
    if kind == 3:
        d = "`" * rng.randint(1, 3)
        pad = rng.choice(["", " ", "  ", "\n"])
        return d + pad + rng.choice([inner(), "`", "a``b", " "]) + pad + d
    if kind == 4:
        return "[" + inner() + "](" + rng.choice(DESTINATIONS) + rng.choice(TITLES) + ")"
    if kind == 5:
        return "![" + inner() + "](" + rng.choice(DESTINATIONS) + rng.choice(TITLES) + ")"
    if kind == 6:
        label = rng.choice(LABELS)
        return rng.choice(["[{0}]", "[{0}][]", "![{0}]", "[x][{0}]", "![x][{0}]", "[{0}] []", "[x] [{0}]"]).format(label)
    if kind == 7:
        return rng.choice(["<http://x.y/é?a=1&b=[c]>", "<a@b.co>", "<MAILTO:a@b>", "<ab:>", "<a:b>", "<http://a b>",
                           "<foo+@bar.example.com>", "<localhost:5001/foo>", "<http://`>"])
    if kind == 8:
        return rng.choice(["<a>", "</a >", "<b\nc=\"d\">", "<e f = g />", "<!-- h -->", "<?i?>", "<!J k>",
                           "<![CDATA[>&<]]>", "<a b='`'>", "<a href=\"*\">", "<m n=o:p>", "<a  \n>", "<a b=\"\\\"\">"])
    if kind == 9:
        return rng.choice(ENTITIES)
    if kind == 10:
        return "\\" + rng.choice("!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~a1 é\n")
    if kind == 11:
        return inner() + rng.choice(["  \n", "\\\n", " \n", "\n", "\t\n", "   \n"]) + inner()
    if kind == 12:
        return rng.choice(["\u00a0", "\u3000", "\u2003", "€", "。", "\t", "\0", "  ", "𐄀", "\u200b"]) + inner()
    if kind == 13:
        return inner() + rng.choice("*_`[]<>!&\\\"'()") + inner()
    return rng.choice(WORDS)


def inlines(rng, depth):
    return rng.choice(["", " ", " ", " "]).join(inline(rng, depth) for _ in range(rng.choice([1, 1, 2, 2, 3])))


def indent(text, first, rest):
    lines = text.split("\n")
    return "\n".join([first + lines[0]] + [rest + l for l in lines[1:]])


def block(rng, depth):
    kind = rng.randrange(13 if depth > 0 else 8)
    text = lambda: inlines(rng, 2)
    if kind == 0:
        return text()
    if kind == 1:
        return "#" * rng.randint(1, 7) + rng.choice([" ", "\t", "  ", ""]) + text() + rng.choice(["", " #", " ###", "#", " \\#", " # "])
    if kind == 2:
        return text() + "\n" + rng.choice(["", " ", "   "]) + rng.choice(["=", "-", "===", "---"]) + rng.choice(["", "  ", " x"])
    if kind == 3:
        return rng.choice(["***", "---", "___", " * * *", "- - -", "**  * **", "_ _ _ _", "--", "+++", "***\t"])
    if kind == 4:
        fence = rng.choice("`~") * rng.randint(3, 5)
        pad = " " * rng.randrange(4)
        info = rng.choice(["", "", "js", " py x", "language-c", "a&amp;b", "\\*", "`", "~", "é\u00a0f", "{.a}", "\tq", "\"<>\""])
        body = "\n".join(rng.choice(["", " ", "  ", "\t"]) + rng.choice([text(), "```", "~~~", "<a>", ""])
                         for _ in range(rng.randrange(3)))
        close = rng.choice([fence, fence, fence + " ", fence[:3], fence + fence[0], "", "  " + fence, fence + " x"])
        return pad + fence + info + "\n" + body + "\n" + pad + close
    if kind == 5:
        lead = rng.choice(["    ", "\t", "  \t", "     ", "      "])
        return "\n".join(lead + rng.choice([text(), "", "- a", "> b"]) for _ in range(rng.randint(1, 3)))
    if kind == 6:
        return rng.choice(["<div>", "<div\n", "<pre>", "<!--", "<?php", "<!DOCTYPE>", "<![CDATA[", "<a>", "</x>", "<script>",
                           "<table><tr>", "<del>", "</ins>", "<br/>", "<search>", "<source x>", "<textarea>", "  <hr", "<h2 a='b'>"]) \
            + rng.choice(["", "\n", " x", "\n*a*", "\n\n*a*"]) + text() \
            + rng.choice(["", "\n</div>", "</pre>", "-->", "?>", "]]>", "</script> *b*", "\n\n", "</textarea>"])
    if kind == 7:
        label = rng.choice(LABELS)
        dest = rng.choice(DESTINATIONS)
        return rng.choice(["", " ", "   "]) + "[" + label + "]:" + rng.choice([" ", "\n", "\t", "", "  \n "]) + dest \
            + rng.choice(TITLES) + rng.choice(["", "", " x", "  ", "\n\"u\""])
    body = blocks(rng, depth - 1)
    if kind in (8, 9):
        marker = rng.choice(["> ", "> ", ">", "  > ", ">\t"])
        if rng.random() < 0.3:  # lazy continuation lines
            return "\n".join(marker + l if i == 0 or rng.random() < 0.5 else l for i, l in enumerate(body.split("\n")))
        return "\n".join(marker + l for l in body.split("\n"))
    bullet = rng.choice(["-", "*", "+", "1.", "2)", "0.", "10.", "003."])
    items = []
    for i in range(rng.randint(1, 3)):
        marker = bullet if rng.random() < 0.9 else rng.choice(["-", "+", "1.", "1)"])
        gap = rng.choice([" ", " ", " ", "  ", "    ", "     ", "\t", ""])
        width = len(marker) + rng.choice([len(gap), len(gap), 1, 2, 0, 4])
        item = body if i == 0 else blocks(rng, depth - 1)
        first = rng.choice(["", " ", "  "]) + marker + gap
        if rng.random() < 0.1:  # an item starting with a blank line
            first = marker + "\n" + " " * width
        items.append(indent(item, first, " " * width))
    return rng.choice(["\n", "\n", "\n\n"]).join(items)


def blocks(rng, depth):
    out = block(rng, depth)
    for _ in range(rng.choice([0, 0, 1, 1, 2])):
        out += rng.choice(["\n", "\n", "\n\n", "\n \n"]) + block(rng, depth)
    return out


def structured(rng, _spec):
    doc = blocks(rng, rng.randint(1, 3))
    if rng.random() < 0.3:
        doc += "\n\n[" + rng.choice(LABELS) + "]: " + rng.choice(DESTINATIONS) + rng.choice(TITLES)
    if rng.random() < 0.5:
        doc += "\n"
    ending = rng.random()
    if ending < 0.08:
        doc = doc.replace("\n", "\r\n")
    elif ending < 0.12:
        doc = doc.replace("\n", "\r")
    elif ending < 0.16:
        doc = "".join(rng.choice(["\n", "\r\n", "\r"]) if c == "\n" else c for c in doc)
    if rng.random() < 0.08:
        at = rng.randrange(len(doc) + 1)
        doc = doc[:at] + rng.choice(["\0", "\t", "\ufeff", "&#x1F600;", "\u000c"]) + doc[at:]
    return doc


GENERATORS = {"soup": soup, "mutation": mutate, "structured": structured}


def spec_sources():
    return [row["markdown"] for row in json.loads(SPEC.read_text(encoding="utf-8"))]


def document(seed, generator, index, spec):
    """Document `index` of `generator` under `seed`, at most MAX_CHARS characters."""
    rng = random.Random(f"{seed}:{generator}:{index}")
    return GENERATORS[generator](rng, spec)[:MAX_CHARS]


if __name__ == "__main__":
    seed, generator, index = sys.argv[1:]
    print(repr(document(int(seed), generator, int(index), spec_sources())))
