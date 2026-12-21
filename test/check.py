"""Exercise the Scala CLI and both machine exports against the pinned corpus."""
from base64 import b64encode, b64decode
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"
JAR = BUILD / "CommonMark-HOL.jar"
CLI = ["java", "-Xmx640m", "-jar", JAR]
MACHINE = ["java", "-Xmx640m", "-Xss8m", "-cp",
           os.pathsep.join(map(str, [BUILD / "check.jar", JAR])), "Check"]


def corpus():
    raw = (ROOT / "test/spec.json").read_bytes()
    digest = (ROOT / "test/spec.sha256").read_text().split()[0]
    rows = json.loads(raw)
    if sha256(raw).hexdigest() != digest or [r["example"] for r in rows] != list(range(1, 653)):
        raise SystemExit("CommonMark corpus does not match the pinned 652 examples")
    return [(f'{r["example"]} {r["section"]}', r["markdown"], r["html"]) for r in rows]


def encode(sources):
    return b"".join(b64encode(src.encode()) + b"\n" for src in sources)


def check(name, command, cases, *options):
    wire = encode(src for _, src, _ in cases)
    result = subprocess.run([*command, "--batch", *options], input=wire,
                            stdout=subprocess.PIPE, check=True)
    lines = result.stdout.splitlines()
    if len(lines) != len(cases):
        raise SystemExit(f"{name}: expected {len(cases)} results, got {len(lines)}")
    for (label, src, expected), line in zip(cases, lines):
        actual = b64decode(line, validate=True)
        if actual != expected.encode():
            raise SystemExit(f"{name} {label}: {src!r} produced {actual!r}, expected {expected!r}")
    print(f"{name} | {len(lines)}/{len(cases)} exact HTML", flush=True)


LONG = [
    ("plain", "a"*30000, "<p>"+"a"*30000+"</p>\n"),
    ("paragraphs", "hi\n\n"*5000, "<p>hi</p>\n"*5000),
    ("escapes", "\\*"*10000, "<p>"+"*"*10000+"</p>\n"),
    ("blank", "\n"*16000, ""),
    ("indented", "    code\n"*5000, "<pre><code>"+"code\n"*5000+"</code></pre>\n"),
    ("quote", "> "*300+"abc", "<blockquote>\n"*300+"<p>abc</p>\n"+"</blockquote>\n"*300),
    ("softbreaks", "a\n"*5000, "<p>"+"a\n"*4999+"a</p>\n"),
    ("list", "- x\n"*5000, "<ul>\n"+"<li>x</li>\n"*5000+"</ul>\n"),
    ("run", "*"*20000+"!", "<p>"+"*"*20000+"!</p>\n"),
    ("unicode", "あ😀"*10000, "<p>"+"あ😀"*10000+"</p>\n"),
]

REGRESSIONS = [
    ("", ""),
    ("[" * 512, "<p>" + "[" * 512 + "</p>\n"),
    ("> " * 96 + "x", "<blockquote>\n" * 96 + "<p>x</p>\n" + "</blockquote>\n" * 96),
    ("*" * 128 + "a" + "*" * 128, "<p>" + "<strong>" * 64 + "a" + "</strong>" * 64 + "</p>\n"),
    ("[a]\n\n" + "".join(f"[a]: /{i}\n" for i in range(128)),
     '<p><a href="/0">a</a></p>\n'),
    ("[a [b](u) c](v)", '<p>[a <a href="u">b</a> c](v)</p>\n'),
]

BOUNDARY_CASES = [
    ("empty", "", ""),
    ("emphasis", "*x*", "<p><em>x</em></p>\n"),
    ("first reference definition", "[x][a]\n\n[a]: /first\n[a]: /second",
     '<p><a href="/first">x</a></p>\n'),
    ("NUL", "a\0b", "<p>a\ufffdb</p>\n"),
    ("CRLF", "a\r\nb\r\n\r\nc\r\n", "<p>a\nb</p>\n<p>c</p>\n"),
    ("non-BMP", "a😀𠮷b", "<p>a😀𠮷b</p>\n"),
    ("nested images", "![outer ![inner](/inner)](/outer)",
     '<p><img src="/outer" alt="outer inner" /></p>\n'),
    ("missing reference", "[x][missing]", "<p>[x][missing]</p>\n"),
    ("unclosed link destination", "[x](/url", "<p>[x](/url</p>\n"),
]

REFERENCE_EXPANSIONS = [
    (f"reference expansion {m}",
     " ".join(["[a]"] * m) + "\n\n[a]: /" + "a" * m,
     "<p>" + " ".join([f'<a href="/{"a" * m}">a</a>'] * m) + "</p>\n")
    for m in (1, 2, 5, 10, 64)
]


def smoke_cli(command):
    src = "[x][a]\n\n[a]: /first\n[a]: /second"
    expected = b'<p><a href="/first">x</a></p>\n'
    for options in ([], ["--check"]):
        result = subprocess.run([*command, *options], input=src.encode(),
                                stdout=subprocess.PIPE, check=True)
        if result.stdout != expected:
            raise SystemExit(f"stdin {options}: got {result.stdout!r}, expected {expected!r}")
    trees = []
    for source in ("", "*x*"):
        result = subprocess.run([*command, "--tree"], input=source.encode(),
                                stdout=subprocess.PIPE, check=True)
        if not result.stdout.strip():
            raise SystemExit(f"--tree produced no output for {source!r}")
        trees.append(result.stdout)
    if trees[0] == trees[1]:
        raise SystemExit("--tree produced the same output for empty input and emphasis")


if __name__ == "__main__":
    spec = corpus()
    command = sys.argv[1:] or CLI
    regressions = [(i, src, html) for i, (src, html) in enumerate(REGRESSIONS, 1)]
    check("CommonMark 0.31.2", command, spec, "--check")
    check("CommonMark 0.31.2 without checker", command, spec)
    for options in ([], ["--check"]):
        check(f"JVM regressions {options}", command, regressions, *options)
        check(f"JVM boundary cases {options}", command, BOUNDARY_CASES, *options)
        check(f"JVM reference expansions {options}", command, REFERENCE_EXPANSIONS, *options)
    smoke_cli(command)
    if len(sys.argv) == 1:
        check("BoundedDoc", MACHINE, spec)
        check("BoundedDoc regressions", MACHINE, regressions)
        extra = ["", "\r", "\r\n", "\r\r\n", "\n\r", "\0", "𠮷\r\n\0"]
        sources = [src for _, src, _ in spec] + extra
        subprocess.run([*MACHINE, "--tape"], input=encode(sources), check=True)
        check("Long inputs", CLI, LONG)
