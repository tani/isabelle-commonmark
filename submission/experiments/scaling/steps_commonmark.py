#!/usr/bin/env python3
"""Measure operation counts of the exported CommonMark converter.

Inputs are generated deterministically, fed as base64 lines to the instrumented
copy compiled under build/scaling, and their HTML is compared with the tracked
(if present) build/commonmark.jar. Writes build/scaling/commonmark_steps.csv.
"""
from pathlib import Path
import base64
import csv
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "submission/experiments/scaling"
SCALA_HOME = Path(subprocess.check_output(
    ["isabelle", "getenv", "-b", "SCALA_HOME"], text=True).strip())
JAVA_HOME = Path(subprocess.check_output(
    ["isabelle", "getenv", "-b", "JAVA_HOME"], text=True).strip())
CP = ":".join([
    str(ROOT / "build/scaling/count-classes"),
    str(SCALA_HOME / "lib/scala-library-2.13.14.jar"),
    str(SCALA_HOME / "lib/scala3-library_3-3.3.4.jar"),
])
SCALAC = str(SCALA_HOME / "bin/scalac")
JAVA = str(JAVA_HOME / "bin/java")
BASE_JAR = ROOT / "build/commonmark.jar"
OUT = ROOT / "build/scaling/commonmark_steps.csv"
COUNT_CLASSES = ROOT / "build/scaling/count-classes"
COUNTED = ROOT / "build/scaling/CommonMarkCounted.scala"


def config():
    return {
        "prose": [1, 2, 4, 8, 16, 32, 64, 128],
        "ref_reuse": [1, 2, 4, 8, 16, 32, 64, 128, 256],
        "many_defs_uses": [1, 2, 4, 8, 16, 32, 64, 128],
        "ref_cube": [1, 2, 4, 8, 16, 32, 64],
        "brackets": [4, 8, 16, 32, 64, 128, 256, 512],
        "links_open": [2, 4, 8, 16, 32, 64, 128],
        "quotes": [4, 8, 16, 32, 64, 128, 256],
        "lists": [4, 8, 16, 32, 64, 128, 256],
        "emph_runs": [4, 8, 16, 32, 64, 128, 256],
        "emph_nested": [4, 8, 16, 32, 64, 128, 256],
        "backticks": [2, 4, 8, 12, 16, 24, 32, 48, 64, 96],
        "emphasis_grid": [1, 2, 4, 8, 16, 32, 64, 128, 256],
        "nested_images": [1, 2, 4, 8, 16, 32, 64, 128],
        "quote_ref": [4, 8, 16, 32, 64],
        "bracket_close_long": [4, 8, 16, 32, 64],
    }


def emphasis_grid(m):
    # x = alternating bits, y = complement reversed pattern; g = m letters.
    x = [i % 2 == 0 for i in range(m)]
    y = [i % 2 == 1 for i in range(m)]
    left = "a _a " + "".join(("*" if b else "_") + "a " for b in x)
    right = "".join(" a" + ("*" if b else "_") for b in reversed(y)) + " a"
    return left + ("a" * m) + right


def make(family, n):
    if family == "prose":
        return ("The quick brown fox jumps over the lazy dog. " * n)
    if family == "ref_reuse":
        return "[a]" + " [a]" * (n - 1) + "\n\n[a]: " + "a" * n
    if family == "many_defs_uses":
        return ("[a]" + " [a]" * (n - 1) + "\n\n" + "[a]: /x\n" * n)
    if family == "ref_cube":
        uses = "[a]" + " [a]" * (n - 1)
        defs = "".join(f"[x{i}]: " + "d" * n + "\n" for i in range(n))
        # Make every use resolve to the last definition, forcing all candidates
        # to be scanned before the winner is reached.
        uses = "[x%i]" % (n - 1)
        uses = uses + (" [x%i]" % (n - 1)) * (n - 1)
        return uses + "\n\n" + defs
    if family == "brackets":
        return "[" * n
    if family == "links_open":
        return "[a](" * n
    if family == "quotes":
        return "> " * n + "x"
    if family == "lists":
        return "- " * n + "x"
    if family == "emph_runs":
        return "*a **a " * n
    if family == "emph_nested":
        return "*" * n + "a" + "*" * n
    if family == "backticks":
        return "a" + "".join("`" * i + "a" for i in range(1, n + 1))
    if family == "emphasis_grid":
        return emphasis_grid(n)
    if family == "nested_images":
        return "![" * n + "x" + "](u)" * n
    if family == "quote_ref":
        uses = "[a]" + " [a]" * (n - 1)
        return "> " * n + uses + "\n\n[a]: " + "a" * n
    if family == "bracket_close_long":
        return "[" * n + "a" * n + "]" * n
    raise ValueError(family)


def run_baseline(docs):
    wire = "".join(base64.b64encode(d.encode()).decode() + "\n" for d in docs)
    r = subprocess.run([JAVA, "-jar", str(BASE_JAR), "--batch"], input=wire.encode(),
                       stdout=subprocess.PIPE, check=True)
    lines = r.stdout.decode().splitlines()
    if len(lines) != len(docs):
        raise SystemExit(f"baseline returned {len(lines)} lines for {len(docs)} docs")
    return lines


def run_instrumented(docs):
    wire = "".join(base64.b64encode(d.encode()).decode() + "\n" for d in docs)
    cmd = [JAVA, "-Xss16m", "-cp", CP, "CountDriver"]
    r = subprocess.run(cmd, input=wire.encode(), stdout=subprocess.PIPE, check=True)
    lines = r.stdout.decode().splitlines()
    if len(lines) != len(docs):
        raise SystemExit(f"instrumented returned {len(lines)} lines for {len(docs)} docs")
    rows = []
    for line in lines:
        b64, steps, outlen, peak, inlen = line.rsplit(",", 4)
        rows.append((b64, int(steps), int(outlen), int(peak), int(inlen)))
    return rows


def ensure_built():
    if not BASE_JAR.exists():
        env = dict(os.environ)
        env["SCALA_HOME"] = str(SCALA_HOME)
        subprocess.run([sys.executable, str(ROOT / "tools/package.py")],
                       check=True, cwd=ROOT, env=env, stdout=subprocess.PIPE)
    subprocess.run([sys.executable, str(HERE / "patch_commonmark.py")],
                   check=True, cwd=ROOT, stdout=subprocess.PIPE)
    marker = COUNT_CLASSES / "CountDriver$.class"
    sources = [COUNTED, HERE / "CountDriver.scala"]
    if (not marker.exists() or
            any(p.stat().st_mtime > marker.stat().st_mtime for p in sources)):
        COUNT_CLASSES.mkdir(parents=True, exist_ok=True)
        env = dict(os.environ)
        env["JAVA_HOME"] = str(JAVA_HOME)
        subprocess.run([SCALAC, "-J-Xss16m", "-no-indent", "-d", str(COUNT_CLASSES),
                        str(COUNTED), str(HERE / "CountDriver.scala")],
                       check=True, cwd=ROOT, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def main():
    ensure_built()
    tasks = []
    for family, grid in config().items():
        for n in grid:
            doc = make(family, n)
            tasks.append((family, n, doc))
    docs = [d for _, _, d in tasks]
    print(f"running {len(tasks)} CommonMark inputs", file=sys.stderr)
    base = run_baseline(docs)
    measured = run_instrumented(docs)
    bad = [i for i in range(len(tasks)) if base[i] != measured[i][0]]
    if bad:
        i = bad[0]
        raise SystemExit(f"HTML mismatch for {tasks[i][0]} n={tasks[i][1]}")
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with OUT.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["family", "h", "n", "input_length", "steps",
                    "output_length", "peak_height", "literal_checked"])
        for (family, n, _), (_, steps, outlen, peak, inlen) in zip(tasks, measured):
            w.writerow([family, "", n, inlen, steps, outlen, peak, "true"])
    print(OUT)


if __name__ == "__main__":
    main()
