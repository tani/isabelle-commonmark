#!/usr/bin/env python3
"""Measure operation counts for subset_grammar h (h=0..5) and squaring_grammar.

Rebuilds the Isabelle session and its Scala export if needed, verifies the
literal dispatcher against the counting evaluator on small inputs, then runs
the configured grids. Writes build/scaling/synthetic_steps.csv.
"""
from pathlib import Path
import csv
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "submission/experiments/scaling"
SCALA_HOME = Path(subprocess.check_output(
    ["isabelle", "getenv", "-b", "SCALA_HOME"], text=True).strip())
JAVA_HOME = Path(subprocess.check_output(
    ["isabelle", "getenv", "-b", "JAVA_HOME"], text=True).strip())
CP = ":".join([
    str(ROOT / "build/scaling/classes"),
    str(SCALA_HOME / "lib/scala-library-2.13.14.jar"),
    str(SCALA_HOME / "lib/scala3-library_3-3.3.4.jar"),
])
SCALAC = str(SCALA_HOME / "bin/scalac")
JAVA = str(JAVA_HOME / "bin/java")
EXPORT = ROOT / "build/scaling/export/code/Scaling.scala"
CLASSES = ROOT / "build/scaling/classes"
OUT = ROOT / "build/scaling/synthetic_steps.csv"
SANITY = ROOT / "build/scaling/synthetic_sanity.csv"

SUBSET_GRID = {
    0: [1, 2, 4, 8, 16, 32, 64, 128, 256],
    1: [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024],
    2: [2, 4, 8, 16, 32, 64, 128, 256, 384, 512],
    3: [2, 4, 8, 12, 16, 24, 32, 48, 64, 96, 128],
    4: [2, 4, 8, 12, 16, 24, 32, 48, 64],
    5: [2, 4, 8, 12, 16, 20, 24, 32, 40],
}
SQUARING_GRID = [4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]


def build():
    (ROOT / "build/scaling").mkdir(parents=True, exist_ok=True)
    subprocess.run(["isabelle", "build", "-e", "-d", str(HERE), "-d", str(ROOT),
                    "-d", str(ROOT / "research"), "Scaling"], check=True,
                   cwd=ROOT, stdout=subprocess.PIPE)
    marker = CLASSES / "SyntheticDriver$.class"
    sources = [EXPORT, HERE / "SyntheticDriver.scala"]
    if (not marker.exists() or
            any(p.stat().st_mtime > marker.stat().st_mtime for p in sources)):
        CLASSES.mkdir(parents=True, exist_ok=True)
        subprocess.run([SCALAC, "-J-Xss16m", "-no-indent", "-d", str(CLASSES),
                        str(EXPORT), str(HERE / "SyntheticDriver.scala")],
                       check=True, cwd=ROOT, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE)


def run_batch(lines):
    r = subprocess.run([JAVA, "-Xss16m", "-cp", CP, "SyntheticDriver", "batch"],
                       input=("\n".join(lines) + "\n").encode(),
                       stdout=subprocess.PIPE, check=True, cwd=ROOT)
    return r.stdout.decode().splitlines()


def params():
    r = subprocess.run([JAVA, "-Xss16m", "-cp", CP, "SyntheticDriver", "params"],
                       stdout=subprocess.PIPE, check=True, cwd=ROOT)
    out = {}
    for line in r.stdout.decode().splitlines():
        if line.startswith("subset,"):
            fam, h, work, mult, nest = line.split(",")
            out[int(h)] = (int(work), int(mult), int(nest))
    return out


def sanity():
    r = subprocess.run([JAVA, "-Xss16m", "-cp", CP, "SyntheticDriver", "sanity"],
                       stdout=subprocess.PIPE, check=True, cwd=ROOT)
    lines = [l for l in r.stdout.decode().splitlines()
             if l.startswith(("subset,", "squaring,"))]
    if not lines:
        raise SystemExit("sanity produced no rows")
    bad = [l for l in lines if not l.endswith(",true")]
    if bad:
        raise SystemExit("literal dispatcher mismatch: " + bad[0])
    SANITY.write_text("\n".join(lines) + "\n")
    print(f"sanity: {len(lines)} literal-dispatch checks passed", file=sys.stderr)


def main():
    build()
    sanity()
    pinfo = params()
    lines = []
    meta = []
    for h, grid in SUBSET_GRID.items():
        for n in grid:
            lines.append(f"subset {h} {n}")
            meta.append(("subset", h, n))
    for n in SQUARING_GRID:
        lines.append(f"squaring {n}")
        meta.append(("squaring", 2, n))
    out = run_batch(lines)
    if out[0] != "family,h,n,steps,output_length,peak,literal_checked":
        raise SystemExit("unexpected SyntheticDriver header: " + out[0])
    rows = []
    for (fam, h, n), line in zip(meta, out[1:]):
        f, rh, rn, steps, outlen, peak, _ = line.split(",")
        if f != fam or int(rh or 0) != h or int(rn) != n:
            raise SystemExit("row mismatch: " + line)
        bound = ""
        if fam == "subset":
            work, mult, nest = pinfo[h]
            bound = work * (2 * mult * (n + 1)) ** nest
        rows.append([fam, h, n, n, int(steps), int(outlen), int(peak), "", bound])
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with OUT.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["family", "h", "n", "input_length", "steps", "output_length",
                    "peak_height", "literal_checked", "bound"])
        w.writerows(rows)
    print(OUT)


if __name__ == "__main__":
    main()
