#!/usr/bin/env python3
"""Merge the synthetic and CommonMark measurements, add local log-log slopes,
and write submission/experiments/scaling/steps.csv."""
from pathlib import Path
import csv
import math

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "submission/experiments/scaling"
SYN = ROOT / "build/scaling/synthetic_steps.csv"
CM = ROOT / "build/scaling/commonmark_steps.csv"
OUT = HERE / "steps.csv"


def read(path, kind):
    rows = []
    with path.open() as f:
        for r in csv.DictReader(f):
            rows.append({
                "family": r["family"],
                "h": r["h"],
                "n": int(r["n"]),
                "input_length": int(r["input_length"]),
                "steps": int(r["steps"]),
                "output_length": int(r["output_length"]),
                "peak_height": int(r["peak_height"]),
                "bound": r.get("bound", ""),
                "check": ("output_length; sanity-dispatch (small inputs)"
                          if kind == "synthetic" else "html equal to baseline"),
            })
    return rows


def slope(a, b, key):
    if a[key] <= 0 or b[key] <= 0 or a["steps"] <= 0 or b["steps"] <= 0:
        return ""
    den = math.log(b[key] / a[key])
    if den == 0:
        return ""
    return f"{math.log(b['steps'] / a['steps']) / den:.4f}"


def main():
    rows = read(SYN, "synthetic") + read(CM, "commonmark")
    groups = {}
    for r in rows:
        groups.setdefault((r["family"], r["h"]), []).append(r)
    for key, rs in groups.items():
        rs.sort(key=lambda r: r["n"])
        prev = None
        for r in rs:
            r["local_slope"] = "" if prev is None else slope(prev, r, "input_length")
            r["local_slope_n"] = "" if prev is None else slope(prev, r, "n")
            prev = r
    order = []
    for r in rows:
        key = (r["family"], r["h"])
        if key not in order:
            order.append(key)
    rows.sort(key=lambda r: (order.index((r["family"], r["h"])), r["n"]))
    with OUT.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["family", "h", "n", "input_length", "steps",
                    "output_length", "peak_height", "local_slope",
                    "local_slope_n", "bound", "steps_over_bound", "check"])
        for r in rows:
            ratio = ""
            if r["bound"]:
                ratio = f"{r['steps'] / int(r['bound']):.6g}"
            w.writerow([r["family"], r["h"], r["n"], r["input_length"], r["steps"],
                        r["output_length"], r["peak_height"], r["local_slope"],
                        r["local_slope_n"], r["bound"], ratio, r["check"]])
    print(OUT)


if __name__ == "__main__":
    main()
