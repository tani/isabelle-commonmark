#!/usr/bin/env python3
"""Generate LaTeX tables in submission/paper/tables from the experiment result files.

Numbers are read from the JSON/CSV files; nothing is typed by hand.
Usage: python3 submission/paper/gen_tables.py
"""
from __future__ import annotations
import csv
import json
import math
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
tables = here / "tables"
exp = root / "submission" / "experiments"


def write(name, text):
    (tables / name).write_text(text.strip() + "\n", encoding="utf-8")


def tex_sci(x):
    if x is None or x == "":
        return "--"
    x = float(x)
    if x == 0:
        return "0"
    if x >= 0.01:
        return f"{x:.4g}"
    e = int(math.floor(math.log10(abs(x))))
    m = x / 10 ** e
    return f"${m:.2f}\\times 10^{{{e}}}$"


def read_rows():
    with (exp / "scaling" / "steps.csv").open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def scaling_table(rows):
    by = {}
    for r in rows:
        by.setdefault(r["family"], []).append(r)
    synth = []
    for h in range(0, 6):
        rs = [r for r in by["subset"] if r["h"] == str(h)]
        rs.sort(key=lambda r: int(r["n"]))
        last = rs[-1]
        slope = last["local_slope"]
        synth.append((h, int(last["n"]), int(last["steps"]), slope,
                      tex_sci(last["steps_over_bound"]) if last["steps_over_bound"] else "--"))
    sq = sorted(by["squaring"], key=lambda r: int(r["n"]))[-1]
    lines = [
        r"\begin{table}[t]",
        r"\centering\small",
        r"\begin{tabular}{@{}rrrrr@{}}",
        r"\toprule",
        r"$h$ & max $n$ & steps & final local slope & steps/bound \\",
        r"\midrule",
    ]
    for h, n, steps, slope, ratio in synth:
        lines.append(f"{h} & {n} & {steps:,} & {slope or '--'} & {ratio} \\\\")
    lines += [
        r"\midrule",
        "\\multicolumn{5}{@{}l}{\\texttt{squaring\\_grammar} (depth 2): "
        f"max $n={int(sq['n'])}$, steps ${int(sq['steps']):,}$, slope {sq['local_slope'] or '--'}" + "} \\\\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\caption{Measured operation counts for the synthetic families (from \texttt{steps.csv}). "
        r"Local slope is the log--log slope between the last two measured sizes.}",
        r"\label{tab:scaling-synthetic}",
        r"\end{table}",
    ]
    write("scaling_synthetic.tex", "\n".join(lines))

    wanted = ["ref_reuse", "many_defs_uses", "ref_cube", "brackets", "links_open",
              "nested_images", "backticks", "emphasis_grid", "lists", "quote_ref"]
    lines = [
        r"\begin{table}[t]",
        r"\centering\small",
        r"\begin{tabular}{@{}lrrrrr@{}}",
        r"\toprule",
        r"family & max $n$ & input len & steps & output len & max slope (input len) \\",
        r"\midrule",
    ]
    for fam in wanted:
        rs = by.get(fam)
        if not rs:
            continue
        rs.sort(key=lambda r: int(r["n"]))
        last = rs[-1]
        slopes = [float(r["local_slope"]) for r in rs if r["local_slope"]]
        mx = max(slopes) if slopes else None
        lines.append(f"\\texttt{{{fam.replace('_', chr(92)+'_')}}} & {last['n']} & "
                     f"{int(last['input_length']):,} & {int(last['steps']):,} & "
                     f"{int(last['output_length']):,} & {mx:.4f} \\\\")
    lines += [
        r"\bottomrule",
        r"\end{tabular}",
        r"\caption{Measured operation counts for representative CommonMark input families "
        r"(from \texttt{steps.csv}). The last column is the maximum log--log slope with respect to "
        r"input length over the family.}",
        r"\label{tab:scaling-commonmark}",
        r"\end{table}",
    ]
    write("scaling_commonmark.tex", "\n".join(lines))


def conformance_table():
    res = json.loads((exp / "conformance" / "results.json").read_text(encoding="utf-8"))
    n = res["counts"]["normalized"]
    rows = [("soup", n["soup"]), ("mutation", n["mutation"]), ("structured", n["structured"]),
            ("total", res["counts"]["total_normalized"])]
    lines = [
        r"\begin{table}[t]",
        r"\centering\small",
        r"\begin{tabular}{@{}lrrrrr@{}}",
        r"\toprule",
        r"generator & agree & ours differs & js differs & cmark differs & all differ \\",
        r"\midrule",
    ]
    for label, c in rows:
        lines.append(f"{label} & {c['agree']:,} & {c['ours_differs_refs_agree']:,} & "
                     f"{c['js_differs_ours_cmark_agree']:,} & {c['cmark_differs_ours_js_agree']:,} & "
                     f"{c['all_differ']:,} \\\\")
    lines += [
        r"\bottomrule",
        r"\end{tabular}",
        r"\caption{Differential testing on 100{,}000 generated documents after attribute-quote "
        r"normalisation (from \texttt{results.json}). ``ours differs'' counts documents where both "
        r"reference implementations agree with each other but not with the verified converter.}",
        r"\label{tab:conformance}",
        r"\end{table}",
    ]
    write("conformance.tex", "\n".join(lines))

    clusters = json.loads((exp / "conformance" / "clusters.json").read_text(encoding="utf-8"))
    verdicts = json.loads((exp / "conformance" / "verdicts.json").read_text(encoding="utf-8"))
    mapping = {"仕様が曖昧": "spec ambiguous", "参照実装側の問題": "reference implementation",
               "本文法の誤り": "grammar error"}
    agg = {}
    for c in clusters["ours_differs_refs_agree"]:
        v = verdicts.get(c["minimal"], {})
        label = mapping.get(v.get("verdict", "unknown"), "unknown")
        a = agg.setdefault(label, [0, 0])
        a[0] += 1
        a[1] += c["count"]
    lines = [
        r"\begin{table}[t]",
        r"\centering\small",
        r"\begin{tabular}{@{}lrr@{}}",
        r"\toprule",
        r"verdict & clusters & documents \\",
        r"\midrule",
    ]
    for label in ["spec ambiguous", "reference implementation", "grammar error"]:
        if label in agg:
            lines.append(f"{label} & {agg[label][0]} & {agg[label][1]:,} \\\\")
    total = [sum(a[0] for a in agg.values()), sum(a[1] for a in agg.values())]
    lines += [
        r"\midrule",
        f"total & {total[0]} & {total[1]:,} \\\\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\caption{Verdicts for the documents where both reference implementations agree against "
        r"the verified converter (minimal reproducers clustered by character deletion; "
        r"from \texttt{clusters.json} and \texttt{verdicts.json}).}",
        r"\label{tab:conformance-verdicts}",
        r"\end{table}",
    ]
    write("conformance_verdicts.tex", "\n".join(lines))


def timing_table():
    t = json.loads((exp / "scaling" / "timing.json").read_text(encoding="utf-8"))
    w = t["workloads"]
    s = t["startup"]
    order = ["examples_652", "spec_text", "reference_reuse_256", "backticks_96"]
    lines = [
        r"\begin{table}[t]",
        r"\centering\small",
        r"\begin{tabular}{@{}lrrrr@{}}",
        r"\toprule",
        r"workload & docs & verified JVM & cmark & commonmark.js \\",
        r"\midrule",
    ]
    for key in order:
        d = w[key]
        lines.append(f"\\texttt{{{key.replace('_', chr(92)+'_')}}} & {d['docs']} & "
                     f"{d['verified_jvm']['cpu_ms_median']:.3f} & {d['cmark']['cpu_ms_median']:.3f} & "
                     f"{d['commonmark_js']['cpu_ms_median']:.3f} \\\\")
    lines += [
        r"\midrule",
        f"startup & -- & {s['verified_jvm']['cpu_ms_median']:.3f} & "
        f"{s['cmark']['cpu_ms_median']:.3f} & {s['commonmark_js']['cpu_ms_median']:.3f} \\\\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\caption{CPU time (ms, median of repeated runs) from \texttt{timing.json}. "
        r"Measured on a shared machine; the verification concerns the formal model, not these runtimes.}",
        r"\label{tab:timing}",
        r"\end{table}",
    ]
    write("timing.tex", "\n".join(lines))


def size_table():
    m = json.loads((exp / "scaling" / "metrics.json").read_text(encoding="utf-8"))
    layers = m["layers"]
    order = [
        ("Library (theories/library)", "Library"),
        ("LBT (theories/lbt)", "LBT"),
        ("RTG (theories/rtg)", "RTG"),
        ("CommonMark syntax and Unicode (syntax+unicode)", "CommonMark syntax"),
        ("CommonMark grammar definitions (theories/commonmark/grammar)", "CommonMark grammar"),
        ("CommonMark certification proofs (theories/commonmark/certification)", "CommonMark certification"),
        ("CommonMark top-level definitions and agreement", "CommonMark top level"),
        ("CommonMark lower bounds (theories/commonmark/complexity/lower)", "CommonMark lower bounds"),
        ("CommonMark upper bounds and classification (complexity/upper+classification)", "CommonMark upper/classification"),
        ("CommonMark export (export)", "CommonMark export"),
        ("research/*", "Research"),
    ]
    lines = [
        r"\begin{table}[t]",
        r"\centering\small",
        r"\begin{tabular}{@{}lrrr@{}}",
        r"\toprule",
        r"layer & files & lines & lemmas/theorems \\",
        r"\midrule",
    ]
    for key, label in order:
        v = layers[key]
        lines.append(f"{label} & {v['files']} & {v['nonblank_noncomment_lines']:,} & "
                     f"{v['lemmas_theorems']:,} \\\\")
    tot = m["all_theories_total"]
    lines += [
        r"\midrule",
        f"total & {tot['files']} & {tot['nonblank_noncomment_lines']:,} & {tot['lemmas_theorems']:,} \\\\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\caption{Size of the Isabelle development (non-blank, non-comment lines; from "
        r"\texttt{metrics.json}). The Research row covers all sessions under \texttt{research/}, "
        r"including earlier work as well as the new proofs; the text describes the new theories.}",
        r"\label{tab:size}",
        r"\end{table}",
    ]
    write("size.tex", "\n".join(lines))


def main():
    tables.mkdir(exist_ok=True)
    rows = read_rows()
    scaling_table(rows)
    conformance_table()
    timing_table()
    size_table()
    print("wrote", ", ".join(sorted(p.name for p in tables.glob("*.tex"))))


if __name__ == "__main__":
    main()
