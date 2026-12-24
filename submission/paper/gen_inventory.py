#!/usr/bin/env python3
"""Generate tables/inventory.tex from inventory.tsv (claim, theorems, files, role)."""
from __future__ import annotations
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
rows = []
for raw in (here / "inventory.tsv").read_text(encoding="utf-8").splitlines():
    line = raw.strip()
    if not line or line.startswith("#"):
        continue
    parts = line.split("\t")
    if len(parts) != 4:
        raise SystemExit(f"bad inventory.tsv row: {raw!r}")
    claim, thms, files, role = (p.strip() for p in parts)
    for f in files.split("; "):
        if not any((root / f).parent.glob((root / f).name)):
            print(f"warning: inventory file not found: {f}")
    rows.append((claim, thms, files, role))

lines = [
    r"\begin{table}[t]",
    r"\centering\small",
    r"\begin{tabular}{@{}lp{5.1cm}p{3.7cm}@{}}",
    r"\toprule",
    r"claim & Isabelle names & theory \\",
    r"\midrule",
]
def esc(s):
    return s.replace("_", "\\_").replace("&", "\\&").replace("%", "\\%")

for claim, thms, files, role in rows:
    files_short = files.replace("theories/", "").replace("research/", "").replace("; ", ";\n")
    lines.append(f"{claim} & \\texttt{{\\raggedright {esc(thms)}}} & \\texttt{{{esc(files_short)}}} \\\\")
lines += [
    r"\bottomrule",
    r"\end{tabular}",
    r"\caption{Principal Isabelle theorems and their theories. ``claim'' refers to the contributions "
    r"in the introduction; see \texttt{submission/outline.md} for the full mapping.}",
    r"\label{tab:inventory}",
    r"\end{table}",
]
(here / "tables" / "inventory.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"wrote {len(rows)} rows to tables/inventory.tex")
