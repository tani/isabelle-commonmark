#!/usr/bin/env python3
"""Generate the Isabelle sessions for theorem statements, build them, and split
Isabelle's LaTeX rendering of each theorem into generated/<key>.tex.

Two sessions are needed because RTG_Arithmetic and CommonMark contain theories
with the same base names (Events, Marker); no single Isabelle session can import
both. Run from anywhere; paths are relative to this file.
"""
from __future__ import annotations
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]

GROUPS = {
    "alg": {
        "session": "Paper_Statements_Alg",
        "parent": "RTG_Clockwork",
        "sessions": ["RTG_Arithmetic", "RTG_Indices", "RTG_Reductions", "RTG_Examples",
                     "RTG_Offline"],
        "imports": [
            "RTG.Grammar_Resources", "RTG.RTG", "RTG_Examples.Squaring",
            "RTG_Clockwork.Equivalence", "RTG_Clockwork.Dispatch_Correct",
            "RTG_Clockwork.Stack_Compiler", "RTG_Clockwork.Lanes",
            "RTG_Arithmetic.Depth_Hierarchy", "RTG_Arithmetic.Depth_Audit",
            "RTG_Indices.Reporter", "RTG_Reductions.Indices", "RTG_Reductions.Audit_Indices",
            "RTG_Offline.Offline",
        ],
        "theory": "Statements_Alg",
    },
    "cm": {
        "session": "Paper_Statements_CM",
        "parent": "CommonMark",
        "sessions": ["RTG_Clockwork", "RTG_Examples", "RTG_One_Tape", "CommonMark_Depth",
                     "CommonMark_Lower", "CommonMark_Emphasis", "CommonMark_Classification"],
        "imports": [
            "RTG.Grammar_Resources", "RTG_Examples.Squaring", "RTG_Clockwork.Equivalence",
            "RTG_One_Tape.One_Tape", "CommonMark_Depth.Markdown_Depth",
            "CommonMark.CommonMark", "CommonMark_Lower.Lower_Bounds",
            "CommonMark_Emphasis.Paragraph", "CommonMark_Emphasis.Emphasis_Lower",
            "CommonMark_Classification.Classification",
        ],
        "theory": "Statements_CM",
    },
}

ROOT_TEMPLATE = """session {session} = {parent} +
  options [document = pdf, document_build = pdflatex, document_output = "../../../../build/statements/{group}"]
{sessions_line}  theories {theory}
  document_files "root.tex"
"""

ROOT_DOC = r"""\documentclass[11pt,a4paper]{article}
\usepackage[T1]{fontenc}
\usepackage{isabelle,isabellesym}
\usepackage{pdfsetup}
\begin{document}
\input{session}
\end{document}
"""


def rows():
    out = []
    for raw in (here / "statements.tsv").read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) != 4:
            raise SystemExit(f"bad statements.tsv row (expected 4 columns): {raw!r}")
        key, fact, group, description = (p.strip() for p in parts)
        if group not in GROUPS:
            raise SystemExit(f"unknown group {group!r} for {key}")
        out.append((key, fact, group, description))
    keys = [k for k, _, _, _ in out]
    if len(set(keys)) != len(keys):
        raise SystemExit("duplicate key in statements.tsv")
    return out


def write_session(group, items):
    cfg = GROUPS[group]
    d = here / "statements" / group
    (d / "document").mkdir(parents=True, exist_ok=True)
    sessions = ""
    if cfg["sessions"]:
        sessions = "  sessions " + " ".join(cfg["sessions"]) + "\n"
    (d / "ROOT").write_text(ROOT_TEMPLATE.format(group=group, sessions_line=sessions, **cfg),
                           encoding="utf-8")
    (d / "document" / "root.tex").write_text(ROOT_DOC, encoding="utf-8")
    lines = ["theory " + cfg["theory"], "imports"]
    lines += ["  " + x for x in cfg["imports"]]
    lines += ["begin", "", "declare [[show_sorts = true]]",
              "declare [[show_question_marks = false]]", ""]
    for key, fact, _, _ in items:
        lines.append(
            "text \\<open>\\<^latex>\\<open>% BEGIN " + key + "\\<close>"
            "@{thm [display] " + fact + "}"
            "\\<^latex>\\<open>% END " + key + "\\<close>\\<close>")
    lines += ["", "end", ""]
    (d / (cfg["theory"] + ".thy")).write_text("\n".join(lines), encoding="utf-8")
    return d


def main():
    items = rows()
    gen = here / "generated"
    gen.mkdir(exist_ok=True)
    manifest = {}
    for group, cfg in GROUPS.items():
        mine = [it for it in items if it[2] == group]
        d = write_session(group, mine)
        cmd = ["isabelle", "build", "-o", "parallel_proofs=0",
               "-d", str(root), "-d", str(root / "research"),
               "-D", str(d), cfg["session"]]
        print("+", " ".join(cmd))
        r = subprocess.run(cmd)
        if r.returncode != 0:
            sys.exit(r.returncode)
        tex = (root / "build" / "statements" / group / "document"
               / (cfg["theory"] + ".tex")).read_text(encoding="utf-8")
        for key, fact, _, description in mine:
            m = re.search(r"% BEGIN " + re.escape(key) + r"%(.*?)% END " + re.escape(key) + r"%",
                          tex, re.S)
            if not m:
                sys.exit(f"missing marker for {key} ({fact}) in {tex}")
            body = m.group(1).strip()
            body = re.sub(r"^\\begin\{isabelle\}%\s*", "", body)
            body = re.sub(r"\s*\\end\{isabelle\}%?$", "", body)
            header = (f"% Generated by gen_statements.py from Isabelle theorem {fact}.\n"
                      "% Do not edit; rerun the script after changing statements.tsv.\n")
            (gen / (key + ".tex")).write_text(header + body + "\n", encoding="utf-8")
            manifest[key] = {"fact": fact, "group": group, "description": description,
                             "file": key + ".tex"}
    (gen / "manifest.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
                                       encoding="utf-8")
    print(f"wrote {len(items)} fragments to {gen}")


if __name__ == "__main__":
    main()
