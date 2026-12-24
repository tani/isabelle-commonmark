#!/usr/bin/env python3
"""Collect source-size metrics per layer and existing session timings.

No Isabelle session is rebuilt. Session timings are read from the SQLite logs
of the already built heaps under ISABELLE_HEAPS.
"""
from pathlib import Path
import json
import re
import sqlite3
import subprocess

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "submission/experiments/scaling/metrics.json"

DECL_RE = re.compile(
    r"(?m)^\s*(lemma|theorem|corollary|proposition|schematic_goal|"
    r"definition|abbreviation|type_synonym|fun|function|primrec|"
    r"inductive|inductive_set|datatype|record|locale|consts|axiomatization|"
    r"context|interpretation|sublocale)\b")
PROSE_RE = re.compile(
    r"(?s)\b(?:text|section|subsection|subsubsection|paragraph|chapter|"
    r"title|author|abstract)\*?\s*(?:‹.*?›|\\<open>.*?\\<close>)")


def strip_comments(text):
    out = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if depth == 0 and text.startswith("(*", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if text.startswith("(*", i):
                depth += 1
                i += 2
            elif text.startswith("*)", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def clean(text):
    text = strip_comments(text)
    prev = None
    while prev != text:
        prev = text
        text = PROSE_RE.sub(lambda m: m.group(0).split()[0] + " ", text)
    return text


def measure_files(paths):
    kinds = {}
    files = 0
    raw_lines = 0
    code_lines = 0
    for p in sorted(paths):
        files += 1
        s = p.read_text(encoding="utf-8")
        raw_lines += len(s.splitlines())
        c = clean(s)
        code_lines += sum(1 for line in c.splitlines() if line.strip())
        for m in DECL_RE.finditer(c):
            k = m.group(1)
            kinds[k] = kinds.get(k, 0) + 1
    lemmas = sum(kinds.get(k, 0) for k in
                 ("lemma", "theorem", "corollary", "proposition", "schematic_goal"))
    definitions = sum(kinds.get(k, 0) for k in
                      ("definition", "abbreviation", "type_synonym", "fun", "function",
                       "primrec", "inductive", "inductive_set", "datatype", "record",
                       "locale", "consts", "axiomatization"))
    structured = sum(kinds.get(k, 0) for k in ("context", "interpretation", "sublocale"))
    return {
        "files": files,
        "raw_lines": raw_lines,
        "nonblank_noncomment_lines": code_lines,
        "lemmas_theorems": lemmas,
        "definitions": definitions,
        "structured_commands": structured,
        "declarations_total": lemmas + definitions + structured,
        "by_kind": dict(sorted(kinds.items())),
    }


def repo_sessions():
    """Session names declared by ROOT files of this repository."""
    roots = [ROOT / "ROOT", ROOT / "research" / "ROOT"]
    roots += sorted((ROOT / "theories").glob("*/ROOT"))
    roots += sorted((ROOT / "submission").glob("**/ROOT"))
    names = set()
    for f in roots:
        if not f.is_file():
            continue
        text = f.read_text(encoding="utf-8", errors="replace")
        names.update(re.findall(r'(?m)^session\s+"?([A-Za-z0-9_.-]+)', text))
    return names


def session_times():
    heaps = Path(subprocess.check_output(
        ["isabelle", "getenv", "-b", "ISABELLE_HEAPS"], text=True).strip())
    allowed = repo_sessions()
    result = {}
    for db in sorted(heaps.glob("*/log/*.db")):
        try:
            con = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
            rows = con.execute(
                "select session_name, session_timing from isabelle_session_info").fetchall()
            con.close()
        except sqlite3.Error:
            continue
        for name, blob in rows:
            if name not in allowed:
                continue
            text = bytes(blob).decode("latin1", errors="ignore")
            def num(key):
                m = re.search(key + r"=([0-9.]+)", text)
                return float(m.group(1)) if m else None
            threads = num("threads")
            result[name] = {
                "threads": int(threads) if threads is not None else None,
                "elapsed_s": num("elapsed"),
                "cpu_s": num("cpu"),
                "gc_s": num("gc"),
                "heap_log": db.name,
                "heap_log_mtime": db.stat().st_mtime,
            }
    return dict(sorted(result.items()))


def layer_paths():
    def glob(*patterns):
        out = []
        for pat in patterns:
            out.extend(ROOT.glob(pat))
        return sorted(set(out))

    return {
        "LBT (theories/lbt)": glob("theories/lbt/**/*.thy"),
        "RTG (theories/rtg)": glob("theories/rtg/**/*.thy"),
        "CommonMark grammar definitions (theories/commonmark/grammar)":
            glob("theories/commonmark/grammar/**/*.thy"),
        "CommonMark certification proofs (theories/commonmark/certification)":
            glob("theories/commonmark/certification/**/*.thy"),
        "CommonMark lower bounds (theories/commonmark/complexity/lower)":
            glob("theories/commonmark/complexity/lower/**/*.thy"),
        "research/*": glob("research/**/*.thy"),
        "CommonMark upper bounds and classification (complexity/upper+classification)":
            glob("theories/commonmark/complexity/upper/**/*.thy",
                 "theories/commonmark/complexity/classification/**/*.thy"),
        "CommonMark syntax and Unicode (syntax+unicode)":
            glob("theories/commonmark/syntax/**/*.thy",
                 "theories/commonmark/unicode/**/*.thy"),
        "CommonMark top-level definitions and agreement":
            glob("theories/commonmark/*.thy"),
        "CommonMark export (export)": glob("theories/commonmark/export/**/*.thy"),
        "Library (theories/library)": glob("theories/library/**/*.thy"),
    }


def main():
    layers = {name: measure_files(paths) for name, paths in layer_paths().items()}
    all_theories = sorted(ROOT.glob("theories/**/*.thy")) + sorted(ROOT.glob("research/**/*.thy"))
    result = {
        "method": "Source text under the listed directories; nested (* *) comments and "
                  "text/section cartouches removed; declarations counted by leading "
                  "Isabelle command keyword.",
        "layers": layers,
        "all_theories_total": measure_files(all_theories),
        "session_build_times": session_times(),
    }
    OUT.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(OUT)


if __name__ == "__main__":
    main()
