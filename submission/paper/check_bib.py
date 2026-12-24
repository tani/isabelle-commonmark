#!/usr/bin/env python3
"""Spot-check bibliography DOIs against Crossref and compare titles/years.

This is a helper for the human authors, not a substitute for reading the sources.
Writes build/bibcheck.json and prints a summary.
Usage: python3 submission/paper/check_bib.py [--all]
By default only checks entries whose key is mentioned in submission/outline.md.
"""
from __future__ import annotations
import json
import re
import sys
import urllib.request
import urllib.parse
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
bib = (here / "refs.bib").read_text(encoding="utf-8")


def entries(text):
    out = {}
    for m in re.finditer(r"(?m)^@(\w+)\{([^,]+),", text):
        start = m.start()
        nxt = re.search(r"(?m)^@\w+\{", text[m.end():])
        end = m.end() + nxt.start() if nxt else len(text)
        body = text[start:end]
        out[m.group(2).strip()] = (m.group(1), body)
    return out


def field(body, name):
    m = re.search(r"(?m)^\s*" + name + r"\s*=\s*\{(.*?)\},?\s*$", body, re.S)
    if not m:
        return None
    return re.sub(r"\s+", " ", m.group(1)).strip("{} ").strip()


def norm(s):
    return re.sub(r"[^a-z0-9]+", " ", s.lower()).strip()


items = entries(bib)
outline = (here.parent / "outline.md").read_text(encoding="utf-8")
main = (here / "main.tex").read_text(encoding="utf-8")
all_keys = "--all" in sys.argv
mention = " ".join([outline, main])
keys = [k for k in items if all_keys or re.search(r"(?<![A-Za-z0-9_])" + re.escape(k) + r"(?![A-Za-z0-9_])", mention)]

results = {}
for i, key in enumerate(keys, 1):
    typ, body = items[key]
    doi = field(body, "doi")
    title = field(body, "title")
    year = field(body, "year")
    rec = {"type": typ, "title": title, "year": year, "doi": doi}
    if doi:
        doi_clean = doi.replace("\\_", "_").strip()
        rec["doi"] = doi_clean
        url = "https://api.crossref.org/works/" + urllib.parse.quote(doi_clean)
        req = urllib.request.Request(url, headers={"User-Agent": "bibcheck/1.0 (mailto:anonymous@example.org)"})
        try:
            with urllib.request.urlopen(req, timeout=25) as f:
                data = json.load(f)["message"]
            ct = " ".join(data.get("title", []))
            cy = None
            for fld in ("published-print", "published-online", "issued", "published"):
                if fld in data and "date-parts" in data[fld]:
                    cy = data[fld]["date-parts"][0][0]
                    break
            rec["source"] = "crossref"
        except Exception:
            url2 = "https://api.datacite.org/dois/" + urllib.parse.quote(doi_clean)
            req2 = urllib.request.Request(url2, headers={"User-Agent": "bibcheck/1.0"})
            try:
                with urllib.request.urlopen(req2, timeout=25) as f:
                    data = json.load(f)["data"]["attributes"]
                ct = " ".join(t.get("title", "") for t in data.get("titles", []))
                cy = data.get("publicationYear")
                rec["source"] = "datacite"
            except Exception as e:  # noqa: BLE001
                rec["status"] = "error"
                rec["error"] = str(e)[:120]
                results[key] = rec
                print(f"{i:3d}/{len(keys)} {key:34s} error", file=sys.stderr)
                continue
        rec["crossref_title"] = ct
        rec["crossref_year"] = cy
        ok_title = norm(title or "")[:40] == norm(ct)[:40] or norm(title or "") in norm(ct) or norm(ct) in norm(title or "")
        rec["title_match"] = bool(ok_title)
        rec["year_match"] = (cy is None or year is None or str(cy) == str(year))
        rec["status"] = "ok" if (ok_title and rec["year_match"]) else "check"
    else:
        rec["status"] = "no-doi"
    results[key] = rec
    print(f"{i:3d}/{len(keys)} {key:34s} {rec['status']}", file=sys.stderr)

out = root / "build" / "bibcheck.json"
out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps(results, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
from collections import Counter
print(Counter(r["status"] for r in results.values()))
print("written", out)
