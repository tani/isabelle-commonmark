"""Generate immutable scalar tables from UCD 15.1 and Python html.entities."""

import hashlib
from html.entities import html5
from pathlib import Path
import sys


def verify(raw, sha):
    if hashlib.sha256(raw).hexdigest() != sha:
        raise ValueError("input does not match the pinned data release")
    return raw.decode("utf-8")


def intervals(points):
    spans = []
    for n in points:
        if spans and spans[-1][1] + 1 == n:
            spans[-1][1] = n
        else:
            spans.append([n, n])
    return " ".join(f"{a}:{b}" for a, b in spans)



root = Path(sys.argv[1])
records = verify(
    (root / "UnicodeData.txt").read_bytes(),
    "2fc713e6a31a87c4850a37fe2caffa4218180fadb5de86b43a143ddb4581fb86",
)
folding = verify(
    (root / "CaseFolding.txt").read_bytes(),
    "4e55acfdc32825a22e87670e9056a3bf94ad7c5400065778e9e10f8314372bcf",
)
punct, spaces, folds = [], [], []
for row in records.splitlines():
    n, name, category, *_ = row.split(";")
    if category[0] in "PS" or category == "Zs":
        assert not name.endswith(("First>", "Last>"))
        (spaces if category == "Zs" else punct).append(int(n, 16))
for row in folding.splitlines():
    if row and not row.startswith("#"):
        n, status, result, *_ = row.split("; ")
        if status in ("C", "F"):
            folds.append(
                f"{int(n, 16)}:" + ",".join(str(int(c, 16)) for c in result.split())
            )
entities = {k[:-1]: v for k, v in sorted(html5.items()) if k.endswith(";")}
assert all(name.isalnum() and name.isascii() for name in entities)
names = " ".join(
    name + ":" + ",".join(str(ord(c)) for c in result)
    for name, result in entities.items()
)
verify(
    names.encode(), "ae5ca697f179e595f0241d0a3857f11f90c8885e1ed823aef5bb2a89cd34d5ec"
)


# A key is either a Unicode scalar or an ASCII name interpreted in base 128.
def key(name):
    acc = 0
    for c in name:
        acc = 128 * acc + ord(c)
    return acc

def rows():
    for group, points in enumerate((spaces, punct)):
        for span in intervals(points).split():
            lo, hi = span.split(":")
            yield f"{group} {lo} {hi}"
    for row in folds:
        point, result = row.split(":")
        yield f"2 {point} {point} {result.replace(',', ' ')}"
    for k, v in sorted(entities.items(), key=lambda entry: key(entry[0])):
        yield f"3 {key(k)} {key(k)} " + " ".join(str(ord(c)) for c in v)

(Path(__file__).resolve().parents[1] / "cli/Unicode.txt").write_text("\n".join(rows()) + "\n", encoding="ascii")
