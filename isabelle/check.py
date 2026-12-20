"""Exact byte comparison. The subprocess receives only the Markdown sources."""
from base64 import b64encode, b64decode
from pathlib import Path
import json
import subprocess
import sys

rows = json.loads(Path("../test/spec.json").read_text(encoding="utf8"))
assert [x["example"] for x in rows] == list(range(1,653))
wire = b"".join(b64encode(x["markdown"].encode()) + b"\n" for x in rows)
result = subprocess.run(sys.argv[1:]+["--batch","--check"], input=wire,
                        stdout=subprocess.PIPE)
lines = result.stdout.splitlines()
errors = 0
for row, line in zip(rows, lines):
    actual = b64decode(line, validate=True)
    if actual != row["html"].encode():
        errors += 1
        print(row["example"],row["section"],repr(row["markdown"]),repr(actual),repr(row["html"]))
print(f"CommonMark 0.31.2 | {len(lines)-errors}/652 exact HTML | {len(lines)} composed vs staged checks")
if result.returncode or len(lines)!=len(rows) or errors:
    sys.exit(1)
