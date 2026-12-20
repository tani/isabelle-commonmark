"""Compare standalone parsers with exact verification and fresh JVMs."""
import argparse
import base64
import json
from pathlib import Path
import statistics
import subprocess
import time

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("jars", type=Path, nargs="*", default=[root.parent / "build/CommonMark-HOL.jar"])
parser.add_argument("--runs", type=int, default=3)
args = parser.parse_args()
if args.runs < 1:
    parser.error("--runs must be positive")
rows = json.loads((root.parent / "test/spec.json").read_text(encoding="utf-8"))
wire = b"".join(base64.b64encode(r["markdown"].encode()) + b"\n" for r in rows)
expected = [r["html"].encode() for r in rows]
times = {path: [] for path in args.jars}
for i in range(args.runs):
    for jar in args.jars[::(-1)**i]:
        cmd = ["java", "-XX:ActiveProcessorCount=3", "-Xmx640m", "-jar", jar, "--batch"]
        start = time.perf_counter()
        result = subprocess.run(cmd, input=wire, stdout=subprocess.PIPE, check=True)
        elapsed = time.perf_counter() - start
        if [base64.b64decode(s, validate=True) for s in result.stdout.splitlines()] != expected:
            raise SystemExit(f"HTML mismatch for {jar}")
        times[jar].append(elapsed)
for jar, samples in times.items():
    print(f"{jar} | {len(rows)} inputs | median {statistics.median(samples):.3f}s",
          " ".join(f"{x:.3f}s" for x in samples))
