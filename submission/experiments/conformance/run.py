"""Differential testing of the verified CommonMark converter against cmark and
commonmark.js (both CommonMark 0.31.2).

Usage:
    python3 submission/experiments/conformance/run.py            # recorded run (100000 documents)
    python3 submission/experiments/conformance/run.py --total 6000 --out build/conformance/pilot

Every document is generated from the recorded seed by generate.py.  The three
converters are driven through the same Base64 line protocol as
`cli/Main.scala --batch`.
"""
import argparse
import base64
from collections import Counter, defaultdict
import difflib
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BUILD = ROOT / "build" / "conformance"
JAR = ROOT / "build" / "commonmark.jar"
SPEC = ROOT / "test" / "spec.json"
CMARK_BIN = BUILD / "cmark_batch"
CMARK_LIB = ROOT / "build/reference/cmark/build/src/libcmark.a"
CMARK_SRC = ROOT / "build/reference/cmark/src"
CMARK_HEADERS = ROOT / "build/reference/cmark/build/src"
JS_DIR = ROOT / "build/reference/js/node_modules/commonmark"
JS_BATCH = HERE / "commonmarkjs_batch.js"

sys.path.insert(0, str(HERE))
import generate  # noqa: E402

SEED = 20261225
TOTAL = 100000
MAX_CHARS = generate.MAX_CHARS
GENERATOR_SHARES = {"soup": 1, "mutation": 1, "structured": 1}
CLASSES = [
    "agree",                 # the three outputs are equal
    "ours_differs_refs_agree",
    "js_differs_ours_cmark_agree",
    "cmark_differs_ours_js_agree",
    "all_differ",
    "error",
]

# The renderers disagree only on whether an apostrophe inside a double-quoted
# attribute value is written as a numeric character reference or literally
# (cmark and our converter write `&#x27;`, commonmark.js writes `'`).  The
# normaliser undoes only that encoding, inside attribute values.
_ATTR = re.compile(r'="([^"]*)"')
_APOS = re.compile(r"&#x27;|&#39;|&apos;")
NORMALIZER = ("inside double-quoted HTML attribute values, replace &#x27;, &#39;, "
              "and &apos; by an ASCII apostrophe")


def normalise(html: str) -> str:
    return _ATTR.sub(lambda m: '="' + _APOS.sub("'", m.group(1)) + '"', html)


def raw_class(o: bytes, c: bytes, j: bytes) -> str:
    if o == c == j:
        return "agree"
    if o == c:
        return "js_differs_ours_cmark_agree"
    if o == j:
        return "cmark_differs_ours_js_agree"
    if c == j:
        return "ours_differs_refs_agree"
    return "all_differ"


def classes(o: bytes, c: bytes, j: bytes):
    """(raw class, normalised class)."""
    return raw_class(o, c, j), raw_class(normalise(o.decode("utf-8", "replace")).encode(),
                                         normalise(c.decode("utf-8", "replace")).encode(),
                                         normalise(j.decode("utf-8", "replace")).encode())


# --------------------------------------------------------------------------
# Converters

def java_command():
    home = os.environ.get("ISABELLE_JDK_HOME")
    if not home:
        try:
            home = subprocess.run(["isabelle", "getenv", "-b", "ISABELLE_JDK_HOME"],
                                  stdout=subprocess.PIPE, check=True, text=True).stdout.strip()
        except Exception:
            home = ""
    java = Path(home) / "bin/java" if home else Path("java")
    return [str(java), "-Xmx640m", "-jar", str(JAR), "--batch"]


def ensure_cmark():
    if not CMARK_BIN.exists() or CMARK_BIN.stat().st_mtime < (HERE / "cmark_batch.c").stat().st_mtime:
        BUILD.mkdir(parents=True, exist_ok=True)
        cmd = ["gcc", "-O2", "-Wall", str(HERE / "cmark_batch.c"),
               "-I", str(CMARK_SRC), "-I", str(CMARK_HEADERS),
               "-DCMARK_STATIC_DEFINE", str(CMARK_LIB), "-o", str(CMARK_BIN)]
        subprocess.run(cmd, check=True)
        return " ".join(cmd)
    return f"gcc -O2 -Wall cmark_batch.c -I {CMARK_SRC} -I {CMARK_HEADERS} -DCMARK_STATIC_DEFINE {CMARK_LIB} -o {CMARK_BIN}"


def converters():
    return {"ours": java_command(), "cmark": [str(CMARK_BIN)],
            "js": ["node", str(JS_BATCH)]}


def encode(docs):
    return b"".join(base64.b64encode(d.encode("utf-8")) + b"\n" for d in docs)


def decode_lines(out, n):
    lines = out.split(b"\n")
    if lines and lines[-1] == b"":
        lines.pop()
    if len(lines) != n:
        raise ValueError(f"expected {n} output lines, got {len(lines)}")
    return [base64.b64decode(l, validate=True) for l in lines]


class BatchFailure(Exception):
    def __init__(self, name, detail, timed_out=False):
        super().__init__(f"{name}: {detail}")
        self.timed_out = timed_out


def run_one(command, docs, timeout, name):
    try:
        proc = subprocess.run(command, input=encode(docs), stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise BatchFailure(name, f"timeout after {timeout}s", timed_out=True)
    if proc.returncode != 0:
        raise BatchFailure(name, f"exit {proc.returncode}: {proc.stderr[:300]!r}")
    try:
        return decode_lines(proc.stdout, len(docs))
    except ValueError as error:
        raise BatchFailure(name, f"{error}; stderr {proc.stderr[:300]!r}")


def run_three(docs, timeout):
    cmds = converters()
    out = {}
    for name, command in cmds.items():
        out[name] = run_one(command, docs, timeout, name)
    return [tuple(out[n][i] for n in ("ours", "cmark", "js")) for i in range(len(docs))]


def run_three_robust(docs, timeout=900):
    """Run all three drivers; on failure, bisect down to single documents and
    record errors per document instead of aborting the run."""
    try:
        return run_three(docs, timeout), [None] * len(docs)
    except BatchFailure as failure:
        if len(docs) <= 1:
            err = str(failure)
            return [(None, None, None)], [err]
        mid = len(docs) // 2
        left, errs_l = run_three_robust(docs[:mid], timeout)
        right, errs_r = run_three_robust(docs[mid:], timeout)
        return left + right, errs_l + errs_r


# --------------------------------------------------------------------------
# Spec corpus

def check_spec():
    rows = json.loads(SPEC.read_text(encoding="utf-8"))
    docs = [r["markdown"] for r in rows]
    expected = [r["html"].encode() for r in rows]
    cmds = converters()
    result = {}
    for name, command in cmds.items():
        got = run_one(command, docs, 300, name)
        wrong = [rows[i]["example"] for i in range(len(rows)) if got[i] != expected[i]]
        result[name] = {"examples": len(rows), "exact": len(rows) - len(wrong), "wrong": wrong}
    return result


# --------------------------------------------------------------------------
# Generation and classification

def split_total(total):
    names = list(GENERATOR_SHARES)
    base = total // len(names)
    counts = {n: base for n in names}
    for i in range(total - base * len(names)):
        counts[names[i]] += 1
    return counts


def generate_documents(seed, counts, spec):
    for name in counts:
        for index in range(counts[name]):
            yield name, index, generate.document(seed, name, index, spec)


def classify_run(seed, counts, spec, out_dir, timeout=900):
    started = time.perf_counter()
    per_gen = {g: Counter() for g in counts}
    per_gen_raw = {g: Counter() for g in counts}
    failures = []          # (generator, index, doc, (o, c, j)) for ours_differs_refs_agree
    ref_disagreements = []  # (generator, index, doc, (o, c, j), raw_class)
    errors = []
    class_examples = {}
    docs_by_gen = {g: [] for g in counts}
    for gen, index, doc in generate_documents(seed, counts, spec):
        docs_by_gen[gen].append(doc)
    for gen in counts:
        docs = docs_by_gen[gen]
        t = time.perf_counter()
        print(f"  {gen}: {len(docs)} documents ...", file=sys.stderr, flush=True)
        results, errs = run_three_robust(docs, timeout)
        for index, ((o, c, j), err) in enumerate(zip(results, errs)):
            if err is not None:
                per_gen[gen]["error"] += 1
                per_gen_raw[gen]["error"] += 1
                errors.append({"generator": gen, "index": index, "document": docs[index], "error": err})
                continue
            raw, norm = classes(o, c, j)
            per_gen[gen][norm] += 1
            per_gen_raw[gen][raw] += 1
            class_examples.setdefault((gen, norm), []).append(index)
            if norm == "ours_differs_refs_agree":
                failures.append((gen, index, docs[index], (o, c, j)))
            if norm in ("js_differs_ours_cmark_agree", "cmark_differs_ours_js_agree", "all_differ"):
                ref_disagreements.append((gen, index, docs[index], (o, c, j), raw))
        print(f"  {gen}: {time.perf_counter() - t:.1f}s", file=sys.stderr, flush=True)
        del docs_by_gen[gen]
    elapsed = time.perf_counter() - started
    return {
        "per_gen": per_gen, "per_gen_raw": per_gen_raw, "failures": failures,
        "ref_disagreements": ref_disagreements, "errors": errors,
        "elapsed": elapsed,
    }


# --------------------------------------------------------------------------
# Automatic shrinking of ours_differs_refs_agree documents

class Evaluator:
    def __init__(self):
        self.cache = {}

    def evaluate(self, docs):
        unknown = sorted({d for d in docs if d not in self.cache})
        if unknown:
            results, errs = run_three_robust(unknown, 300)
            for d, res, err in zip(unknown, results, errs):
                self.cache[d] = (res, err)
        return {d: self.cache[d] for d in docs}

    def is_target(self, doc, o, c, j):
        if o is None:
            return False
        return classes(o, c, j)[1] == "ours_differs_refs_agree"


def shrink_all(failures, evaluator):
    """Delete chunks of characters while `ours_differs_refs_agree` survives.
    All states advance in lockstep; candidates are deduplicated and cached."""
    states = []
    for gen, index, doc, outputs in failures:
        states.append({"gen": gen, "index": index, "origin": doc, "cur": doc,
                       "k": max(1, len(doc) // 2)})
    evaluator.evaluate([s["cur"] for s in states])
    rounds = 0
    active = states
    while active:
        rounds += 1
        proposals = {}
        for st in active:
            cur, k = st["cur"], st["k"]
            if k <= 0:
                continue
            cands = []
            for i in range(0, len(cur), k):
                cand = cur[:i] + cur[i + k:]
                if cand and cand != cur:
                    cands.append(cand)
            proposals[id(st)] = cands
        wanted = [c for cands in proposals.values() for c in cands if c not in evaluator.cache]
        evaluator.evaluate(wanted)
        for st in active:
            if st["k"] <= 0:
                continue
            accepted = None
            for cand in proposals[id(st)]:
                (o, c, j), err = evaluator.cache[cand]
                if evaluator.is_target(cand, o, c, j):
                    accepted = cand
                    break
            if accepted is not None:
                st["cur"] = accepted
                st["k"] = max(1, len(accepted) // 2)
            else:
                st["k"] //= 2
        active = [st for st in active if st["k"] > 0 and len(st["cur"]) > 1]
    for st in states:
        (o, c, j), err = evaluator.cache[st["cur"]]
        st["outputs"] = (o, c, j)
    return states, rounds, len(evaluator.cache)


def signature_text(text):
    """Shape of an output: letters, digits, and non-ASCII runs collapsed."""
    text = re.sub(r"[A-Za-z]+", "W", text)
    text = re.sub(r"[0-9]+", "N", text)
    text = re.sub(r"[^\x00-\x7f]+", "U", text)
    return text


def output_diff_signature(a, b):
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    ops = [(tag, signature_text(a[i1:i2])[:40], signature_text(b[j1:j2])[:40])
           for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag != "equal"]
    return tuple(ops[:2])


def cluster_minimal(states):
    groups = defaultdict(list)
    for st in states:
        o, c, j = st["outputs"]
        key = output_diff_signature(normalise(o.decode("utf-8")),
                                    normalise(c.decode("utf-8")))
        groups[key].append(st)
    clusters = []
    for key, members in groups.items():
        members.sort(key=lambda s: (len(s["cur"]), s["cur"]))
        rep = members[0]
        o, c, j = rep["outputs"]
        clusters.append({
            "count": len(members),
            "distinct_minimal": len({s["cur"] for s in members}),
            "minimal": rep["cur"],
            "ours": o.decode("utf-8"),
            "cmark": c.decode("utf-8"),
            "js": j.decode("utf-8"),
            "examples": [{"generator": s["gen"], "index": s["index"], "document": s["origin"]}
                         for s in members[:3]],
            "origins": Counter(s["gen"] for s in members),
        })
    clusters.sort(key=lambda c: (-c["count"], c["minimal"]))
    for i, cl in enumerate(clusters, 1):
        cl["id"] = f"ours-{i}"
        cl["origins"] = dict(cl["origins"])
    return clusters


# --------------------------------------------------------------------------
# Brief clustering of reference-vs-reference disagreements

def ref_signature(o, c, j, raw):
    co = normalise(o.decode("utf-8", "replace"))
    cc = normalise(c.decode("utf-8", "replace"))
    cj = normalise(j.decode("utf-8", "replace"))
    # signature uses the pair of outputs that differ most simply
    a, b = (cc, cj) if cc != cj else (co, cj)
    return (raw, output_diff_signature(a, b))


def cluster_references(ref_disagreements):
    groups = defaultdict(list)
    for gen, index, doc, outputs, raw in ref_disagreements:
        groups[ref_signature(*outputs, raw)].append((gen, index, doc, outputs, raw))
    clusters = []
    for sig, members in groups.items():
        members.sort(key=lambda m: (len(m[2]), m[2]))
        gen, index, doc, (o, c, j), raw = members[0]
        clusters.append({
            "raw_class": raw,
            "signature": [list(sig[0])] + [list(op) for op in sig[1]],
            "count": len(members),
            "origins": dict(Counter(m[0] for m in members)),
            "document": doc,
            "example": {"generator": gen, "index": index},
            "ours": o.decode("utf-8", "replace"),
            "cmark": c.decode("utf-8", "replace"),
            "js": j.decode("utf-8", "replace"),
        })
    clusters.sort(key=lambda c: (-c["count"], c["document"]))
    for i, cl in enumerate(clusters, 1):
        cl["id"] = f"refs-{i}"
    return clusters


# --------------------------------------------------------------------------
# Metadata

def versions():
    def out(cmd):
        try:
            return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, check=True).stdout.strip().splitlines()[0]
        except Exception as error:
            return f"unknown: {error}"
    jar_sha = hashlib.sha256(JAR.read_bytes()).hexdigest()
    spec_sha = hashlib.sha256(SPEC.read_bytes()).hexdigest()
    return {
        "ours_jar": str(JAR.relative_to(ROOT)),
        "ours_jar_sha256": jar_sha,
        "cmark_version": out([str(ROOT / "build/reference/cmark/build/src/cmark"), "--version"]),
        "cmark_reference_rev": "eec0eeba6d31189fd828314576494566d539b1e3",
        "commonmark_js": json.loads((JS_DIR / "package.json").read_text())["version"],
        "node": out(["node", "--version"]),
        "java": out(java_command()[:1] + ["-version"]),
        "python": sys.version.split()[0],
        "spec_sha256": spec_sha,
        "max_chars": MAX_CHARS,
        "seed": SEED,
        "normalizer": NORMALIZER,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=SEED)
    parser.add_argument("--total", type=int, default=TOTAL)
    parser.add_argument("--out", type=Path, default=HERE)
    parser.add_argument("--no-shrink", action="store_true")
    args = parser.parse_args()
    out_dir = args.out
    out_dir.mkdir(parents=True, exist_ok=True)
    BUILD.mkdir(parents=True, exist_ok=True)
    build_cmd = ensure_cmark()

    print("versions and spec corpus ...", file=sys.stderr)
    meta = versions()
    meta["seed"] = args.seed
    meta["generator_counts"] = split_total(args.total)
    meta["total"] = sum(meta["generator_counts"].values())
    spec_report = check_spec()
    spec = generate.spec_sources()

    t0 = time.perf_counter()
    run = classify_run(args.seed, meta["generator_counts"], spec, out_dir)
    run_time = time.perf_counter() - t0

    def counter_dict(counter):
        return {name: int(counter.get(name, 0)) for name in CLASSES if counter.get(name, 0)}

    results = {
        "versions": meta,
        "commands": {
            "build_cmark_driver": build_cmd,
            "ours": " ".join(converters()["ours"]),
            "cmark": " ".join(converters()["cmark"]),
            "js": " ".join(converters()["js"]),
            "run": "python3 submission/experiments/conformance/run.py "
                   f"--seed {args.seed} --total {args.total}",
        },
        "spec_652": spec_report,
        "counts": {
            "normalized": {gen: counter_dict(run["per_gen"][gen]) for gen in meta["generator_counts"]},
            "raw": {gen: counter_dict(run["per_gen_raw"][gen]) for gen in meta["generator_counts"]},
            "total_normalized": counter_dict(sum(run["per_gen"].values(), Counter())),
            "total_raw": counter_dict(sum(run["per_gen_raw"].values(), Counter())),
        },
        "errors": run["errors"],
        "timing_seconds": {"conversion": round(run_time, 1)},
    }
    print(f"conversion took {run_time:.1f}s; errors {len(run['errors'])}", file=sys.stderr)

    clusters = []
    if run["failures"] and not args.no_shrink:
        print(f"shrinking {len(run['failures'])} ours-vs-refs failures ...", file=sys.stderr)
        t = time.perf_counter()
        evaluator = Evaluator()
        states, rounds, evals = shrink_all(run["failures"], evaluator)
        clusters = cluster_minimal(states)
        results["shrinking"] = {"failures": len(run["failures"]), "rounds": rounds,
                                "documents_evaluated": evals,
                                "seconds": round(time.perf_counter() - t, 1),
                                "clusters": len(clusters)}
        print(f"shrinking took {time.perf_counter() - t:.1f}s, {len(clusters)} clusters", file=sys.stderr)
    elif run["failures"]:
        clusters = [{"id": f"ours-{i}", "count": 1, "minimal": d,
                     "ours": o.decode("utf-8"), "cmark": c.decode("utf-8"), "js": j.decode("utf-8")}
                    for i, (_, _, d, (o, c, j)) in enumerate(run["failures"], 1)]

    ref_clusters = cluster_references(run["ref_disagreements"])
    results["reference_disagreements"] = {
        "total_normalized": int(sum(run["per_gen"][g]["js_differs_ours_cmark_agree"]
                                   + run["per_gen"][g]["cmark_differs_ours_js_agree"]
                                   + run["per_gen"][g]["all_differ"]
                                   for g in meta["generator_counts"])),
        "clusters": len(ref_clusters),
    }

    verdicts_file = HERE / "verdicts.json"
    if verdicts_file.exists():
        verdicts = json.loads(verdicts_file.read_text(encoding="utf-8"))
        for cluster in clusters:
            if cluster["minimal"] in verdicts:
                cluster["diagnosis"] = verdicts[cluster["minimal"]]
    (out_dir / "results.json").write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n",
                                          encoding="utf-8")
    (out_dir / "clusters.json").write_text(
        json.dumps({"ours_differs_refs_agree": clusters,
                    "reference_disagreements": ref_clusters},
                   ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {out_dir / 'results.json'} and {out_dir / 'clusters.json'}", file=sys.stderr)


if __name__ == "__main__":
    main()
