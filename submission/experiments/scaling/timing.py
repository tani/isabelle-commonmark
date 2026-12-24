#!/usr/bin/env python3
"""Measure CPU time of the verified converter, cmark and commonmark.js.

JVM startup is measured separately by a minimal probe that initialises the
converter; workload timings measure only the conversion loop and exclude
process startup and input decoding. All numbers go to timing.json.
"""
from pathlib import Path
import base64
import csv
import importlib.util
import json
import os
import platform
import statistics
import struct
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "submission/experiments/scaling"
CREATE = ROOT / "build/scaling/timing_inputs"
OUT = HERE / "timing.json"
SCALA_HOME = Path(subprocess.check_output(
    ["isabelle", "getenv", "-b", "SCALA_HOME"], text=True).strip())
JAVA_HOME = Path(subprocess.check_output(
    ["isabelle", "getenv", "-b", "JAVA_HOME"], text=True).strip())
JAVA = str(JAVA_HOME / "bin/java")
SCALAC = str(SCALA_HOME / "bin/scalac")
CP = ":".join([
    str(ROOT / "build/scaling/timing-classes"),
    str(SCALA_HOME / "lib/scala-library-2.13.14.jar"),
    str(SCALA_HOME / "lib/scala3-library_3-3.3.4.jar"),
])
JVM_CLASSES = ROOT / "build/scaling/timing-classes"
CMARK_BIN = ROOT / "build/scaling/cmark_timing"
CMARK_LIB = ROOT / "build/reference/cmark/build/src/libcmark.a"
NODE_SCRIPT = HERE / "commonmark_timing.js"
REPEATS = {"examples_652": 5, "spec_text": 3,
           "reference_reuse_256": 5, "backticks_96": 5}


def load_steps_commonmark():
    spec = importlib.util.spec_from_file_location("sc", HERE / "steps_commonmark.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def write_inputs(path, docs):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("wb") as f:
        f.write(struct.pack(">I", len(docs)))
        for d in docs:
            b = d.encode("utf-8")
            f.write(struct.pack(">I", len(b)))
            f.write(b)


def prepare_inputs():
    rows = json.loads((ROOT / "test/spec.json").read_text(encoding="utf-8"))
    if [r["example"] for r in rows] != list(range(1, 653)):
        raise SystemExit("test/spec.json is not the pinned 652 examples")
    sc = load_steps_commonmark()
    spec_text = (ROOT / "build/reference/cmark/test/spec.txt").read_text(encoding="utf-8")
    workloads = {
        "examples_652": [r["markdown"] for r in rows],
        "spec_text": [spec_text],
        "reference_reuse_256": [sc.make("ref_reuse", 256)],
        "backticks_96": [sc.make("backticks", 96)],
    }
    paths = {}
    for name, docs in workloads.items():
        p = CREATE / (name + ".bin")
        write_inputs(p, docs)
        paths[name] = p
    return workloads, paths


def ensure_built():
    marker = JVM_CLASSES / "TimingDriver$.class"
    src = ROOT / "generated/code/CommonMark.scala"
    drv = HERE / "TimingDriver.scala"
    if (not marker.exists() or
            any(p.stat().st_mtime > marker.stat().st_mtime for p in (src, drv))):
        JVM_CLASSES.mkdir(parents=True, exist_ok=True)
        subprocess.run([SCALAC, "-J-Xss16m", "-no-indent", "-d", str(JVM_CLASSES),
                        str(src), str(drv)], check=True, cwd=ROOT,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if (not CMARK_BIN.exists() or
            HERE.joinpath("cmark_timing.c").stat().st_mtime > CMARK_BIN.stat().st_mtime):
        subprocess.run([
            "gcc", "-O2",
            "-I", str(ROOT / "build/reference/cmark/src"),
            "-I", str(ROOT / "build/reference/cmark/build/src"),
            str(HERE / "cmark_timing.c"), str(CMARK_LIB), "-o", str(CMARK_BIN)],
            check=True, cwd=ROOT)


def run_harness(cmd, repeats):
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       check=True, cwd=ROOT)
    rows = []
    for line in r.stdout.decode().splitlines():
        if not line.strip():
            continue
        parts = line.split(",")
        rows.append((int(parts[0]), int(parts[1]), int(parts[2])))
    if len(rows) != repeats:
        raise SystemExit(f"{cmd}: expected {repeats} rows, got {len(rows)}")
    return rows


def measure_process(cmd):
    """Return wall seconds and CPU seconds of a child, including startup."""
    t0 = time.perf_counter()
    p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, cwd=ROOT)
    _, status, ru = os.wait4(p.pid, 0)
    wall = time.perf_counter() - t0
    if status != 0:
        raise SystemExit(f"startup probe failed: {cmd}")
    return wall, ru.ru_utime + ru.ru_stime


def machine():
    info = {}
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                info["cpu_model"] = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass
    info.update({
        "architecture": platform.machine(),
        "kernel": platform.release(),
        "python": platform.python_version(),
        "cpu_count": os.cpu_count(),
        "java": str(JAVA),
        "load_average_start": list(os.getloadavg()),
    })
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemTotal:"):
                info["mem_total_kb"] = int(line.split()[1])
                break
    except OSError:
        pass
    return info


def summarize(rows, docs):
    cpus = [row[1] / 1e6 for row in rows]
    walls = [row[2] / 1e6 for row in rows]
    return {
        "repeats": len(rows),
        "cpu_ms_median": statistics.median(cpus),
        "wall_ms_median": statistics.median(walls),
        "cpu_ms_runs": cpus,
        "wall_ms_runs": walls,
        "per_doc_cpu_ms": statistics.median(cpus) / docs,
    }


def main():
    ensure_built()
    workloads, paths = prepare_inputs()
    result = {
        "machine": machine(),
        "notes": "CPU time measured inside each process after warm-up; process startup "
                 "is measured separately and excluded from workload timings. "
                 "Each harness runs one unmeasured warm-up pass; the listed repeats are "
                 "the measured loops and medians are over them.",
        "startup": {},
        "workloads": {},
    }
    # Startup probes (process CPU including JVM/node startup).
    probes = {
        "verified_jvm": [JAVA, "-Xss16m", "-cp", CP, "TimingDriver", "--startup"],
        "cmark": [str(CMARK_BIN), "--startup"],
        "commonmark_js": ["node", str(NODE_SCRIPT), "--startup"],
    }
    for name, cmd in probes.items():
        samples = [measure_process(cmd) for _ in range(3)]
        result["startup"][name] = {
            "wall_ms_median": statistics.median(s[0] * 1000 for s in samples),
            "cpu_ms_median": statistics.median(s[1] * 1000 for s in samples),
            "samples_wall_ms": [s[0] * 1000 for s in samples],
            "samples_cpu_ms": [s[1] * 1000 for s in samples],
        }
    for wname, docs in workloads.items():
        n = len(docs)
        out = {"docs": n, "input_bytes": sum(len(d.encode()) for d in docs)}
        r = REPEATS[wname]
        cmds = {
            "verified_jvm": [JAVA, "-Xss16m", "-cp", CP, "TimingDriver",
                             str(paths[wname]), str(r)],
            "cmark": [str(CMARK_BIN), str(paths[wname]), str(r)],
            "commonmark_js": ["node", str(NODE_SCRIPT), str(paths[wname]), str(r)],
        }
        for impl, cmd in cmds.items():
            rows = run_harness(cmd, r)
            out[impl] = summarize(rows, n)
        result["workloads"][wname] = out
        print(wname, n, "docs", file=sys.stderr)
    result["machine"]["load_average_end"] = list(os.getloadavg())
    OUT.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(OUT)


if __name__ == "__main__":
    main()
