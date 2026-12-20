"""Compile and exercise the independent LBT export on the spec sources."""
from pathlib import Path
from base64 import b64encode
import json
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parent
scala = Path(os.environ["SCALA_HOME"]).resolve()
rows = json.loads((root.parent / "test/spec.json").read_text(encoding="utf8"))
assert [r["example"] for r in rows] == list(range(1, 653))
wire = b"".join(b64encode(r["markdown"].encode()) + b"\n" for r in rows)
# Include CR and CRLF combinations, NUL and non-BMP characters.
wire += b"".join(b64encode(s.encode()) + b"\n" for s in
                 ["", "\r", "\r\n", "\r\r\n", "\n\r", "\0", "𠮷\r\n\0"])
with tempfile.TemporaryDirectory() as tmp:
    jar = str(Path(tmp) / "tape.jar")
    parser = str(root / "CommonMark-HOL.jar")
    subprocess.run([str(scala / "bin/scalac"), "-no-indent",
                    "-d", jar, "generated/code/CommonMark.scala", "generated/code/LinearTape.scala", "Tape_Check.scala"],
                   cwd=root, check=True)
    subprocess.run(["java", "-cp", os.pathsep.join([jar, parser]), "Tape_Check"],
                   input=wire, cwd=root, check=True)
