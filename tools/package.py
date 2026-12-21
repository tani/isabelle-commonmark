"""Package the unmodified Scala export and its data as a Java application."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
os.chdir(root)
scala = Path(os.environ["SCALA_HOME"]).resolve()
libs = [scala / "lib" / s for s in ("scala-library-2.13.14.jar", "scala3-library_3-3.3.4.jar")]
if not all(f.is_file() for f in libs):
    raise SystemExit("Expected the Scala 3.3.4 distribution bundled with Isabelle2025-2")

with tempfile.TemporaryDirectory() as tmp:
    app = Path(tmp) / "app.jar"
    # Write straight to a jar. The Isabelle export contains both Nat and nat.
    subprocess.run([str(scala / "bin/scalac"), "-no-indent", "-d", app, "generated/code/CommonMark.scala",
                    "cli/Main.scala", "cli/UnicodeTables.scala"], check=True)
    out = root / "build/CommonMark-HOL.jar"
    out.parent.mkdir(exist_ok=True)
    with ZipFile(out, "w") as jar:
        def put(name, data):
            entry = ZipInfo(name)
            entry.external_attr = 0o100644 << 16
            jar.writestr(entry, data, compress_type=ZIP_DEFLATED)

        put("META-INF/MANIFEST.MF", b"Manifest-Version: 1.0\r\nMain-Class: Main\r\n\r\n")
        for part in [app, *libs]:
            with ZipFile(part) as src:
                for name in sorted(src.namelist()):
                    if name.endswith(".class") or name in ("NOTICE","LICENSE"):
                        put(name, src.read(name))
        put("Unicode.txt", Path("cli/Unicode.txt").read_bytes())
        put("META-INF/GPL-3.0.txt", Path("LICENSE").read_bytes())
        put("META-INF/Scala3-LICENSE", (scala / "LICENSE").read_bytes())
        for name in ("Isabelle", "CommonMark", "Python", "Unicode"):
            f = Path("licenses") / (name + ".txt")
            put("META-INF/" + f.name, f.read_bytes())
        put("META-INF/CommonMark-NOTICE", Path("NOTICE").read_bytes())
    print(out.name, out.stat().st_size, "bytes")
