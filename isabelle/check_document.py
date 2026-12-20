"""Check the exported document machine and HTML pipeline on all spec examples."""
from base64 import b64encode, b64decode
from pathlib import Path
import os
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
scalac = Path(os.environ["SCALA_HOME"]).resolve() / "bin/scalac"
runtime = root / "CommonMark-HOL.jar"
if not runtime.is_file():
    raise SystemExit("Run python3 package.py first to package the Scala runtime and Unicode.txt")

# Reuse the normal UTF-8 transport, CLI and dictionary loader in a temporary driver.
driver = (root / "Main.scala").read_text(encoding="utf8")
driver = driver.replace("object Main {", "object CheckDocument {")
driver = driver.replace("import CommonMark.*", "import BoundedDoc.*")
check = """val result = html(data, src)
      if (args.contains("--check"))
        require(result == render(resolveRefs(parse(data, src))), "pipeline mismatch")"""
if driver.count(check) != 1:
    raise SystemExit("Main.scala changed. Cannot locate the staged pipeline check.")
driver = driver.replace(check, """val emitted = Iterator.unfold(word_start(src))(s => word_step(data, s)).flatten.toList
      val doc = decodeDoc(emitted)
      val result = render(resolveRefs(doc))
      val direct = parse(data, src)
      require(emitted == encodeDoc(direct), "document machine mismatch")
      require(doc == direct, "tree or definition tape mismatch")
      require(result == html(data, src), "pipeline mismatch")""")

with tempfile.TemporaryDirectory() as tmp:
    main = Path(tmp) / "CheckDocument.scala"
    main.write_text(driver, encoding="utf8")
    jar = Path(tmp) / "document.jar"
    subprocess.run([scalac, "-no-indent", "-d", jar, "generated/code/BoundedDoc.scala", main],
                   cwd=root, check=True)
    classpath = os.pathsep.join([str(jar), str(runtime)])
    command = ["java", "-Xmx640m", "-Xss8m", "-cp", classpath, "CheckDocument"]
    subprocess.run([sys.executable, "check.py", *command], cwd=root, check=True)
    print("BoundedDoc | 652/652 encoded outputs, syntax forests and ordered definition tapes match")

    # The same driver also checks each decoded document against the direct grammar.
    cases = [
        ("", ""),
        ("[" * 512, "<p>" + "[" * 512 + "</p>\n"),
        ("> " * 96 + "x", "<blockquote>\n" * 96 + "<p>x</p>\n" + "</blockquote>\n" * 96),
        ("*" * 128 + "a" + "*" * 128, "<p>" + "<strong>" * 64 + "a" + "</strong>" * 64 + "</p>\n"),
        ("[a]\n\n" + "".join(f"[a]: /{i}\n" for i in range(128)),
         '<p><a href="/0">a</a></p>\n'),
        ("[a [b](u) c](v)", '<p>[a <a href="u">b</a> c](v)</p>\n'),
    ]
    wire = b"".join(b64encode(src.encode()) + b"\n" for src, _ in cases)
    result = subprocess.run([*command, "--batch", "--check"], input=wire, cwd=root,
                            stdout=subprocess.PIPE, check=True)
    got = [b64decode(s, validate=True) for s in result.stdout.splitlines()]
    if got != [html.encode() for _, html in cases]:
        raise SystemExit("Unexpected HTML in the document machine regression tests")
    print(f"BoundedDoc | {len(cases)}/{len(cases)} additional regression cases")
