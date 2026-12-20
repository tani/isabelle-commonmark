"""Long inputs for the exported Scala parser. No reference parser required."""
import base64
from pathlib import Path
import subprocess

cases = [
    ("plain", "a"*30000, "<p>"+"a"*30000+"</p>\n"),
    ("paragraphs", "hi\n\n"*5000, "<p>hi</p>\n"*5000),
    ("escapes", "\\*"*10000, "<p>"+"*"*10000+"</p>\n"),
    ("blank", "\n"*16000, ""),
    ("indented", "    code\n"*5000, "<pre><code>"+"code\n"*5000+"</code></pre>\n"),
    ("quote", "> "*300+"abc", "<blockquote>\n"*300+"<p>abc</p>\n"+"</blockquote>\n"*300),
    ("softbreaks", "a\n"*5000, "<p>"+"a\n"*4999+"a</p>\n"),
    ("list", "- x\n"*5000, "<ul>\n"+"<li>x</li>\n"*5000+"</ul>\n"),
    ("run", "*"*20000+"!", "<p>"+"*"*20000+"!</p>\n"),
    ("unicode", "あ😀"*10000, "<p>"+"あ😀"*10000+"</p>\n"),
]
jar = Path(__file__).with_name("CommonMark-HOL.jar")
wire = b"".join(base64.b64encode(text.encode()) + b"\n" for _, text, _ in cases)
result = subprocess.run(["java", "-Xmx640m", "-jar", jar, "--batch"],
                        input=wire, stdout=subprocess.PIPE)
rows = result.stdout.splitlines()
for (name, _, expected), row in zip(cases, rows):
    if base64.b64decode(row, validate=True) != expected.encode():
        raise SystemExit(f"Wrong HTML for {name}")
if len(rows) != len(cases) or result.returncode:
    raise SystemExit(f"Stopped after {len(rows)} cases")
print(f"Long inputs | {len(rows)}/{len(cases)} exact HTML")
