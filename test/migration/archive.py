"""Load the pre-migration proof over the live grammar, never the converse."""
from pathlib import Path
import re
import subprocess

revision = 'b740eb2712900932648552cabd30958316e74d07'
legacy = Path('build/legacy')
legacy.mkdir(parents=True, exist_ok=True)
base = 'theories/commonmark'
with subprocess.Popen(['git', 'archive', revision, 'ROOT', f'{base}/specification',
                       f'{base}/implementation', f'{base}/correctness',
                       f'{base}/Certification.thy'], stdout=subprocess.PIPE) as archive:
    subprocess.run(['tar', '-x', '-C', legacy], stdin=archive.stdout, check=True)
    if archive.wait():
        raise SystemExit(f'Cannot extract {revision}; fetch the migration baseline first.')

# Only rebuild the legacy proof through its certification theorem. The
# actual Markdown, CM_Syntax and RTG sessions come from this checkout.
manifest = legacy / 'ROOT'
blocks = [b for b in re.split(r'(?m)(?=^session )', manifest.read_text()) if b.strip()]
names = [block.split()[1] for block in blocks]
selected = [name for name in names[:names.index('CommonMark') + 1]
            if name not in ('CM_Syntax', 'Markdown')]
qualifier = re.compile(r'\b(' + '|'.join(selected) + r')\b')
imports = re.compile(qualifier.pattern + r'(?=\.)')


def rename(text):
    return qualifier.sub(r'Legacy_\1', text)


# Isabelle session names also key the shared heap cache. Never overwrite a
# production session with the historical proof or load two different RTGs.
sessions = []
for name, block in zip(names, blocks):
    if name not in selected:
        continue
    if name == 'CommonMark':
        block = block.replace('theories CommonMark Examples', 'theories Certification')
    sessions.append(rename(block))
manifest.write_text(''.join(sessions))
for theory in (legacy / base).rglob('*.thy'):
    header, sep, body = theory.read_text().partition('\nbegin')
    theory.write_text(imports.sub(r'Legacy_\1', header) + sep + body)
