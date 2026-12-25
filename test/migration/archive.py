"""Load the pre-migration proof over the live grammar, never the converse."""
from pathlib import Path
import re
import shutil
import subprocess

revision = 'b740eb2712900932648552cabd30958316e74d07'
legacy = Path('build/legacy')
shutil.rmtree(legacy, ignore_errors=True)
legacy.mkdir(parents=True, exist_ok=True)
base = 'theories/commonmark'
with subprocess.Popen(['git', 'archive', revision, 'ROOT', f'{base}/specification',
                       f'{base}/implementation', f'{base}/correctness',
                       f'{base}/Certification.thy'], stdout=subprocess.PIPE) as archive:
    subprocess.run(['tar', '-x', '-C', legacy], stdin=archive.stdout, check=True)
    if archive.wait():
        raise SystemExit(f'Cannot extract {revision}; fetch the migration baseline first.')

# Only rebuild the legacy proof through its certification theorem. The
# grammar, syntax and RTG sessions come from this checkout, under their
# current names; renames.tsv lists the names changed since the archive.
current_session = {'CM_Syntax': 'CommonMark_Syntax', 'Markdown': 'CommonMark_Grammar'}
renames = [line.split('\t') for line in Path('test/migration/renames.tsv').read_text().splitlines()
           if not line.startswith('#')]
current_theory = {old: new for kind, old, new in renames if kind == 'theory'}
current_fact = {old: new for kind, old, new in renames if kind == 'fact'}
manifest = legacy / 'ROOT'
blocks = [b for b in re.split(r'(?m)(?=^session )', manifest.read_text()) if b.strip()]
names = [block.split()[1] for block in blocks]
selected = [name for name in names[:names.index('CommonMark') + 1]
            if name not in current_session]
qualifier = re.compile(r'\b(' + '|'.join(selected) + r')\b')
live = re.compile(r'\b(' + '|'.join(current_session) + r')\b')

# Isabelle rejects two theories with one base name in the same import graph.
live_names = {f.stem for d in ('theories/library', 'theories/lbt', 'theories/rtg', f'{base}/grammar',
                               f'{base}/syntax', f'{base}/unicode') for f in Path(d).rglob('*.thy')}
theories = list((legacy / base).rglob('*.thy'))
clashes = {f.stem for f in theories} & live_names


def rename_sessions(text):
    return live.sub(lambda m: current_session[m[1]], qualifier.sub(r'Legacy_\1', text))


def rename_import(token):
    session, dot, theory = token.rpartition('.')
    if session in current_session:
        return f'{current_session[session]}.{current_theory.get(theory, theory)}'
    if theory in clashes:
        theory = 'Legacy_' + theory
    return ('Legacy_' if session in selected else '') + session + dot + theory


def rename_qualifier(match):
    theory = match[1]
    if theory in clashes:
        return f'Legacy_{theory}.'
    return current_theory.get(theory, theory) + '.'


# Isabelle session names also key the shared heap cache. Never overwrite a
# production session with the historical proof or load two different RTGs.
sessions = []
for name, block in zip(names, blocks):
    if name not in selected:
        continue
    if name == 'CommonMark':
        block = block.replace('theories CommonMark Examples', 'theories Certification')
    lines = []
    for line in rename_sessions(block).splitlines():
        if line.startswith('  theories '):
            line = '  theories ' + ' '.join(map(rename_import, line.split()[1:]))
        lines.append(line)
    sessions.append('\n'.join(lines) + '\n\n')
manifest.write_text(''.join(sessions))
qualified = re.compile(r"(?<![\w.'])(" + '|'.join(sorted(clashes | set(current_theory))) + r')\.(?=[a-z])')
fact = re.compile(r"(?<![\w'])(" + '|'.join(current_fact) + r")(?![\w'])")
for theory in theories:
    header, sep, body = theory.read_text().partition('\nbegin')
    head, imports, parents = header.partition('imports')
    parents = re.sub(r'[\w.]+', lambda m: rename_import(m[0]), parents)
    target = theory
    if theory.stem in clashes:
        head = head.replace(theory.stem, 'Legacy_' + theory.stem)
        target = theory.with_stem('Legacy_' + theory.stem)
        theory.unlink()
    body = fact.sub(lambda m: current_fact[m[1]], qualified.sub(rename_qualifier, body))
    target.write_text(head + imports + parents + sep + body)
