"""Produce the paper appendix, declaration inventory and theory browser data from the checkout."""
from pathlib import Path
import hashlib
import json
import re
import shutil
import sys
import string
import textwrap

here = Path(__file__).resolve().parent
root = here.parent
dest = root / 'build/book/document'
browser_dir = root / 'build/book/browser'
dest.mkdir(parents=True, exist_ok=True)
shutil.rmtree(browser_dir, ignore_errors=True)
browser_dir.mkdir(parents=True)

sources = sorted(root.glob('theories/**/*.thy'))
files = {f.stem: f for f in sources}
if len(files) != len(sources):
    raise ValueError('Duplicate theory name')  # browser pages are keyed by stem
texts = {name: f.read_text() for name, f in files.items()}

inputs = sources + [root/'ROOT', root/'docs/notation.typ', root/'cli/Unicode.txt',
                    root/'licenses/Unicode.txt', root/'test/spec.json'] + sorted(
    f for f in here.iterdir() if f.suffix in {'.typ', '.thy', '.py', '.css'} or f.name == 'ROOT')
manifest = ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(root)}\n'
                   for f in inputs)
fingerprint = hashlib.sha256(manifest.encode()).hexdigest()[:16]

# Declarations recorded in the inventory; statements are kept as headers only.
types = {'datatype', 'typedef', 'type_synonym', 'inductive'}
decls = types | {'fun', 'function', 'primrec', 'definition', 'lift_definition', 'abbreviation'}
statements = {'lemma', 'theorem', 'corollary'}
commands = decls | statements | set(
    'inductive_cases termination instantiation end instance begin text section subsection '
    'lemmas declare ML ML_val local_setup export_code interpretation locale context '
    'external_file setup_lifting code_reserved'.split())

# Chapters, in order, by directory below theories/. Theories directly in theories/ are endpoints.
chapters_spec = [
    ('base', 'Shared vocabulary, lexical data and tape primitives'),
    ('grammar', 'Ranked transduction grammars: rulebooks, equations, derivations and input attributes'),
    ('tape', 'Tape compilation, resources, machine bounds and the squaring example'),
    ('markdown', 'Case study: the CommonMark rulebook, tokens and lexical normalization'),
    ('spec', 'The relational specification'),
    ('convert', 'The executable converter'),
    ('match', 'Converter and specification correspondence'),
    ('proof', 'Agreement proofs'),
    ('', 'Endpoint theorems'),
    ('lower', 'Lower bounds and nonsemilinearity')]
# Theories whose declarations all appear in the appendix; elsewhere only types and relations do.
interface = {'Converter', 'Machine', 'Markdown', 'Compilation', 'Profile', 'Resources', 'Squaring'}
interface_dirs = {'base', 'spec', 'grammar', ''}
sessions = {'base': 'Base', 'spec': 'Spec', 'convert': 'Convert', 'tape': 'Tape',
            'match': 'Correspondence', 'lower': 'CommonMark_Lower_Bounds', 'grammar': 'Grammar',
            'markdown': 'Markdown', 'proof': 'CommonMark', '': 'CommonMark'}
# Proof families live in theories/proof/<lowercase session>/; theories directly in proof/ are CommonMark.
proof_names = {s.lower(): s for s in ('HTML', 'Cuts', 'Lexing', 'Frames', 'Blocks', 'Inlines', 'Pages')}


def session(f):
    rel = f.relative_to(root/'theories').parts
    if rel[0] == 'proof' and len(rel) > 2:
        if rel[1] not in proof_names:
            raise ValueError(f'Unexpected proof session directory: {rel[1]}')
        return proof_names[rel[1]]
    return sessions[rel[0] if len(rel) > 1 else '']


def extract(text):
    # Mask ML and prose while preserving source positions.
    masked = re.sub(r'(?ms)^(?:ML|ML_val|local_setup|text|section|subsection)\s+\\<open>.*?\\<close>',
                    lambda m: 'text' + '\n' * m[0].count('\n'), text)
    lines = text.splitlines()
    cmds = [(i, l.split()[0]) for i, l in enumerate(masked.splitlines())
            if l and l[0].isalpha() and l.split()[0] in commands]
    cmds.append((len(lines), 'end'))
    for (i, k), (j, _) in zip(cmds, cmds[1:]):
        if k not in decls and k not in statements:
            continue
        data = '\n'.join(lines[i:j]).rstrip()
        if k in statements or k in {'typedef', 'lift_definition'}:
            data = re.split(r'\n\s*(?:proof|by|using|unfolding|apply)\b', data)[0]
        # Ignore escaped quotes in Isabelle string literals such as HTML attributes.
        assert re.sub(r'\\.', '', data).count('"') % 2 == 0, (i + 1, data)
        yield (i + 1, k, data)


# Decode Isabelle source symbols using the running distribution's symbol table.
symbol_file = Path(sys.argv[1]) / 'etc/symbols'
symbols = {s: chr(int(code, 16)) for s, code in
           re.findall(r'^(\\<\S+?>)\s+code:\s+0x([0-9a-fA-F]+)', symbol_file.read_text(), re.M)}
symbols.update({r'\<^sub>': '_', r'\<^sup>': '^'})
symbol = re.compile(r'\\<[^>\s]+>')


def decode(source):
    return symbol.sub(lambda m: symbols.get(m[0], m[0]), source)


def listing(source):
    lines = []
    for line in decode(source).splitlines():
        indent = min(14, len(line) - len(line.lstrip()))
        lines.extend(textwrap.wrap(line.strip(), width=98, initial_indent=' '*indent,
                                   subsequent_indent=' '*(indent+2), break_on_hyphens=False) or [''])
    return '\n'.join(lines)


def title(name):
    m = re.search(r'^section\s+\\<open>(.*?)\\<close>', texts[name], re.M | re.S)
    return decode(' '.join(m[1].split())) if m else name.replace('_', ' ')


def directory(f):
    rel = f.relative_to(root/'theories').parts
    return rel[0] if len(rel) > 1 else ''


def imports(name):
    head = re.split(r'\bkeywords\b|\bbegin\b', texts[name].split('imports', 1)[-1], 1)[0]
    return [x for x in dict.fromkeys(i.split('.')[-1] for i in re.findall(r'[\w.]+', head))
            if x in files and x != name]


def keep(name, kind):
    if kind in types:
        return True
    d = directory(files[name])
    if kind in statements:
        return (d in {'', 'lower', 'grammar'} or name in interface) and kind == 'theorem'
    return d in interface_dirs or name in interface


known = {d for d, _ in chapters_spec}
unknown = {directory(f) for f in sources} - known
if unknown:
    raise ValueError(f'Unexpected theory directories: {sorted(unknown)}')

# Root endpoints keep a fixed reading order; others sort by name.
rank = {'Agreement': 0, 'Certification': 1, 'Machine': 2, 'Examples': 3, 'Scala_Export': 4,
        'Squaring': 20, 'Markdown': 0, 'Productions': 0, 'Equations': 1, 'Composition': 2}
index = ['theory\tline\tcommand\tfirst_line']
chapters, browser = [], []
for i, (d, ctitle) in enumerate(chapters_spec, start=1):
    letter = string.ascii_uppercase[i]
    sections, groups = [], {}
    for name in sorted((n for n in files if directory(files[n]) == d), key=lambda n: (rank.get(n, 9), n)):
        path = files[name].relative_to(root).as_posix()
        ttl = title(name)
        deps = imports(name)
        groups.setdefault(session(files[name]), []).append(dict(name=name, title=ttl, path=path))
        (browser_dir/f'{name}.json').write_text(json.dumps(
            dict(name=name, title=ttl, path=path, chapter=letter, session=session(files[name]), deps=deps, source=decode(texts[name])),
            ensure_ascii=False))
        rows = []
        for line, kind, body in extract(texts[name]):
            index.append(f'{path}\t{line}\t{kind}\t{body.splitlines()[0]}')
            if keep(name, kind):
                rows.append(dict(line=line, body=listing(body)))
        if rows:
            sections.append(dict(name=name, title=ttl, path=path, rows=rows))
    chapters.append(dict(letter=letter, dir=d, title=ctitle, sections=sections))
    multi = d == 'proof'
    order = [*proof_names.values(), 'CommonMark'] if multi else [sessions[d]]
    for sess in order:
        if sess not in groups:
            continue
        browser.append(dict(letter=letter, title=f'{ctitle}: {sess}' if multi else ctitle,
                            session=sess, theories=groups[sess]))

listed = [t['name'] for group in browser for t in group['theories']]
if sorted(listed) != sorted(files):
    raise ValueError('Theory browser must list each theory exactly once')

for f in [*here.glob('*.typ'), root/'docs/notation.typ']:
    shutil.copyfile(f, dest/f.name)
(dest/'appendix.json').write_text(json.dumps(chapters, ensure_ascii=False))
(dest/'fingerprint.txt').write_text(fingerprint)
(dest/'inventory.tsv').write_text('\n'.join(index)+'\n')
(dest/'SHA256SUMS').write_text(manifest)
(browser_dir/'index.json').write_text(json.dumps(browser, ensure_ascii=False))
shown = sum(len(s['rows']) for c in chapters for s in c['sections'])
print(f"{len(files)} theories, {len(index) - 1} inventory entries, {shown} listed in the appendix")
