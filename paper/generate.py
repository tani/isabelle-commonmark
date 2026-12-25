"""Produce the paper appendix, declaration inventory and theory browser data from the checkout."""
from pathlib import Path
import hashlib
import json
import os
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


# The project ROOT and the self-contained ROOT files of the generic parts; ROOTS lists are inputs too.
roots = [root/'ROOT', *sorted(root.glob('theories/*/ROOT'))]
root_files = roots + sorted(root.glob('ROOTS')) + sorted(root.glob('theories/*/ROOTS'))


def parse_root(file):
    """Map each directory declared in a ROOT file (relative to it) to its session."""
    order, dirs = [], {}
    for block in re.split(r'(?m)^(?=session\s)', file.read_text())[1:]:
        header = block.split('=', 1)[0]
        name = re.match(r'session\s+"?([\w.-]+)', header)[1]
        order.append(name)
        where = re.search(r'\bin\s+"([^"]+)"', header)
        base = file.parent / (where[1] if where else name)
        dirs[Path(os.path.normpath(base)).relative_to(root)] = name
        for line in re.findall(r'(?m)^\s*directories\s+(.*)$', block):
            for quoted, bare in re.findall(r'"([^"]+)"|(\S+)', line):
                dirs[Path(os.path.normpath(base / (quoted or bare))).relative_to(root)] = name
    return order, dirs


# Generic sessions come first, then the project ROOT in its own order.
session_order, session_dirs = [], {}
for file in sorted(roots, key=lambda f: f != root/'ROOT', reverse=True):
    o, d = parse_root(file)
    session_order += o
    session_dirs.update(d)
session_rank = {s: i for i, s in enumerate(session_order)}


def session(f):
    d = f.parent.relative_to(root)
    while d != Path('.'):
        if d in session_dirs:
            return session_dirs[d]
        d = d.parent
    raise ValueError(f'No session in ROOT for {f}')


by_stem = {}
for f in sources:
    by_stem.setdefault(f.stem, []).append(f)
# A page is named by its theory, or session.theory when two sessions use one name.
page = {f: f.stem if len(fs) == 1 else f'{session(f)}.{f.stem}' for fs in by_stem.values() for f in fs}
files = {page[f]: f for f in sources}
texts = {name: f.read_text() for name, f in files.items()}

inputs = sources + root_files + [root/'docs/notation.typ', root/'cli/Unicode.txt',
                    root/'licenses/Unicode.txt', root/'test/spec.json',
                    root/'test/migration/Migration.thy'] + sorted(
    f for f in here.iterdir() if f.suffix in {'.typ', '.thy', '.py', '.css'} or f.name == 'ROOT')
manifest = ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(root)}\n'
                   for f in inputs)
fingerprint = hashlib.sha256(manifest.encode()).hexdigest()[:16]

# Declarations recorded in the inventory; statements are kept as headers only.
types = {'datatype', 'typedef', 'type_synonym', 'inductive', 'rtg_structure', 'rtg_relation'}
decls = types | {'fun', 'function', 'primrec', 'definition', 'lift_definition', 'abbreviation',
                 'rtg_fragment', 'rtg_token', 'rtg_predicate', 'rtg_render', 'rtg_rules', 'rtg_grammar',
                 'rtg_class', 'rtg_literals', 'rtg_terminals', 'rtg_lexemes', 'rtg_attribute',
                 'rtg_cases', 'rtg_primitive', 'rtg_recursive', 'rtg_template', 'rtg_output',
                 'rtg_emission'}
statements = {'lemma', 'theorem', 'corollary'}
commands = decls | statements | set(
    'inductive_cases termination instantiation end instance begin text section subsection '
    'lemmas declare ML ML_val local_setup export_code interpretation locale context '
    'external_file setup_lifting code_reserved'.split())

# Chapters in reading order, grouped in three parts. `dirs` are directories below theories/;
# a trailing "=" matches that directory only, otherwise its subdirectories belong too.
# `decls`: list every declaration; `thms`: list theorem statements. Other chapters list types and
# relations, plus everything in the `interface` theories below.
parts = ['Linear-bounded transducers', 'Ranked transduction grammars', 'CommonMark 0.31.2']
chapters_spec = [
    dict(key='library', part=0, dirs=['library'], decls=True, thms=False,
         title='Libraries: binary words and semilinear sets'),
    dict(key='lbt', part=0, dirs=['lbt'], decls=True, thms=True,
         title='Linear-bounded transducers: configurations, execution, resources and lower bounds'),
    dict(key='rtg-grammar', part=1, dirs=['rtg/grammar'], decls=True, thms=True,
         title='Ranked transduction grammars: rulebooks, equations, derivations and input attributes'),
    dict(key='rtg-syntax', part=1, dirs=['rtg/syntax'], decls=True, thms=False,
         title='Executable grammar notation'),
    dict(key='rtg-compiler', part=1, dirs=['rtg/compiler'], decls=False, thms=False,
         title='Compilation of certified grammars to tape machines'),
    dict(key='rtg-complexity', part=1, dirs=['rtg/complexity'], decls=False, thms=True,
         title='Resource bounds of compiled grammars'),
    dict(key='rtg-interpreter', part=1, dirs=['rtg/interpreter'], decls=True, thms=True,
         title='Reference interpreter: evaluation, execution, optimization and traces'),
    dict(key='rtg-verification', part=1, dirs=['rtg/verification'], decls=True, thms=True,
         title='Verification rules: contracts, composition and invariants'),
    dict(key='rtg-examples', part=1, dirs=['rtg/examples'], decls=False, thms=False,
         title='Example: word repetition'),
    dict(key='rtg', part=1, dirs=['rtg='], decls=True, thms=True,
         title='Ranked transduction grammars: endpoint theorem'),
    dict(key='cm-syntax', part=2, dirs=['commonmark/unicode', 'commonmark/syntax'], decls=True, thms=False,
         title='Scalars, Unicode data and document syntax'),
    dict(key='cm-grammar', part=2, dirs=['commonmark/grammar'], decls=False, thms=False,
         title='The CommonMark rulebook: lexical, block, inline and rendering rules and the relation'),
    dict(key='cm-certification', part=2, dirs=['commonmark/certification'], decls=False, thms=False,
         title='Proof-only certification by local invariants'),
    dict(key='cm', part=2, dirs=['commonmark='], decls=True, thms=True,
         title='Agreement, machine and derivation checker'),
    dict(key='cm-upper', part=2, dirs=['commonmark/complexity/upper'], decls=False, thms=True,
         title='Upper bounds'),
    dict(key='cm-lower', part=2, dirs=['commonmark/complexity/lower'], decls=False, thms=True,
         title='Lower bounds and nonsemilinearity'),
    dict(key='cm-classification', part=2, dirs=['commonmark/complexity/classification'], decls=False,
         thms=True, title='Classification and audit'),
    dict(key='cm-export', part=2, dirs=['commonmark/export'], decls=False, thms=False,
         title='Scala export')]
# Theories whose declarations all appear in the appendix; elsewhere only types and relations do.
interface = {'CM_Machine', 'Markdown', 'Denotation', 'Markdown_Certification', 'Grammar_Compilation', 'Grammar_Time_Profile', 'Grammar_Resources',
             'Squaring'}


def chapter_of(f):
    rel = f.parent.relative_to(root/'theories').as_posix()
    best = None
    for c in chapters_spec:
        for d in c['dirs']:
            exact = d.endswith('=')
            d = d.rstrip('=')
            if rel == d or (not exact and rel.startswith(d + '/')):
                if best is None or len(d) > best[0]:
                    best = (len(d), c)
    if best is None:
        raise ValueError(f'Unexpected theory directory: {rel}')
    return best[1]


def extract(text):
    # Mask ML and prose while preserving source positions.
    # ML antiquotations contain nested cartouches. Stop at the matching close.
    depth = 0
    lines = text.splitlines()
    masked = []
    for line in lines:
        if depth or re.match(r'^(?:ML|ML_val|local_setup|text|section|subsection)\s+\\<open>', line):
            masked.append('' if depth else 'text')
            depth += line.count(r'\<open>') - line.count(r'\<close>')
        else:
            masked.append(line)
    cmds = [(i, l.split()[0]) for i, l in enumerate(masked)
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
    return decode(' '.join(m[1].split())) if m else name.split('.')[-1].replace('_', ' ')


def imports(name):
    """Resolve the imports of a theory to page names; unqualified names stay in the session."""
    head = re.split(r'\bkeywords\b|\bbegin\b', texts[name].split('imports', 1)[-1], 1)[0]
    own = session(files[name])
    found = []
    for token in re.findall(r'"([^"]+)"|([\w.]+)', head):
        token = (token[0] or token[1]).split('/')[-1]
        sess, _, stem = token.rpartition('.')
        stem = stem or token
        hits = [p for p in by_stem.get(stem, []) if not sess or session(p) == sess]
        hits = [p for p in hits if session(p) == own] or hits
        if len(hits) == 1 and page[hits[0]] != name and page[hits[0]] not in found:
            found.append(page[hits[0]])
    return found


def keep(name, kind):
    if kind in types:
        return True
    c = chapter_of(files[name])
    stem = files[name].stem
    if kind in statements:
        return (c['thms'] or stem in interface) and kind == 'theorem'
    return c['decls'] or stem in interface


# Fixed reading order for endpoints and the generic tape theories; others sort by name.
rank = {'CM_Machine': 0, 'Agreement': 1, 'Observation': 2, 'Derivation_Checker': 3,
        'Render_Run': 4, 'CommonMark': 5, 'Examples': 6, 'Denotation': 1, 'Markdown_Certification': 0,
        'Phrase_Evaluation': 0, 'Evaluator_Correctness': 1, 'Well_Formedness_Code': 2, 'Grammar_Execution': 3,
        'Optimized_Evaluation': 4, 'Grammar_Trace': 5,
        'Phrase_Contracts': 0, 'Contract_Rules': 1, 'Loop_Invariants': 2, 'Grammar_Contracts': 3, 'LBT_Machine': 0, 'LBT_Configuration': 1, 'LBT_Execution': 2, 'Transduction': 3,
        'LBT_Resources': 4, 'Crossing_Sequences': 5, 'Splicing': 6, 'Crossing_Counting': 7, 'LBT': 8,
        'Squaring': 20, 'Markdown': 0, 'Productions': 0, 'Rulebook_Equations': 1, 'Bounded_Derivations': 2}
index = ['theory\tline\tcommand\tfirst_line']
chapters, browser = [], []
for i, c in enumerate(chapters_spec, start=1):
    letter = string.ascii_uppercase[i]
    sections, groups = [], {}
    members = sorted((n for n in files if chapter_of(files[n]) is c),
                     key=lambda n: (rank.get(files[n].stem, 9), n))
    for name in members:
        path = files[name].relative_to(root).as_posix()
        ttl = title(name)
        deps = imports(name)
        sess = session(files[name])
        groups.setdefault(sess, []).append(dict(name=name, title=ttl, path=path))
        (browser_dir/f'{name}.json').write_text(json.dumps(
            dict(name=name, title=ttl, path=path, chapter=letter, session=sess, deps=deps,
                 source=decode(texts[name])), ensure_ascii=False))
        rows = []
        for line, kind, body in extract(texts[name]):
            index.append(f'{path}\t{line}\t{kind}\t{body.splitlines()[0]}')
            if keep(name, kind):
                rows.append(dict(line=line, body=listing(body)))
        if rows:
            sections.append(dict(name=name, title=ttl, path=path, rows=rows))
    chapters.append(dict(letter=letter, dir=c['key'], part=c['part'], title=c['title'], sections=sections))
    order = sorted(groups, key=session_rank.__getitem__)
    for sess in order:
        browser.append(dict(letter=letter, title=f"{c['title']}: {sess}" if len(order) > 1 else c['title'],
                            session=sess, theories=groups[sess]))

listed = [t['name'] for group in browser for t in group['theories']]
if sorted(listed) != sorted(files):
    raise ValueError('Theory browser must list each theory exactly once')

for f in [*here.glob('*.typ'), root/'docs/notation.typ']:
    shutil.copyfile(f, dest/f.name)
(dest/'appendix.json').write_text(json.dumps(dict(parts=parts, chapters=chapters), ensure_ascii=False))
(dest/'fingerprint.txt').write_text(fingerprint)
(dest/'inventory.tsv').write_text('\n'.join(index)+'\n')
(dest/'SHA256SUMS').write_text(manifest)
(browser_dir/'index.json').write_text(json.dumps(browser, ensure_ascii=False))
shown = sum(len(s['rows']) for c in chapters for s in c['sections'])
print(f"{len(files)} theories, {len(index) - 1} inventory entries, {shown} listed in the appendix")
