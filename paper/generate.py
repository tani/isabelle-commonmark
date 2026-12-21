"""Produce a Typst appendix of the paper from an Isabelle checkout."""
from pathlib import Path
import re, sys, collections, hashlib, json, shutil, textwrap
here=Path(__file__).resolve().parent
root = here.parent
dest = root / 'build/book/document'
dest.mkdir(parents=True, exist_ok=True)
sources = sorted(root.glob('theories/**/*.thy'))
files = {f.stem: f for f in sources}
if len(files) != len(sources):
    raise ValueError("Duplicate theory name")
inputs = sources + [root/'ROOT', root/'docs/notation.typ'] + sorted(
    f for f in here.iterdir() if f.suffix in {'.typ', '.thy', '.py', '.css'} or f.name == 'ROOT')
manifest = ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(root)}\n'
                   for f in inputs)
fingerprint = hashlib.sha256(manifest.encode()).hexdigest()[:16]
decls='class instantiation syntax translations no_notation notation type_synonym datatype cm_rule production inductive fun primrec definition abbreviation'.split()
stop='end instance begin text section subsection lemma theorem lemmas declare named_theorems ML local_setup parse_translation export_code method_setup method setup bundle'.split()
def extract(f):
    src=f.read_text()
    # Mask ML and prose while preserving source positions.
    masked=re.sub(r'(?ms)^(?:ML|local_setup|parse_translation|text|section|subsection)\s+\\<open>.*?\\<close>',lambda m:'text'+'\n'*m[0].count('\n'),src)
    lines=src.splitlines()
    cmds=[(i,l.split()[0]) for i,l in enumerate(masked.splitlines()) if l and l[0].isalpha() and l.split()[0] in decls+stop]
    cmds.append((len(lines),'end'))
    for (i,k),(j,_) in zip(cmds,cmds[1:]):
        if k not in decls and not (k=='lemma' and '[code]' in lines[i]) and not (k in ['lemma','theorem'] and lines[i].split()[1].rstrip(':') in 'builds_activeResultL builds_frontTickL unicode_LBT unicode_table document_bitsW compiled_correctH next_traceH cap_nextH stream_outputW word_step_simulation scanner_bracket_bound build_pipeline resource_preservation LBATG_sound LBATG_complete LBATG_simulation typed_spaceG LBATG_iff_table pipelineG_correct commonmark_LBATG commonmark_yieldsG lbHtml_code grammar_program_if_ticks output_finite'.split()+['commonmark_to_html','grammar_program','rendererW_proved','htmlBitsW_inj','output_linear','parse_total','grammar_result','compileL_correct','machine_table']):continue
        data='\n'.join(lines[i:j]).rstrip()
        if k in ['lemma','theorem']:data=re.split(r'\n\s*(?:proof|by|using|unfolding|apply)\b',data)[0]
        assert data.count('"')%2==0,(f,i,data)
        yield (i+1,k,data)
parts={name:list(extract(f)) for name,f in files.items()}
for name,f in files.items():
    lines=f.read_text().splitlines()
    expected=[i for i,s in enumerate(lines,1) if s and s.split(' ')[0] in decls]
    assert expected==[i for i,k,d in parts[name] if k in decls], name
    for i,k,d in parts[name]:
        assert d=='\n'.join(lines[i-1:i-1+len(d.splitlines())]).rstrip(),(name,i)
alltext='\n'.join(d for part in parts.values() for _,_,d in part)
if '--check' in sys.argv:
    print(len(alltext.splitlines()),len(alltext),sum(map(len,parts.values())))
    print(sorted(set(re.findall(r'\\<([^>]+)>',alltext))))
    print([c for c in set(alltext) if ord(c)>127])
    print([(f,len(es)) for f,es in parts.items()])
    print(*[l for l in alltext.splitlines() if re.search(r'^\s*(?:proof|lemma(?! .*code)|qed|by |instance|using |have |declare |text |section |ML |apply |end\b|theory |export_code|method |named_theorems|setup |lemmas )|\\<open>',l)],sep='\n')
    exit()
groups=[
('Grammar and interpretation',[
('Rule_Syntax','Equations and guarded choice'),
('Scalars','Characters, dictionaries, entities and normalization'),
('Markup','Lexical patterns, tags and autolinks'),
('References','Labels, destinations, titles and definitions'),
('Openings','Columns, container prefixes and block starts'),
('Leaves','Literal blocks and paragraphs'),
('Blocks','Container recursion and block extraction'),
('Emphasis','Delimiter matching and code spans'),
('Inlines','Bracket scope, link epochs and inline dispatch'),
('Rendering','Resolution and denotational HTML rendering'),
('Transducer','Typed document flow and projections'),
('CommonMark','Productions, evaluation and the HTML function'),
('List_Equations','List operations used by code generation')]),
('Encoded parser states and document transitions',[
('Bracket_Space','Intermediate scanner states'),
('Delimiter_Space','Space charges for pieces and trees'),
('Space_Analysis','Bracket codes, span reductions and reference fields'),
('Block_Encoding','Block budgets, return slots and events'),
('Document_Machine','Document cells and parser transitions'),
('Word_Machine','Decoding and transitions on encoded words')]),
('Local machines and program compilation',[
('Linear_Tape','Local steps, reachability and normalization'),
('Stack_Machine','Four stacks on a single tape and binary trees'),
('Tree_Programs','Resource judgement, compilation and iteration'),
('Document_Program','Symbol encodings and the document driver'),
('Block_Program','Active block and inline interfaces'),
('Emphasis_Program','Encoded reductions and delimiter metadata'),
('Classical_CommonMark','The word machine contract')]),
('Refinement and streaming HTML output',[
('Wire','Structural codes and bounded list operations'),
('Block_State','Encoded block cursors and return states'),
('Block_Rules','Local computations for block recognition'),
('Inline_Rules','Local computations for inline recognition'),
('HTML_Renderer','Commands, alternative plans and output steps'),
('CommonMark_Classical','Finite rows, the stream judgement and the theorem')]),
('Linearly bounded attributed transducer grammars',[
('LBATG','Resource typing and two-way machine simulation'),
('CommonMark_LBATG','Document and output macros and executable refinement')])]
assert {n for _,g in groups for n,_ in g}==set(files)
counts = collections.Counter(k for part in parts.values() for _, k, _ in part)
definitions = sum(counts[k] for k in decls)
equations = sum(k == 'lemma' and '[code]' in d.splitlines()[0]
                for part in parts.values() for _, k, d in part)
interfaces = sum(counts.values()) - definitions - equations

# Decode Isabelle source symbols using the running distribution's symbol table.
symbol_file = Path(sys.argv[1]) / 'etc/symbols'
symbols = {s: chr(int(code, 16)) for s, code in
           re.findall(r'^(\\<\S+?>)\s+code:\s+0x([0-9a-fA-F]+)', symbol_file.read_text(), re.M)}
symbols.update({r'\<^sub>': '_', r'\<^sup>': '^'})


def decode(source):
    return re.sub(r'\\<[^>\s]+>', lambda m: symbols.get(m[0], m[0]), source)


def listing(source):
    lines = []
    for line in decode(source).splitlines():
        indent = min(14, len(line) - len(line.lstrip()))
        lines.extend(textwrap.wrap(line.strip(), width=98, initial_indent=' '*indent,
                                   subsequent_indent=' '*(indent+2), break_on_hyphens=False) or [''])
    return '\n'.join(lines)


index = ['theory\tline\tcommand\tfirst_line']
chapters = []
browser = []
for letter, (title, group) in zip('BCDEF', groups):
    sections = []
    for name, desc in group:
        path = files[name].relative_to(root).as_posix()
        browser.append(dict(name=name, title=desc, path=path, chapter=letter,
                            source=decode(files[name].read_text())))
        rows = []
        for line, command, body in parts[name]:
            index.append(f'{path}\t{line}\t{command}\t{body.splitlines()[0]}')
            rows.append(dict(line=line, body=listing(body)))
        sections.append(dict(name=name, title=desc, path=path, rows=rows))
    chapters.append(dict(letter=letter, title=title, sections=sections))
for f in [*here.glob('*.typ'), root/'docs/notation.typ']:
    shutil.copyfile(f, dest/f.name)
(dest/'appendix.json').write_text(json.dumps(chapters, ensure_ascii=False))
(dest/'fingerprint.txt').write_text(fingerprint)
(dest/'inventory.tsv').write_text('\n'.join(index)+'\n')
(dest/'SHA256SUMS').write_text(manifest)
(dest.parent/'theories.json').write_text(json.dumps(browser, ensure_ascii=False))
print(f'{len(files)} theories, {definitions} declarations, {equations} code equations, {interfaces} statements')
