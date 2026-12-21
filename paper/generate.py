"""Produce a standalone LaTeX edition of the paper from an Isabelle checkout."""
from pathlib import Path
import re, sys, collections, hashlib
here=Path(__file__).resolve().parent
root = here.parent
dest = root / 'build/paper'
dest.mkdir(parents=True, exist_ok=True)
sources = sorted(root.glob('theories/**/*.thy'))
files = {f.stem: f for f in sources}
if len(files) != len(sources):
    raise ValueError("Duplicate theory name")
inputs = sources + [root / f for f in (
    'ROOT', 'paper/main.tex', 'paper/generate.py', 'docs/notation.tex',
    'generated/paper/grammar.tex', 'generated/paper/typing.tex')]
manifest = ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(root)}\n'
                   for f in inputs)
fingerprint = hashlib.sha256(manifest.encode()).hexdigest()[:16]
decls='class instantiation syntax translations no_notation notation type_synonym datatype cm_rule production inductive fun primrec definition abbreviation'.split()
stop='end instance begin text section subsection lemma theorem lemmas declare named_theorems ML parse_translation export_code method_setup method setup bundle'.split()
def extract(f):
    src=f.read_text()
    # Mask ML and prose while preserving source positions.
    masked=re.sub(r'(?ms)^(?:ML|parse_translation|text|section|subsection)\s+\\<open>.*?\\<close>',lambda m:'text'+'\n'*m[0].count('\n'),src)
    lines=src.splitlines()
    cmds=[(i,l.split()[0]) for i,l in enumerate(masked.splitlines()) if l and l[0].isalpha() and l.split()[0] in decls+stop]
    cmds.append((len(lines),'end'))
    for (i,k),(j,_) in zip(cmds,cmds[1:]):
        if k not in decls and not (k=='lemma' and '[code]' in lines[i]) and not (k in ['lemma','theorem'] and lines[i].split()[1].rstrip(':') in 'builds_activeResultL builds_frontTickL unicode_LBT unicode_table document_bitsW compiled_correctH next_traceH cap_nextH stream_outputW word_step_simulation scanner_bracket_bound build_pipeline grammar_program_if_ticks output_finite'.split()+['commonmark_to_html','grammar_program','rendererW_proved','htmlBitsW_inj','output_linear','parse_total','grammar_result','compileL_correct','machine_table']):continue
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
('CommonMark_Classical','Finite rows, the stream judgement and the theorem')])]
assert {n for _,g in groups for n,_ in g}==set(files)-{'Paper'} and not parts['Paper']
counts = collections.Counter(k for part in parts.values() for _, k, _ in part)
definitions = sum(counts[k] for k in decls)
equations = sum(k == 'lemma' and '[code]' in d.splitlines()[0]
                for part in parts.values() for _, k, d in part)
interfaces = sum(counts.values()) - definitions - equations

def esc(x):
    return ''.join({'_':r'\_', '#':r'\#','&':r'\&','%':r'\%', '$':r'\$', '{':r'\{','}':r'\}', '^':r'\char94{}','~':r'\char126{}','\\':r'\char92{}'}.get(c,c) for c in x)
def line(s):
    sub={'And':'bigwedge','turnstile':'vdash','and':'land','or':'lor','not':'neg','noteq':'ne','union':'cup','Union':'bigcup','box':'square'}
    sub.update(Down='Downarrow',midarrow='mathrel{-}',parallel='Vert')
    def plain(t):
        t=esc(t)
        for c in '{}$_':
            t=t.replace('\\'+c,r'\char'+str(ord(c))+'{}')
        return t.replace(',',r',\allowbreak{}')
    out=''
    end=0
    for m in re.finditer(r'\\<([a-zA-Z]+)>(?:\\<\^sub>(\w))?|\\<\^sub>(\w)|\\<\^sup>([*+?])',s):
        sym,idx,extra,sup=m.groups()
        op='\\'+sub.get(sym,sym) if sym else '{}'
        out+=plain(s[end:m.start()])+'$'+op+('_'+(idx or extra) if idx or extra else '^'+sup if sup else '')+'$'
        end=m.end()
    return out+plain(s[end:])
def tag(n):return n.replace('_','')
def group(i):return 'BCDE'[i]
out=[]
w=out.append
w(r"""
\pg\appendix
\markright{\normalfont\small\textsc{Formal specification}\hfill\textit{Reading guide}\quad}
\pdfdest name {guide} xyz
\pdfoutline goto name {guide} {A. Reading the specification}
\section{Reading the specification}
The following appendices present the grammar and machine as a sequence
of defining equations and inference rules. They use the names of the
Isabelle development with source fingerprint \id{@SOURCE@}. For a short path through
the definitions, start with \id{grammar} in \jump{CommonMark}{B.12}.
For the machine, start with \id{tableComputesW} in
\jump{CommonMarkClassical}{E.6} and work backwards from the output.

\subsection*{Document calculus}
The following two expressions and three typing rules are generated by
Isabelle from the document productions and their typing certificates.
The projections in the first expression expand the local split binder.
""")
for name in ['grammar','typing']:
    w((root/f'generated/paper/{name}.tex').read_text().replace(r'\[\begin',r'{\small\[\begin').replace(r'\]',r'\]}'))
w(r"""
\noindent For the primitive typing rules and the two projections see
\jump{Transducer}{B.11}. Composition runs from left to right. The
following notation also occurs in the lower productions.
\begin{center}\small
\begin{tabular}{lp{310pt}}
\hline
$x\longmapsto_r y$ & Defining equation for an attributed rule.\\
$b\leadsto x\ \square\ y$ & Evaluate $x$ if $b$ holds and $y$ otherwise.\\
$x\oplus_p y$ & On option failure retry $y$ with the original input.\\
$p\diamond q,\ p\oplus_l q$ & Lexical sequencing and prioritized choice.\\
$p^*,p^+,p^?$ & Zero or more, one or more, or an optional match.\\
$a\sim_d b$ & Compatibility of two delimiter records.\\
\id{x\#xs}, \id{xs @ ys} & Prepend an element and concatenate lists, respectively.\\
\id{do}, $\leftarrow$ & Sequence optional computations and bind their results.\\
\hline
\end{tabular}
\end{center}
\noindent \id{glyph ''[''} denotes 91 and \id{codes ''[]''} denotes $[91,93]$.
Isabelle expands both literals before execution. The ordered definition tape
is document data. The four dictionaries in \id{tables} are parameters
to the entire computation.

\hdg{Reading the listings}
The left margin gives the starting line of each declaration in the
named theory. Continuation lines preserve the source order. Mathematical
symbols replace Isabelle escapes. Quotation marks delimit embedded terms
and types. Wrapped lines inside string literals introduce no characters.
Click a theory name on the next page to jump to its definitions.
\pg
\pdfdest name {map} xyz
\pdfoutline goto name {map} {Theory directory}
\subsection*{Theory directory}
\noindent The final column gives the first page of each theory.
The PDF outline follows the same order.
\par\medskip
{\small
""")
for i,(title,g) in enumerate(groups):
    w(r'\par\medskip\noindent\textbf{'+group(i)+'. '+title+r'}\par\nobreak')
    for j,(n,desc) in enumerate(g,1):
        w(r'\noindent\makebox[25pt][l]{'+group(i)+'.'+str(j)+r'}\makebox[137pt][l]{\jump{'+tag(n)+r'}{\texttt{'+esc(n)+r'}}}{\footnotesize '+desc+r'}\hfill\pageref{m:'+tag(n)+r'}\par')
w(r"""}\medskip
\noindent\small The listings contain @DEFS@ declarations, @EQ@ list code equations and @IFACE@
interface statements. These include all eight results checked by the proof audit.
The display exporter \id{Paper.thy} contributes the generated formulas in Appendix A.
\normalsize
\pg
\pdfdest name {judgements} xyz
\pdfoutline goto name {judgements} {Machine judgements}
\subsection*{Machine judgements}
""")
notation=(root/'docs/notation.tex').read_text()
w(notation[notation.index("The subscript selects"):].split(r'\vfill')[0])
w(r"""
\pg
\subsection*{How to follow a computation}
\pdfdest name {route} xyz
\pdfoutline goto name {route} {Following one reference}
Consider the reference in Section~1. There are two routes from the
source to its output. The denotational route specifies the required
answer. The machine route explains which data must be live at each step.

\hdg{Recognition}
\jump{Blocks}{\id{extractBlocks}} collects the definition in the last
line. \jump{CommonMark}{\id{Presence}} projects its key. On the first
opening bracket \jump{Inlines}{\id{openBracket}} records the suffix,
piece height, image flag and epoch. At the matching closer,
\id{linkEnd} gives a direct target priority. The reference alternative
checks membership of the normalized label in the keys. Success leaves
an indirect address in the inline tree. The epoch update controls which
earlier brackets can still open a link.

\hdg{Denotation}
\jump{Rendering}{\id{resolveRefs}} traverses the forest, using
\id{addressOf} on each indirect address. The HTML functions in the same
theory determine the attribute quoting, body and paragraph boundary.
This route defines the output even when complete substitution would
exceed the available workspace.

\hdg{Representation}
\jump{SpaceAnalysis}{\id{store\_chain}} represents the saved bracket
positions by differences. \jump{DocumentMachine}{\id{encodeDoc}}
serializes definitions and syntax. Follow
\jump{WordMachine}{\id{word\_step}} for transitions on words and
\jump{DocumentProgram}{\id{driverL}} for the driver over coded values.
The local block and inline interfaces are in
\jump{BlockProgram}{D.5}. Their implementations use the structural
codes and auxiliary operations in Appendices E.1--E.4.

\hdg{Emission}
In \jump{HTMLRenderer}{E.5}, \id{linkH} assembles a plan and
\id{fragH} interprets each command. An indirect URL issues a tag 4
lookup. Its tag 5 title command contributes no characters for an empty
title. The next step can skip this empty result. Follow \id{nextH},
\id{traceH} and \id{capH} to separate the operational state, the
mathematical suffix it denotes and the bound on its storage.

\hdg{Locality}
\jump{CommonMarkClassical}{\id{streamCodeW}} runs the send loop.
\jump{TreePrograms}{\id{compileL}} implements tree operations on stacks.
\jump{StackMachine}{\id{stackDelta}} implements stack operations by
local steps of \jump{LinearTape}{\id{stepL}}. The finite table is an
existential witness. The last appendix gives its lookup semantics and
the exact contract, including the initial layout and terminal condition.

\hdg{Coverage}
The listings include every project-level datatype, type synonym,
abbreviation, function, defining equation, inductive relation and
production declaration, with the concrete syntax and coding instances.
They also include @EQ@ list code equations and selected theorem
statements. Proof scripts, ML command implementations, theory boilerplate,
library definitions, dictionary data and generated Scala are outside
the listings. A theorem statement records a proof obligation discharged
in the artifact. It does not add a transition to the machine.
""")
for i,(title,g) in enumerate(groups):
    G=group(i)
    w(r'\pg\pdfdest name {part'+G+r'} xyz\pdfoutline goto name {part'+G+'} count -'+str(len(g))+' {'+G+'. '+title+r'}\section{'+title+'}')
    for j,(n,desc) in enumerate(g,1):
        key=G+'.'+str(j)
        slug=tag(n)
        w(r'\room{87}\pdfdest name {'+slug+r'} xyz\pdfoutline goto name {'+slug+'} {'+key+'. '+n.replace('_',' ')+r'}')
        w(r'\markright{\normalfont\small\textsc{Appendix '+G+r'}\quad\texttt{'+esc(n)+r'}\hfill\jump{map}{Directory}\quad}')
        w(r'\subsection{'+desc+r'}\label{m:'+slug+r'}\noindent{\small\ttfamily '+esc(str(files[n].relative_to(root)))+r'}\par\nobreak\smallskip\hrule\nobreak')
        w(r'\begingroup\listing')
        for lineno,k,body in parts[n]:
            rows=body.splitlines()
            w(r'\room{'+str(min(220,13+sum(11+10*(len(t)//94) for t in rows)))+r'}\vskip 3.7pt plus .5pt minus .5pt')
            for ix,s in enumerate(rows):
                data=line(s.strip())
                if not ix:data=r'\kw{'+esc(k)+'}'+data[len(line(k)):]
                indent=min(14,len(s)-len(s.lstrip()))
                w(r'\rowcm{'+('' if ix else str(lineno))+'}{'+str(indent)+'}{'+data+'}')
        w(r'\endgroup')
w(r'\end{document}')
pre=r"""
\newcommand{\jump}[2]{\leavevmode\pdfstartlink attr{/Border[0 0 0]} goto name {#1}{\color{nav}#2}\pdfendlink}
\definecolor{nav}{rgb}{0.03,0.28,0.42}
\newcommand{\room}[1]{\par\ifdim\pagegoal<10000pt\relax\ifdim\dimexpr\pagegoal-\pagetotal\relax<#1pt\relax\newpage\fi\fi}
\newcommand{\listing}{\parindent=0pt\parskip=0pt\footnotesize\ttfamily\raggedright
\rightskip=0pt plus 1fil\hyphenpenalty=10000\exhyphenpenalty=10000\baselineskip=11.2pt}
\newcommand{\kw}[1]{{\color{nav}\sffamily\bfseries #1}}
\newcommand{\rowcm}[3]{\begingroup
\leftskip=\dimexpr 23pt+#2\fontdimen2\font\relax
\hangindent=12pt\hangafter=1\noindent
\llap{\normalfont\sffamily\scriptsize\color{nav}#1\hspace{7pt}}#3\par\endgroup}
"""
main=(here/'main.tex').read_text().split(r'\end{document}')[0]
main=main.replace(r'\usepackage{amsmath,amssymb,url}',r'\usepackage{amsmath,amssymb,url,xcolor}'+pre).replace(r'\thispagestyle{plain}',r'\thispagestyle{plain}\pdfdest name {main} xyz\pdfoutline goto name {main} {Article}')
main=main.replace('the machine theorem in Section~2.',r'the machine theorem in Section~2. \jump{guide}{Appendix A} introduces the full listings in \jump{map}{Appendices B--E}.')
document = main + '\n'.join(out) + '\n'
for key, value in [('SOURCE', fingerprint), ('DEFS', definitions),
                   ('EQ', equations), ('IFACE', interfaces)]:
    document = document.replace('@' + key + '@', str(value))
(dest/'CommonMark-LBT-Extended.tex').write_text(document)
(dest/'SHA256SUMS').write_text(manifest)
with (dest/'inventory.tsv').open('w') as f:
    print('theory','line','command','first_line',sep='\t',file=f)
    for _,groupdefs in groups:
        for n,_ in groupdefs:
            for l,k,d in parts[n]:print(str(files[n].relative_to(root)),l,k,d.splitlines()[0],sep='\t',file=f)
print('Printed',sum(map(len,parts.values())),'entries')
