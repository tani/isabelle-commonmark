"""Assemble the Pages documentation from the paper and Isabelle builds."""
from html import escape
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import urlsplit

site = Path('build/pages')
site.mkdir(parents=True, exist_ok=True)
paper = Path('build/paper/CommonMark-LBT-Extended')
shutil.copytree('build/html', site / 'theories', dirs_exist_ok=True)
for source in [paper.with_suffix('.pdf'), paper.with_suffix('.tex'),
               Path('build/paper/inventory.tsv'), Path('build/paper/SHA256SUMS'),
               Path('build/notation.pdf'), Path('docs/results.txt'), Path('test/spec.json'),
               Path('LICENSE'), Path('NOTICE'), *Path('web').glob('*.css'),
               Path('web/app.js'), Path('web/worker.js'), Path('web/demo.html')]:
    name = 'paper' + source.suffix if source.stem == paper.name else source.name
    shutil.copyfile(source, site / name)

# Use the actual section pages from the last LaTeX pass.
entries = re.findall(r'\\numberline \{([A-E])\}([^{}]+)\}\{(\d+)\}',
                     paper.with_suffix('.aux').read_text())
if ''.join(letter for letter, _, _ in entries) != 'ABCDE':
    raise ValueError('Expected appendix sections A through E')
links = '\n'.join(f'<a href="paper.pdf#page={page}">{letter}. {escape(title)}'
                  f'<span>p. {page}</span></a>' for letter, title, page in entries)
index = Path('web/index.html').read_text().replace('<!-- appendices -->', links)
(site / 'index.html').write_text(index)

targets = {'README.md': 'overview.html', 'docs/README.md': 'guide.html',
           'docs/results.txt': 'results.txt', 'docs/notation.tex': 'notation.pdf',
           'LICENSE': 'LICENSE', 'NOTICE': 'NOTICE'}
for theory in Path('theories').rglob('*.thy'):
    page, = (site / 'theories/Unsorted').glob('*/' + theory.stem + '.html')
    targets[str(theory)] = str(page.relative_to(site))


def link(match):
    url = urlsplit(match[1])
    if url.scheme or not url.path:
        return match[0]
    path = (source.parent / url.path).resolve().relative_to(Path.cwd())
    if not path.exists():
        raise FileNotFoundError(path)
    kind = 'tree' if path.is_dir() else 'blob'
    dest = targets.get(str(path), f'https://github.com/tani/isabelle-commonmark/{kind}/main/{path}')
    return 'href="' + dest + ('#' + url.fragment if url.fragment else '') + '"'


for name, title in [('README.md', 'Build instructions'), ('docs/README.md', 'Proof guide')]:
    source = Path(name)
    body = subprocess.check_output(['pandoc', '-f', 'gfm', '-t', 'html5',
                                    '--no-highlight', name], text=True)
    body = re.sub(r'href="([^"]+)"', link, body)
    (site / targets[name]).write_text(index.split('<main>')[0].replace(
        'Isabelle CommonMark · Masaya Taniguchi', title + ' · Isabelle CommonMark'
    ).replace('href="#library"', 'href="index.html#library"') +
        '<main><article>' + body + '</article></main></html>')

for name in ['index.html', 'overview.html', 'guide.html', 'demo.html']:
    for ref in re.findall(r'(?:href|src)="([^"]+)"', (site / name).read_text()):
        url = urlsplit(ref)
        if not url.scheme and not (site / url.path).exists():
            raise FileNotFoundError(f'{name}: {ref}')
