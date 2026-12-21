"""Build the Pages tree using Typst. Only the two README inputs require Pandoc."""
from pathlib import Path
from html.parser import HTMLParser
from concurrent.futures import ThreadPoolExecutor
import json
import re
import shutil
import subprocess
from urllib.parse import urlsplit

site = Path('build/pages')
work = Path('build/site')
book = Path('build/book/output/document')
browser = Path('build/book/browser')
for stale in site.glob('*.html'):
    stale.unlink()
site.mkdir(parents=True, exist_ok=True)
work.mkdir(parents=True, exist_ok=True)
for src in Path('web').glob('*.typ'):
    shutil.copy(src, work)
for name in ('appendix.json', 'isabelle.sublime-syntax'):
    shutil.copy(book/name, work)
shutil.copytree(browser, work/'t', dirs_exist_ok=True)
for src in ('web/site.css', 'web/style.css', 'web/app.js', 'web/worker.js',
            'docs/results.txt', 'test/spec.json', 'LICENSE', 'NOTICE',
            'build/notation.pdf', 'build/paper.zip'):
    shutil.copy(src, site)
for name in ('inventory.tsv', 'SHA256SUMS', 'Isabelle-Typst-LICENSE.txt', 'THIRD_PARTY_NOTICES.txt'):
    shutil.copy(book/name, site)
shutil.copy(book/'index.html', site/'paper.html')
shutil.copy(book.with_suffix('.pdf'), site/'paper.pdf')

modules = [t for c in json.loads((browser/'index.json').read_text()) for t in c['theories']]
names = {m['name'] for m in modules}
targets = {'README.md': 'overview.html', 'docs/README.md': 'guide.html',
           'docs/results.txt': 'results.txt', 'docs/notation.typ': 'notation.pdf',
           'LICENSE': 'LICENSE', 'NOTICE': 'NOTICE', 'paper/main.typ': 'paper.html'}
for mod in modules:
    targets[mod['path']] = mod['name'] + '.html'


def render(template, name):
    out = site/(name+'.html')
    cmd = ['typst', 'compile', '--features', 'html', '--input', 'name='+name,
           work/(template+'.typ'), out]
    result = subprocess.run(cmd, stderr=subprocess.PIPE, text=True)
    if result.returncode:
        raise SystemExit(result.stderr)
    return out


def link(match):
    url = urlsplit(match[1])
    if url.scheme or not url.path:
        return match[0]
    path = (source.parent / url.path).resolve().relative_to(Path.cwd())
    if not path.exists():
        raise FileNotFoundError(path)
    kind = 'tree' if path.is_dir() else 'blob'
    dest = targets.get(str(path), f'https://github.com/tani/isabelle-commonmark/{kind}/main/{path}')
    return '](' + dest + ('#' + url.fragment if url.fragment else '') + ')'


outputs = [render('index', 'index'), render('demo', 'demo'), site/'paper.html']
for name, path in [('overview', 'README.md'), ('guide', 'docs/README.md')]:
    source = Path(path)
    md = re.sub(r'\]\(([^)]+)\)', link, source.read_text())
    subprocess.run(['pandoc', '-f', 'gfm+tex_math_dollars', '-t', 'typst', '--wrap=none',
                    '-o', work/(name+'-body.typ')], input=md, text=True, check=True)
    outputs.append(render('guide', name))
with ThreadPoolExecutor(max_workers=4) as pool:
    outputs += pool.map(lambda n: render('theories', n), ['theories', *sorted(names)])


class Navigation(HTMLParser):
    def __init__(self, file):
        super().__init__()
        self.links = []
        self.ids = set()
        self.feed(file.read_text())
        self.close()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if 'id' in attrs:
            self.ids.add(attrs['id'])
        if tag in ('a', 'script', 'link', 'img'):
            ref = attrs.get('href') or attrs.get('src')
            if ref:
                self.links.append(urlsplit(ref))


pages = {out: Navigation(out) for out in outputs}
for out, nav in pages.items():
    for url in nav.links:
        if url.scheme or url.netloc:
            continue
        target = site/url.path if url.path else out
        if not target.is_file() or (url.fragment and target in pages and
                                    url.fragment not in pages[target].ids):
            raise FileNotFoundError(f'{out}: {url.geturl()}')
print(f'Checked links in {len(outputs)} Typst pages.')
