#!/usr/bin/env python3
"""Print the executable CommonMark productions without Isabelle proof scaffolding."""
from pathlib import Path
import re
import sys
import textwrap


COMMAND = re.compile(r'^rtg_(\w+)\s+(\w+)\b(.*?)\bwhere\b(.*?)^[ \t]*rtg_end\s*$', re.M | re.S)
SECTION = re.compile(r'^(?:sub)*section\s+\\<open>(.*?)\\<close>', re.M | re.S)
QUOTED = re.compile(r'"((?:[^"\\]|\\.)*)"', re.S)


def listing(src):
    sections = iter(SECTION.finditer(src))
    section = next(sections, None)
    for cmd in COMMAND.finditer(src):
        title = None
        while section and section.start() < cmd.start():
            title = section[1]
            section = next(sections, None)
        if title:
            yield '-- ' + ' '.join(title.split())
        kind, name, header, body = cmd.groups()
        if kind == 'grammar':
            yield 'grammar ' + name + ' ' + header[header.index('start '):].strip()
        if kind in ('grammar', 'rules', 'literals'):
            # Keep guarded alternatives indented under the production they select.
            lines = body.strip('\n').splitlines()
            yield '\n'.join(re.sub(r'^\s*(?:(?:and|\|)\s+)?', '', line)
                            if '::=' in line else line.removeprefix('      ')
                            for line in lines)
        else:
            lhs, rhs = body.strip().split('::=', 1)
            lhs = QUOTED.fullmatch(lhs.strip())[1]
            rhs = textwrap.dedent(rhs.strip('\n')).strip()
            quoted = QUOTED.fullmatch(rhs)
            if quoted:
                rhs = quoted[1]
            yield lhs + ' ::=' + (('\n' + textwrap.indent(rhs, '    ')) if '\n' in rhs else ' ' + rhs)


def main(home, output):
    table = (Path(home) / 'etc/symbols').read_text()
    symbols = {s: chr(int(code, 16)) for s, code in
               re.findall(r'^(\\<\S+?>)\s+code:\s+0x([0-9a-fA-F]+)', table, re.M)}
    root = Path('theories/commonmark')
    pages = [root / 'grammar/Markdown.thy']
    for group in ('syntax', 'grammar/lexical', 'grammar/blocks', 'grammar/inlines', 'grammar/rendering'):
        pages.extend(sorted((root / group).glob('*.thy')))
    chunks = []
    for path in pages:
        src = path.read_text()
        if not re.search(r'^rtg_', src, re.M):
            continue
        if len(list(COMMAND.finditer(src))) != len(re.findall(r'^rtg_(?!end\b)', src, re.M)):
            raise ValueError(f'Unterminated or unrecognised production in {path}')
        chunks.extend(['== ' + str(path.relative_to(root)) + ' ==', *listing(src)])
    text = re.sub(r'\\<[^>\s]+>', lambda m: symbols.get(m[0], m[0]), '\n\n'.join(chunks))
    target = Path(output)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text + '\n', encoding='utf-8')


if __name__ == '__main__':
    main(*sys.argv[1:])
