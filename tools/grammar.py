#!/usr/bin/env python3
"""Collect the checked CommonMark productions, without the surrounding proofs."""
from pathlib import Path
import re
import sys
import textwrap


COMMAND = re.compile(r'^rtg_(?!end\b)(\w+)\b', re.M)
SECTION = re.compile(r'^(?:sub)*section\s+\\<open>(.*?)\\<close>', re.M | re.S)
QUOTED = re.compile(r'"((?:[^"\\]|\\.)*)"', re.S)
RANKED = {'grammar', 'rules', 'fragment', 'token', 'predicate', 'render'}
CARTOUCHE = re.compile(r'\s*\\<open>(.*?)\\<close>', re.S)
END = re.compile(r'^[ \t]*rtg_end\s*$', re.M)


def ranked_rule(kind, header, body):
    if kind == 'grammar':
        yield 'grammar ' + header.split()[0] + ' ' + header[header.index('start '):].strip()
    if kind in ('grammar', 'rules', 'literals'):
        # Keep guarded alternatives under the production they select.
        yield '\n'.join(re.sub(r'^\s*(?:(?:and|\|)\s+)?', '', line)
                        if '::=' in line else line.removeprefix('      ')
                        for line in body.strip('\n').splitlines())
    else:
        lhs, rhs = body.strip().split('::=', 1)
        lhs = QUOTED.fullmatch(lhs.strip())[1]
        rhs = textwrap.dedent(rhs.strip('\n')).strip()
        quoted = QUOTED.fullmatch(rhs)
        if quoted:
            rhs = quoted[1]
        yield lhs + ' ::=' + (('\n' + textwrap.indent(rhs, '    ')) if '\n' in rhs else ' ' + rhs)


def productions(path):
    src = path.read_text()
    sections = iter(SECTION.finditer(src))
    section = next(sections, None)
    title = None
    commands = list(COMMAND.finditer(src))
    for i, cmd in enumerate(commands):
        kind = cmd[1]
        limit = commands[i + 1].start() if i + 1 < len(commands) else len(src)
        while section and section.start() < cmd.start():
            title = ' '.join(section[1].split())
            section = next(sections, None)
        if kind == 'emission':
            continue  # Event constructor bindings, not a production.
        where = src.find('where', cmd.end(), limit)
        if where < 0:
            raise ValueError(f'Missing where after {cmd[0]} in {path}')
        header = src[cmd.end():where].strip()
        start = where + len('where')
        if kind in RANKED or kind in {'class', 'literals'}:
            end = END.search(src, start, limit)
            if not end:
                raise ValueError(f'Missing rtg_end in {path}')
            text = '\n\n'.join(ranked_rule(kind, header, src[start:end.start()]))
        else:
            body = CARTOUCHE.match(src, start, limit)
            if not body:
                raise ValueError(f'Invalid {cmd[0]} body in {path}')
            text = textwrap.dedent(body[1].strip('\n')).rstrip()
            if kind in {'attribute', 'relation', 'lexemes', 'output'}:
                # Show the HOL name alongside the human-readable rule name.
                text = f'-- {kind} {header.split()[0]}\n' + text
        yield kind, title, text


def main(home, output):
    table = (Path(home) / 'etc/symbols').read_text()
    symbols = {s: chr(int(code, 16)) for s, code in
               re.findall(r'^(\\<\S+?>)\s+code:\s+0x([0-9a-fA-F]+)', table, re.M)}
    root = Path('theories/commonmark')
    # Read from the start judgement down to individual tests. New production
    # theories are included even if they have no explicit place in this order.
    order = ['Declarative_CommonMark', 'Document_Syntax', 'Block_Result', 'Line_Step',
             'Block_Attributes', 'Leaf_Continuation_Correct', 'Inline_Moves', 'Inline_Attributes',
             'Delimiter_Attributes', 'Reference_Attributes', 'Decode_Attributes',
             'Tag_Attributes', 'Line_Projection', 'Line_Tokens', 'Character_Attributes',
             'Short_Lexemes', 'Inline_Pass', 'Entity', 'Block_Events', 'Inline_Events', 'Output_Events']
    pages = {}
    for group in ('syntax', 'certification', 'grammar'):
        for path in sorted((root / group).rglob('*.thy')):
            rules = list(productions(path))
            if rules:
                pages[path.relative_to(root)] = rules

    chunks = []
    for appendix, heading in [(False, 'CommonMark — declarative productions'),
                              (True, 'Appendix — ranked transducer implementation')]:
        chunks.append('= ' + heading + ' =')
        sequence = ['Markdown'] if appendix else order
        priority = {name: i for i, name in enumerate(sequence)}
        for path in sorted(pages, key=lambda p: priority.get(p.stem, len(priority))):
            previous = None
            first = True
            for kind, title, text in pages[path]:
                if (kind in RANKED) != appendix:
                    continue
                if first:
                    chunks.append(f'== {path} ==')
                    first = False
                if title and title != previous:
                    chunks.append('-- ' + title)
                    previous = title
                chunks.append(text)
    text = re.sub(r'\\<[^>\s]+>', lambda m: symbols.get(m[0], m[0]), '\n\n'.join(chunks))
    target = Path(output)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text + '\n', encoding='utf-8')


if __name__ == '__main__':
    main(*sys.argv[1:])
