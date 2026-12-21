import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {renderMarkdown} from '../build/pages/parser.js';
const corpus = readFileSync('test/spec.json');
assert.equal(createHash('sha256').update(corpus).digest('hex'), readFileSync('test/spec.sha256', 'utf8').split(' ')[0]);
const cases = JSON.parse(corpus);
assert.equal(cases.length, 652);
for (const [i, test] of cases.entries()) {
  assert.equal(test.example, i + 1);
  assert.equal(renderMarkdown(test.markdown), test.html, 'Example ' + test.example);
}
const edgeCases = [
  ['', ''],
  ['a\r\nb', '<p>a\nb</p>\n'],
  ['a\0b', '<p>a\uFFFDb</p>\n'],
  ['日本語 🌿', '<p>日本語 🌿</p>\n'],
  ['a\uD800b', '<p>a\uFFFDb</p>\n'],
  ['[x][a]\n\n[a]: /first\n[a]: /second', '<p><a href="/first">x</a></p>\n'],
  ['![outer ![inner](/inner)](/outer)', '<p><img src="/outer" alt="outer inner" /></p>\n'],
  ['[missing][reference]', '<p>[missing][reference]</p>\n'],
];
for (const [markdown, html] of edgeCases) {
  assert.equal(renderMarkdown(markdown), html, JSON.stringify(markdown));
}
console.log('Scala.js passed all 652 CommonMark examples and boundary cases.');
