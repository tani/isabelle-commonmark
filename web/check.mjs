import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {loadTables, renderMarkdown} from '../build/pages/parser.js';

loadTables(readFileSync('build/pages/Unicode.txt', 'utf8'));
const corpus = readFileSync('test/spec.json');
assert.equal(createHash('sha256').update(corpus).digest('hex'), readFileSync('test/spec.sha256', 'utf8').split(' ')[0]);
const cases = JSON.parse(corpus);
assert.equal(cases.length, 652);
for (const [i, test] of cases.entries()) {
  assert.equal(test.example, i + 1);
  assert.equal(renderMarkdown(test.markdown), test.html, 'Example ' + test.example);
}
assert.equal(renderMarkdown('日本語 🌿'), '<p>日本語 🌿</p>\n');
console.log('Scala.js passed all 652 CommonMark examples and the Unicode smoke test.');
