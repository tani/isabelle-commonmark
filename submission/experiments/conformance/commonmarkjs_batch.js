'use strict';
// Batch driver for commonmark.js: one Base64 UTF-8 document per stdin line, one
// Base64 HTML per stdout line (the protocol of `cli/Main.scala --batch`).
// The renderer keeps raw HTML (its default, `safe: false`).
const path = require('path');
const commonmark = require(path.resolve(
  __dirname, '../../../build/reference/js/node_modules/commonmark'));

const lines = require('fs').readFileSync(0, 'utf8').split('\n');
if (lines.length && lines[lines.length - 1] === '') lines.pop();

const renderer = new commonmark.HtmlRenderer();
const out = [];
for (const line of lines) {
  const source = Buffer.from(line, 'base64').toString('utf8');
  let html;
  try {
    html = renderer.render(new commonmark.Parser().parse(source));
  } catch (error) {
    html = 'EXCEPTION ' + error.constructor.name + ': ' + error.message;
  }
  out.push(Buffer.from(html, 'utf8').toString('base64'));
  if (out.length >= 1000) process.stdout.write(out.splice(0).join('\n') + '\n');
}
if (out.length) process.stdout.write(out.join('\n') + '\n');
