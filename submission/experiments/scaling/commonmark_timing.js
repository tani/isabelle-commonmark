'use strict';
const fs = require('fs');
const path = require('path');
const commonmark = require(path.join(__dirname, '../../../build/reference/js/node_modules/commonmark'));

const parser = new commonmark.Parser();
const renderer = new commonmark.HtmlRenderer();

function convert(s) {
  return renderer.render(parser.parse(s));
}

function readDocs(file) {
  const buf = fs.readFileSync(file);
  let off = 0;
  const n = buf.readUInt32BE(off); off += 4;
  const docs = [];
  for (let i = 0; i < n; i++) {
    const len = buf.readUInt32BE(off); off += 4;
    docs.push(buf.subarray(off, off + len).toString('utf8'));
    off += len;
  }
  return docs;
}

function cpuNs() {
  const u = process.cpuUsage();
  return (u.user + u.system) * 1000;
}

if (process.argv[2] === '--startup') {
  convert('');
} else {
  const file = process.argv[2];
  const repeats = process.argv.length > 3 ? parseInt(process.argv[3], 10) : 5;
  const docs = readDocs(file);
  for (const d of docs) convert(d); // warm up once
  for (let r = 0; r < repeats; r++) {
    const c0 = cpuNs();
    const w0 = process.hrtime.bigint();
    let sink = 0;
    for (const d of docs) sink += convert(d).length;
    const w1 = process.hrtime.bigint();
    const c1 = cpuNs();
    if (sink < 0) process.exit(4);
    console.log(`${r},${c1 - c0},${Number(w1 - w0)}`);
  }
}
