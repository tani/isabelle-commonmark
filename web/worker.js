import {loadTables, renderMarkdown} from './parser.js';

const ready = fetch('./Unicode.txt').then(async response => {
  if (!response.ok) throw Error('Missing Unicode tables');
  loadTables(await response.text());
}).then(() => true, () => false);

self.onmessage = async ({data: {id, text}}) => {
  if (!await ready) return postMessage({id, error: 'Cannot load tables. Reload the page.'});
  try {
    const start = performance.now();
    const html = renderMarkdown(text);
    postMessage({id, html, ms: Math.round(performance.now() - start)});
  } catch {
    postMessage({id, error: 'Rendering failed. Try a shorter or less deeply nested input.'});
  }
};
