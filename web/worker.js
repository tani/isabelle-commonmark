import {renderMarkdown} from './parser.js';

self.onmessage = ({data: {id, text}}) => {
  try {
    const start = performance.now();
    const html = renderMarkdown(text);
    postMessage({id, html, ms: Math.round(performance.now() - start)});
  } catch {
    postMessage({id, error: 'Rendering failed. Try a shorter or less deeply nested input.'});
  }
};
