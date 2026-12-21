const $ = id => document.getElementById(id);
const examples = [
  '## One definition, two links\n\nRead the [specification][cm] or visit the [same page][CM].\n\n> Reference labels ignore **case**.\n\n[cm]: https://spec.commonmark.org/ "CommonMark"',
  '> ## Field notes\n>\n> 1. Collect samples\n>    - Stone\n>    - *Sea glass*\n> 2. Record the tide',
  '## Literal text\n\nCompare *emphasis* with `*emphasis*`.\n\n~~~html\n<p>A &amp; B</p>\n~~~',
  '## ことばと記号\n\n**日本語** · Ελληνικά · 🌿\n\nStraße &amp; [STRASSE]\n\n[straße]: /example'
];

// Parse into an inert template. Copy only formatting nodes with no active attributes.
const allowed = new Set('h1 h2 h3 h4 h5 h6 p br hr a pre code blockquote em strong ol ul li'.split(' '));
function preview(html) {
  const template = document.createElement('template');
  template.innerHTML = html;
  function copy(node, parent) {
    if (node.nodeType === Node.TEXT_NODE) return parent.append(node.data);
    if (!allowed.has(node.localName)) return;
    const element = document.createElement(node.localName);
    if (node.localName === 'ol') element.start = node.start;
    for (const child of node.childNodes) copy(child, element);
    parent.append(element);
  }
  const fragment = document.createDocumentFragment();
  for (const node of template.content.childNodes) copy(node, fragment);
  $('preview').replaceChildren(fragment);
}

let worker, timer, timeout, revision = 0;
function stop(message) {
  clearTimeout(timeout);
  worker?.terminate();
  worker = null;
  $('status').textContent = message;
}
function createWorker() {
  const instance = new Worker(new URL('./worker.js', import.meta.url), {type: 'module'});
  instance.onerror = () => stop('Cannot load the parser. Reload the page.');
  instance.onmessage = ({data}) => {
    if (data.id !== revision) return;
    clearTimeout(timeout);
    if (data.error) return stop(data.error);
    $('html').textContent = data.html;
    $('copy').disabled = false;
    $('status').textContent = 'Scala.js · ' + data.ms + ' ms';
    try { preview(data.html); }
    catch { $('status').textContent = 'Preview unavailable. Open HTML for the output.'; }
  };
  return instance;
}
function update() {
  const id = ++revision;
  clearTimeout(timer);
  clearTimeout(timeout);
  $('html').textContent = '';
  $('preview').replaceChildren();
  $('copy').disabled = true;
  $('copy').textContent = 'Copy HTML';
  const text = $('source').value;
  const n = Array.from(text).length;
  $('count').textContent = n + (n === 1 ? ' character' : ' characters');
  if (n > 16000) return stop('Demo limit exceeded. Use at most 16,000 characters.');
  $('status').textContent = 'Rendering…';
  timer = setTimeout(() => {
    worker ??= createWorker();
    worker.postMessage({id, text});
    timeout = setTimeout(() => stop('Time limit reached. Try a shorter input.'), 12000);
  }, 160);
}
function selectExample() {
  $('source').value = examples[$('example').selectedIndex];
  update();
}
$('example').onchange = selectExample;
$('source').oninput = update;
$('clear').onclick = () => {
  $('source').value = '';
  $('source').focus();
  update();
};
for (const name of ['preview', 'html']) {
  $(name + 'Tab').onclick = () => {
    for (const pane of ['preview', 'html']) {
      $(pane).hidden = pane !== name;
      $(pane + 'Tab').setAttribute('aria-pressed', String(pane === name));
    }
  };
}
$('copy').onclick = async () => {
  try {
    await navigator.clipboard.writeText($('html').textContent);
    $('copy').textContent = 'Copied';
  } catch {
    $('htmlTab').click();
    $('status').textContent = 'Clipboard unavailable. Select the HTML to copy it.';
  }
};
selectExample();
