# CommonMark 0.31.2 参照実装との差分テスト

対象は検証済み変換器 `build/commonmark.jar` と、固定版の参照実装 cmark 0.31.2 および commonmark.js 0.31.2。数値はすべて `results.json` と `clusters.json` の記録から取る。

## 1. 対象と版

| 項目 | 値 |
|---|---|
| 本文法 JAR | `build/commonmark.jar` (`sha256 fa8b9e1ae5fc4fb79e67a331e49e37612c300049072e0b2d358feee7b3f3a650`) |
| cmark | 0.31.2、rev `eec0eeba6d31189fd828314576494566d539b1e3` |
| commonmark.js | 0.31.2 |
| Node.js | v24.16.0 |
| Java | OpenJDK 21.0.12 |
| Python | 3.12.3 |
| 仕様例 `test/spec.json` | 652 件、`sha256 d431b29d97b6f73e69d547109cf5081578fac931e72afe95639ebe766c1b2a20` |
| 仕様テキスト | `build/reference/cmark/test/spec.txt` (0.31.2, 2024-01-28, `sha256 257c41ad946f7a1414a499aca402a1aa8fdac3678532266611348c1cf54f4b80`) |

3 実装を同じ Base64 行プロトコル (`cli/Main.scala --batch` と同じ、1 行 1 文書) で動かす。cmark 用ドライバは C (`cmark_batch.c`、`libcmark.a` にリンク、`CMARK_OPT_UNSAFE`)、commonmark.js 用は `commonmarkjs_batch.js` (HTML レンダラはデフォルトで raw HTML を保持)。

仕様例 652 件の完全一致数 (`results.json` の `spec_652`):

| 実装 | 一致 |
|---|---|
| 本文法 | 652 / 652 |
| cmark | 652 / 652 |
| commonmark.js | 652 / 652 |

## 2. 再現手順

```sh
# 参照実装の固定版を用意（実行済み。submission/experiments/reference.sh）
sh submission/experiments/reference.sh

# cmark ドライバは run.py が未ビルド時に次で作る
gcc -O2 -Wall submission/experiments/conformance/cmark_batch.c \
  -I build/reference/cmark/src -I build/reference/cmark/build/src \
  -DCMARK_STATIC_DEFINE build/reference/cmark/build/src/libcmark.a \
  -o build/conformance/cmark_batch

# 仕様例 652 件の確認と、seed 20261225・10 万件の差分テスト（既定引数）
python3 submission/experiments/conformance/run.py

# 6,000 件の予備実行
python3 submission/experiments/conformance/run.py --total 6000 --out build/conformance/pilot

# 任意の 1 文書を同じ seed から再生成
python3 submission/experiments/conformance/generate.py 20261225 structured 25457
```

記録した実行は `python3 submission/experiments/conformance/run.py --seed 20261225 --total 100000`。文書は各生成器の index ごとに `random.Random("seed:generator:index")` で決まり、最大 200 文字。内訳は soup 33334、mutation 33333、structured 33333。変換時間は 715.2 秒、ドライバエラーは 0 件、縮小 288.7 秒。同一 seed の 2 回の実行で分類件数、失敗 1032 件、14 クラスタは一致した。

生成器 (`generate.py`):

- `soup`: 記号・エンティティ・HTML 断片・制御文字・非 ASCII を含む Markdown 断片の連結。
- `mutation`: `test/spec.json` の例に対する削除・挿入・複製・行の接合・接頭辞付与・改行種の置換など。
- `structured`: ブロックとインラインの再帰的構造生成。リスト、引用、フェンス、見出し、参照定義、リンク、画像、エンティティ、CRLF/CR、NUL、タブ、非 ASCII を含む。

正規化 (`results.json` の `normalizer`): 二重引用符付き HTML 属性値の中だけで `&#x27;`、`&#39;`、`&apos;` を ASCII の `'` に置き換える。cmark と本文法は属性内のアポストロフィを `&#x27;`、commonmark.js は `'` と書くため。比較は生バイトと正規化後の両方を行った。

## 3. 全体の分類

正規化後の分類 (`results.json` の `counts.normalized`):

| 生成器 | 一致 | 本文法のみ不一致 (参照は一致) | commonmark.js のみ不一致 | cmark のみ不一致 | 3 者不一致 | 合計 |
|---|---:|---:|---:|---:|---:|---:|
| soup | 30486 | 414 | 2107 | 205 | 122 | 33334 |
| mutation | 32419 | 33 | 800 | 68 | 13 | 33333 |
| structured | 26189 | 585 | 4183 | 1729 | 647 | 33333 |
| 合計 | 89094 | 1032 | 7090 | 2002 | 782 | 100000 |

生バイトでの合計は一致 88575、本文法のみ不一致 1022、commonmark.js のみ不一致 7609、cmark のみ不一致 1950、3 者不一致 844。差の 519 件は主に上述のアポストロフィ表記である。

## 4. 両参照実装が一致して本文法が異なる 1032 件

1032 件を文字削除で自動縮小した（64 ラウンド、のべ 18846 文書を再評価）。縮小は「本文法の出力が両参照実装の一致する出力と異なる」性質を保つ文字部分列を求める。14 クラスタに分かれた。

### 4.1 クラスタ一覧

`×` は制御文字。最小再現の表記は Python の文字列リテラルと同じエスケープ。

| ID | 件数 | 生成器内訳 | 最小再現 | 判定 |
|---|---:|---|---|---|
| ours-1 | 544 | structured 544 | ```` ```language- ```` | 仕様が曖昧 |
| ours-2 | 206 | soup 155, mutation 15, structured 36 | `\x0c` | 参照実装側の問題 |
| ours-3 | 166 | soup 153, mutation 13 | `\x0b` | 参照実装側の問題 |
| ours-4 | 94 | soup 92, structured 2 | `\ufeff"` | 仕様が曖昧 |
| ours-5 | 8 | soup 7, mutation 1 | `[a]:\x7f` | 参照実装側の問題 |
| ours-6 | 4 | soup 3, mutation 1 | `[a]:\x01` | 参照実装側の問題 |
| ours-7 | 2 | mutation 2 | `[](\x01)` | 参照実装側の問題 |
| ours-8 | 2 | soup 2 | `~~~\x0b>` | 仕様が曖昧 |
| ours-9 | 1 | structured 1 | `*\n  >-\n  >\n  _` | 本文法の誤り |
| ours-10 | 1 | structured 1 | `0. [S]:/\n\n\n    \t\` | 本文法の誤り |
| ours-11 | 1 | mutation 1 | `[*]:\x01` | 参照実装側の問題 |
| ours-12 | 1 | soup 1 | ```` ```\x0b” ```` | 仕様が曖昧 |
| ours-13 | 1 | soup 1 | `~~~\x0c;` | 仕様が曖昧 |
| ours-14 | 1 | structured 1 | `~~~\x0cn` | 仕様が曖昧 |
| 合計 | 1032 | | | |

判定別の集計:

| 判定 | 件数 | 原因 |
|---|---:|---|
| 仕様が曖昧 | 643 | info string 549 (ours-1, 8, 12, 13, 14)、BOM 94 (ours-4) |
| 参照実装側の問題 | 387 | 段落・見出し末尾の FF/VT 372 (ours-2, 3)、リンク先の ASCII 制御文字 15 (ours-5, 6, 7, 11) |
| 本文法の誤り | 2 | tight list 判定 1 (ours-9)、参照定義だけの item 後の空行 1 (ours-10) |
| 合計 | 1032 | |

### 4.2 本文法の誤り（2 件、2 クラスタ）

文法は変更していない。以下は修正対象の記録。

#### ours-9: ブロック引用内の空行で外側リストが loose になる

入力 `*\n  >-\n  >\n  _`

| 実装 | 出力 |
|---|---|
| 本文法 | `<ul>\n<li>\n<blockquote>\n<ul>\n<li></li>\n</ul>\n</blockquote>\n<p>_</p>\n</li>\n</ul>\n` |
| cmark | `<ul>\n<li>\n<blockquote>\n<ul>\n<li></li>\n</ul>\n</blockquote>\n_</li>\n</ul>\n` |
| commonmark.js | 同上 |

仕様 5.3 Lists: "A list is loose if any of its constituent list items are separated by blank lines, or if any of its constituent list items directly contain two block-level elements with a blank line between them. Otherwise a list is tight." 同節の例 "This is a tight list, because the blank line is inside the block quote" (`* a\n  > b\n  >\n* c`)。この item は blockquote と paragraph を直接もち、空行は blockquote の内部 (`>` 行) にあるので tight。したがって `_` を `<p>` で包まないのが正しい。より短い同型例 `- > -\n  >\n  _` も同じ差になる。

原因箇所: `theories/commonmark/grammar/blocks/Block_Dispatch.thy` の `bk_effect col (Extend b) = (bk_carry ;; bk_gap b)`。`bk_gap` (`Block_Frame_Operations.thy`) は `bk.map_gap` を経由して `Container_Frames.thy` の `map_frames` を全フレームに適用し、`fr_setgap` が外側の `FSItem` の `g` も立てる。次のブロック開始時に `Container_Frames.fr_mark` が `g \<and> ne` で item の内部 gap `a` を設定し、`fr_tight` が loose と判定する。blockquote を越えて gap を伝播させず、現在のブロック階層のフレームだけに `setgap` する必要がある。

#### ours-10: 参照定義だけの item の後、2 つ目の空行で item が閉じる

入力 `0. [S]:/\n\n\n    \t\`

| 実装 | 出力 |
|---|---|
| 本文法 | `<ol start="0">\n<li></li>\n</ol>\n<pre><code>\t\\\n</code></pre>\n` |
| cmark | `<ol start="0">\n<li>\n<pre><code> \\\n</code></pre>\n</li>\n</ol>\n` |
| commonmark.js | 同上 |

仕様 5.2 (List items) の rule 3 は "Item starting with a blank line" の場合だけを扱い、"A list item can begin with at most one blank line" とある。1 行目の `[S]:/` は非空白なので rule 3 ではない（rule 1/2 により content indent は 3）。`[S]:/` は 4.7 の link reference definition として段落ごと除去される（4.7: "A link reference definition does not correspond to a structural element of a document"）が、`    \t\` は展開後 8 桁で content indent 3 以上なので item 内の indented code block になる（参照両実装は item 内に `<pre><code> \`、1 個の空白と `\`）。本実装は item を閉じて top-level の code block とし、タブをそのまま出力する。

原因箇所: `theories/commonmark/grammar/blocks/Container_Matching.thy` の `match_item` (62-70 行) が空白行の継続判定を `hc` で行い、`match_frame` (78 行) が `hc \<or> ne` を渡す。唯一の段落が参照定義として除去されると item の `ne` が偽になり、2 つ目の空行で `reject_match` が選ばれる。item が実際に空行で始まったかどうかを、残っている子の有無 `ne` で近似しているのが原因。

### 4.3 参照実装側の問題（387 件）

#### 段落・見出し末尾の U+000C と U+000B (ours-2, 3; 372 件)

入力 `\x0c`: 本文法 `<p>\x0c</p>\n`、cmark `<p></p>\n`、commonmark.js `<p></p>\n`。入力 `\x0b` も同様。

仕様 2.1: "A [space] is `U+0020`", "A [tab] is `U+0009`"。4.8 Paragraphs: "The paragraph's raw content is formed by concatenating the lines and removing initial and final spaces or tabs." 4.2 Headings も同じく "spaces or tabs"。U+000C (form feed) と U+000B (vertical tab) は space/tab ではないので保持が文面通り。さらに 2.1 の Unicode whitespace の列挙は tab (U+0009)、LF (U+000A)、FF (U+000C)、CR (U+000D) と Unicode `Zs` で、U+000B は含まれない。cmark は `cmark_isspace` に基づく rtrim (`src/inlines.c:1396, 1416`) で、commonmark.js は `String.prototype.trim` (`dist/commonmark.js:8581`) で両方を除去する。

#### リンク先の ASCII 制御文字 (ours-5, 6, 7, 11; 15 件)

入力と出力:

| クラスタ | 入力 | 本文法 | cmark / commonmark.js |
|---|---|---|---|
| ours-5 | `[a]:\x7f` | `<p>[a]:\x7f</p>\n` | 空文字列 |
| ours-6 | `[a]:\x01` | `<p>[a]:\x01</p>\n` | 空文字列 |
| ours-7 | `[](\x01)` | `<p>[](\x01)</p>\n` | `<p><a href="%01"></a></p>\n` |
| ours-11 | `[*]:\x01` | `<p>[*]:\x01</p>\n` | 空文字列 |

仕様 4.7 Link reference definitions は 6.3 の [link destination] を使い、6.3 は裸の destination を "a nonempty sequence of characters that does not start with `<`, does not include ASCII control characters or space character, ..." と定義する。2.1 で ASCII control character は `U+0000–1F` (両端含む) と `U+007F`。したがって `\x01` と `\x7f` を含むものは link reference definition にも inline link にもならず、本文法の出力が正しい。参照両実装はこれらを受理し、`[x]:\x01\n\n[x]` を `<p><a href="%01">x</a></p>\n` にする（実測）。

### 4.4 仕様が曖昧（643 件）

#### fenced code の info string と `language-` 前置 (ours-1, 8, 12, 13, 14; 549 件)

`language-` 前置の差 (ours-1; 544 件): 入力 ```` ```language- ````（閉じないフェンス）

| 実装 | 出力 |
|---|---|
| 本文法 | `<pre><code class="language-language-"></code></pre>\n` |
| cmark / commonmark.js | `<pre><code class="language-"></code></pre>\n` |

仕様 4.5 Fenced code blocks: "the first word is typically used to specify the language of the code block. In HTML output, the language is normally indicated by adding a class to the `code` element consisting of `language-` followed by the language name." ただし同節に "However, this spec does not mandate any particular treatment of the [info string]" とある。両参照実装は info string が `language-` で始まる場合に前置を省略する（cmark `src/html.c:164-165`、commonmark.js `dist/commonmark.js:9853`）。この省略規則は仕様文面にない。本実装は常に前置する。

先頭の VT/FF (ours-8, 12, 13, 14; 5 件): 入力 `~~~\x0b>`: 本文法 `<pre><code></code></pre>\n`、cmark / commonmark.js `<pre><code class="language-&gt;"></code></pre>\n`。`~~~\x0c;` と `~~~\x0cn` では参照側が `language-;`、`language-n` を付ける。4.5 は info string を "trimmed of leading and trailing spaces or tabs" とした後、"first word" の扱いを規定しない。先頭が VT/FF の場合、本実装は space/tab だけを除いてから空白までの先頭語を取るため空になる。参照実装は VT/FF も除く（cmark は `cmark_isspace` ベースの trim、commonmark.js は `firstLine.trim()`、`dist/commonmark.js:9063`）。"first word" の定義がなく、いずれも文面と矛盾しない。

#### 文書先頭の U+FEFF (BOM) (ours-4; 94 件)

入力 `\ufeff"`: 本文法 `<p>\ufeff&quot;</p>\n`、cmark / commonmark.js `<p>&quot;</p>\n`。

仕様 2.1 は符号化を規定せず "thinks of lines as composed of [characters] rather than bytes" とするだけで、U+FEFF に関する規則は `spec.txt` にない。U+FEFF は Unicode 一般カテゴリ `Cf` で、space/tab でも `Zs` でもないため、文字単位の文面では保持される（本文法）。cmark は文書先頭の UTF-8 BOM を明示的に読み飛ばし（`src/blocks.c:586-590`、コメント `#334`）、commonmark.js は `String.prototype.trim` により段落内容の端の BOM を除去する。単独の `\ufeff` では参照両実装も一致しない（cmark は空、commonmark.js は `<p></p>`）。

## 5. 参照実装同士の不一致（概要）

正規化後、両参照実装が互いに異なる文書は 9874 / 100000 件（9.87%）。内訳は commonmark.js のみ本文法・cmark と異なる 7090、cmark のみ本文法・commonmark.js と異なる 2002、3 者とも異なる 782（`results.json` の `counts.normalized`）。クラスタは出力の差分（最初の 2 個の非一致編集、英字と数字を同一記号に潰す）で 1960 個。上位 10 個で 5133 件（52.0%）を占める。全クラスタは `clusters.json` の `reference_disagreements`。

| ID | 件数 | 分類 (生) | 例 | 差分の要点 |
|---|---:|---|---|---|
| refs-1 | 2101 | js | `\xa0` | commonmark.js が Unicode 空白 (NBSP など) を段落端で `trim` する |
| refs-2 | 769 | js | `&ngE;\t\n$...` | 改行前のタブ: 本文法・cmark は除去、js は保持 |
| refs-3 | 502 | js | ```` ```é\xa0f ```` | info string の最初の語を js が NBSP で切る |
| refs-4 | 464 | js | `[é](%20%zz)` | URL 目的語中の不正な `%` を js が `%25` にする |
| refs-5 | 361 | cmark | `` - `one\n two` `` | コードスパン内の改行後の空白: cmark は 1 個多く保持 |
| refs-6 | 209 | cmark | `-   \\\n  foo\\` | ハード改行後の行頭空白: cmark は保持 |
| refs-7 | 194 | js | `\x0c;` | 行頭の FF を js が `trim` する |
| refs-8 | 182 | js | `![x_y  \n"q"...]` | 画像 alt 内の改行: js は改行を保持、本文法・cmark は空白にする |
| refs-9 | 180 | js | `<a\xa0b=c>` | raw HTML タグ名中の NBSP: js は HTML とみなし、他はエスケープ |
| refs-10 | 171 | js | `\x0b,` | 行頭の VT を js が `trim` する |

主な傾向は、commonmark.js の `String.trim()` と正規表現 `\s` が Unicode 空白・VT・FF・BOM を空白として扱うことによる差 (refs-1, 2, 3, 7, 8, 9, 10 など)、commonmark.js が URL の不正な `%` を `%25` にすること (refs-4)、cmark がハード改行後やコードスパン内の空白・インデントを保持すること (refs-5, 6 など)、コードブロックの空行の空白を保持すること。全クラスタの例と 3 出力は `clusters.json` に記録した。

## 6. 制約

- 縮小は 1 文字削除の反復で、削除に関して極小な再現を返す。最短とは限らない（例: `- > -\n  >\n  _` は ours-9 の最小再現より 1 文字短く、同じ差を示す）。
- 文書長は 200 文字以下。生成器 3 種のサンプリングであり、仕様全体の網羅ではない。
- 正規化は二重引用符付き属性値内のアポストロフィ表記だけを吸収する。生の HTML 属性も同じ正規表現の対象になるため、raw HTML 中の `&#x27;` 表記の差は正規化されうる。raw HTML の構造差は別クラスに残る。
- 文法と既存の理論・`research/ROOT`・`ROOT` は変更していない。ours-9 と ours-10 は本文法側の誤りとして上に原因箇所を記録した。
- 仕様引用は `build/reference/cmark/test/spec.txt`（CommonMark 0.31.2 の固定版）に対応する。
