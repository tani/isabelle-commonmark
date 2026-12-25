# ITP 2027 投稿原稿: 執筆指示書 (日本語)

対象会議: **ITP 2027** (18th International Conference on Interactive Theorem Proving, Glasgow, 2027-08-03〜06)
- 要旨締切 2027-02-08 (AoE)、本文締切 2027-02-15 (AoE)
- LIPIcs `lipics-v2021` (v2021.1.3)。regular paper は **参考文献を除き 16 頁以内**、**付録なし**、**lightweight double-blind** (`anonymous` オプション、自己引用は第三人称)
- **AI 利用の開示は本文に含め、16 頁に算入**。実質的な AI 生成文は不可。形式化開発への GenAI 利用は方法論として具体的に開示。書誌の生成は LIPIcs の GenAI 方針で認められていないため、著者が全項目を一次資料で確認する。
- 匿名化した補足資料 (形式化ソース) の添付が期待される。`submission/supplement/` を参照。

本ファイルは著者が英語本文を書くための日本語の事実整理・構成案。**英語の本文は本ファイルに書いていない**。`submission/paper/main.tex` の `% TODO(author, ja):` の位置に著者が英語で書く。定理文 (`generated/*.tex`) は Isabelle が出力したものをそのまま組版している (形式コードの組版として ITP の AI 規定で許容される範囲)。

---

## 0. ファイル構成

| パス | 内容 |
|---|---|
| `submission/paper/main.tex` | LIPIcs 原稿の骨格。節見出し、定理環境、図表の `\input`、TODO コメント |
| `submission/paper/generated/*.tex` | `statements.tsv` から Isabelle の `@{thm [display]}` 出力を自動抽出した定理文断片。編集禁止。生成理論で `declare [[show_sorts = true]]` を設定し、`'i::finite` などのソート制約を明示する (型クラス制約は本文でも説明する) |
| `submission/paper/statements.tsv` | 掲載する定理の一覧 (key, Isabelle の `Theory.name`, 用途) |
| `submission/paper/gen_statements.py` | 定理文断片の生成スクリプト (`isabelle build` を呼ぶ) |
| `submission/paper/figures/models.tex` | 図 1: モデル間の対応 (TikZ) |
| `submission/paper/tables/*.tex` | 表 (実験結果・形式化規模は結果ファイルから生成) |
| `submission/paper/refs.bib` | 書誌ドラフト (著者による一次確認が必須) |
| `submission/paper/build.sh` | PDF ビルド (`--statements` で定理文再生成) |
| `submission/outline.md` | 本ファイル |
| `submission/ai-use.md` | AI 利用の事実記録 (英文開示は著者が書く) |
| `submission/survey/` | 調査ノート (位置づけ・会場比較) |
| `submission/experiments/` | 実験スクリプトと結果 |
| `research/offline/`, `research/one_tape/`, `research/depth/` | 本投稿の新規証明 |

ビルド: リポジトリルートで `submission/paper/build.sh --statements` (要 Isabelle2025-2, Typst 不要, pdflatex/bibtex)。既存ヒープがあれば 30 秒程度。

---

## 1. タイトル・要旨・キーワード

### タイトル候補 (著者が選ぶ)
- Repetition Depth Is the Time Exponent: Certified Ranked Grammars for Linear-Space Transductions
- Repetition Depth and the Time Exponent of Linear-Space Transductions
- From Certified Ranked Grammars to Linear-Space Transducers, Level by Level

副題を付けるなら "A formal correspondence, a strict hierarchy, and CommonMark 0.31.2 in Isabelle/HOL" など。短縮タイトル (`\titlerunning`) も書く。

### 要旨に必ず入れる点 (この順)
1. 対象: acyclic なルールブックと順位付き反復 (`Many`) をもつ変換文法 (RTG)。各規則はスタック群を読み書きし出力語を生成する。`certified` はすべての入力に線形高さの導出があることを主張する意味的証明義務。
2. 主結果 (C2): 認証済み文法の反復の入れ子深さ $h$ は、有限制御の複数スタック機械が計算できる関数の時間指数 $h$ と段階ごとに一致する。空間乗数 $K$ は双方向で保存される ($h \ge 0$ を一様に扱い、単一ルール正規形をもつ)。
3. 通常モデルへの橋渡し (C3): 認証済み文法（深さ $h \ge 1$）と通常のオフライン多テープ変換器の間の往復を 2 定理として証明した (順方向 `grammar_to_offline`, 逆方向 `offline_to_grammar`/`closed_offline_to_grammar`)。逆方向は状態・入力・作業・出力型が有限で、時計レーン型について $h \le |'k|$ が必要。単一の HOL 同値ではなく、定数も往復しない (順方向は `multiplier G` を保存、逆方向は `max 3 (S+1)`)。要旨・貢献では「有限型仮定付きの 2 定理」と書き、単一の iff とは書かない。
4. 階層と 1 テープ化 (C4, C5): 出力長 $\binom{n}{h}$ を使い、2 レーン・2 文字・$K=3$ で深さの階層が厳密であることを示す。$h=1$ では 1 テープ化で指数 1 を失うことが避けられない (区切り付き反転テスト `mirror` の深さ 1 文法が 1 テープで $\Omega(n^2)$、一方コンパイル済み機械は $O(n^2)$)。コンパイラは一般に $O(n^{h+1})$ の上界を与える。
5. 認証の限界 (C6): `nonhalting_to_certification` は、深さ 1 の trap 文法が認証済みであることと、符号化された 4 カウンタプログラムが 0 で停止しないことが同値であることを示す。カウンタ機械の非停止問題の決定不能性 (Minsky 1961) と符号化の構文性は形式化していないため、決定不能性は非形式的な系として述べ、形式化済みの同値と区別する。
6. 事例 (C7): CommonMark 0.31.2 全体を 1 つの文法 (20 非終端記号, $K=46000000$) で定義し、関係・インタプリタ・コンパイル済み機械の一致を無前提で証明。深さは $2 \le d \le 4$ (上界 4 は新規証明、下界 2。正確な値は未解決)。最悪で二次出力、線形出力でも 1 テープは $\Omega(n^2)$、逆像の正則性を保たない (polyregular 関数との分離)。
7. 検証: Isabelle/HOL で機械検証。652 件の仕様例、参照実装 (cmark 0.31.2, commonmark.js 0.31.2) との 100000 文書差分テスト、操作回数の実測 (C8) を補足資料で再現可能。
8. 限界を 1 文: 英語仕様への適合の証明ではなく、文法の定義と定理を特徴づけるもの。差分テストでは 2 件の文法のずれが見つかっている (未修正、Limitations に明記)。言語クラスに対する DTISP の厳密な時間階層は主張しない (未解決)。

### キーワード
ranked transduction grammars, linear-bounded transducers, implicit computational complexity, certified compilation, interactive theorem proving, Isabelle/HOL, CommonMark, parsing complexity

CCS: Theory of computation (Models of computation; Complexity classes; Automata); Software and its engineering (Parsing; Formal methods).

---

## 2. 節ごとの執筆指示と頁配分

全体で **参考文献を除き 16 頁以内**。AI 開示も頁数に算入。以下は目安 (合計 15.5〜16.0 頁)。図表を増やすとすぐ超過するので、本文は簡潔に。

| 節 | 頁 | 役割 |
|---|---|---|
| 1 Introduction | 1.6 | 問題・答え・貢献・主張しないこと |
| 2 Overview and results | 0.8 | モデル図と主定理の一覧 |
| 3 Linear-bounded transducers and RTGs | 3.0 | Part I/II の定義、コンパイラ定理、出力上界、二次深さ |
| 4 Stacks, tapes, hierarchy, limits | 3.8 | C2 の詳細、C4、C5 (新規)、C3 の両方向 (`grammar_to_offline`, `offline_to_grammar`; 型と定数の注意)、C6 |
| 5 CommonMark 0.31.2 | 3.3 | 文法、3 視点、深さ窓、下界、正則逆像、実務、実験要約 |
| 6 Formalization and experiments | 1.3 | 形式化アーキテクチャ、規模、信頼性、再現、実験結果 |
| 7 Related work | 0.8 | 位置づけ (Covino–Pani を最重視) |
| 8 Limitations | 0.4 | 限界を明示 |
| AI use disclosure | 0.3 | 本文に含める |
| References | 頁数外 | `refs.bib` |

図 1 (`figures/models.tex`)、表 1 (モデルと資源指数)、表 2 (定理とファイル)、表 3 (実験) を基本。表 2 は枠を切るか、本文中の小さい表にする。16 頁を超えたら、まず Related work を圧縮し、表 2 を補足資料参照にする。

---

### 2.1 Introduction (1.6 頁)

目的: 非専門の ITP 読者にも「何を形式化し、何が新しいか」が伝わるように。

書く内容 (段落構成の案):
1. 動機 (1 段落): 長さ $n$ の語を $n$ 回コピーする計算は $n^2$ 文字を出力するが、作業記憶は線形でよい。文書処理でも 1 つのリンク定義が出力の多数の箇所に展開される。仕様のどんな情報から、作業空間・出力長・時間の界を別々に導けるか。
2. 答え (1 段落): 反復の入れ子の深さ $h$ が時間の指数を与える。$h$ は展開済み開始記号の構文から決まる静的量 (`grammar_nesting`)。空間は別に `certified` な証明義務で押さえる。$h$ は出力長の指数でもある (`grammar_output_bound`)。1 テープでは掃引のため指数が 1 増える ($h+1$)。
3. 問題設定と主定理 (1〜2 段落): RTG、`certified`、深さによる段階。定理 4.x (`grammar_to_stack`, `stack_to_grammar`, `single_rule_normal_form`)、定理 4.x (`depth_hierarchy`)、定理 4.x (`mirror_quadratic`, `one_tape_loss`)、定理 4.x (`grammar_to_offline` と `offline_to_grammar`; 別々の 2 定理で、逆方向は有限型仮定付き)、命題 4.x (`nonhalting_to_certification`)、定理 5.x (CommonMark の窓)。定理番号は最終レイアウトで合わせる。
4. 貢献 (箇条書き 5〜6 点):
   - (i) 認証済み RTG と多スタック機械の厳密な対応。同じ空間乗数 $K$ を保存し、各段階の高さは $K(n+1)-2$、操作数は $c(n+1)^h$。$h \ge 0$ を一様に扱い、単一ルール正規形をもつ。
   - (ii) 認証済み文法と通常のオフライン多テープ変換器の両方向 (`grammar_to_offline` と `offline_to_grammar`/`closed_offline_to_grammar`)。順方向は入力型任意・状態型 `nat` に埋め込み・有限到達集合、乗数 `multiplier G`、時間 $O(n^h)$。逆方向は状態・入力・作業・出力型有限と $h \le |'k|$ を仮定し、深さちょうど $h$、乗数 `max 3 (S+1)`。**単一の HOL iff ではなく、定数も往復しない**ので、そう明記する。
   - (iii) 深さの階層は厳密。2 レーン・2 文字・$K=3$。出力成長のみを使うため、関数 (変換) の階層であることを明記。
   - (iv) 1 テープ化の指数損失は $h=1$ で避けられない。コンパイラの $O(n^{h+1})$ は深さ 1 で最適。
   - (v) 認証の実行判定と非停止の符号化 (`certification_by_execution`, `nonhalting_to_certification`)。認証は証明義務であり構文検査では置き換えられない。決定不能性は Minsky 1961 と符号化の構文性による非形式的な系として述べる (形式化は同値まで)。
   - (vi) CommonMark 0.31.2 全体の形式化 (定義)。1 つの文法から関係・実行可能変換器・機械を導出し、すべて一致。深さは 2 以上 4 以下 (正確な値は未解決)、$K = 46{,}000{,}000$。最悪二次出力、線形出力で二次時間、逆像の正則性を保たない。
   - (vii) Isabelle/HOL での機械検証と、仕様例 652 件・参照実装との差分テスト・操作回数の実測。
5. 関連研究の位置づけ (1 段落): 「入れ子深さで同時時間・空間クラスを特徴付ける結果は既にある」— Covino–Pani 2002 (最も近い: レジスタ機械、クラスレベルの $O$ 記法)。本論文の新規性は、(a) 認証済み文法と厳密な資源対応 (空間乗数 $K$ と高さ $K(n+1)-2$、操作数 $c(n+1)^h$ を双方向で保存)、(b) 単一ルール正規形と $h=0$ の扱い、(c) 深さ階層、(d) 1 テープ損失の下界、(e) CommonMark への適用、(f) Isabelle/HOL 検証。**「初めての特徴付け」とは書かない。**
6. 論文の構成 (短く)。

禁止: 言語クラス $\mathrm{DTISP}(n^h,n)$ の厳密な時間階層を示したと読める書き方。CommonMark の英語仕様への適合証明。$h>1$ の 1 テープ下界 ($n^{h+1}$)。polyregular との包含関係の断定。

---

### 2.2 Overview and results (0.8 頁)

- 図 1 (`figures/models.tex`): 3 つのモデル (認証済み RTG、多スタック機械、1 テープ) と対応定理・資源指数。**オフライン変換器は本文の小節で両方向を扱うが、紙面のため図 1 は 3 モデルのまま** (必要なら著者が図に追加してもよい)。
- 表 1 (`tables/models.tex`): モデルごとの空間・時間・深さ $h$ の範囲・定理名。
- 主要記号をここで定義: $n = |xs|$、$K = \mathrm{multiplier}(G)$、$h = \mathrm{grammar\_nesting}(G)$、$w = \mathrm{grammar\_work}(G)$。
- 静的量 $h, w$ は展開後の開始句 (`start_phrase`) から決まり、入力に依存しないことを明記。
- 資源の表 (RTG のコンパイラ):
  - 作業テープ $K(n+1)$ セル (両端マーカー含む、書き込み専用出力は数えない)
  - 出力長 $w (2K(n+1))^h$ (`grammar_output_bound`)
  - ローカル遷移数 $(2+w)(2K+3)^{h+1}(n+1)^{h+1}$ (`grammar_resources`; `grammar_degree = h+1`, `grammar_coefficient = (2+w)(2K+3)^{h+1}`)
- 注意: 上界の定数は最適でない。$K$ は文法ごとに固定で、入力に依存しない。

---

### 2.3 Linear-bounded transducers and ranked transduction grammars (3.0 頁)

この節は既存の長編論文 (`paper/main.typ`) の要約。新規性は主に次節。簡潔に、定義と主要定理だけ。

#### 2.3.1 局所機械と交差列 (1.0 頁)
- LBT モデル: 1 テープ、有限制御、命令 `Write q a m o` (1 セル書換え、左右/停止、最大 1 記号出力)。`validL M` (幅 $\ge 2$, `inj encodeL`, 開始状態 $\in Q$, `finite_control`)、`initialL M xs` (左マーカー、点ごとの符号化、空白、右マーカー; 幅は `widthL M * (|xs|+1)`)、`acceptingL`、`computesL`、`timeL`、`stepsL`。
- 事実: `tape_invariant` (テープ長不変)、`computesL_unique`、`spaceL_cells`、`output_timeL` (時間 ≥ 出力長)。テープ長は固定で、制御もパディングも前処理に使えない。
- 交差列: `crossing_walk`、`passes_splice` (カットでの制御列が等しい 2 入力の実行を接ぎ木)、`crossing_lower_bound` (有限集合上の平均化: 短い交差列を数え上げ、全カットで和をとる)。`dimension Q k = (card Q + 1) k + 1` と `bits m` (長さ $m$ のビット列)。
- 交差列補題は任意の局所機械に適用でき、CommonMark の下界 (節 5) で具体化する。ランダムアクセス機械の時間下界は導かない。
- 図は不要。式は少なめに。

#### 2.3.2 RTG と証明義務 (1.0 頁)
- 型: 有限レーン $I$ (`'i::finite`)、有限スタック文字 $A$ (`'a::finite`)、入力アルファベット $\Sigma$、出力 $\Delta$。ストア $s : I \to A^*$、可視部 `peek s` は各レーンの先頭記号または空。
- 文法 `Grammar K i_0 encode X_0 productions`: 乗数 $K \ge 3$、入力レーン $i_0$、単射符号化 $\Sigma \to A$、開始名 $X_0$、スコープ付きルールブック (呼び出しは後方の名のみ、再帰なし)。右辺の構文: `Epsilon`, `Save i a`, `DropTop i`, `EmitScalar c`, `Call X`, `Cat`, `Alternative`, `Observe`, `Many R g p`。`Many` のランク $R$ は `Consume i` / `Accumulate i` / `Consume2 i j`。
- 意味: `interpret_rhs` による連立方程式、`iterate_rule` の帰納的導出 (終了反復はランクが減少しなくてもよい)。`rule_meaning_satisfies`, `rule_meaning_unique`, `rule_order_independent`, `expand_rules_correct`, `start_expansion`。`translates G xs ys b` (ピーク $b = \max(|xs|, k)$)、`generates`。
- `certified G` の定義: `well_formed G` かつ $\forall xs.\ \exists ys\ b.\ \text{translates } G\ xs\ ys\ b \land b + 2 \le K(|xs|+1)$。**意味的証明義務**であり、入力ごとの導出の存在。`translates_within` で有界導出と一致。完備性の主張ではない (認証済みでない文法も生成関係をもち得る)。
- 役割分担: 高さの証明 (`certified`) とループの進行 (`Many` のランク) は別。どちらも構文からは判定できない (節 4.5)。

#### 2.3.3 コンパイラとインタプリタ (1.0 頁)
- `compile_grammar G`: 展開済み開始句を有限制御の 1 テープ機械に落とす。セルはレーンごとのスロットの列。`grammar_space`: 到達可能な構成の `alphabet_ok` と `tape_size t = K(n+1)`。`grammar_time`: 受理まで $m \le \text{grammar\_coefficient } G \cdot (n+1)^{\text{grammar\_degree } G}$。`compile_correct` (`computes M xs ys ↔ generates G xs ys`)、`compilation_iff` (有界スクリプト実行 ↔ 有界導出)。
- `grammar_resources` を定理として提示 (生成済み `generated/grammar_resources.tex` を `\begin{theorem}...\end{theorem}` に `\input`)。ただし長いので、紙面では「主要な連言だけを拔き出す」か、`\small` で組版。著者が方針を決める。
- インタプリタ: `evaluate B p s` は `Repeat` を最大 $2B+1$ 回実行し、継続反復でランク減少を確認。`evaluate_sound`, `evaluate_complete`, `execute_correct`, `execute_total`、最適化版 `optimized_execute_correct` (Scala エクスポートが使う)、`interpreter_compiler_agreement`。トレース (`Grammar_Trace`) と導出検査器 (`check_derivation_iff`) は短く触れる。
- 出力上界 `grammar_output_bound`: $|y| \le w (2K(n+1))^h$。`quadratic_depth`: 線形サイズの族で $m^2$ 出力なら $h \ge 2$。`squaring_grammar` は 3 レーン、$K=3$、深さ 2 が最小 (`squaring_output`, `squaring_depth`, `squaring_minimal`)。
- 表 1 はここか節 2.2 で参照。

---

### 2.4 Stacks, tapes, hierarchy and limits (4.4 頁; 本論文の中心)

#### 2.4.1 多スタック機械と文法の対応 (C2, 1.0 頁)
- モデル `budget n m p q s ys`: 有限制御 `'q::finite`、レーン `'i::finite`、スタック文字 `'a::finite`、出力 `'o::finite` のプログラム `p : 'q ⇒ ('i ⇒ 'a) ⇒ ('q,'i,'a,'o) action`。作用は `Finish` (0 操作), `Jump`, `Push r i a` (高さ $< n$ のときのみ), `Pop r i`, `Emit r c`。遷移はスタック頂 (`peek s`) だけを読み、高さと時間の界 $n, m$ はプログラムに渡されない。
- `stack_computes K h c ι i p q f` は $\forall xs.\ \text{budget }(K(n+1)-2)\ (c(n+1)^h)\ p\ q\ (\text{raw } i\ (\text{map } \iota\ xs))\ (f\ xs)$。入力は 1 レーンに $\iota$ で置かれる。
- 定理 `grammar_to_stack_embed` (行 52): 認証済み $G$、深さ $\le h$、$G$ が $f$ を生成 →有限 $Q$、遷移閉、`stack_computes (multiplier G) h c raw_code raw_lane p q0 f`、ただし $c = \text{grammar\_work } G \cdot (2 \cdot \text{multiplier } G)^h$。`grammar_to_stack` (行 117) は状態を `nat` に埋め込んだ系。証明: `direct_dispatch` と `dispatch_iff` でコンパイル済み機械を `dispatch` プログラムとみなし、`budget_rename` で制御を埋め込む。`budget_ge` で時間界を拡大。
- 定理 `stack_to_grammar` (行 271): $K \ge 3$、単射 $\iota$、$h \le |'k|$ (有限型)、`stack_computes K h c ι i p q f` → 認証済み $G$ (型 `(unit, 'i option + ('k × bool), 'a + 'q, 'inp, 'o)`)、`grammar_nesting G = h`、`multiplier G = K`、`raw_lane G = Inl (Some i)`、`raw_code G = Inl ∘ ι`、生成関数一致。
  - 証明の部品: `emulator p` は 1 ステップを `change q` (制御レーンの先頭を `Inr q` に更新) とスタック操作で模擬し、深さ 0。`nest` が $h$ 対の時計レーンを使い、$N^h$ 回の反復を編成 (`nested_clock`)。`copies c` が 1 手を $c$ 回コピーし、入力長 $N$ に対し $cN^h$ 回に一致。`load_clocks` が入力を 2 回掃いて時計レーンを充填し、入力を元の順に戻し、制御状態を一時レーンに置く (`load_run`, 深さ 1)。$h=0$ は `unroll p c q` (`unroll_depth = 0`, `unroll_run`) で別扱い。全体を `bounded_table_compiler` (深さ $\max(1,|l|)$, `clock_depth`) と `stack_program_to_grammar` にまとめる。
- 定理 `single_rule_normal_form`: 認証済み $G$、深さ $\le h$、$G$ が $f$ を生成、制御アドレス数 $\le |'q|$、$h \le |'k|$ → 単一ルール $H$ (同じ乗数、深さちょうど $h$、同じ関数)。$h=0$ も含む。
- 注意: `grammar_to_stack` の状態集合は `nat set` で有限。`stack_to_grammar` は有限型を要求。$h \le |'k|$ は時計レーンの名前のための条件で、レーン型を十分大きく取れば常に満たせる。
- 定理文は `generated/grammar_to_stack.tex`, `generated/stack_to_grammar.tex`, `generated/single_rule_normal_form.tex` をそのまま `\small` で入れるか、著者が数学記法で書き直す (その場合も Isabelle の定理名を併記)。

#### 2.4.2 通常のオフライン多テープ変換器 (C3; **両方向完了・型と定数の注意**)
- 動機: `budget` は「スタックの頂を読む」抽象機械であり、教科書的な「読み取り専用の 2 方向入力テープ + 左右無限の作業テープ群 + 書き込み専用出力」とは別物。この隙間を両方向の定理で埋めた。
- **証明済み** (`research/offline/`, 4 ファイル 2505 行: Offline_Machine 107, Stack_To_Offline 1221, Grammar_To_Offline 266, Offline_To_Grammar 911。`Grammar_To_Offline` が `Offline_To_Grammar` を import。`isabelle build -o parallel_proofs=0 -d . -d research RTG_Offline` 成功、`sorry`・オラクルなし、`Grammar_To_Offline.thy` と `Offline_To_Grammar.thy` の ML 監査):
  - `Offline_Machine.thy` (107 行): `datatype 'x scanned = LeftEnd | Letter 'x | RightEnd`、1 ステップで制御・入力記号・全作業ヘッド記号を読み、全作業テープを同時更新し最大 1 記号出力する `offline` モデル (`ostep`, `orun`)、`offline_computes S h c z M q0 f` (停止・出力・時間 $\le c(n+1)^h$・各作業テープの訪問セル数 $\le S(n+1)$)、`offline_unique` (停止出力の一意性)。
  - `Stack_To_Offline.thy` (1221 行): スタックプログラムを模擬する `front_machine`。`copy_phase_run` (2n+3 ステップで `copy_result` に到達)、`simulate_budget` (1 回の `budget` 実行を 2m ステップ以内に模擬し出力を連結; 途中全時刻で各ヘッドが区間 `[stack_base i0 i - n, stack_base i0 i]` に収まる不変量も証明)。
  - `Grammar_To_Offline.thy` (266 行): 順方向の 2 定理と監査ブロック。
    - `stack_to_offline`: `3 ≤ K`, `1 ≤ h`, `stack_computes K h c code i0 p q0 f` → `offline_computes K h (2*c+3) None (front_machine i0 code p q0) Seek f`。
    - `grammar_to_offline`: 有限型の文法 $G$ (`'i::finite`, `'a::finite`, `'o::finite`)、`certified G`、`grammar_nesting G ≤ h`、`1 ≤ h`、$G$ が $f$ を生成 → 有限な到達状態集合 $Q$、遷移閉な `M :: ((nat,'i,'a) ostate,'i,'a option,'inp,'o) offline`、`s0 ∈ Q` が存在し、`offline_computes (multiplier G) h (2 * (grammar_work G * (2 * multiplier G)^h) + 3) None M s0 f`。作業アルファベットは `'a option` (`None` が空白)、状態型は `nat` を埋め込んだ `ostate`。
  - `Offline_To_Grammar.thy` (911 行): 逆方向の 3 定理と監査ブロック。
    - `offline_tape_run`: `M :: ('q,'i::finite,'a,'x,'o) offline`、`offline_computes S h c z M q0 f` なら全 `xs` で
      `tape_run (max 3 (S+1) * (length xs+1) - 2) ((length xs+1)^h * ((card (UNIV::'i set)+3)*c)) TB (back_machine z M) (Inl q0) (case_option TL (λ_. TB)) (raw (None,True) (map Inl xs)) (f xs)`。レーンは `'i option` (`None` が読み取り専用入力、`Some i` が作業テープ i)、入力は左端マーカと右端マーカ、1 オフラインステップは定数個 (`card 'i + 3` 以内) の局所操作で模擬。
    - `offline_to_grammar`: `M :: ('q::finite,'i::finite,'a::finite,'x::finite,'o::finite) offline`、`1 ≤ h`、`h ≤ card (UNIV::'k::finite set)`、`offline_computes S h c z M q0 f` → $\exists G.\ \text{certified } G \land \text{grammar\_nesting } G = h \land \text{multiplier } G = \max 3 (S+1) \land (\forall xs\ ys.\ \text{generates } G\ xs\ ys \leftrightarrow ys = f\ xs)$。証明は `tape_to_grammar` と `finite_names` による。
    - `closed_offline_to_grammar`: 状態型 `'q` は任意でよい。有限な M-閉集合 $Q$ (`q0 ∈ Q`)、`card Q ≤ card (UNIV::'s::finite set)` を仮定して同じ結論。`offline_rename` が状態を有限型 `'s` に埋め込む。
  - 監査済み端点 (8): `offline_unique`, `copy_phase_run`, `simulate_budget`, `stack_to_offline`, `grammar_to_offline`, `offline_tape_run`, `offline_to_grammar`, `closed_offline_to_grammar`。
- **注意 (Limitations に必ず書く)**:
  - 逆方向は状態・入力・作業・出力型が有限で、有限な時計レーン型 `'k` について $h \le \mathrm{card}(\mathrm{UNIV})$ が必要 (標準的な有限アルファベット機械)。順方向は入力型任意・状態は `nat` に埋め込み・有限到達集合 $Q$ の存在を結論とする。生成される定理文は `Offline_To_Grammar.thy` の内部型 `tsym` / `bstate` を名指すので、著者が本文で定義するか、`Offline_To_Grammar.offline_to_grammar` を引用して数学記法で書き直す (定義は `Offline_To_Grammar.thy` 参照)。
  - 2 方向は別々の定理であり、**単一の HOL iff として形式化していない**。定数も往復しない: 順方向 `S = multiplier G`、逆方向 `multiplier = max 3 (S+1)`。深さは順方向 $\le h$、逆方向 $= h$。
- **論文での扱い**: 4.x の小節「Off-line multitape transducers」に `grammar_to_offline` と `offline_to_grammar` の両定理を `\small` で載せる (`generated/grammar_to_offline.tex`, `generated/offline_to_grammar.tex`; 後者は型 `tsym`/`bstate` を名指すため本文で定義するか数学記法に直す)。要旨・貢献では「有限型仮定付きの 2 定理」と書き、機械検証済みの単一 iff とは書かない。Limitations で型・定数の注意を明記。`stack_to_offline`, `offline_tape_run`, `closed_offline_to_grammar` は証明の要約で名前を挙げるに留める。図 1 は 3 モデルのまま (紙面のため)。

#### 2.4.3 深さ階層 (C4, 0.7 頁)
- 構成 `subset_grammar h`: 2 レーン (`False` に $n$ 個の印、`True` にフレームの共有スタック)、2 文字 (`bool`)、$K=3$、単一ルール。`enumerate_subsets h` は入力 `()^n` から `replicate (n choose h) ()` を出力する (全 $h$ 部分集合の列挙)。
- 定理: `subset_certified`, `subset_function`, `subset_depth` (`grammar_nesting = h`), `subset_minimal` (行 239): 認証済み $G$ が `subset_output h` を生成するなら $h \le \text{grammar\_nesting } G$。`depth_hierarchy` (行 249): 任意の認証済み $G$ と $h$ について、`grammar_nesting G < h` なら `subset_grammar h` は認証済み・深さ $h$ で $G$ と異なる関数を生成。
- 証明: 認証済み文法の出力上界 `grammar_output_bound` と $\binom{n}{h} = \Theta(n^h)$ を比べる。`choose_block` ($m\binom{n}{h} \le \binom{n+m}{h+1}$)、`choose_power` ($m^h \le \binom{hm}{h}$)、`growth_obstruction` (行 178 付近): もし $h > d$ なら $m$ を選んで矛盾。$K$ は任意なので、認証済みなら $K \ge 3$ に限らず成立。
- **重要な限定**: この分離は出力長が $\binom{n}{h}$ の**関数**に対するもの。言語 (出力長 $\le 1$) に対する $\mathrm{DTISP}(n^h,n) \subsetneq \mathrm{DTISP}(n^{h+1},n)$ は得られない。固定空間クラス内の時間階層は未解決とされている (Fish et al. 2015 が Wagner–Wechsung 1986 の未解決問題を引用)。**「言語の厳密な階層」と書かない。**
- 比較: Covino–Pani 2002 Thm 25 ($q=1,p=h$) はクラス $TS^h_1$ = 同時時間 $O(n^h)$・空間 $O(n)$ のレジスタ機械を特徴付ける。本研究の新規性は (i) 意味的認証をもつ RTG、(ii) 空間乗数 $K$ と高さ $K(n+1)-2$ の厳密保存、(iii) 単一ルール正規形、(iv) 出力成長による階層、(v) CommonMark 事例、(vi) 機械検証。Bojańczyk 2023 は一般の polyregular 関数では出力成長の次数と pebble 数が一致しないことを示す。本研究の深さ下界はこの文法モデル固有であり、pebble 変換器の最小化には移植できない。
- 定理文: `generated/depth_hierarchy.tex`, `generated/subset_minimal.tex`。

#### 2.4.4 1 テープ化の指数損失 (C5, 0.9 頁; **証明完了**)
- 動機: コンパイラは認証済み深さ $h$ の文法を 1 テープで $O(n^{h+1})$ に実行する。多スタックでは $O(n^h)$。この 1 の差は本質か?
- 構成 (`research/one_tape/One_Tape.thy`, 1815 行、`isabelle build ... RTG_One_Tape` 成功、`sorry`・オラクルなし、監査済み):
  - 入力アルファベット `bool option` (`None` が区切り)、出力 `bool`。`mirror w = [mirror_ok w]`、`mirror_ok w ⟷ (∃x g. w = map Some x @ replicate (Suc g) None @ map Some (rev x))`。区切りは **1 個以上** (`Suc g`)。形が合わない入力では `[False]`。
  - `mirror_grammar :: (unit,lane,sym,bool option,bool) grammar`、レーン `Left | Stack | Flag`、記号 `Sep | Bit bool`、乗数 3、符号化 `code`、単一ルール `inline_rhs mirror_phrase`。左半分を `Stack` に積み、区切りを飛ばし、右半分を先頭から比較して `Flag` に不一致を記録し、判定を 1 記号出力する。`mirror_doc: 0 < g ⟹ mirror (doc x g y) = [y = x]`、ただし `doc x g y = map Some x @ replicate g None @ map Some (rev y)`。
- 定理 (すべて無前提・監査済み):
  - `mirror_certified : certified mirror_grammar`
  - `mirror_function : generates mirror_grammar xs ys ⟷ ys = mirror xs`
  - `mirror_depth : grammar_nesting mirror_grammar = 1`
  - `mirror_quadratic`: `M :: ('q,'t,bool option,bool) lbt`、`validL M`、`computesL M x y ⟷ y = mirror x`、$A = 2(\mathrm{card}(\mathrm{statesL}\,M)+1)+1$、$13 + 14A \le N$ のとき、$\exists s\ t.\ |s| = N \land \mathrm{timeL}\ M\ s\ t\ (\mathrm{mirror}\ s) \land N^2 \le 8A^2 t$。
  - `mirror_compiled : validL (as_lbt (compile_grammar mirror_grammar)) ∧ (∀xs. ∃t. timeL (as_lbt (compile_grammar mirror_grammar)) xs t (mirror xs) ∧ t ≤ grammar_coefficient mirror_grammar * (length xs + 1)^2)`。
  - `one_tape_loss`: `certified mirror_grammar ∧ grammar_nesting mirror_grammar = 1 ∧ (validL M ⟶ (∀x y. computesL M x y ⟷ y = mirror x) ⟶ (∀C. ∃s t. timeL M s t (mirror s) ∧ C * (length s + 1) < t)) ∧ (∃C. ∀xs. ∃t. timeL (as_lbt (compile_grammar mirror_grammar)) xs t (mirror xs) ∧ t ≤ C * (length xs + 1)^2)`。**同一の $f$、同一の 1 テープモデル。**
  - 交差列の議論: `doc x g y` の区切り区間のカットで交差列が同じなら `cut_splice_doc` と `passes_splice` で 2 入力を継ぎ木し、`mirror_doc` により反転した入力で受理してしまう。`dimension`, `bits`, `crossing_lower_bound` で $k$ ビット族から長い実行を強制する。
- 位置づけ: 下界は Hennie 1965 (パリンドローム型言語の $n^2$ 下界) の適応。多テープ $T$ → 1 テープ $T^2$ は Hartmanis–Stearns 1965 Theorem 6。ここでは空間 $S=O(n)$ の機械を 1 テープで模擬すると $O(TS) = O(n^{h+1})$ になることを上界に使い、$h=1$ では Hennie 型の $\Omega(n^2)$ と一致する。
- **$h>1$ の同様の下界は証明していない**: $n^{h+1}$ は上界のみ。証明済みの下界は $h=1$ の $\Omega(n^2)$ だけ。既知の明示的下界も $n^2$ まで (Hennie 1965; Maass 1984/1985 は一方向入力モデル)。**「1 テープでは常に指数が 1 増えるのが最適」と書かない。**
- 定理文: `generated/mirror_quadratic.tex`, `generated/one_tape_loss.tex` (必要なら `generated/mirror_compiled.tex`)。

#### 2.4.5 認証の実行判定と非停止の符号化 (C6, 0.5 頁)
- `certification_by_execution` (`Certification_By_Execution`): 任意の文法 $G$ について `certified G ↔ (∀x. execute G x ≠ None)` (`execute_total` + `evaluate_sound` による判定法の有限性 `cap_arithmetic`)。
- `trap_depth`: `trapC P q A` の `grammar_nesting = 1`。
- `nonhalting_to_certification` (`Counter_Program_Codes`): 4 カウンタ機械の符号化 `codeC e` について `certified (trapC (codeC e) 1 (λq. q=0)) ↔ (∀s. stagesC e 0 s = None)`。右辺は符号化されたプログラムが入力 0 で停止しないこと。
- **型の注意**: `trapC (codeC e) ...` の文法型は状態に `nat`、スタック文字に `unit + nat` を含み、**有限型ではない**。したがって C1/C2 の有限型定理の範囲外。`certified` の定義自体は型の有限性を要求しないので同値は意味をもつ。
- **決定不能性の扱い**: 4 カウンタ機械の非停止問題が決定不能であること (Minsky 1961, Ann. of Math. 74(3):437–455; 非形式) と符号化 `e ↦ trapC (codeC e) ...` が構文的であることから、認証可能性は一般に決定不能と結論できる。**この決定不能性と符号化の計算可能性は Isabelle で形式化していない**。有限型の文法に制限した決定不能性も未証明。論文では「形式化した同値」と「非形式的な系」を明確に分けて書く。
- 解釈: 認証は入力ごとの導出の存在という証明義務で、構文検査では置き換えられない。だからこそ `certified` を前提にコンパイラと解釈器を検証する意味がある。`execute_total` により認証済みならインタプリタは全入力で停止する。
- 付随結果 (1 文で触れるか省略): `paired_second`, `paired_reductions`, `counter_second`, `counter_third` (`Index_Set_Reductions`) は、認証済み深さ 1 文法の逆像の正則性・最小化・最終沈黙などの性質が算術的述語を符号化することを示す。特に逆像は正則性を保たない。細部は補足資料。

---

### 2.5 CommonMark 0.31.2 case study (3.3 頁)

#### 2.5.1 単一の文法と認証 (0.9 頁)
- 入力: Unicode スカラー値 ($0 \le c \le 1114111$, surrogate を除く)。Unicode データ (空白・句読点・大文字小文字・HTML5 エンティティ) は `cli/Unicode.txt` に固定され、ダイジェストで検証され、理論にリテラルとして埋め込まれる。辞書を前提としない。
- `markdown` 文法 (`theories/commonmark/grammar/Markdown.thy`): 20 非終端記号、開始 `Document`、`Document → NormalizeInput · Content`, `Content → Blocks · Page`。`NormalizeInput` (CRLF, NUL, 最終行)、`Blocks` (`BlockLine*`, `ReadLine`, `DispatchLine`)、`Page` (`PagePlan`, `PageItem*`, `RenderHTML`) など。字句・ブロック・インライン・描画の規則はローカルスキャナ表現 (`phrase`) を `inline_rhs` で埋め込んだもの。字句正規化・トークン処理は `Markdown` セッションにあり、`RTG` ではない。
- 乗数 $K = \text{cm\_factor} = 46{,}000{,}000$ (`markdown_multiplier`)。`markdown_well_formed`。
- 認証: `markdown_certified` (`Markdown_Certification`), `markdown_derives`, `markdown_derivation`。証明はローカル不変量 (字句・ブロック・インライン・ページのパスごとの大きさの界) を組み合わせる。文法を実行もコンパイルもせずに認証する。`document_contract` はページ導出の契約。$K$ は保守的な値で、コンパイラの要件ではない。
- 表 2 (CommonMark 文法の統計) を置くか: 非終端記号 20、乗数 46,000,000、深さ 2〜3、仕様例 652、理論ファイル数など。数字は `submission/experiments/scaling/metrics.json` から生成。

#### 2.5.2 3 つの見方と一致 (0.8 頁)
- `commonmark x y = generates markdown x y` (`Denotation`; `commonmark_def`)。
- `convert xs = the (execute markdown xs)` (`Agreement`, `convert_def`)。
- `cm_lbt = compile_grammar markdown` (`CM_Machine`; `cm_lbt_def`)。
- 定理 `commonmark_agreement`, `commonmark_convert`, `commonmark_unique`, `commonmark_machine`, `cm_total`, `commonmark_three_way`。
- `commonmark_three_way` は無前提で、機械 $M$ と定数 $K=46000000, C, d$ が存在し、全 $xs$ について: 受理までのステップ数 $\le C(n+1)^d$、作業テープは到達可能なすべての構成でちょうど $K(n+1)$ セル (両端含む; 書き込み専用出力は数えない)、関係・変換器・機械が一致。詳細な連言は `generated/commonmark_three_way.tex`。
- **重要**: これは英語の CommonMark 仕様への適合の証明ではない。仕様例 652 件はテストであり証明ではない。仕様の異議は人間のレビューに依存する。
- `check_derivation_iff` と `--check` CLI: 入力と HTML から文法の導出を検査できる。トレース (`Grammar_Trace`) は画像代替テキストの入れ子など描画で消える構造を保持。`commonmark_valid_run`。短く触れる。

#### 2.5.3 深さの窓と資源の系 (0.7 頁; **証明完了** C7)
- ファイル: `research/depth/Markdown_Depth.thy` (108 行、エントリ)、`Markdown_Depth_Bounds.thy` (1133 行、`nesting_le` と 326 個の構文上界補題)。`isabelle build -o parallel_proofs=0 -d . -d research CommonMark_Depth` 成功 (約 66 秒)、`sorry`・オラクルなし、5 端点の監査ブロックあり。
- 定理 (すべて無前提・監査済み):
  - `markdown_nesting_upper : grammar_nesting markdown ≤ 4` (lemma)。`nesting_le k p` を句の構成子で定義し、`Repeat` で予算を 1 減らす。展開済み開始句 `markdown_expansion` の `lexical`、`relocate ... (bk_stream ;; bk_eof)`、`relocate ... write_document` にそれぞれ `nesting_le 4` を示す。上界 4 を与える鎖は page 側 (`page_pass` → `page_step` → `page_field` → `inline_field` → `i_scan` → `i_step`/`window` → `i_pick` → `i_ordinary` → `i_lex` → `lex_one` → `lx_pick` → `lx_ticks` → `code_span` → `backtick_search` の 2 重 `Repeat`) と block 側 (`bk_stream` → … → `definitions` → `def_loop` → `def_attempt` → `tl_def` の 2 重 `Repeat`)。**上界 4 が最適とは主張しない。**
  - `markdown_depth_lower : 2 ≤ grammar_nesting markdown` (lemma)。`quadratic_depth[OF markdown_certified, where a=14]` を `CommonMark_Lower.Reference_Growth` の `quadratic_output` に適用。`CommonMark_Depth` の親セッションは `CommonMark_Lower`。
  - `commonmark_depth_window : 2 ≤ grammar_nesting markdown ∧ grammar_nesting markdown ≤ 4` (theorem)。**正確な値 (2, 3, 4 のいずれか) は未解決。`grammar_nesting markdown = 4` と書かない。**
  - `commonmark_stack_time : ∃(Q::nat set) (p::(nat,cm_lane,cm_cell,scalar) program) q0. finite Q ∧ q0 ∈ Q ∧ (∀q∈Q. ∀v. next_pc (p q v) ⊆ Q) ∧ stack_computes 46000000 4 (grammar_work markdown * (2 * 46000000)^4) raw_char (Inr BkLine) p q0 convert`。高さ $\le 46000000(n+1)-2$、操作数 $\le c(n+1)^4$、$c$ は上記の明示式。
  - `commonmark_one_tape_time : ∀x. ∃k. timeL (as_lbt cm_lbt) x k (convert x) ∧ k ≤ grammar_coefficient markdown * (length x + 1)^5`。コンパイル済み 1 テープ機械の上界 $O(n^5)$。
- 下界 (既存、CommonMark_Lower 側): `rendering_depth_spec` (任意の認証済み $G$ で `commonmark` を生成するなら深さ $\ge 2$)、`commonmark_lbt_lower` (最悪で $N^2 \le 100k$、線形出力の族で $N^3 \le C k^2$ すなわち $\Omega(n^{3/2})$)、`commonmark_quadratic` (出力 $\le 3N$ の族で $N^2 \le 8A^2 t$、$A=6(|Q|+1)+1$)。線形出力では `commonmark_quadratic` の $\Omega(n^2)$ がより強い。1 テープ上界 $n^5$ と下界 $\Omega(n^2)$ (最悪・線形出力とも) の間に差がある。**上界 $n^5$ が最適とも、深さ 4 が最小とも主張しない。**
- 下界の詳細: `rendering_depth_spec` (認証済み $G$ が `commonmark` を生成するなら `grammar_nesting G >= 2`)、`commonmark_quadratic` (`research/emphasis/Emphasis_CommonMark_Bound.thy`: `validL M`、`computesL M x y ↔ commonmark x y`、$A = 6(|Q|+1)+1$、$N \ge 26+2A$ なら長さ $N$ の $s$ で $|\text{convert } s| \le 3N$ かつ $N^2 \le 8 A^2 t$; 出力が線形でも二次時間。入力族は `doc x g y`、交差列の接ぎ木と平均化による)、`commonmark_lbt_lower` (任意の有効な 1 テープ LBT $M$ で `computesL M x y ↔ commonmark x y` なら (a) $\forall N \ge 26.\ \exists x\ y\ k.\ |x| = N \land \text{timeL } M\ x\ k\ y \land N^2 \le 100 k$; (b) $\exists C\ K.\ \forall N \ge K.\ \exists x\ y\ k.\ |x| = N \land \text{timeL } M\ x\ k\ y \land |y| \le 14 N \land N^3 \le C k^2$)、`commonmark_classification` (上記をまとめた既存定理)。
- **上下界が一致する資源 (新規、`research/bounds/`, セッション `CommonMark_Bounds`)**:
  - 出力長は $\Theta(n^2)$: `output_length_tight`。上界は $|y| \le 2652652800\,(n+1)^2$ (`output_quadratic_upper`)、下界は `quadratic_worst_spec`。証明は文法の深さを使わず、パケット列と参照定義表がともに線形で、1 回の引用の展開が表の長さで抑えられることによる。深さ上界 4 から出る $O(n^4)$ より強い。
  - 一度読みの記憶量は $\Theta(n)$ ビット: `single_pass_lower` ($N \le r+4$) と `single_pass_upper` ($r=21N$)。モデル `single_pass` は「各切断点での状態数 $\le 2^r$、出力は書き込み専用、記号間の計算時間は無制限、$N$ は既知でよい」。上界は入力を全部溜めるだけの自明な構成なので、主張の重みは下界側に置く。
  - 1 テープ時間は $n^2$ と $n^5$ の間 (`one_tape_time_window`)。上下界とも同じ機械モデル `timeL` の定理。
  - **入力を読み直せる機械の作業領域の下界はない。対数領域で足りるかは未解決**と書く。「線形領域が必要」とは書かない (一度読みに限れば可)。
- 解釈: 1 テープの上界 $O(n^5)$ (深さ上界 4 から) と下界 $\Omega(n^2)$ (最悪は `commonmark_lbt_lower` の $N^2 \le 100k$、線形出力は `commonmark_quadratic` の $N^2 \le 8A^2 t$) の間にはまだ差がある。**上界 $n^5$ が最適とも深さ 4 が最小とも主張しない。** 深さの下界 2 は出力成長 (反復参照リンク) から。深さが 2, 3, 4 のどれかも未解決。
- `commonmark_lbt_lower` の仮定は `commonmark` との関係だけ (特定のコンパイラや文法に依存しない)。時間は生入力配置からの局所遷移数。

#### 2.5.4 正則逆像と表現力 (0.4 頁)
- 逆像の正則性: 出力に小文字 `c` を含まないという正則言語 $R$ をとる。入力は `a` に続く正の長さのバッククォート列と `a` の繰り返し。出力が $R$ に属するのは run 長がすべて相異なるときに限る (コードタグ `<code>` の `c` が唯一の `c` の源)。異なる有限集合を表す接頭辞は延長で区別できる。よって逆像は DFA で認識できない (`no_input_dfa`, `allowed_dfa`, `inverse_separation`)。
- 帰結: 認証済み文法は逆像で正則言語を保つとは限らない。polyregular 関数は正則逆像を保つので、認証済み文法の変換のクラスは polyregular 関数に含まれない。**この最後の比較は公開された閉包定理 [Bojańczyk 2018] に依拠し、polyregularity を Isabelle で形式化したわけではない。逆の包含関係は主張しない。** さらに `regular_observation_spec` は逆像が半線形でないことまで示すので、正則言語の逆像が文脈自由になる**一方向** pushdown transducer も除外できる (閉包性と Parikh の定理は引用で、機械検証の範囲外。双方向 pushdown transducer は対象外)。DFA で認識できないこと自体は紙で数行の議論なので、単独の主結果にはしない。（既存の論文の主張を踏襲）
- 関連: `paired_second`, `counter_second` は逆像の正則性が算術的述語を符号化することを示す (1 文)。

#### 2.5.5 実務と実験の要約 (0.5 頁)
- cmark は参照展開に `max_ref_size = max(input_size, 100000)` の実装上限を設け、仕様にない制限で厳密な展開を打ち切る (cmark 0.30.0; `CmarkPR357`)。cmark-gfm には 2023 年に二次時間の脆弱性が複数 (GHSA/CVE 6 件)。他実装 (markdown-it, pulldown-cmark, marked, commonmark.js, PHP league/commonmark, Dart markdown) にも同種の報告 (調査ノート参照)。
- 本形式化の文法は上限を設けず、仕様どおり展開し、最悪二次出力と線形出力での二次時間を証明する。アルゴリズム的複雑性攻撃 [Crosby–Wallach 2003] の文脈で 1 段落。
- 仕様例 652 件は JVM (`make test`) と Scala.js (`make web-test`) で 652/652 一致 (既存)。
- **差分テスト (新規、著者が必ず目を通す)**: seed 20261225、100000 文書 (soup 33334, mutation 33333, structured 33333、最大 200 文字) を、本文法 JAR・cmark 0.31.2・commonmark.js 0.31.2 で比較 (`submission/experiments/conformance/`)。
  - 正規化後 (二重引用符属性内の `&#x27;`/`&#39;`/`&apos;` を `'` に統一): 89094 一致、本実装のみ不一致 (両参照は一致) 1032、commonmark.js のみ不一致 7090、cmark のみ不一致 2002、3 者不一致 782。生バイトの一致は 88575 (差の主因はアポストロフィ表記)。
  - 本実装のみ不一致 1032 件は 14 クラスタ (文字削除で自動縮小)。判定: 仕様が曖昧 643、参照実装側の問題 387、**本文法の誤り 2 (2 クラスタ、各 1 件)**。
  - 仕様が曖昧 643: fenced code の info string の `language-` 前置 (549; 仕様 4.5 は「この仕様は info string の扱いを規定しない」と明記、参照実装は info string が `language-` で始まると前置を省略、本文法は常に前置)、文書先頭 U+FEFF BOM (94; 仕様 2.1 に符号化規則なし)。
  - 参照実装側 387: 段落・見出し末尾の U+000B/U+000C を両参照が trim (372; 仕様 4.8/4.2 は spaces or tabs のみ除去、2.1 の whitespace に VT は入らない)、link destination 内の ASCII 制御文字 U+007F/U+0001 を参照が受理 (15; 仕様 6.3/2.1 は不許可)。本文法の出力の方が仕様文面と一致。
  - **本文法の誤り 2 件 (未修正; そのまま報告する)**:
    1. `*\n  >-\n  >\n  _`: 本文法は `_` を `<p>_</p>` で包むが、cmark/commonmark.js は `<blockquote>...</blockquote>\n_` と出力する。仕様 5.3 の tight list の例「This is a tight list, because the blank line is inside the block quote」に反する。原因は `theories/commonmark/grammar/blocks/Block_Dispatch.thy` の `bk_effect col (Extend b) = bk_carry ;; bk_gap b` で、`bk_gap`/`map_frames` が外側 `FSItem` のフレームにも `fr_setgap` を適用し、のちに `Container_Frames.fr_mark (g ∧ ne)` と `fr_tight` が loose と判定するため。
    2. 入力 `0. [S]:/` の後に空行 2 つ、続いて 4 スペース + タブ + バックスラッシュ (ASCII 0x5C): 本文法は item を閉じて code block を top-level に出すが、cmark/commonmark.js は indented code を item 内に保つ。仕様 5.2 (List items) の rule 3 は「Item starting with a blank line」の場合だけを扱い、1 行目 `[S]:/` は非空白。原因は `theories/commonmark/grammar/blocks/Container_Matching.thy` の `match_item`/`match_frame` が「空行で始まったか」を残存子 `ne` で近似し、唯一の段落が 4.7 の参照定義として除去されると `ne` が偽になるため。
  - 参照実装同士の不一致: 9874 / 100000 (commonmark.js のみ 7090、cmark のみ 2002、3 者 782)。主因は commonmark.js の Unicode 空白/VT/FF/BOM の `trim`、URL 中の不正 `%` の `%25` 化、cmark のコードスパン・ハード改行後の空白保持など。
  - 表として出すのは `tables/conformance.tex` (生成器×分類) と `tables/conformance_verdicts.tex` (判定別)。両方載せると頁を食うので、どちらかを本文、もう一方を補足資料の説明に回す。判定と 2 件の誤りは本文で明記する。
- **操作回数 (新規)**: 15 族 112 入力。入力長に対する最大局所指数は 1.9750 (`ref_reuse`, n=128→256)、どの族も入力長指数は 2 を超えない。族パラメータ n に対する最大は 2.8460 (`backticks`, n=64→96; 入力長は約 n²/2 なので入力長指数は 1.4504)。合成族 `subset_grammar h` の最終傾きは h=1..5 で 0.9990, 1.9950, 2.9829, 3.9852, 5.0242、`squaring_grammar` は 1.9989。**`steps <= bound` は `subset_grammar` の全点でのみ確認** (bound 列は squaring と CommonMark の行では空欄で、未評価)。詳細は `report.md`、表は `tables/scaling_synthetic.tex` / `tables/scaling_commonmark.tex`。
- **実行時間 (新規、共有マシンの高負荷下; 静穏時に再計測)**: CPU 時間中央値 (ms) は examples_652 で本文法 1487.369 / cmark 0.405 / commonmark.js 11.613、spec_text で 8978.605 / 2.850 / 32.581、ref_reuse n=256 で 3157.971 / 0.157 / 1.681、backticks n=96 で 2116.647 / 0.033 / 3.982。JVM 起動は 483.518。仕様モデルの保証ではなく、JVM/JS の実装コストであることを明記。
- 差分テストの数値は `submission/experiments/conformance/results.json`, `clusters.json`, `verdicts.json` から、時間は `submission/experiments/scaling/timing.json` から生成する。手で転記しない。

---

### 2.6 Formalization and experiments (1.3 頁)

- 実装: Isabelle/HOL 2025-2、セッション構成 (`LBT_Library`, `LBT`, `RTG`, `RTG_Trace`, `RTG_Examples`, CommonMark 系, `research/*`)。新規セッション `RTG_Offline`, `RTG_One_Tape`, `CommonMark_Depth`。
- 信頼性: `quick_and_dirty=false`, `skip_proofs=false`。端点定理の ML 監査 (オラクルなし、ローカル仮定なし)。`CommonMark_Classification.Dependency_Audit` は import 祖先とコード依存を検査し、未登録公理・オラクル・局所仮定を拒否。`CommonMark_Export` の Scala エクスポートは `optimized_evaluate` を使う。標準の Isabelle/HOL の公理 (choice, extensionality 等) 以外は使わない (Audit による)。
- 規模の表 (`tables/size.tex` を `metrics.json` から生成): レイヤごとのファイル数、行数 (空行・コメント除外)、定理数。現在の値: 全 387 `.thy`、非空非コメント 53,000 行、lemma/theorem 等 3,442、定義等 1,536。`research/*` 層は 54 ファイル、10,085 行、887 定理 (証明スライス完了後に `metrics.py` を再実行して更新済み; `theories` 層は 42,915 行)。
- ビルド: `isabelle build -o parallel_proofs=0 -d . -d research RTG_Offline RTG_One_Tape CommonMark_Bounds` (分単位の値は記録したビルドログから)。既存ヒープ利用時は数十秒。
- 補足資料: 匿名化アーカイブの作り方 (`submission/supplement/make_supplement.sh`)。中身に含まれるもの、含まないもの (原稿、paper/、web/)。査読者向けコマンド (English の短い README は著者が確認)。
- 実験:
  1. 仕様例 652 件: JVM/Scala.js で 652/652 一致 (既存)。
  2. 差分テスト (`submission/experiments/conformance/`): cmark 0.31.2 と commonmark.js 0.31.2 を固定ビルドし、100000 文書 (seed 20261225、soup/mutation/structured 各 33334/33333/33333、最大 200 文字) を 3 実装で比較。仕様例 652 件は 3 実装とも 652/652。正規化後の一致 89094、本実装のみ不一致 1032 (14 クラスタ: 仕様が曖昧 643、参照実装側 387、**本文法の誤り 2**)、参照同士の不一致 9874。2 件の誤りの最小再現と原因箇所は節 2.5.5 に記載。**文法は変更していない**。この結果を隠さず、Limitations と実務の節で明記する。表は `tables/conformance.tex` と `tables/conformance_verdicts.tex`。生成分布は 3 種・最大 200 文字・seed 固定であり網羅でないことも書く。
  3. 操作回数 (`submission/experiments/scaling/`): `budget` の非 `Finish` 遷移数 (式で定義)。`steps(G,x)` は句の構造に沿って合成できる (Silent/Store/Discard/Yield は 1、`;;` は 1+両者、`Predict` は 1+選択枝、`Repeat` はテスト各回 1)。合成文法 `subset_grammar h` (h=0..5) と `squaring_grammar`、CommonMark 15 族 112 入力について倍々のサイズで実測。合成族の最終傾きは h に一致 (h=1..5 で 0.9990, 1.9950, 2.9829, 3.9852, 5.0242; `squaring` 1.9989)。**`steps <= bound` は `subset_grammar` の全点でのみ確認** (bound 列は squaring と CommonMark の行では空欄)。CommonMark の入力長に対する最大傾きは 1.9750 (`ref_reuse`)、2 を超える族はない。族パラメータ n に対する最大は 2.8460 (`backticks`; 入力長は約 n²/2)。決定論的で再現可能 (`run_steps.sh`)。表は `tables/scaling_synthetic.tex`、`tables/scaling_commonmark.tex`。
  4. 実行時間 (`timing.json`): 検証済み変換器 (JVM, プロセス内 CPU 時間; 起動は別計測 483.5 ms) と cmark/commonmark.js の比較。**遅いことを隠さない**。examples_652: 1487.4 / 0.405 / 11.613 ms、spec_text: 8978.6 / 2.850 / 32.581 ms、ref_reuse 256: 3158.0 / 0.157 / 1.681 ms、backticks 96: 2116.6 / 0.033 / 3.982 ms (中央値)。計測中の load average は約 48→42.5 の高負荷共有マシンであり、**静穏な環境で `timing.py` を再実行して数値を差し替える**。時間は形式的保証の対象外 (JVM/JS の計算量は未検証) と明記。表は `tables/timing.tex`。
- 図表: 頁の都合で、表は「モデル一覧」「差分テスト」「操作回数 (合成 or CommonMark)」「形式化規模」の 4 つ程度に絞る。実行時間は表か 1 段落。データは結果ファイルから生成した LaTeX を `\input`。

---

### 2.7 Related work (0.8 頁)

優先順に 4 段落、各 2〜4 文:
1. **暗黙的計算量・入れ子による特徴付け (最優先)**: Covino–Pani 2002 (`CovinoPani2002`, Definition 21, Theorem 25: $TS^p_q$ はレジスタ機械の同時時間 $O(n^p)$・空間 $O(n^q)$; $q=1$ が本研究のクラスレベル版)。Covino–Pani–Caporaso 2000 (`CovinoPaniCaporaso2000`) も同様。Caporaso 1996 (`Caporaso1996`)、Meyer–Ritchie 1967 (`MeyerRitchie1967`)、Kristiansen–Niggl 2004 (`KristiansenNiggl2004`)、Niggl–Wunderlich 2006 (`NigglWunderlich2006`)、Leivant 1995 (`Leivant1995`)、Marion 2009 (`Marion2009`)、Avanzini–Eguchi–Moser 2015 (`AvanziniEguchiMoser2015`)、Clote 1999 (`Clote1999`)、Hofmann 2002 (`Hofmann2002`)、Jones 1999/2001 (`Jones1999`, `Jones2001`)、Bellantoni–Niggl 1999 (`BellantoniNiggl1999`)。**差分を明確に**: クラスレベルの特徴付けは既知。本研究は意味的認証、空間乗数 $K$ の双方向保存、正確な高さ $K(n+1)-2$ と操作数 $c(n+1)^h$、単一ルール正規形、$h=0$ の統一、出力成長による階層、CommonMark、Isabelle/HOL 検証が新しい。
2. **時間・空間階層と 1 テープ模擬**: Hartmanis–Stearns 1965 (`HartmanisStearns1965`, Theorem 6: 多テープ $T$ → 1 テープ $T^2$)、Hennie 1965 (`Hennie1965`)、Maass 1984/1985 (`Maass1984`, `Maass1985`)、Rabin 1963 (`Rabin1963`)、Li–Vitányi 1988 (`LiVitanyi1988`)、Fish et al. 2015 (`FishKunLelkesReyzinTuran2015`; 固定空間内の時間階層が未解決と明記)。**言語の $\mathrm{DTISP}(n^h,n)$ の厳密な時間階層は未解決**であり、本研究の階層は出力長を使う関数の分離である、と 1 文。
3. **変換器・polyregular**: Bojańczyk–Kiefer–Lhote 2019 (`BojanczykKieferLhote2019`)、Bojańczyk 2022 (`Bojanczyk2022`)、Bojańczyk 2023 (`Bojanczyk2023`: 出力成長の次数 = MSO 解釈の次元、一般の pebble 変換器では成長次数と pebble 数が一致しない)、Nguyên–Noûs–Pradic 2021 (`NguyenNousPradic2021`)、Douéneau-Tabot 2023 (`DoueneauTabot2023`)、Kiefer–Nguyên–Pradic 2023 (`KieferNguyenPradic2023`)。Lhote 2020 (`Lhote2020`) の一般 pebble minimization は Bojańczyk 2023 が誤りを明記したので、確立した結果として引用しない。本研究の逆像非正則性 (`no_input_dfa`) が polyregular との分離を与える。
4. **機械検証・検証済みパーサ**: Forster–Kunze–Wuttke 2020 (`ForsterKunzeWuttke2020`)、Forster–Kunze–Smolka–Wuttke 2021 (`ForsterKunzeSmolkaWuttke2021`)、Gäher–Kunze 2021 (`GaeherKunze2021`)、Balbach 2023 (`Balbach2023`)、Dalvit–Thiemann 2022 (`DalvitThiemann2022`, 多→単 $O(f(n)^2+n)$)、Xu–Zhang–Urban 2013 (`XuZhangUrban2013`)、Carneiro 2019 (`Carneiro2019`)、Heraud–Nowak 2011 (`HeraudNowak2011`)、Férée et al. 2018 (`FereeEtAl2018`)、Salamon–Wehar 2026 (`SalamonWehar2026Reduction`, `SalamonWehar2026Enlargement`)、Glover–Hoffmann 2026 (`GloverHoffmann2026`)。検証済みパーサ: Lasser et al. 2019 (`LasserEtAl2019`)、Lasser et al. 2021 (`LasserEtAl2021`)、Rau–Nipkow 2024 (`RauNipkow2024`)、Jourdan–Pottier–Leroy 2012 (`JourdanPottierLeroy2012`)、Ridge 2011 (`Ridge2011`)、Koprowski–Binsztok 2011 (`KoprowskiBinsztok2011`)、Firsov–Uustalu 2014 (`FirsovUustalu2014`)、Edelmann–Hamza–Kunčak 2020 (`EdelmannHamzaKuncak2020`)、Jia–Kumar–Tan 2023 (`JiaKumarTan2023`)、Ramananandro et al. 2019 (`RamananandroEtAl2019`)、Delaware et al. 2019 (`DelawareEtAl2019`)。Markdown/HTML: Butcher 2026 (`Butcher2026`, Lean 4 の部分的形式化、完全な CommonMark 0.31.2 の独立形式化は本リポジトリ以外に見つからなかった)、Minamide–Mori 2012 (`MinamideMori2012`)。実務: Crosby–Wallach 2003 (`CrosbyWallach2003`)、cmark の参照上限 (`CmarkPR357`, `CmarkChangelog`)、cmark-gfm の勧告 (`CmarkGFMAdvisory2023a` など)。
- 紙幅が厳しいので、すべてを列挙せず、代表的な数点に絞る。サーベイの詳細は補足資料 (匿名化してよい。ただし補足資料に `submission/survey` を含める場合は著者名の混入を確認)。

---

### 2.8 Limitations (0.4 頁)

- 認証は十分条件であり、線形空間変換器全体の特徴付けではない。
- 証明義務は意味的: 構文検査ではなく、深さ 1 の trap 文法の認証が 4 カウンタ機械の非停止と同値 (`nonhalting_to_certification`)。ただしこの trap 文法は無限型 (`nat` を含む) で、決定不能性は Minsky 1961 と符号化の構文性による非形式的な系 (形式化は同値まで)。文字通りの証明項や、証明支援系の外での自動検査の話ではない。
- 定数は最適でない ($K = 46{,}000{,}000$ は保守的)。時間の上界 $n^{h+1}$ は最適でない。
- CommonMark の深さの窓は $2 \le d \le 4$ (`commonmark_depth_window`; 上界 4、下界 2) で、正確な値 (2, 3, 4 のいずれか) と最小深さは未解決。時間の厳密な指数も未確定 (1 テープの上界は $O(n^5)$、下界は最悪 $\Omega(n^2)$)。 入力を読み直せる場合に必要な作業領域の下界もなく、対数領域で計算できるかは未解決。
- 英語仕様への適合は証明せず、652 例との一致と参照実装との差分テストはテストであって証明ではない。
- **既知の文法のずれが 2 件ある** (2026-12-25 の差分テスト、各 1 文書): (i) ブロック引用内の空行で外側リストが loose になる (`*\n  >-\n  >\n  _`; 仕様 5.3 の tight list の例に反する; `Block_Dispatch.thy` の `bk_effect`/`bk_gap`/`fr_mark`)、(ii) 参照定義だけの item の後に 2 つ目の空行があると item を早期に閉じる (入力 `0. [S]:/` + 空行 2 つ + 4 スペース + タブ + バックスラッシュ; 仕様 5.2 (List items) rule 3; `Container_Matching.thy` の `match_item`/`match_frame` が `hc ∨ ne` で「空行で始まる item」を近似)。**修正は行っていない**。論文では「定義した文法は 652 例に一致し、100000 件の差分テストで 2 件の孤立した仕様とのずれが見つかった。修復は今後の課題」と明記する。修正・再認証は本セッションの範囲外。
- $h > 1$ の 1 テープ下界はない。言語に対する厳密な時間階層も未解決。
- 通常の読み取り専用入力テープと複数作業テープをもつオフライン多テープ変換器との往復は、順方向 (`grammar_to_offline`: 認証済み文法 → オフライン変換器、空間乗数 `multiplier G`、時間 $O(n^h)$、`nat` 状態に埋め込み・有限到達集合) と逆方向 (`offline_to_grammar`: 有限型の状態・入力・作業・出力、$h \le |'k|$、深さちょうど $h$、乗数 $\max 3 (S+1)$) を**別々の 2 定理**として証明した。**単一の HOL iff ではなく、定数も往復しない** (順方向 `S = multiplier G`、逆方向 `multiplier = max 3 (S+1)`)。逆方向の有限型仮定は標準的な有限アルファベット機械には自然だが、無限アルファベットの入力型は扱わない。
- 時間・空間の保証は形式モデルに対するもので、JVM/JavaScript 実装、ブラウザ、Scala コンパイラ、UTF-8 デコード、Unicode データの出所などは検証対象外。Unicode データは埋め込みリテラルでダイジェストのみ。
- 入力は有限の Unicode スカラー列。出力は書き込み専用で、空間に数えない。外部メモリやランダムアクセスは扱わない。
- 出力は生 HTML をそのまま含む (サニタイズなし)。セキュリティ上の保証ではない。

---

### 2.9 AI use disclosure (0.3 頁; 頁数算入)

`submission/ai-use.md` の事実を著者が英語でまとめる。ITP 2027 の要件:
- 本研究の形式化・証明・実験コード・論文骨格の作成に、エージェント型ハーネス (omp) 上のモデル `claude-opus-5-6`、`claude-sonnet-5-6`、`deepseek-v4.1-flash-1214` を 2026-12-25 に使用したこと。担当と時間帯の内訳は `ai-use.md` の表に従う (証明の大半は deepseek、オフライン変換器の両方向の端点定理と命名見直し案は sonnet)。
- 役割: 調査 (文献ノート・書誌候補・会場規定)、Isabelle 証明 (`research/offline` の両方向 `grammar_to_offline`, `offline_to_grammar`/`closed_offline_to_grammar`, `research/one_tape`, `research/depth`)、実験スクリプトと実行 (`submission/experiments`)、論文の LaTeX 骨格・定理文の組版・図表生成・匿名化スクリプト、理論・セッション・定理名の見直し。英語本文は著者が書く。
- 既存開発 (`4d698cd` の `Co-Authored-By: Claude Sonnet 5.6` など) の記載は著者が補う。
- 著者が全成果を批判的にレビューし、再ビルドして検証したこと。見落としがあれば正直に書く。
- 書誌は AI が候補を収集したが、著者が一次資料で確認したこと (LIPIcs の GenAI 方針に適合させるため、確認を実際に行うこと)。
- 追加の開示は ITP の要求 (「complete picture of usage, its role, development, its costs」) に従い、費用・期間・回数も書ける範囲で書く。

---

## 3. 定理と Isabelle 名・ファイルの対応表 (下書き)

**新規 (** 付き) は結果待ちで名前が変わる可能性がある。最終値は `submission/paper/generated/manifest.json` を正とする。

| 主張 | 論文での役割 | Isabelle 名 | 理論ファイル |
|---|---|---|---|
| C1 | コンパイラ定理 | `grammar_resources`, `grammar_space`, `grammar_time`, `compile_correct` | `theories/rtg/complexity/Grammar_Resources.thy`, `theories/rtg/compiler/Grammar_Compilation.thy` |
| C1 | インタプリタ | `evaluate_sound`, `evaluate_complete`, `execute_correct`, `execute_total`, `optimized_execute_correct`, `interpreter_compiler_agreement` | `theories/rtg/interpreter/*.thy`, `theories/rtg/RTG.thy` |
| C1 | 出力上界・二次深さ | `grammar_output_bound`, `quadratic_depth` | `theories/rtg/complexity/Grammar_Resources.thy` |
| C1 | 例 | `squaring_output`, `squaring_depth`, `squaring_minimal` | `theories/rtg/examples/Squaring.thy` |
| C2 | 文法→スタック | `grammar_to_stack_embed`, `grammar_to_stack` | `research/stacks/Grammar_Stack_Equivalence.thy` |
| C2 | スタック→文法 | `stack_to_grammar` | `research/stacks/Grammar_Stack_Equivalence.thy` |
| C2 | 単一ルール正規形 | `single_rule_normal_form` | `research/stacks/Grammar_Stack_Equivalence.thy` |
| C2 | 時計付き表 | `bounded_table_compiler`, `clock_depth`, `stack_program_to_grammar` | `research/stacks/Stack_Compiler.thy`, `Lanes.thy` |
| C3 | 両方向 (別々の定理; 逆方向は有限型仮定付き、定数は往復しない) | `offline_unique`, `copy_phase_run`, `simulate_budget`, `stack_to_offline`, `grammar_to_offline`, `offline_tape_run`, `offline_to_grammar`, `closed_offline_to_grammar` | `research/offline/Offline_Machine.thy`, `Stack_To_Offline.thy`, `Grammar_To_Offline.thy`, `Offline_To_Grammar.thy` |
| C4 | 厳密な深さ階層 | `depth_hierarchy`, `subset_minimal`, `subset_depth`, `subset_certified`, `subset_function` | `research/arithmetic/Depth_Hierarchy.thy` |
| C5 | mirror の下界 | `mirror_certified`, `mirror_function`, `mirror_depth`, `mirror_quadratic`, `mirror_compiled`, `one_tape_loss` (証明済み) | `research/one_tape/One_Tape.thy` |
| C6 | 認証の実行判定 | `certification_by_execution` | `research/arithmetic/Certification_By_Execution.thy` |
| C6 | 非停止の符号化 | `nonhalting_to_certification`, `trap_depth` | `research/reductions/Counter_Program_Codes.thy`, `research/reductions/Gate_Grammars.thy` |
| C6 | さらなる符号化 | `paired_second`, `paired_reductions`, `counter_second`, `counter_third` | `research/reductions/Counter_Program_Codes.thy`, `Index_Set_Reductions.thy` |
| C7 | CommonMark 文法・認証 | `markdown_well_formed`, `markdown_multiplier`, `markdown_certified`, `markdown_derives` | `theories/commonmark/grammar/Markdown.thy`, `certification/Markdown_Certification.thy` |
| C7 | 3 視点の一致 | `commonmark_agreement`, `commonmark_convert`, `commonmark_unique`, `commonmark_machine`, `cm_total`, `commonmark_three_way` | `theories/commonmark/Agreement.thy` |
| C7 | 深さの窓 (**) | `markdown_nesting_upper`, `markdown_depth_lower`, `commonmark_depth_window` (証明済み) | `research/depth/Markdown_Depth.thy`, `Markdown_Depth_Bounds.thy` |
| C7 | 資源の系 (**) | `commonmark_stack_time`, `commonmark_one_tape_time` (証明済み) | `research/depth/Markdown_Depth.thy` |
| C7 | 深さ ≥ 2 | `rendering_depth_spec` | `theories/commonmark/complexity/lower/Lower_Bounds.thy` |
| C7 | 1 テープ下界 | `commonmark_lbt_lower`, `rendering_time_bounds_spec`, `commonmark_quadratic` | `Lower_Bounds.thy`, `research/emphasis/Emphasis_CommonMark_Bound.thy` |
| C7 | 一致する上下界 | `output_length_tight`, `single_pass_lower`, `single_pass_upper`, `one_tape_time_window` (証明済み) | `research/bounds/*.thy` |
| C7 | 正則逆像 | `no_input_dfa`, `inverse_separation`, `length_nonsemilinear_spec` | `theories/commonmark/complexity/lower/language/*.thy` |
| C7 | 導出検査 | `check_derivation_iff`, `commonmark_valid_run` | `theories/commonmark/Derivation_Checker.thy`, `Observation.thy` |
| C1 | 交差列 | `passes_splice`, `crossing_lower_bound`, `tape_invariant`, `computesL_unique` | `theories/lbt/*.thy` |

---

## 4. 図表とデータの出所

- **図 1** `submission/paper/figures/models.tex` (TikZ): モデル対応。著者がラベル・配置を調整してよい。色は使わず白黒。
- **表 1** `tables/models.tex`: モデルごとの資源と定理 (手書きの表; 数値を含まない)。定理名は上表で確認。
- **表 2** (実験) は `submission/experiments/*/results.json`, `steps.csv`, `timing.json`, `metrics.json` から生成する。手で数字を写さない。生成スクリプトは `submission/paper/gen_tables.py`、出力は `submission/paper/tables/{conformance,conformance_verdicts,scaling_synthetic,scaling_commonmark,timing,size}.tex`。`report.md` の数字と食い違う場合は結果ファイルを正とする。`metrics.py` は証明スライス完了後に再実行して `metrics.json` と `tables/size.tex` を更新する。
- **表 (定理対応)** `tables/inventory.tex` は `inventory.tsv` から `python3 submission/paper/gen_inventory.py` で生成 (主張・Isabelle 名・理論ファイル)。頁に余裕がなければ本文に入れず、補足資料の対応表として使う。`main.tex` にはまだ `\input` していない (著者が採否を決める)。列幅の調整 (`p{...}`、`\raggedright`) が必要なら著者が行う。

---

## 5. 書誌について (重要)

- `submission/paper/refs.bib` は `submission/bib/*.bib` の統合 (110 件)。投稿で引用するのは 30〜45 件程度に絞る。
- 各項目はサーベイのエージェントが DOI/Crossref/DBLP/AFP/出版社ページで照合したが、**未確認の項目もある** (サーベイの「未確認」列を参照)。LIPIcs の GenAI 方針は「引用文献の生成」を許容しないため、**著者が全項目を一次資料で確認し、必要なら修正・削除する**。
- 2026-12-25 に `python3 submission/paper/check_bib.py` で outline が言及する 62 項目を照合: DOI 付き 47 項目はすべて Crossref または DataCite (LIPIcs/arXiv/JUCS) でタイトル・年が一致した。DOI なし 15 項目 (`Niggl2001`, `Balbach2023`, `DalvitThiemann2022`, `SalamonWehar2026Reduction`, `SalamonWehar2026Enlargement`, `HarfiShafei2026`, `SenellartGnatenko2026`, `Barish2026`, `RamananandroEtAl2019`, `Butcher2026`, `Tani2026LeanCommonMark`, `CrosbyWallach2003`, `CmarkChangelog`, `CmarkPR357`, `CmarkGFMAdvisory2023a`) は URL・AFP・出版社・一次ページで著者が確認する。結果は `build/bibcheck.json` (ビルド成果物)。
- 一次確認を推奨する項目:
  - `CovinoPani2002` (JUCS 8(1):75-84; PDF で Definition 21, Lemma 23, Lemma 24, Theorem 25 を確認済み — 2026-12-25 に PDF を取得して確認。DOI `10.3217/jucs-008-01-0075` は DataCite でタイトル一致)。
  - `CovinoPaniCaporaso2000` (CIAC 2000, LNCS 1767:239-252; Theorem 1 は検索スニペットのみ — 原典本文で確認)。
  - `Niggl2001` (habilitation; PDF の定理番号)。
  - `SalamonWehar2026*`, `GloverHoffmann2026`, `Barish2026`, `HarfiShafei2026`, `SenellartGnatenko2026` (2026 年の新しい文献・未査読の可能性。原典で確認)。
  - cmark-gfm の勧告・CVE 番号、cmark の PR 番号、issue 番号。
- bib のスタイルは `plainurl` (LIPIcs 必須)。`bibtex` は `submission/paper/build.sh` 内で実行 (引用が 0 件の骨格では自動で省略)。
- **自己引用の匿名性**: `Tani2026LeanCommonMark` は同一著者の Lean 移植。double-blind のため本文で言及しないか第三人称にする。`paper/` の既存長編論文を参照する場合も第三人称。

---

## 6. 投稿前チェックリスト

- [ ] 頁数: 本文 + AI 開示 + 図表 = 参考文献を除き 16 頁以内 (LIPIcs)。付録なし。
- [ ] 匿名性: 本文に著者名・所属・謝辞・自己言及 (「我々の以前の…」を第三人称に)・リポジトリ URL がない。図表・LaTeX コメント・PDF メタデータにも注意。`main.tex` は `anonymous` オプションを使用。
- [ ] 自己引用: `Tani2026LeanCommonMark` は同一著者の Lean 移植。匿名性のため本文では第三者表現にするか、省く。`paper/` の既存成果を引く場合は第三人称で。
- [ ] 補足資料: `submission/supplement/make_supplement.sh` を実行し、匿名性スキャンが通ること、展開したアーカイブで `isabelle build -o parallel_proofs=0 -d . -d research RTG_Offline RTG_One_Tape CommonMark_Bounds` が通ること。
- [ ] 定理名と数字: `generated/manifest.json`、`tables/*.tex` の数値はすべて結果ファイル・Isabelle 出力と一致。`outline.md` の【結果待ち】をすべて更新。
- [ ] AI 開示: `ai-use.md` の内容を英文で本文に記載。頁数に含まれる。LIPIcs の GenAI 方針 (書誌の生成不可) との整合。
- [ ] 禁止主張: 節 2 の各「禁止」を確認。
- [ ] 実験の再現: `submission/experiments/conformance/run.py`, `scaling/*.py` を結果ファイルのシードで再実行。時間計測は静かな環境で。
- [ ] ビルド: `submission/paper/build.sh --statements` が成功し、`build/paper-submission/main.pdf` が生成される。
- [ ] `git status` にビルド成果物 (`build/` は無視) 以外の不要物がない。エージェントのスクラッチファイル (`Scratch.thy` 等) を削除。

---

## 7. 2026-12-25 時点の結果一覧

| 項目 | 現状 | 更新先 |
|---|---|---|
| C3 オフライン変換器の往復 | **両方向完了** (`stack_to_offline`, `grammar_to_offline`, `offline_tape_run`, `offline_to_grammar`, `closed_offline_to_grammar`; 有限型仮定と定数の注意付き)。単一の HOL iff ではない | 節 2.4.2, 節 2.8 |
| C5 mirror 文法・下界定数 | **完了** (ビルド・監査確認済み) | 節 2.4.4 |
| CommonMark 深さ D と等式/上界 | **完了**: `grammar_nesting markdown ≤ 4`、`2 ≤ grammar_nesting markdown`、`commonmark_depth_window`、`commonmark_stack_time`、`commonmark_one_tape_time` (ビルド・監査確認済み) | 節 2.5.3, 節 2.8 |
| 差分テストの結果・クラスタ | **完了** (100k 件; 2 件の文法の誤りを含む) | 節 2.5.5, 節 2.6 |
| 操作回数・時間の結果 | **完了** (高負荷下の時間は静穏時に再計測) | 節 2.6 |
| 形式化規模の数値 | **完了** (`metrics.py` 再実行済み: 全 387 ファイル、53,000 行、3,442 定理; research 層 54 ファイル、10,085 行、887 定理) | 節 2.6 |
