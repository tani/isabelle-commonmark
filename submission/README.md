# 国際学会投稿: 計画と状態

作業ブランチは `paper/conference-2027`。既存の長編論文 (`paper/`, Typst) とは別に、会議用の短い論文をこのディレクトリで準備する。

## 論文の主張

仮題: *Repetition Depth Is the Time Exponent: Certified Ranked Grammars for Linear-Space Transductions*

順位付き変換文法 (RTG) の「反復の入れ子の深さ h」は、線形空間の決定性変換器の時間指数と段階ごとに一致する。この対応、階層の厳密性、1 テープ化の損失、CommonMark 0.31.2 全体への適用を Isabelle/HOL で検証する。

| ID | 主張 | 根拠 | 状態 |
|---|---|---|---|
| C1 | 認証済み文法は、検証済みインタプリタと線形空間 1 テープ変換器に翻訳できる | `grammar_resources`, `execute_correct`, `interpreter_compiler_agreement` | 既存 |
| C2 | 深さ h の認証済み文法 = 同じ空間係数 K、O((n+1)^h) 操作の多スタック機械 (h ≥ 0) | `grammar_to_stack`, `stack_to_grammar`, `single_rule_normal_form` | 既存 |
| C3 | h ≥ 1 では、読み取り専用入力テープと書き込み専用出力をもつ通常の多テープ変換器 (O(n) 空間, O(n^h) 時間) とも一致する | `research/offline` | **両方向の定理を証明**: 順方向 (`stack_to_offline`, `grammar_to_offline`) と逆方向 (`offline_tape_run`, `offline_to_grammar`, `closed_offline_to_grammar`)。逆方向は状態・入力・作業・出力型が有限で `1 ≤ h ≤ card (UNIV :: 'k::finite set)` が必要、乗数は順方向 `multiplier G`、逆方向 `max 3 (S+1)`。**単一の HOL iff ではなく、定数も往復しない** (論文では 2 定理と注意を明記) |
| C4 | 深さの階層は厳密。2 レーン、2 文字、K = 3 で足りる | `depth_hierarchy`, `subset_minimal` | 既存 |
| C5 | 1 テープ化で失う指数 1 は、深さ 1 では避けられない | `research/onetape` | **証明完了**: `mirror_certified`, `mirror_function`, `mirror_depth`, `mirror_quadratic`, `mirror_compiled`, `one_tape_loss` (ビルド・監査確認済み) |
| C6 | 深さ 1 の trap 文法の認証が 4 カウンタ機械の非停止と同値。証明義務として残すしかない | `nonhalting_to_certification`, `trap_depth` | 既存。ただし trap 文法は無限型 (`nat` を含む) で、決定不能性は Minsky 1961 と符号化の構文性による非形式的な系 (形式化は同値まで) |
| C7 | CommonMark 0.31.2 全体が認証済み文法になり、深さは 2 以上 4 以下。出力が線形でも 1 テープでは二次時間が必要 | `markdown_certified`, `rendering_depth_spec`, `commonmark_quadratic`, `research/commonmark` | **上界証明完了** (`markdown_nesting_upper ≤ 4`, `markdown_depth_lower ≥ 2`, `commonmark_depth_window`, `commonmark_stack_time`, `commonmark_one_tape_time`; 正確な深さは 2..4 で未解決)。**差分テストで文法のずれ 2 件 (未修正)** |
| C8 | 仕様例 652 件、参照実装との差分テスト、操作回数の実測、実行性能、証明規模 | `submission/experiments` | 実験完了。**100k 件差分テストで本文法の誤り 2 クラスタ (各 1 件) を検出**。時間は静穏時に再計測 |

主張しないこと: 英語の CommonMark 仕様への適合の証明、JVM/JavaScript 実装の計算量、出力が有界な関数 (言語) に対する階層の厳密性。

重要な既知の事実 (2026-12-25): 100000 文書の差分テストで、CommonMark 文法 (`markdown`) と cmark 0.31.2 / commonmark.js 0.31.2 の両方が食い違う事例が 1032 件見つかった。内訳は仕様が曖昧 643、参照実装側 387、**本文法の誤り 2 (2 クラスタ)**。誤りの再現、仕様引用、原因箇所は `outline.md` の節 2.5.5 と `experiments/conformance/report.md` に記録。**文法は変更していない**。論文では既知のずれとして Limitations に明記する (隠さない)。

## 構成

| パス | 内容 |
|---|---|
| `survey/`, `bib/` | 調査ノート (日本語) と書誌候補 (要一次確認) |
| `../research/offline`, `../research/onetape`, `../research/commonmark` | 投稿のための新しい証明 |
| `experiments/` | 実験の再現スクリプトと結果。`reference.sh` が固定版の cmark と commonmark.js を用意する |
| `outline.md` | ITP 2027 の執筆指示書 (日本語; 著者が英語本文を書く) |
| `ai-use.md` | AI 利用の事実記録 (英文開示は著者が書く) |
| `paper/` | LIPIcs 原稿骨格、定理文の自動抽出、図・表、`build.sh` |
| `supplement/` | 匿名化した補足資料アーカイブの生成スクリプト |

## 規約

- 新しい証明は `quick_and_dirty=false`、`skip_proofs=false` で通し、`sorry`、公理、オラクルを使わない。セッション定義は `research/ROOT`。
- 数値は実験の結果ファイルから論文へ取り込む。手で転記しない。
- 書誌は一次情報 (DOI、出版社、DBLP) で確認したものだけを載せる。確認できない事項は「未確認」と書く。

## 引き継ぎ (著者が行う作業)

1. `outline.md` を読み、`submission/paper/main.tex` の `\authortodo{...}` を英語本文に置き換える (ITP 2027 は実質的な AI 生成文を認めていない; 英文は著者が書く)。
2. `submission/rebuild.sh` を実行し、定理文 (`generated/`)・表 (`tables/`)・PDF・3 セッション (`RTG_Offline`, `RTG_One_Tape`, `CommonMark_Depth`) のビルドをまとめて確認する。`RTG_Offline` は順方向 (`stack_to_offline`, `grammar_to_offline`) と逆方向 (`offline_tape_run`, `offline_to_grammar`, `closed_offline_to_grammar`) を証明済み。
3. C3 (オフライン多テープ変換器) は両方向を別々の定理として証明済み。逆方向は有限型アルファベットと `h ≤ card (UNIV :: 'k::finite set)` を仮定し、定数は往復しない (`multiplier G` と `max 3 (S+1)`)。単一の HOL iff ではないため、`main.tex` では 2 定理を並べ、Limitations に型・定数の注意を書く。`research/commonmark` の深さ上界 (≤ 4) と `research/onetape` は証明済み。
4. **差分テストの 2 件の文法の誤り** (節 2.5.5) を論文の Limitations に明記する。修正する場合は文法・認証・生成コード・テストの再検証が必要。
5. 書誌を一次資料で全件確認する (`submission/paper/check_bib.py` は補助)。`refs.bib` から引用するものだけに絞る。
6. 静穏な環境で `python3 submission/experiments/scaling/timing.py` を再実行し、`gen_tables.py` で表を更新する。
7. `sh submission/supplement/make_supplement.sh` で匿名化アーカイブを作り、展開して `isabelle build -o parallel_proofs=0 -d . -d research RTG_Offline RTG_One_Tape CommonMark_Depth` が通ることを確認する (現時点のアーカイブは証明未完のファイルを含む)。
8. `ai-use.md` を事実確認し、英文の AI 開示を本文に書く (16 頁に算入)。既存開発の AI 利用 (4d698cd など) も著者が記入。
9. 投稿前に `outline.md` のチェックリスト (節 6) を実行する。
