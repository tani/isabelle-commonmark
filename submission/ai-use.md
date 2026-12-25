# AI 利用の記録と開示草案 (ITP 2027 用)

ITP 2027 の規定では、実質的な AI 利用を本文 (頁数に算入) で開示し、形式化開発への利用は方法論として具体的に記述することが求められる。本ファイルは著者が英文の開示を書くための事実記録。**未記入・未確認の項目は著者が埋めること。**

## 既存の開発 (2026-12 以前)

- リポジトリの既存開発は本セッションの前に行われている。著者が当時の利用状況を記載する。
- `git log` 上で確認できる事実:
  - `4d698cd` (2026-12-23): commit message に `Co-Authored-By: Claude Sonnet 5.6` と Claude セッション URL が付く。
  - `4e33796`, `897b493` (2026-12-22) ほか: 著者名は TANIGUCHI Masaya。AI 利用の有無は commit からは不明。著者が記入。
- 本セッションの記録は、これら既存成果の AI 利用について追加の主張をしない。

## 本セッション (2026-12-25、ブランチ `paper/conference-2027`)

実行環境: omp (エージェント型コーディングハーネス)。サブエージェントは延べ 12 本・16 エージェント実行 (証明・調査・実験の 7 本 + 再開 4 回、命名見直しの 5 本)。使用モデルは、セッション記録に残るツール呼び出しごとのモデル識別子から集計した (時刻は 2026-12-25 JST)。

| 実行者 | 時間帯 | モデル |
|---|---|---|
| メインセッション (計画・サブエージェント起動) | 00:57–01:11 | `claude-opus-5-6` |
| メインセッション (統合、論文骨格、書誌、補足資料) | 01:29–04:13 | `deepseek-v4.1-flash-1214` |
| メインセッション (命名見直しと本記録の訂正) | 15:17 以降 | `claude-opus-5-6` |
| 調査・証明・実験の 7 本 (初回実行) | 01:11 開始 | 開始時は `claude-sonnet-5-6`、01:13–01:14 に全件 `deepseek-v4.1-flash-1214` へ切り替わり、以後の作業の大半は後者 |
| CommonMark 深さの再開 (1 回)、オフライン証明の再開 1 回目 | 02:48 まで | `deepseek-v4.1-flash-1214` |
| オフライン証明の再開 2・3 回目 (`grammar_to_offline`, `offline_to_grammar`) | 03:15–04:03 | `claude-sonnet-5-6` |
| 命名見直しの 5 本 | 15:18–15:21 | `claude-sonnet-5-6` |

| 作業 | 実行者 | 成果物 |
|---|---|---|
| サーベイ (計算量理論の位置づけ) | AI サブエージェント 1 本 | `submission/survey/complexity.md`, `submission/bib/complexity.bib` |
| サーベイ (機械モデル・検証済みパーサ・会場規定) | AI サブエージェント 1 本 | `submission/survey/formalization.md`, `submission/survey/venues.md`, `submission/bib/formalization.bib` |
| 証明 (オフライン変換器との往復) | AI サブエージェント 1 本 (再開 3 回) | `research/offline/` (両方向; 逆方向は有限型仮定付き) |
| 証明 (1 テープ化の指数損失) | AI サブエージェント 1 本 | `research/one_tape/One_Tape.thy` (完了) |
| 証明 (CommonMark の深さ上界) | AI サブエージェント 1 本 (再開 1 回) | `research/depth/` (完了) |
| 実験 (仕様例・差分テスト) | AI サブエージェント 1 本 | `submission/experiments/conformance/` (完了) |
| 実験 (操作回数・性能・証明規模) | AI サブエージェント 1 本 | `submission/experiments/scaling/` (完了) |
| 論文の骨格、定理文の LaTeX 抽出、図、表、書誌統合、ビルド、補足資料の匿名化 | AI (メインセッション) | `submission/paper/`, `submission/supplement/`, `submission/outline.md`, 本ファイル |
| 理論・セッション・定理・ファイル名の見直し | 改名案: AI サブエージェント 5 本 (層ごと)。採否の決定、一括適用、文書・スクリプトの追随、再ビルド: AI (メインセッション) | コミット `372d0e9` (理論 260、セッション 15、定理 64 件の改名。定理の主張は変更なし) |
| 証明 (出力長と一度読み記憶量の上下界) | AI (メインセッション、`claude-opus-5-6`)。論点は利用者が提示した査読想定コメントに基づく | `research/bounds/` (完了) |

- 英語の本文は著者が書く (ITP 2027 は実質的な AI 生成文を認めていない)。AI は日本語の執筆指示書と、Isabelle が出力した定理文の組版 (LIPIcs 向け LaTeX)、図の組版、実験結果から生成した表を提供した。`main.tex` の `\authortodo{...}` は著者が英語本文に置き換える。
- 書誌: AI が候補を収集し、DOI/Crossref/DBLP/AFP/出版社ページでの照合を試みた (63 項目中 DOI 付き 48 項目を Crossref/DataCite で機械照合; 追加の Minsky 1961 も Crossref で確認)。**LIPIcs の GenAI 方針は引用文献の生成を認めていないため、著者が全項目を一次資料で確認し、最終的な書誌の責任を負うこと。** 未確認項目はサーベイに「未確認」と記載。
- 実験: 参照実装 (cmark 0.31.2, commonmark.js 0.31.2) との 100000 文書差分テスト、操作回数の実測、CPU 時間の測定を AI サブエージェントが実装・実行した。**この差分テストで、定義した CommonMark 文法と両参照実装・仕様のずれを 2 クラスタ検出した** (各 1 文書; tight list と参照定義のみの item)。**AI は文法を修正していない**。著者が結果を検証し、論文で明記すること。
- 証明: 新規証明は AI サブエージェントが作成した。`research/one_tape/One_Tape.thy` (1815 行) は完了 (`mirror_certified`, `mirror_function`, `mirror_depth`, `mirror_quadratic`, `mirror_compiled`, `one_tape_loss`; ビルド・監査確認済み)。`research/depth/` (Markdown_Depth_Bounds, Markdown_Depth) は完了 (`markdown_nesting_upper : grammar_nesting markdown ≤ 4`, `markdown_depth_lower : 2 ≤ grammar_nesting markdown`, `commonmark_depth_window`, `commonmark_stack_time`, `commonmark_one_tape_time`; ビルド・監査確認済み)。`research/offline/` (Offline_Machine, Stack_To_Offline, Grammar_To_Offline, Offline_To_Grammar) は**両方向完了** (順方向 `stack_to_offline`, `grammar_to_offline`; 逆方向 `offline_tape_run`, `offline_to_grammar`, `closed_offline_to_grammar`; 逆方向は有限型仮定付きで、単一の HOL iff ではなく定数も往復しない)。最終的な定理名と成否は `submission/README.md` と `submission/outline.md` の最終状態を参照。著者が全証明を再ビルドし、監査 (oracle なし、ローカル仮定なし) を確認すること。
- 費用: サブエージェントごとの概算 API 費用は `proc://` の記録参照 (ProofOffline 合計約 $3.6 (再開 3 回を含む; 概算), ProofOneTape $1.32, ProofMarkdownDepth 初回 $1.26 + 再開分 $0.54, ExpConformance 約 $0.45, ExpScaling 約 $0.91。調査 2 本は記録から取得できず)。著者が最終値を実行記録から記入。
- 人間による確認 (必須): 定理文の意味と論文の主張、書誌、実験結果、AI が書いたコードと証明の再ビルド。本セッションの後、著者が全差分をレビューする前提。
- セッション記録: 2026-12-25、ブランチ `paper/conference-2027`。最初に AI サブエージェント 7 本を並列起動し、CommonMark 深さ上界を 1 回、オフライン証明を 3 回再開した (計 11 エージェント実行)。その後、命名見直しで 5 本を並列起動した (総計 16 エージェント実行)。命名見直し分の費用は未集計。

## 英文開示の下書き (著者が翻訳・加筆すること)

(ここには英文を置かない。著者が上記の事実を ITP 2027 の規定に沿って 1 段落程度にまとめ、本文の方法論または独立節として記載し、頁数に算入する。)
