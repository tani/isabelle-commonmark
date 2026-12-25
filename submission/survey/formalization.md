# 機械モデル・検証済みパーサ・Markdown の形式的扱い

調査日: 2026-12-25。URL はすべて 2026-12-25 に取得。数値は一次資料で確認したものだけで、確認していない事項は「未確認」と書く。

## 判定

### A. 機械モデルと計算量

- 機械モデルの形式化は多いが、時間・空間上界を明示的な係数・次数つきで証明し、モデル間のシミュレーション費用まで追跡しているものは少数。該当するのは Forster–Kunze–Wuttke (CPP 2020)、Forster–Kunze–Smolka–Wuttke (ITP 2021)、Gäher–Kunze (ITP 2021、λ計算 L 経由)、Dalvit–Thiemann (AFP 2022)、Balbach (AFP 2023、多テープ多項式時間の忘却 2 テープ化)、Salamon–Wehar (AFP 2026)、Glover–Hoffmann (LICS 2026)、Barish の Lean 4 リポジトリ (2026、単一テープ TM 上で SAT 等の NP 完全性と機械ステップ数の多項式上界) 程度。
- 「文法の反復ネスト深さ h が決定性線形空間変換器の時間指数に一致する」という厳密な階層定理を機械検証した研究は、本調査の範囲では本プロジェクト以外に見つからない。特に h = 2 でタイトな下界（`quadratic_depth`、`rendering_depth_spec`）、単一テープでの Ω(n^{3/2})（`single_tape_time_bound`、`transducer_time_bounds`）、1 テープ化での指数 1 の損失（`research/one_tape` は現時点で補題のみ）を同じ基盤で示すものはない。
- 本プロジェクトの上界は多テープ機械のシミュレーションではなく、単一テープのローカル変換器を直接構成する。作業テープは常に K(n+1) セル、出力は書き込み専用の別ストリーム、時間は生入力からのローカル遷移数で、m ≤ (2 + w)(2K + 3)^{h+1}(n+1)^{h+1}（`grammar_resources`、`Grammar_Time_Profile.thy` の `grammar_degree = Suc (grammar_nesting)`）。
- 関連研究の多くは多テープ機械を出発点にし、単一テープ化では O(f(n)^2 + n) または多項式時間＋定数倍空間を証明する。本プロジェクトは指数 h を文法のネスト深さから直接読み、下界は特定の機械・コンパイラに依存しない（`computesL = commonmark` のみを仮定する `commonmark_lbt_lower`）。
- 2026-12-25 時点で `research/offline/Grammar_To_Offline.thy` は 2 行（`RTG_Tapes.Grammar_To_Tape` と `RTG_Stacks.Grammar_Stack_Equivalence` を import するだけ）で定理がない。`research/one_tape/One_Tape.thy` は補題のみ。C3・C5 の完成形はこの調査では確認できなかった。

### B. 検証済みパーサ・文書変換

- 検証済みパーサの主流は文法レベル（LL(1)、LR(1)、Earley、CYK、PEG、VPG）で、証明の中身は健全性・完全性・停止性。実行時間上界を形式化しているものは少ない。時間を明示的に扱うのは Ridge 2011（メモ化で多項式時間）、Firsov–Uustalu 2014（非曖昧文法で O(n^3)、曖昧文法では指数）、Lasser et al. 2019（抽出コードが線形時間、要旨）、Jia–Kumar–Tan 2023（構文森を線形時間）、Edelmann–Hamza–Kunčak 2020（線形時間アルゴリズム、Coq には実行時間の節を入れていないと本文にある）。
- バイナリ形式の検証済みパーサ（EverParse、EverParse3D、Narcissus）はメモリ安全性・パース結果の正しさを証明するが、最悪時間・空間の上界は示さない。
- 本リポジトリの著者による Lean 移植を除き、CommonMark 0.31.2 を証明支援系で完全に形式化した独立の例は、検索した範囲では見つからない。最も近いのは Paul Butcher の `lean-markdown`（Lean 4、CommonMark 0.31.2 と GFM、全域性・HTML 安全性・整形式性を証明、仕様適合性は公式テストで確認し「形式的には未検証」と明記）。同一著者 `tani` による `tani/lean-commonmark`（Lean 4.19.0、2026-12-20 作成）は Lean への移植で、変換文法の同値性と公式例 652/652 一致を README で主張するが、独立した第三者の形式化ではない。
- HTML5 パーサ仕様については Minamide–Mori (FM 2012) の到達可能性解析があるが、証明支援系での検証済みパーサではない。AFP の Core DOM は DOM モデルの形式化でパーサではない。
- Markdown 系では Rocq による `djot.v`（djot、CommonMark ではない）がある。CommonMark の独立した完全形式化は本リポジトリ以外に見当たらない。

### C. 超線形 Markdown 描画の実務的関連

- cmark は `test/pathological_tests.py` に 20 件超の病的入力（強調、リンク、括弧、引用、深いリスト、バッククォート、未閉鎖 HTML、参照のハッシュ衝突など）を持ち、各テストを 5 秒でタイムアウトさせる。参照のハッシュ衝突テストは 16 バケットの参照表に 25,000 個の衝突キーを作る。
- cmark 0.30.0 で、参照リンク展開による追加出力を入力サイズまたは 100KB の大きい方に制限する実装上の上限が入った（`max_ref_size = max(parser->total_size, 100000)`、超過時は展開を止めて NULL を返す）。CommonMark 0.31.2 の仕様文書にはこの上限の記述が見当たらない。本プロジェクトの `quadratic_worst` は、長さ N ≥ 26 の入力で N²/100 文字以上の出力を要求するので、この上限は仕様にない制限であり、cmark は DoS 防止と引き換えに厳密な仕様適合を犠牲にしている。
- cmark-gfm には 2023 年に二次時間の脆弱性が複数報告され、GHSA と CVE が 6 件確認できる（下表）。修正は 0.29.0.gfm.7、.10、.11、.12 に分かれる。
- 他の実装でも同種の問題が繰り返し見つかっている。markdown-it（2026 年の GHSA 2 件と ReDoS の CVE-2026-2327）、pulldown-cmark（RUSTSEC-2026-0433）、marked（2019 年の二次時間 issue と 2026 年の修正 PR）、commonmark.js（病的入力の issue 群）、PHP league/commonmark（2026 年の GHSA と参照展開のメモリ上限）、Dart markdown（参照定義のコピー上限）。
- アルゴリズム複雑性攻撃の一般的枠組みは Crosby–Wallach (USENIX Security 2003)。cmark の参照ハッシュ衝突テストと `Fix #220`（参照表をソート済み配列＋二分探索に変更）はその直接の事例。本プロジェクトの下界は、仕様レベルで二次出力が不可避であること、線形出力でも単一テープでは Ω(n^{3/2}) 時間が必要であること、一回走査のストリームは Ω(n) ビットを要することを示す。

---

## A. 機械モデルと計算量

### A.1 計算モデルの形式化

| 研究 | モデル | 時間・空間についての証明 | 明示的なシミュレーション費用 | 規模 | 出典 |
|---|---|---|---|---|---|
| Xu, Zhang & Urban, ITP 2013 | Isabelle/HOL、単一テープ TM（Boolos et al. 方式、左右 2 リスト、空白/非空白セル）、アバカス、再帰関数 | 万能 TM、停止問題の決定不能性。時間・空間上界はなし | アバカス・再帰関数・TM 間の翻訳はあるが費用は追跡しない | 未確認（要旨に記載なし） | [Springer](https://doi.org/10.1007/978-3-642-39634-2_13) |
| Xu, Zhang, Urban, Joosten & Regensburger, AFP 2019 | 上記の AFP 版。TuringDecidable、TuringReducible、TuringComputable、一般停止問題などを追加 | 決定不能性のみ。資源上界なし | なし | 未確認 | [AFP](https://www.isa-afp.org/entries/Universal_Turing_Machine.html) |
| Asperti & Ricciotti, TCS 2015 | Matita、単一・多テープ TM、万能 TM、多→単テープ変換 | 受理言語の一致と万能性。Forster et al. 2020 は「時間・空間複雑性を解析していない」と明記 | なし（時間・空間は追跡しない） | 未確認 | [DOI](https://doi.org/10.1016/j.tcs.2015.07.013) |
| Forster, Kunze & Wuttke, CPP 2020 | Coq、多テープ TM と 4 層の抽象化（L0–L3、レジスタ付き命令型言語） | 正しさと時間・空間を構成的に検証。多→単テープと万能 TM は多項式時間・定数倍空間 | 多→単テープ：多項式時間・定数倍空間。万能 TM：同様 | 19,100 行の Coq（ライブラリ 4,800 行、L0+L1 1,158、L2 2,694、L3 3,005、加算・乗算 496、多→単 2,717、万能 TM 1,844、Ltac 約 200、コンパイル約 5 分） | [DOI](https://doi.org/10.1145/3372885.3373816) / [PDF](https://www.ps.uni-saarland.de/Publications/documents/ForsterEtAl_2019_VerifiedTMs.pdf) |
| Kunze, Smolka & Forster, APLAS 2018（課題の「POPL 2020」に該当する論文は見つからない） | Coq、call-by-value λ計算の抽象機械の小ステップ検証 | 正しさの検証。時間・空間上界なし | なし | 未確認 | [DOI](https://doi.org/10.1007/978-3-030-02768-1_15) |
| Forster, Kunze & Roth, POPL 2020（PACMPL 4） | Coq、弱 call-by-value λ計算 L と TM | L と TM が時間・空間とも「reasonable」：多項式時間オーバーヘッド、定数倍空間オーバーヘッド（Bool 値関数、サーベイ 2026 の記述） | 多項式時間・定数倍空間 | 未確認 | [DOI](https://doi.org/10.1145/3371095) |
| Gäher & Kunze, ITP 2021 | Coq、弱 call-by-value λ計算 L を計算モデルにし TM を中間モデルに使う | Cook–Levin 定理（SAT の NP 完全性）を時間計算量つきで機械検証。多項式時間還元を L で実装・解析 | L と TM の多項式時間同値を使う。明示的な次数・係数は要旨に記載なし | 18 ページ | [DOI](https://doi.org/10.4230/LIPIcs.ITP.2021.20) |
| Forster, Kunze, Smolka & Wuttke, ITP 2021 | Coq、L と TM の時間不変性定理 | L の β 回数と TM ステップが多項式時間で相互シミュレート可能 | 多項式時間オーバーヘッド（明文） | 20 ページ | [DOI](https://doi.org/10.4230/LIPIcs.ITP.2021.19) |
| Balbach, AFP 2023 | Isabelle/HOL、決定性多テープ TM、P、NP、多項式時間多対一還元 | Cook–Levin 定理。多項式時間計算を 2 テープ忘却 TM で実行できることを示し、SAT への CNF 変換を検証 | 多項式時間（忘却 2 テープ化）。閉じた係数は要旨に記載なし | AFP エントリ（行数未確認） | [AFP](https://isa-afp.org/entries/Cook_Levin.html) |
| Dalvit & Thiemann, AFP 2022 | Isabelle/HOL、決定性・非決定性の単一・多テープ TM | 受理言語の一致。多テープ時間 O(f(n)) のとき単一テープ最悪時間 O(f(n)^2 + n) | 明示的な O(f(n)^2 + n)。空間上界は要旨に記載なし | AFP エントリ（行数未確認） | [AFP](https://isa-afp.org/entries/Multitape_To_Singletape_TM.html) |
| Carneiro, ITP 2019 | Lean 3 / mathlib、部分再帰関数 | 万能部分再帰関数、Rice の定理、停止問題の決定不能性。時間・空間上界なし | なし | 17 ページ | [DOI](https://doi.org/10.4230/LIPIcs.ITP.2019.12) |
| Salamon & Wehar, AFP 2026a | Isabelle/HOL、非決定性多テープ TM（テープ数をデータとして持つ、左端マーカーの移動） | 受理言語の保存。テープ数可変 | 左端マーカー移動は言語を保存 | AFP エントリ | [AFP](https://isa-afp.org/entries/Multitape_TM_Substrate.html) |
| Salamon & Wehar, AFP 2026b | 上記基盤、多テープのアルファベット縮小 | 4 記号アルファベット {BLANK4, LE4, BIT0, BIT1} への縮小。受理言語・テープ数・決定性を保存 | 時間 (6k+1)bT(\|w\|)、b = ceil(log2 \|Γ\|)、k はテープ数。加法的項なしの単一定数倍 | AFP エントリ | [AFP](https://isa-afp.org/entries/Multitape_Alphabet_Reduction.html) |
| Salamon & Wehar, AFP 2026c | 上記基盤、アルファベット拡大による線形加速定理 | 決定性・非決定性の線形加速定理 | T(n) → 2⌈n/c⌉ + 8⌈T(n)/c⌉ + 4。線形上界 T(n) ≤ d0 n と ε = 1/q に対し (1+ε)\|w\| + K、K = 28 + 8d0 | AFP エントリ | [AFP](https://isa-afp.org/entries/Multitape_Alphabet_Enlargement.html) |
| Barish, 2026（Lean 4 リポジトリ、未査読） | Lean 4 core、単一テープ決定性 TM（両方向無限、アルファベット {blank,0,1,separator}） | SAT、3-SAT、exactly-3-SAT、(≤1,≤2)-SAT、binary-index SAT、planar 3-SAT、Lichtenstein planar 3-SAT の NP 完全性、NP = 非決定性多項式時間。すべての実行時間を機械ステップ数で証明 | 還元を機械として実装し、実行ステップ数の多項式上界を証明。明示的な次数・係数は README に記載なし | Complexity ライブラリ 74 モジュール約 17,000 行、変種約 23,900 行。`sorry` なし、公理は `propext`、`Classical.choice`、`Quot.sound` のみ | [GitHub](https://github.com/RBarish-UTokyo/NPCompleteness-Lean4) |

注記:

- 課題にあった「Kunze, Smolka & Forster (POPL 2020)」は著者名の組み合わせが一致する POPL 2020 論文が見つからない。Kunze–Smolka–Forster は APLAS 2018、POPL 2020 は Forster–Kunze–Roth である。両方を表に載せた。
- Salamon–Wehar の AFP 3 エントリは 2026-07-14 公開。AFP ページに「The Claude family of AI models, via Claude Code, was used for proof engineering」および「Generative AI was used for proof engineering and to write descriptions of the results, together with human design, steering, and review」と明記されている。
- Barish の Lean 4 リポジトリは 2026-10-02 作成、2026-11-30 更新（GitHub API）。README は「This development was written by AI, under human direction」と明記し、GPT-6 Astra と Claude Opus 5.5 の役割を列挙している。Palomar registry の comparator と独立チェッカで検証したと主張するが、査読論文は未確認。
- Lean では Mathlib の computability（部分再帰関数、`Mathlib/Computability/TuringMachine`）が知られるが、時間・空間上界の定理は確認していない。検索で見つかった「A Verified Constructive Reduction of the Cook-Levin Theorem in Lean 4」とされる文書は arXiv 2610.00152 の ID では別の物理学論文が返り、一次確認できなかったため載せない（Barish のリポジトリは上の表の別項目）。

### A.2 暗黙的計算量と型による多項式時間

| 研究 | モデル | 何を証明するか | 明示的な係数・次数 | 出典 |
|---|---|---|---|---|
| Heraud & Nowak, ITP 2011 | Coq、ビット列上の Cobham クラス C と Bellantoni–Cook クラス B の深い埋め込み | C と B が多項式時間関数と一致すること、相互翻訳、B の実行時間を縛る多項式を明示 | 陰伏的な多項式 Pol_C、Pol_B を構成的に定義。C→B の多項式 Pol_{C→B} も明示 | [DOI](https://doi.org/10.1007/978-3-642-22863-6_11) |
| Férée, Hym, Mayero, Moyen & Nowak, CPP 2018 | Coq、準解釈と停止順序による FP の特徴づけ | 健全性と外延的完全性。モジュラ指数の例 | 時間ステップ数は数えない。FP の特徴づけで多項式上界を与える | [DOI](https://doi.org/10.1145/3167097) |
| Glover & Hoffmann, LICS 2026 | Istari、アフィン型に基づく LFPL と LFPL+ のメタ理論 | 健全性（big-step コスト意味論に対して明示的な多項式上界）と完全性（多項式時間 TM のシミュレーション） | LFPL+ のコストを明示多項式で上界 | [DOI](https://doi.org/10.4230/LIPIcs.LICS.2026.51) |
| Senellart & Gnatenko, arXiv 2026 | Lean 4、記述的計算量 | 14 クラス・68 問題・73 完全性結果。Cook–Levin を機械なしで示し、TM 模型への橋渡しも示す | 明示的な時間・空間多項式ではなく論理による特徴づけ | [arXiv](https://arxiv.org/abs/2609.18261) |
| Harfi & Shafei, arXiv 2026 | 証明支援系横断サーベイ | 計算可能性・計算量形式化の比較、資源上界のモデル間移送が障害だと指摘 | 各研究の数値を集約 | [arXiv](https://arxiv.org/abs/2612.18470) |

### A.3 本プロジェクトの端点定理（確認したもの）

| 定理 | 内容 | ファイル |
|---|---|---|
| `grammar_space` | `well_formed G` と到達可能な構成 t から、`alphabet_ok` と `tape_size t = multiplier G * (length xs + 1)` | [`Grammar_Resources.thy`](../../theories/rtg/complexity/Grammar_Resources.thy) |
| `grammar_time` | `certified G` と `generates G xs ys` から、受理までのローカル遷移 m ≤ `grammar_coefficient G * (length xs + 1) ^ grammar_degree G` | 同 |
| `grammar_resources` | 上記に加え、有限制御・有限表、書換えと受理の一致（`computes M xs ys ⟷ generates G xs ys`）を一括 | 同 |
| `grammar_degree` / `grammar_coefficient` | `grammar_degree G = Suc (grammar_nesting G)`、`grammar_coefficient G = (2 + grammar_work G) * (2 * multiplier G + 3) ^ grammar_degree G` | [`Grammar_Time_Profile.thy`](../../theories/rtg/complexity/Grammar_Time_Profile.thy) |
| `grammar_output_bound` | `certified G` と `generates G xs ys` から `length ys ≤ grammar_work G * (2 * multiplier G * (length xs + 1)) ^ grammar_nesting G` | [`Grammar_Resources.thy`](../../theories/rtg/complexity/Grammar_Resources.thy) |
| `quadratic_depth` | 線形サイズの族で出力が m² 以上なら、任意の認証済み文法は `2 ≤ grammar_nesting G` | 同 |
| `grammar_to_stack_embed` / `grammar_to_stack` | `certified G`、深さ ≤ h、`generates G xs ys ⟷ ys = f xs` から、有限 Q・p・q0・c を得て `stack_computes K h c raw_code raw_lane p q0 f`。各レーンの高さ ≤ K(n+1)-2、c = `grammar_work G * (2 * multiplier G)^h` | [`Grammar_Stack_Equivalence.thy`](../../research/stacks/Grammar_Stack_Equivalence.thy) |
| `stack_to_grammar` | K ≥ 3、単射 ι、h ≤ card k、`stack_computes K h c ι i p q f` から、`certified G`、`grammar_nesting G = h`、`multiplier G = K`、`raw_lane G = Inl (Some i)`、`raw_code G = Inl ∘ ι` を得る | 同 |
| `single_rule_normal_form` | 認証済み G と十分な状態数から、同じ乗数・同じ関係で深さちょうど h の単一規則文法 H を構成 | 同 |
| `bounded_table_compiler` / `stack_program_to_grammar` / `clock_depth` | 有界テーブルから時計付き文法制約 `clock_grammar` を構成し、`certified` と `generates ⟷ = f`、深さ `max 1 h` を証明 | [`Stack_Compiler.thy`](../../research/stacks/Stack_Compiler.thy), [`Lanes.thy`](../../research/stacks/Lanes.thy) |
| `rendering_depth_spec` | `certified G` かつ `generates G x y ⟷ commonmark x y` なら `2 ≤ grammar_nesting G` | [`Lower_Bounds.thy`](../../theories/commonmark/complexity/lower/Lower_Bounds.thy) |
| `commonmark_lbt_lower` | `validL M` かつ `computesL M x y ⟷ commonmark x y` なら、(a) ∀N≥26 ∃x y k. length x=N ∧ timeL M x k y ∧ N² ≤ 100k、(b) ∃C K ∀N≥K ∃x y k. length x=N ∧ timeL M x k y ∧ length y ≤ 14N ∧ N³ ≤ C k² | 同 |
| `quadratic_time` | 空出力から長さ 5n+8 の対角証人を描画すると n² ステップ以上 | [`Tape_Lower.thy`](../../theories/commonmark/complexity/lower/tape/Tape_Lower.thy) |
| `quadratic_worst` | ∀N≥26 存在する長さ N の入力が少なくとも N²/100 個のスカラーを出力 | [`Reference_Growth.thy`](../../theories/commonmark/complexity/lower/witnesses/Reference_Growth.thy) |
| `commonmark_quadratic` | `validL M`、仕様、A = 6(card(statesL M)+1)+1、N ≥ 26+2A のとき、長さ N の s で `length (convert s) ≤ 3N` かつ `N² ≤ 8A² * t` | [`Emphasis_CommonMark_Bound.thy`](../../research/emphasis/Emphasis_CommonMark_Bound.thy) |
| `streaming_states` / `stream_bits` | 長さ N=n+4 で、最後のスカラー直前に少なくとも 2^n 個の区別可能な構成、容量 n ビットが必要 | [`Streaming.thy`](../../theories/commonmark/complexity/lower/Streaming.thy) |
| `no_input_dfa` / `inverse_separation` / `fibre_bound` / `length_nonsemilinear` | 逆像が正則交差と半線形 Parikh 射影で閉じたクラスに属さない、長さ関係が半線形でない | [`language/`](../../theories/commonmark/complexity/lower/language) |

### A.4 本プロジェクトとの比較（要点）

- Forster et al. 2020 は多テープから単一テープへのコンパイラを検証し、多項式時間・定数倍空間オーバーヘッドを明示する。しかし時間指数を文法のネスト深さ h の関数として取り出す定理ではない。本プロジェクトは h を直接に `grammar_degree = h+1` として使い、単一テープの作業セル数を K(n+1) に固定する。また CommonMark の K = 46000000、20 非終端記号という具体的な定数を与える。
- Dalvit–Thiemann は単一テープ化の O(f(n)^2 + n) を与えるが、深さ階層や CommonMark の下界は扱わない。本プロジェクトの単一テープ化の損失は h=1 で避けられないことを `research/one_tape` が示そうとしている（現状は補題のみ）。
- Balbach は多テープ決定性 TM の上で Cook–Levin を検証し、多項式時間の忘却 2 テープ化を証明する。本プロジェクトは決定性の単一テープ変換器と、機械に依存しない下界（`computesL = commonmark` のみを仮定）を扱う点で異なる。
- Gäher–Kunze と Forster et al. 2021 は λ計算 L を経由した時間計算量の形式化だが、文法の反復深さに相当する階層はない。本プロジェクトは文法とスタック機械の間の往復変換（`grammar_to_stack`、`stack_to_grammar`、`single_rule_normal_form`）で深さを厳密に保つ。
- Barish の Lean 4 形式化は単一テープ TM と 4 記号アルファベットという本プロジェクトに近いモデルで、機械ステップ数の多項式上界を証明する。ただし対象は NP 完全性と多項式時間還元で、線形空間変換器の反復深さによる時間指数の階層や、特定言語の単一テープ時間下界は扱わない。
- ICC の系譜（Heraud–Nowak、Férée et al.、Glover–Hoffmann）は型・構文で多項式時間を特徴づけるが、機械ステップの明示的上界や、ある言語に対して下界を出すことは目的でない。本プロジェクトは上界と下界の両方を単一の機械モデル上で示す。
- 本プロジェクトの下界は `theories/lbt` の crossing sequence（`Crossing_Sequences.thy` の `crossing_walk`、`walk_forward`、`walk_backward`、`local_move`、`Splicing.thy` の `passes_splice`、`Crossing_Counting.thy` の `crossing_lower_bound`）を使う。Forster et al. と Dalvit–Thiemann は上界のみで、crossing sequence による時間下界は扱わない。
- 計測値: `fd . theories -e thy | xargs wc -l` の合計は 49,249 行（2026-12-25 時点、`theories` 以下全体）。CommonMark の乗数 K は 46,000,000（`README.md` および `CM_Machine` 関連）。これは他の形式化の「19,100 行 Coq」などと同種の規模指標だが、行数の定義が異なるので単純比較はできない。

---

## B. 検証済みパーサ、文法定義、文書変換

### B.1 文法パーサ

| 研究 | 対象・形式 | 支援系 | 証明内容 | 時間・空間 | 規模・報告 | 出典 |
|---|---|---|---|---|---|---|
| Barthwal & Norrish, ESOP 2009 | SLR パーサ生成器 | HOL4 | 健全性、完全性、非曖昧性。パーサ木が文法と入力に適合 | 明示的上界なし | HOL から SML への変換で実行可能 | [DOI](https://doi.org/10.1007/978-3-642-00590-9_12) |
| Koprowski & Binsztok, ESOP 2010 / LMCS 2011 | PEG パーサインタプリタ TRX | Coq | 停止性と正しさ（健全性・完全性） | 明示的上界なし | 26 ページ（LMCS） | [DOI](https://doi.org/10.2168/LMCS-7(2:18)2011) |
| Ridge, CPP 2011 | 全文脈自由文法のコンビネータパーサ | HOL4 | 健全性・完全性。メモ化版は多項式時間 | メモ化版が入力長の多項式時間（要旨） | 16 ページ | [DOI](https://doi.org/10.1007/978-3-642-25379-9_10) |
| Jourdan, Pottier & Leroy, ESOP 2012 | LR(1) パーサ検証器（C99） | Coq | 文法と LR(1) オートマトンの一致を事後検証。意味アクション対応 | 明示的上界なし | C99 パーサの検証に適用 | [DOI](https://doi.org/10.1007/978-3-642-28869-2_20) |
| Firsov & Uustalu, CPP 2013 | 正規言語のパーサ | Agda | 正規表現パーサの正しさ | 明示的上界なし | — | [DOI](https://doi.org/10.1007/978-3-319-03545-1_7) |
| Firsov & Uustalu, JLAMP 2014 | CYK パーサ | Agda | 正しさと停止性。メモ化版の同値性 | 非曖昧文法で O(n^3)、曖昧文法では指数（論文） | 10 ページ | [DOI](https://doi.org/10.1016/j.jlamp.2014.09.002) |
| Coglio, VSTTE 2018 | ABNF 記法と ABNF 文法パーサ | ACL2 | ABNF の構文・意味の形式化と、ABNF テキストを形式表現に変換する検証済みパーサ | 明示的上界なし | HTTP・URI・JSON 文法の例 | [DOI](https://doi.org/10.1007/978-3-030-03592-1_10) |
| Lasser, Casinghino, Fisher & Roux, ITP 2019 | LL(1) パーサ生成器 Vermillion | Coq | 生成器と生成パーサの健全性・完全性、燃料なし停止性 | 抽出コードは線形時間、未検証パーサの 2–4 倍（JSON、要旨・実験） | 18 ページ、GitHub `slasser/vermillion` | [DOI](https://doi.org/10.4230/LIPIcs.ITP.2019.24) |
| Blaudeau & Shankar, CPP 2020 | PEG と packrat パーサ | PVS | 参照インタプリタ、packrat 版、意味アクション版の健全性・完全性・同値性。全パーサ実行可能 | メモ化で効率化（明示的上界は要旨に記載なし） | 15 ページ | [DOI](https://doi.org/10.1145/3372885.3373836) |
| Edelmann, Hamza & Kunčak, PLDI 2020 | LL(1) 文脈自由式の微分パーサ（zipper） | Coq | アルゴリズムの正しさを Coq で証明 | 線形時間アルゴリズム。ただし実行時間の議論は Coq 証明に含めないと本文に明記 | Coq 約 9,000 行 | [DOI](https://doi.org/10.1145/3385412.3385992) |
| Lasser, Casinghino, Fisher & Roux, PLDI 2021 | ALL(*) パーサ CoStar | Coq | 非左再帰文法に対して健全・完全。構文木を生成 | 曖昧でない文法の範囲で線形時間（実験） | PLDI 15 ページ | [DOI](https://doi.org/10.1145/3453483.3454053) |
| Lasser, Casinghino, Egolf, Fisher & Roux, NFM 2023 | CoStar++（意味アクション、動的入力検証） | Coq | 意味アクション付き ALL(*) パーサの健全性・完全性 | 明示的上界なし | 16 ページ | [DOI](https://doi.org/10.1007/978-3-031-33170-1_25) |
| Jia, Kumar & Tan, TOPLAS 2023 | 可視プッシュダウン文法（VPG）の微分ベースパーサ生成器 | Coq | パース森を生成するアルゴリズムの正しさを Coq で検証 | パース森を線形時間で生成、各構文木も線形時間（要旨） | 68 ページ | [DOI](https://doi.org/10.1145/3591472) |
| Rau & Nipkow, ITP 2024 | Earley パーサ | Isabelle/HOL | 認識器とパーサの健全性・完全性。Cliff Jones の証明を洗練 | 実行時間・空間は非形式的な議論と実験データ（要旨） | 18 ページ | [DOI](https://doi.org/10.4230/LIPIcs.ITP.2024.31) |
| Tilscher & Wimmer, AFP 2024 | LL(1) パーサ生成器 | Isabelle/HOL | 正しさ・健全性・エラーなし停止性。JSON 文法の例 | 明示的上界なし | AFP エントリ | [AFP](https://isa-afp.org/entries/LL1_Parser.html) |

### B.2 バイナリ形式の検証済みパーサ

| 研究 | 対象 | 支援系 | 証明内容 | 時間・空間 | 出典 |
|---|---|---|---|---|---|
| Ramananandro et al., USENIX Security 2019 | EverParse（TLV バイナリ形式） | F* | 生成 C コードの安全性（オーバーフロー・use-after-free なし）と正しさ（パースとシリアライズの逆関係） | 明示的上界なし | [USENIX](https://www.usenix.org/conference/usenixsecurity19/presentation/delignat-lavaud) |
| Swamy et al., PLDI 2022 | EverParse3D | F* | バイナリ形式パーサの安全性・正しさ | 明示的上界なし | [DOI](https://doi.org/10.1145/3519939.3523708) |
| Delaware, Suriyakarn, Pit-Claudel, Ye & Chlipala, ICFP 2019 | Narcissus（バイナリ形式のデコーダ・エンコーダ） | Coq | 宣言的仕様から正しさを保つデコーダ・エンコーダを導出 | 明示的上界なし | [DOI](https://doi.org/10.1145/3341686) |

### B.3 Markdown、CommonMark、HTML

| 研究・実装 | 対象 | 支援系・言語 | 証明・保証 | 仕様適合 | 出典 |
|---|---|---|---|---|---|
| Paul Butcher, 2026 | CommonMark 0.31.2 と GFM | Lean 4 | 全域性（パニック・無限ループなし）、HTML 安全性、整形式性（raw HTML を含まない入力）。`renderHtmlSafe` は任意入力で整形式 | 公式 CommonMark・cmark-gfm テスト通過。仕様適合は「形式的には未検証」と明記 | [ブログ](https://paulbutcher.com/lean-markdown.html) / [GitHub](https://github.com/paulbutcher/lean-markdown) |
| `tani/lean-commonmark`, 2026-12-20 作成 | CommonMark 0.31.2 の変換文法 | Lean 4.19.0 | README は型付き DSL の規則評価、出力の一意性、参照解決後の木と HTML が比較パーサに一致することを Lean で証明したと主張 | 公式例 652/652 で HTML 一致と主張 | [GitHub](https://github.com/tani/lean-commonmark) |
| `Lean.Data.Markdown` | CommonMark パーサ（Lean 言語サーバ用） | Lean 4 | ソース範囲を記録するパーサ。形式検証の主張は確認していない | 未確認 | [未確認（検索結果のみ）](https://lean-lang.org/doc/api/Lean/Data/Markdown/Parser/Block.html) |
| `xubaiw/CMark.lean` | C の cmark への Lean ラッパー | Lean 4 | ラッパー。形式検証なし | cmark に依存 | [GitHub](https://github.com/xubaiw/cmark.lean)（検索結果のみ、未確認） |
| `hon-gyu/djot.v`, 2026 | djot（CommonMark 派生の軽量マークアップ） | Rocq | バックトラッキングなし、コンテナ一様性、安全なハード折り返しを証明。OCaml に抽出 | djot の仕様に対して | [GitHub](https://github.com/hon-gyu/djot.v) |
| Minamide & Mori, FM 2012 | HTML5 パーサ仕様 | モデル検査・書換え系（証明支援系ではない） | HTML5 パーサ仕様の到達可能性解析と互換性テストへの応用 | HTML5 仕様のサブセット | [DOI](https://doi.org/10.1007/978-3-642-32759-9_26) |

### B.4 本リポジトリ以外の CommonMark 完全形式化について

結論: **本リポジトリの著者による Lean 移植（`tani/lean-commonmark`）を除き、CommonMark 0.31.2 を証明支援系で完全に形式化した例は、2026-12-25 時点の検索では見つからなかった。** 最も近いものは Butcher の `lean-markdown` だが、著者自身が仕様適合はテストによる確認で形式的証明ではないと明記している。`tani/lean-commonmark` は本リポジトリと同じ著者による Lean 移植であり、独立した第三者の形式化ではない（README で変換文法の同値性を主張、査読論文は未確認）。

実行した検索（2026-12-25、Web 検索）:

- `CommonMark formal verification proof assistant OR "CommonMark" Coq OR "CommonMark" Isabelle OR "CommonMark" Agda`
- `verified CommonMark parser proof assistant "CommonMark" formalization Coq Isabelle Lean Agda`
- `"Markdown" formalization OR "verified" parser theorem prover paper`
- `Butcher lean-markdown CommonMark verification Lean; formal specification CommonMark proof assistant`

いずれも、仕様文書、cmark/commonmark.js、Lean の `lean-markdown`・`Lean.Data.Markdown`、Rocq の `djot.v`、Markdown 実装の比較記事が上位を占め、査読された CommonMark の完全形式化は出てこなかった。GitHub 全体のコード検索は認証が必要で実行していない（未確認）。

---

## C. 超線形 Markdown 描画の実務的関連

### C.1 cmark の病的テストと参照展開の上限

- テスト: `test/pathological_tests.py`（2026-12-25 取得）に 20 件以上の入力と期待正規表現。例: `("*a **a " * 32500) + "b" + (" a** a*" * 32500)`、`"a_ " * 32500`、`"[a" * 32500`、`"[" * 25000 + "a" + "]" * 25000`、`"> " * 25000 + "a"`、深さ 500 のリスト、`"e" + "`" * x`（x=1..2499）、`"[a](<b" * 30000`、`"</" + "<!--" * 300000`、`">" * 100000 + "a*" * 100000`。テストランナーは各ケースを 5 秒でタイムアウトし、`many references` を既知の失敗として許容する。
- 参照衝突: `hash_collisions()` は 16 バケットの参照表に対して `h % 16 == 0` となるラベルを 25,000 個生成し、`[x]: /url` の定義と参照を並べる。cmark 0.30.0 で「hash collisions for references」(#220) が修正され、参照表は挿入時に O(1)、最初の lookup 時に安定ソート（O(n log n)）と二分探索 O(log n) に変更された。changelog は「never becoming pathological regardless of the input」と述べる。
- 参照展開の上限: cmark 0.30.0 の changelog に「Avoid quadratic output growth with reference links (#354, Nick Wellnhofer). Keep track of the number bytes added through expansion of reference links and limit the total to the size of the input document. Always allow a minimum of 100KB. ... all we can do is to stop expanding reference links without returning an error.」とある。ソース `src/blocks.c` は `if (parser->total_size > 100000) max_ref_size = total_size; else max_ref_size = 100000;` とし、`src/references.c` の `cmark_reference_lookup` は `r->size > max_ref_size - ref_size` なら NULL を返す。したがって参照展開による追加出力は入力サイズと 100KB の大きい方に抑えられる。CommonMark 0.31.2 の仕様 `spec.txt` を検索した範囲では参照展開の上限の記述はなく、`Any sequence of characters is a valid CommonMark document` とあるだけ（`limit` は 1–9 桁のリスト番号など別の文脈）。
- 本プロジェクトの `quadratic_worst` は「∀N≥26 存在する長さ N の入力が少なくとも N²/100 個のスカラーを出力」を示す。cmark の上限はこの仕様の帰結と衝突するので、cmark は DoS 防止のために仕様から外れる。cmark にはエラー戻り値がないため、超過時はリンクを展開せずリテラルとして残すしかない（changelog の記述）。

出典: [cmark changelog](https://github.com/commonmark/cmark/blob/master/changelog.txt)、[pathological_tests.py](https://github.com/commonmark/cmark/blob/master/test/pathological_tests.py)、[PR #357](https://github.com/commonmark/cmark/pull/357)、[src/blocks.c](https://github.com/commonmark/cmark/blob/master/src/blocks.c)、[src/references.c](https://github.com/commonmark/cmark/blob/master/src/references.c)、[CommonMark 0.31.2 spec.txt](https://spec.commonmark.org/0.31.2/spec.txt)

### C.2 cmark-gfm の二次時間アドバイザリ（GHSA と CVE）

| 日付 | タイトル | GHSA | CVE | 修正版 | 出典 |
|---|---|---|---|---|---|
| 2023-01-23 | Quadratic complexity bugs may lead to a denial of service | GHSA-29g3-96g3-jg6c | CVE-2023-22483 | < 0.29.0.gfm.7 → 0.29.0.gfm.7 | [GitHub](https://github.com/github/cmark-gfm/security/advisories/GHSA-29g3-96g3-jg6c) / [GHSL-2022-088 ほか](https://securitylab.github.com/advisories/GHSL-2022-088_cmark-gfm/) |
| 2023-01-23 | Quadratic complexity bug in handle_close_bracket may lead to a denial of service | GHSA-r572-jvj2-3m8p | CVE-2023-22486 | < 0.29.0.gfm.7 → 0.29.0.gfm.7 | [GitHub](https://github.com/github/cmark-gfm/security/advisories/GHSA-r572-jvj2-3m8p) |
| 2023-01-23 | Quadratic complexity bug in handle_pointy_brace may lead to a denial of service | GHSA-24f7-9frr-5h2r | CVE-2023-22484 | < 0.29.0.gfm.7 → 0.29.0.gfm.7 | [GitHub](https://github.com/github/cmark-gfm/security/advisories/GHSA-24f7-9frr-5h2r) / [GHSL-2022-098](https://securitylab.github.com/advisories/GHSL-2022-098_cmark) |
| 2023-03-31 | Quadratic complexity bugs may lead to a denial of service | GHSA-66g8-4hjf-77xh | CVE-2023-24824 | ≤ 0.29.0.gfm.9 → 0.29.0.gfm.10（一部は .11） | [GitHub](https://github.com/github/cmark-gfm/security/advisories/GHSA-66g8-4hjf-77xh) / [GHSL-2023-031](https://securitylab.github.com/advisories/GHSL-2023-031_cmark/) |
| 2023-03-31 | Quadratic complexity bug may lead to a denial of service | GHSA-r8vr-c48j-fcc5 | CVE-2023-26485 | ≤ 0.29.0.gfm.9 → 0.29.0.gfm.10 | [GitHub](https://github.com/github/cmark-gfm/security/advisories/GHSA-r8vr-c48j-fcc5) |
| 2023-07-13 | Quadratic complexity bugs may lead to a denial of service | GHSA-w4qg-3vf7-m9x5 | CVE-2023-37463 | 0.29.0.gfm.11 → 0.29.0.gfm.12 | [GitHub](https://github.com/github/cmark-gfm/security/advisories/GHSA-w4qg-3vf7-m9x5) / [GHSL-2023-117..119](https://securitylab.github.com/advisories/GHSL-2023-117_GHSL-2023-119_cmark-gfm/) |

関連（二次時間ではない）: GHSA-84x9-qqwv-3w4q「Use-after-free in inline footnote reference parsing」（0.29.0.gfm.14 で修正、CVE 未確認）。[GitHub](https://github.com/github/cmark-gfm/security/advisories/GHSA-84x9-qqwv-3w4q)

GHSL が示した具体的な入力（各アドバイザリの Proof of Concept、一部）:

- `![[]()` を 20,000 回（cmark の `handle_close_bracket`、CVE-2023-22486）。[GHSL-2022-128](https://securitylab.github.com/advisories/GHSL-2022-128_cmark/)
- `" -" * n + "x" + "\n" * n`（深いリスト＋空行、`check_open_blocks`、CVE-2023-24824）。[GHSL-2023-031](https://securitylab.github.com/advisories/GHSL-2023-031_cmark/)
- `|-\nt>|-\n` を 10,000 回（GFM テーブル、`try_opening_table_header`、GHSL-2022-089、CVE-2023-22483 の一部）。
- 20,000 列のテーブル（`"|" + "x|" * n + "\n|" + "-|" * n`、GHSL-2023-117、CVE-2023-37463）。
- 幅 N のヘッダと幅 1 の M 行で N×M に展開されるテーブル（GHSL-2023-118、CVE-2023-37463 の一部）。

cmark（GitHub fork でない本家）の CVE:

- CVE-2023-22486（`![[]()`、`handle_close_bracket`）、cmark 0.30.3 で修正。GHSL-2022-128。
- CVE-2023-22484（`<!--` の繰り返し、`handle_pointy_brace`）、cmark 0.30.3 で修正。GHSL-2022-098。
- CVE-2023-24824（深いリスト＋空行など、`check_open_blocks` と `S_insert_emph`）、cmark 0.31.0 で修正。GHSL-2023-031。

### C.3 他の Markdown 実装

| 実装 | 事象 | 番号 | 修正・上限 | 出典 |
|---|---|---|---|---|
| PHP league/commonmark | コードフェンス、参照リンク、強調区切りによる DoS（2026-08-09） | GHSA-j8pm-gj4c-rq4x（High） | 2.9.1 で修正 | [GitHub](https://github.com/thephpleague/commonmark/security/advisories/GHSA-j8pm-gj4c-rq4x) |
| PHP league/commonmark | 参照展開のメモリ上限 | — | 展開結果を 100KB と入力サイズの大きい方に制限（`MemoryLimitedReferenceMap`） | [GitHub](https://github.com/thephpleague/commonmark/blob/24b07741/src/Reference/MemoryLimitedReferenceMap.php)（検索結果のみ、未確認） |
| markdown-it | 単一の複数行参照定義による二次時間描画（2026-10-16） | GHSA-gfr2-rv44-r23c（High） | 14.3.3 / 15.0.3 で修正 | [GitHub](https://github.com/markdown-it/markdown-it/security/advisories/GHSA-gfr2-rv44-r23c) |
| markdown-it | html 有効時のインライン HTML 解析の二次時間 DoS（2026-10-16） | GHSA-vfgh-jcmw-g37q（Low） | 14.3.3 / 15.0.3 で修正 | [GitHub](https://github.com/markdown-it/markdown-it/security/advisories/GHSA-vfgh-jcmw-g37q) |
| markdown-it | 正規表現の ReDoS | CVE-2026-2327 / GHSA-38C4-R59V-3VQW | 未確認（検索結果のみ） | [GitHub Advisory](https://github.com/advisories/GHSA-38C4-R59V-3VQW)（検索結果のみ、未確認） |
| pulldown-cmark | 入れ子画像 wikilink の二次時間解析（`ENABLE_WIKILINKS`） | RUSTSEC-2026-0433 | 2026-10-28 報告、2026-11-02 発行 | [RustSec](https://rustsec.org/advisories/RUSTSEC-2026-0433) |
| marked | `~~~~~~` の二次時間解析（2019） | issue #1463 | 未確認 | [GitHub](https://github.com/markedjs/marked/issues/1463) |
| marked | `reflinkSearch` の O(n^2) 走査 | PR #4090 | 2026-09-11 merge（確認） | [GitHub](https://github.com/markedjs/marked/pull/4090) |
| commonmark.js | 病的入力、指数時間、強調の二次時間、遅い入力 | issues #129, #157, #172, #273 | 個別の状態は未確認 | [GitHub](https://github.com/commonmark/commonmark.js/issues/129)（検索結果のみ、未確認） |
| Dart markdown | 参照定義からのコピー量の上限 | PR #2815 | 2026-11-09 merge。上限は `max(input, 100000)` | [GitHub](https://github.com/dart-lang/tools/pull/2815) |
| cmark CommonMark renderer | CommonMark 出力の二次的成長（issue #377） | issue #377 | 2026-12-25 時点で open | [GitHub](https://github.com/commonmark/cmark/issues/377)（検索結果のみ、未確認） |

### C.4 アルゴリズム複雑性攻撃の文献

- Crosby & Wallach, “Denial of Service via Algorithmic Complexity Attacks”, 12th USENIX Security Symposium, 2003。平均計算量と最悪計算量の差を突く低帯域 DoS の枠組みを提示し、Perl のハッシュ表、Squid、Bro への攻撃を示す。[USENIX](https://www.usenix.org/conference/12th-usenix-security-symposium/denial-service-algorithmic-complexity-attacks)
- 本プロジェクトの下界との対応: `quadratic_worst`（二次出力）、`quadratic_time`（二次時間）、`single_tape_time_bound` / `transducer_time_bounds`（線形出力でも単一テープで Ω(n^{3/2})）、`streaming_states` / `stream_bits`（一回走査で Ω(n) ビット）は、Markdown の意味論そのものから出る下界。cmark の参照展開上限はこの種の攻撃への実務的な緩和だが、仕様の出力を切り捨てる（エラーを返さない）ので、形式的な仕様適合とは両立しない。

---

## 未確認・未取得

- `research/offline/Grammar_To_Offline.thy` は 2 行のスタブで定理なし。C3 の証明は本調査時点で確認できない。
- `research/one_tape/One_Tape.thy` は補題のみで、C5 の最終定理（指数 1 の損失）は確認できない。
- `research/depth/Markdown_Depth.thy` も 2 行のスタブ（`CommonMark.CommonMark` と `RTG_Stacks.Grammar_Stack_Equivalence` を import するだけ）。
- `Mathlib/Computability/TuringMachine` に時間・空間上界の定理があるかは未確認。
- arXiv 2610.00152（Lean 4 の Cook–Levin とされる検索結果）は arXiv API が別論文を返したため未確認。
- ACM の AI ポリシー本文（`https://www.acm.org/publications/policies/frequently-asked-questions` と `new-acm-policy-on-authorship`）は 403 で取得できず、CPP 2027 の CFP にある要約と条件のみ確認した。
- Springer の AI ポリシー本文（`link.springer.com` と `group.springernature.com`）は 503 で取得できず、FM・CAV・DLT の CFP からの参照のみ確認した。
- CIAA 2027 の公式サイトはタイムアウトし、CFP を確認できなかった。
- CommonMark の GitHub 全体コード検索は認証が必要で実行していない。
