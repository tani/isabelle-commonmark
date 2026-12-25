# スケーリング実験 (C8)

対象: `submission/experiments/scaling/` のみ。数値はすべて生成された
`steps.csv`, `timing.json`, `metrics.json` から取っている。未確認の事項は
「未確認」と書く。

## 0. 成果物と再現コマンド

リポジトリルートから実行する。

```
sh submission/experiments/scaling/run_steps.sh
python3 submission/experiments/scaling/timing.py
python3 submission/experiments/scaling/metrics.py
```

- `run_steps.sh` は `steps_synthetic.py`, `steps_commonmark.py`,
  `merge_steps.py` を順に実行し、`steps.csv` を作る。
- `steps_synthetic.py` は `isabelle build -e -d submission/experiments/scaling
  -d . -d research Scaling` を実行し、`build/scaling/export/code/Scaling.scala`
  と Scala ドライバをビルドしてから計測する。
- `steps_commonmark.py` は追跡ファイル
  `generated/code/CommonMark.scala` を変更せず、
  `patch_commonmark.py` が `build/scaling/CommonMarkCounted.scala` を作る。
  パッチは期待するコード片が各 1 回だけ現れることを検査し、欠けていれば
  非ゼロ終了する。計測前に `build/commonmark.jar` と全入力を照合する。
- `timing.py` は未改変の `generated/code/CommonMark.scala` を
  `build/scaling/timing-classes` にコンパイルし、`build/scaling/cmark_timing`
  と `build/reference/js/node_modules/commonmark` を使う。
  `build/reference` が無い場合は先に
  `sh submission/experiments/reference.sh` が必要（本実験では構築済み）。
- `metrics.py` は Isabelle のビルドは行わず、ソースと既存ヒープの
  `isabelle_session_info` を読む。

出力: `steps.csv`, `timing.json`, `metrics.json`, `report.md`。
中間生成物は `build/scaling/`（追跡しない）。

## 1. 操作回数の定義と検証

`steps(G, x)` は `dispatch [body (compile_grammar G)] (raw_store ... x)` が
Finish に至るまでの非 Finish 遷移数とする。`Budgeted_Stack_Machine.thy` の `run_budget` に
より、これは `Silent`, `Store`, `Discard`, `Yield` を 1、`p ;; q` を
1 + 両者、`Predict` を 1 + 選択分枝、`Repeat` の検査を毎回 1（成立中は
1 + 本体 + 継続、不成立時は 1）とした場合の総和と一致する。
`lower` は `Seq`/`Inspect`/`Loop` を同じ構造で写すので、文を一度展開した
`dispatch` の遷移数はこの「節点訪問数 + 反復検査数」に等しい。

この等式は次の二段で確認した。

- `Scaling.thy` は `count_loop`, `count_while`, `count_run`,
  `count_evaluate` を定義し、`count_evaluate_projection` を証明した。
  これは `count_evaluate` が `optimized_evaluate` と同じ出力・最終ストア・
  ピークを返すこと、および `count_run` の再帰が `opt_run` と一致することを
  述べる。この数え方を合成族の計測値そのものに使っている。
- `SyntheticDriver.scala` の `dispatchCount` は `phrase` の AST 上で
  `dispatch` と同じ遷移（節点ごとに 1、`Repeat` の検査ごとに 1）を数える
  別実装である。小さな入力 53 件（`subset_grammar h`, h=0..5, n=0..6 の
  42 件と `squaring_grammar`, n=0..10 の 11 件）で両者は全件一致した
  （`build/scaling/synthetic_sanity.csv`、`steps_synthetic.py` の sanity）。
  また出力長は全件で `choose(n,h)` または `n^2` に一致した。

`steps.csv` の `output_length` は出力の scalar 数、`peak_height` は
評価器の `opt_peak`（push で到達した最大のレーン高。初期ストアの高さは
含まない）、`input_length` は入力の scalar 数。

## 2. 合成族

`subset_grammar h` は `research/arithmetic/Depth_Hierarchy.thy`、
`squaring_grammar` は `theories/rtg/examples/Squaring.thy` のものを、
`Scaling.thy` からエクスポートした。容量は
`multiplier G * (length x + 1) - 2`。`subset` の `grammar_work` と
`multiplier` はエクスポートした関数で評価し、`grammar_work = 1 + 16h`,
`multiplier = 3`、`grammar_nesting = h` を確認した。したがって
`direct_dispatch` の上界は `bound = (1+16h) * (6(n+1))^h` である。

### `subset_grammar h`（抜粋）

| h | n | steps | 出力長 | peak | 局所傾き | bound | steps/bound |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 0 | - | 1 | 1 |
| 0 | 8 | 1 | 1 | 0 | 0.0000 | 1 | 1 |
| 0 | 64 | 1 | 1 | 0 | 0.0000 | 1 | 1 |
| 0 | 256 | 1 | 1 | 0 | 0.0000 | 1 | 1 |
| 1 | 1 | 17 | 1 | 2 | - | 204 | 0.0833333 |
| 1 | 8 | 87 | 8 | 9 | 0.8884 | 918 | 0.0947712 |
| 1 | 128 | 1287 | 128 | 129 | 0.9922 | 13158 | 0.0978112 |
| 1 | 1024 | 10247 | 1024 | 1025 | 0.9990 | 104550 | 0.0980105 |
| 2 | 2 | 49 | 1 | 4 | - | 10692 | 0.00458287 |
| 2 | 16 | 1463 | 120 | 18 | 1.8177 | 343332 | 0.00426118 |
| 2 | 128 | 83335 | 8128 | 130 | 1.9755 | 19769508 | 0.00421533 |
| 2 | 512 | 1316359 | 130816 | 514 | 1.9950 | 312644772 | 0.0042104 |
| 3 | 2 | 55 | 0 | 5 | - | 285768 | 0.000192464 |
| 3 | 12 | 3455 | 220 | 15 | 2.7281 | 23253048 | 0.000148583 |
| 3 | 48 | 191783 | 17296 | 51 | 2.9472 | 1245197016 | 0.000154018 |
| 3 | 128 | 3545863 | 341376 | 131 | 2.9829 | 22720556376 | 0.000156064 |
| 4 | 2 | 55 | 0 | 5 | - | 6823440 | 8.06045e-06 |
| 4 | 12 | 9725 | 495 | 16 | 3.6892 | 2405978640 | 4.04201e-06 |
| 4 | 32 | 447415 | 35960 | 36 | 3.9540 | 99901985040 | 4.47854e-06 |
| 4 | 64 | 7053671 | 635376 | 68 | 3.9852 | 1503736650000 | 4.69076e-06 |
| 5 | 2 | 55 | 0 | 5 | - | 153055008 | 3.59348e-07 |
| 5 | 12 | 20615 | 792 | 17 | 4.6262 | 233861123808 | 8.81506e-08 |
| 5 | 24 | 632247 | 42504 | 29 | 4.9982 | 6150937500000 | 1.02789e-07 |
| 5 | 40 | 8213527 | 658008 | 45 | 5.0242 | 72972723337056 | 1.12556e-07 |

最終区間の局所傾きは h=0 で 0、h=1 で 0.9990、h=2 で 1.9950、
h=3 で 2.9829、h=4 で 3.9852、h=5 で 5.0242 であり、深さ h に
収束する。全点で `steps <= bound` を満たし、`steps/bound` は
h=1 で約 0.098、h=2 で約 0.0042、h=5 で約 1e-7 まで単調に落ちる。
上界の定数 `grammar_work * (2K)^h` は厳しい上界で、実測は h が
大きいほど相対的に小さい。

### `squaring_grammar`（h=2 は `squaring_depth`）

| n | steps | 出力長 | peak | 局所傾き |
|---:|---:|---:|---:|---:|
| 4 | 269 | 16 | 4 | - |
| 32 | 12869 | 1024 | 32 | 1.9352 |
| 256 | 791045 | 65536 | 256 | 1.9916 |
| 2048 | 50368517 | 4194304 | 2048 | 1.9989 |

出力長は `n^2` に一致し、局所傾きは 1.9989 へ収束する。
`squaring_grammar` の `grammar_work` の数値は、`phrase_work` が
関数型の `range` 上の `Max` を含むため、このエクスポート経路では
評価できなかった（未確認）。よって `squaring` の行の `bound` と
`steps_over_bound` は空欄で、上界との数値比較は `subset` 族に対して
行っている。h=2 は `squaring_depth` で証明されている。

## 3. CommonMark の操作回数

`generated/code/CommonMark.scala` の `opt_run` を `opt_run0` に改名して
1 回ごとに `stepCount += 1` するラッパを置き、`opt_loop` も同様に
ラッパを置いた。`opt_run` は評価節点ごとに 1 回、`opt_loop` は反復本体の
実行ごとに 1 回だけ呼ばれ、`Repeat` の初回検査は `opt_run` 側で数える
ので、この合計は上の「節点訪問数 + 検査数」に等しい。出力は
`build/commonmark.jar`（未改変の追跡ソースからビルド済み）と全 112 入力で
一致した（`steps_commonmark.py` は不一致で終了する）。
`CommonMarkCounted.scala` の SHA256 は
`63bcb04ed52416f80845b35a9962967d3ffe3640a16d3aefa9bfda70695070e1`
（`patch_commonmark.py` が表示）。

`n` は族ごとのパラメータ（例: `ref_reuse` の使用数、ブロック引用の深さ）。
`input_length` は上記の scalar 長。表中の「最終」は族の最大 n の行、
「最大」はその族の全区間での局所傾きの最大値。`local_slope` は入力長に
対する傾き、`local_slope_n` はパラメータ n に対する傾きである。

| 族 | n 範囲 | 入力長(最終) | steps(最終) | 出力長(最終) | peak(最終) | 最終傾き(入力長) | 最大傾き(入力長) | 最終傾き(n) | 最大傾き(n) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| prose | 1..128 | 5760 | 983564 | 5767 | 5765 | 0.9919 | 0.994 | 0.9919 | 0.994 |
| ref_reuse | 1..256 | 1286 | 12930109 | 69895 | 2307 | 1.9750 | 1.975 | 1.9618 | 1.962 |
| many_defs_uses | 1..128 | 1537 | 3442401 | 2439 | 1537 | 1.8946 | 1.895 | 1.8928 | 1.893 |
| ref_cube | 1..64 | 4983 | 8031167 | 5319 | 4983 | 1.4386 | 1.457 | 2.5436 | 2.544 |
| brackets | 4..512 | 512 | 3354519 | 520 | 1536 | 1.9664 | 1.966 | 1.9664 | 1.966 |
| links_open | 2..128 | 512 | 2465201 | 520 | 518 | 1.9385 | 1.938 | 1.9385 | 1.938 |
| quotes | 4..256 | 513 | 87867 | 6921 | 1543 | 0.9934 | 0.993 | 0.9907 | 0.991 |
| lists | 4..256 | 513 | 811346 | 5632 | 2307 | 1.7502 | 1.750 | 1.7453 | 1.745 |
| emph_runs | 4..256 | 1792 | 338096 | 1799 | 2303 | 0.9809 | 0.995 | 0.9809 | 0.995 |
| emph_nested | 4..256 | 513 | 283121 | 2185 | 519 | 1.6120 | 1.612 | 1.6075 | 1.607 |
| backticks | 2..96 | 4753 | 6699991 | 4761 | 4759 | 1.4504 | 1.450 | 2.8460 | 2.846 |
| emphasis_grid | 1..256 | 1799 | 3510036 | 3599 | 2312 | 1.8635 | 1.863 | 1.8531 | 1.853 |
| nested_images | 1..128 | 769 | 3883786 | 31 | 1028 | 1.9607 | 1.961 | 1.9570 | 1.957 |
| quote_ref | 4..64 | 454 | 894478 | 6919 | 963 | 1.8744 | 1.874 | 1.8389 | 1.839 |
| bracket_close_long | 4..64 | 192 | 608949 | 200 | 449 | 1.9151 | 1.915 | 1.9151 | 1.915 |

族の定義（`steps_commonmark.py`）:
`prose = "The quick brown fox..."*n`, `ref_reuse` は
`[a]` を n 個、`[a]: a^n` を 1 個、`many_defs_uses` は `[a]` を n 個と
`[a]: /x` を n 個、`ref_cube` は `[x(n-1)]` を n 個使い `[x0]..[x(n-1)]`
に長さ n の宛先を n 個、`brackets = "["*n`, `links_open = "[a]("*n`,
`quotes = "> "*n+"x"`, `lists = "- "*n+"x"`, `emph_runs = "*a **a "*n`,
`emph_nested = "*"*n+"a"+"*"*n`, `backticks` は長さ 1..n の逆引用符走を
`a` で区切る、`emphasis_grid` は `Emphasis_Lower.thy` の
`doc x g y` で x を交互ビット、y をその補ビット、g=n としたもの、
`nested_images = "!["*n+"x"+](u)"*n`, `quote_ref` は深さ n の引用に
`ref_reuse` の使用部、`bracket_close_long = "["*n+"a"*n+"]"*n`。

観測された最大の局所指数は次のとおり。

- 入力長に対する最大: **1.9750**（`ref_reuse`, n=128→256）。
  同族の傾きは 1.5020, 1.5219, 1.6267, 1.7571, 1.8579, 1.9182, 1.9535,
  1.9750 と 2 へ単調に近づく。他に `brackets` 1.9664、`nested_images`
  1.9607、`links_open` 1.9385、`bracket_close_long` 1.9151 が 2 に近い。
  今回の 15 族のどの区間でも入力長に対する傾きは 2 を超えなかった。
- 族パラメータ n に対する最大: **2.8460**（`backticks`, n=64→96）。
  ただし `backticks` の入力長は n についてほぼ n^2/2 なので、入力長に
  対する傾きは最大 1.4504 である。`ref_cube` も入力長が n^2 程度なので
  n の傾き 2.5436 に対し入力長の傾きは 1.4386 である。
- 証明された窓（最悪で少なくとも二次、上界は文法の入れ子深さ D）との
  関係では、観測された入力長指数はすべて 2 以下で、最大の族は
  `ref_reuse` である。D の数値は別スライスの担当でここでは未確認。

`steps.csv` には族ごとの全点（112 CommonMark 行 + 69 合成族行）と
`output_length`, `peak_height`, 上界（`subset` の行）を保存している。
出力長は例えば `ref_reuse` n=256 で 69895、`emphasis_grid` n=256 で
3599、`nested_images` n=128 では入力長 769 に対して出力 31 のまま
（HTML の画像タグは入れ子でも 1 個）である。ピークは
`ref_reuse` n=256 で 2307、`backticks` n=96 で 4759、`brackets` n=512 で
1536 だった。

## 4. 実行時間（CPU 時間、中央値）

`timing.py` は JVM の起動を `--startup` プローブで別に測り、本計測では
入力をデコードした後、1 回のウォームアップを挟んで変換ループだけの
スレッド CPU 時間（cmark は `CLOCK_PROCESS_CPUTIME_ID`、commonmark.js は
`process.cpuUsage()`）を測る。壁時計は参考値。`examples_652` は
`test/spec.json` の 652 例を各文書として順に変換、`spec_text` は
`build/reference/cmark/test/spec.txt`（205025 バイト）、残り 2 族は
`ref_reuse` n=256 と `backticks` n=96。

起動プローブ（3 回の中央値）:

| 実装 | CPU ms | wall ms |
|---|---:|---:|
| verified JVM | 483.518 | 643.292 |
| cmark 0.31.2 | 0.699 | 2.673 |
| commonmark.js 0.31.2 | 48.613 | 94.146 |

ワークロード（CPU 時間中央値、括弧内は wall 中央値）:

| workload | docs | 入力バイト | verified JVM ms | cmark ms | commonmark.js ms |
|---|---:|---:|---:|---:|---:|
| examples_652 | 652 | 14919 | 1487.369 (2905.008) | 0.405 (0.405) | 11.613 (15.430) |
| spec_text | 1 | 205025 | 8978.605 (16233.901) | 2.850 (5.917) | 32.581 (44.586) |
| reference_reuse_256 | 1 | 1286 | 3157.971 (5644.674) | 0.157 (0.156) | 1.681 (1.636) |
| backticks_96 | 1 | 4753 | 2116.647 (3234.640) | 0.033 (0.033) | 3.982 (5.785) |

`per_doc_cpu_ms`（中央値合計 / docs）は `timing.json` にあり、
`examples_652` で verified 2.2812、cmark 0.0006、commonmark.js 0.0178 ms。
`timing.json` には各 run の値も保存している。

マシンは aarch64、20 logical CPU、kernel 7.0.0-1019-nvidia、RAM 約
121.6 GiB、OpenJDK 21.0.12。計測中の load average は開始 48.01、終了
42.50 で、他ジョブの負荷が非常に高い。したがって上の JVM の値は
静穏時の性能ではなく、wall のばらつきも大きい。静穏なマシンで
`python3 submission/experiments/scaling/timing.py` を再実行すべきである。
「操作回数」を主指標とし、この節の時間は参考値として扱う。

## 5. 証明規模

`metrics.py` は `.thy` をコメント（入れ子の `(* *)`）と `text`/`section`
のカルトゥーシュを除いて数え、行頭の Isabelle コマンド語で宣言を分類した。

| 層 | files | 非空非コメント行 | lemma/theorem 等 | 定義等 | 宣言合計 |
|---|---:|---:|---:|---:|---:|
| LBT (`theories/lbt`) | 9 | 575 | 43 | 34 | 77 |
| RTG (`theories/rtg`) | 39 | 6052 | 358 | 316 | 676 |
| CommonMark grammar definitions (`theories/commonmark/grammar`) | 120 | 13266 | 581 | 475 | 1059 |
| CommonMark certification proofs (`.../certification`) | 134 | 19983 | 1344 | 195 | 1558 |
| CommonMark lower bounds (`.../complexity/lower`) | 12 | 1302 | 121 | 48 | 169 |
| `research/*` | 51 | 6222 | 424 | 275 | 700 |
| CommonMark upper/classification | 3 | 172 | 5 | 14 | 19 |
| CommonMark syntax+Unicode | 5 | 560 | 44 | 39 | 83 |
| CommonMark top-level definitions/agreement | 7 | 830 | 43 | 112 | 156 |
| CommonMark export | 2 | 87 | 11 | 5 | 16 |
| Library (`theories/library`) | 2 | 85 | 5 | 3 | 8 |

全 `.thy`（`theories/` と `research/`）の合計は 384 files、49134 行、
lemma/theorem 等 2979、定義等 1516、宣言合計 4521 である。
`lemma` だけでは 2570、`theorem` は 358、`definition` は 573、`fun` は
482、`datatype` は 124、`inductive` は 23（`metrics.json` の `by_kind`）。

既存ヒープのログから読んだセッション時間（再ビルドなし、elapsed/cpu/gc
秒、括弧内は threads）:

| session | elapsed s | cpu s | gc s |
|---|---:|---:|---:|
| LBT | 5.660 | 8.518 | 0.636 |
| RTG | 11.249 | 33.879 | 3.362 |
| CommonMark_Syntax | 7.560 | 7.625 | 0.472 |
| Markdown | 79.683 | 81.100 | 6.174 |
| CommonMark | 32.926 | 33.145 | 3.518 |
| CommonMark_Lower | 6.456 | 9.871 | 0.705 |
| CommonMark_Upper | 0.167 | 0.266 | 0.000 |
| CommonMark_Classification | 11.284 | 13.015 | 1.139 |
| CommonMark_Depth | 5.212 | 4.309 | 0.250 |
| CommonMark_Emphasis | 9.590 | 9.021 | 0.647 |
| CommonMark_Export | 22.471 | 24.584 | 2.766 |
| RTG_Stacks | 3.602 | 4.047 | 0.269 |
| RTG_Arithmetic | 4.947 | 6.709 | 0.292 |
| RTG_Tapes | 7.390 | 5.307 | 0.684 |
| RTG_Indices | 5.071 | 6.951 | 0.807 |
| RTG_Reductions | 3.889 | 3.739 | 0.156 |

ヒープのログは `~/.isabelle/Isabelle2025-2/heaps/*/log/*.db` にあり、
`isabelle_session_info.session_timing` のバイト列から
`threads=`, `elapsed=`, `cpu=`, `gc=` を抽出した。`RTG_Offline`,
`RTG_One_Tape` など一部はこの形式のログが見つからず未確認。

## 6. 制約・未確認

- `squaring_grammar` の `grammar_work` の数値は本スライスで評価していない
  （`phrase_work` の `Predict` が関数 `range` 上の `Max` を持つため、
  Scala エクスポートの `top_set`/`image` 経路では動かせなかった）。
  したがって `squaring` の行は `bound` が空欄である。上界との数値比較は
  `subset_grammar h` の全行で行った。
- CommonMark の文法の入れ子深さ D は別スライスで計算中であり、本報告では
  値を使っていない。
- CommonMark の操作回数は選んだ 15 族の実験であり、文法の最悪値を証明する
  ものではない。最大の入力長指数 1.9750 は観測値である。
- CommonMark については、文字どおりの `dispatch` 実行と計数評価器の
  一致を大規模に比較してはいない。`Scaling.thy` の
  `count_evaluate_projection` と合成族 53 件のリテラル `dispatch` 検査で
  同じ数え方を確認し、CommonMark は生成された `opt_run` の呼び出しを
  数えている。
- 実行時間は負荷平均 48→42.5 の共有マシン上での値である。`timing.json`
  に生の run 値とマシン情報を残した。静穏時の再実行は `timing.py` で行える。
