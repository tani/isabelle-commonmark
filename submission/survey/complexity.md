# 計算量理論との位置づけ

本ノートは、投稿論文の主定理を計算量理論・変換器理論の既存結果と比較する。2026-12-25 時点で参照した一次資料は PDF または出版社ページ。確認できなかった定理番号・本文は「未確認」と明記する。箇条書きの「差」は、断りがない限り本ノートの分析である。

## 0. 比較対象の定理

対象は `research/stacks/Grammar_Stack_Equivalence.thy` の二定理である。

- `stack_computes K h c ι i p q f`（11 行）は
  $\forall xs.\ \mathrm{budget}\,(K(n+1)-2)\,(c(n+1)^h)\,p\,q\,(\mathrm{raw}\,i\,(\mathrm{map}\,\iota\,xs))\,(f\,xs)$（$n=|xs|$）。
- `budget`（`Budgeted_Stack_Machine.thy` 9 行）は有限制御の複数スタック機械の実行である。遷移はスタック頂だけを読み、`Jump`, `Push`, `Pop`, `Emit` を行う。`Push` は当該レーンの高さが界未満のときだけ許され、`Finish` は 0 操作。界と操作数はプログラムに渡されず、実行時に参照できない。入力は一つのレーンに初期配置される。
- `grammar_to_stack`（117 行）: 有限型の $G$ に対し、`certified G`、`grammar_nesting G ≤ h`、`generates G xs ys ⟷ ys = f xs` ならば、有限な制御状態集合 $Q$ とプログラム $p$、初期状態 $q_0$、定数 $c$ が存在し、$Q$ は有限で $q_0\in Q$、$Q$ は遷移で閉じ、`stack_computes (multiplier G) h c (raw_code G) (raw_lane G) p q0 f`。埋め込み版（`grammar_to_stack_embed`, 52 行）では $c=\mathrm{grammar\_work}(G)\cdot(2\,\mathrm{multiplier}(G))^h$。
- `stack_to_grammar`（271 行）: $K\ge 3$、$\iota$ 単射、$h\le |\mathtt{'k}|$、`stack_computes K h c ι i p q f` ならば、`certified G`、`grammar_nesting G = h`、`multiplier G = K`、入出力レーンと入力符号化が一致し、`generates G xs ys ⟷ ys = f xs` を満たす $G$ が存在する。
- `single_rule_normal_form`（348 行）: 認証済み $G$ が深さ $h$ 以下で関数を生成するなら、十分大きな状態型と名前型の下で、同じ乗数 $K$、深さちょうど $h$、単一ルールの認証済み文法が存在する。
- `bounded_table_compiler`（`Stack_Compiler.thy` 38 行）と `clock_depth`（34 行）は、有界表から作る `clock_grammar` の深さを $\max(1,|l|)$ とする。$h\ge 1$ ではちょうど $h$。
- `depth_hierarchy`（`research/arithmetic/Depth_Hierarchy.thy` 249 行）: 任意の $h$ に対し、`certified G` かつ `grammar_nesting G < h` なら `subset_grammar h` は認証済みで深さ $h$、かつ関数として $G$ と異なる。`subset_minimal`（239 行）は、`certified G` が `subset_output h`（入力 $()^n$ に対し長さ $\binom{n}{h}$ の単語）を生成するなら $h\le\mathrm{grammar\_nesting}(G)$ を主張する。ここで `subset_grammar h` は 2 レーン、2 スタック文字、乗数 $K=3$。
- 認証 `certified`（`theories/rtg/grammar/Grammar_Certification.thy` 11 行）は、整形式性と、すべての入力 $xs$ について $b+2\le \mathrm{multiplier}(G)(|xs|+1)$ を満たす導出の存在である。構文的測度ではなく、入力ごとの意味的証明義務である。

範囲の注意: 上記はスタック機械 `budget` に対する定理である。読み取り専用入力テープと書き込み専用出力をもつ通常のオフライン多テープ変換器に対する同値（主張 C3）は `research/offline` で作業中であり、本ノートでは未確定として扱う。1 テープ化（C5）も `research/one_tape` で作業中。

## 1. 新規性

**判定: partly known（新規ではないが、定式化と検証は新しい）。** 関数に対する「同時時間 $O(n^h)$・線形空間」のクラスを再帰・ループの入れ子深さで特徴付ける結果は Covino and Pani (2002) の Theorem 25（$q=1$）と Covino, Pani and Caporaso (2000) の Theorem 1 に既にある。時間指数 $h$ を入れ子深さ $h$ に一致させる特徴付けも、Leivant (1995) の入れ子再帰次数による $\mathrm{DTIME}(n^k)$ の把握（Marion 2009, p. 6 の記述）、Marion (2009) の Theorem 4.6（$I_k(W)=\mathrm{DTIME}(n^k)$）、Avanzini, Eguchi and Moser (2015) の Theorem 3, 13（次数 $d$ の TRS の実行時間 $O(n^d)$）にある。本研究の新規性は、認証済み RTG の深さ $h$ と有限制御多スタック機械の高さ $K(n+1)-2$・操作数 $c(n+1)^h$ の間で空間乗数 $K$ を保存する厳密な同値、意味的認証による定式化、単一ルール正規形、$h\ge 0$ の統一、出力成長による深さ階層、CommonMark 0.31.2 への適用、および Isabelle/HOL での機械検証である。

| 文献 | 正確な主張 | 本研究との差 | 出典URL・定理番号 | 確認状況 |
|---|---|---|---|---|
| Covino and Pani (2002), JUCS 8(1):75-84 | Def. 21: $TS^p_q$ は $h\in T^q$ と $g\in S^p$（$q\le p$）の weak composition。Thm 25: $f\in TS^p_q$ であることと、レジスタ機械が $f$ を時間 $O(n^p)$・空間 $O(n^q)$ で同時に計算できることは同値。$q=1,p=h$ で時間 $O(n^h)$・線形空間。Thm 19: $T_k$ は時間 $O(n^k)$。 | レジスタ機械と自由代数、構文的クラス。時間・空間は $O$ 記法で常数 $K$ の保存なし。意味的認証、文法、単一ルール正規形、深さ階層、CommonMark、機械検証はない。クラスレベルの形は本定理と同じ。 | https://www.jucs.org/jucs_8_1/an_implicit_recursive_language/Covino_E.pdf ; Def. 13, 21, Lemma 23, Thm 25 | PDF 全文で確認 |
| Covino, Pani and Caporaso (2000), CIAC 2000, LNCS 1767:239-252 | Theorem 1 の断片: 「For all finite k, T_k = dtimef(n^k)」「TS^p_q = dtimespacef(n^p,n^q)」。 | 上と同じクラスレベルの最初の明示的主張。順序数による超限的な階層。 | https://doi.org/10.1007/3-540-46521-9_20 ; Theorem 1（Academia の検索スニペット） | 書誌は Crossref。Theorem 1 は検索スニペットのみ、本文未確認 |
| Avanzini, Eguchi and Moser (2015), TCS 585:3-24（APLAS 2012 版） | 要旨: sPOP* に適合し再帰深さ $d$ までの書き換え系は innermost 実行時間が次数 $d$ の多項式で抑えられ、界は tight。Theorem 3: 次数 $d$ の predicative recursive TRS の実行時間は $O(n^d)$。Theorem 13: $d$ 段の predicative recursion を持つ Bwsc 関数は次数 $d$ の TRS で計算でき、レジスタ機械で $O(n^d)$。 | 時間指数を入れ子深さに厳密に対応させる点は近い。項書き換え系であり線形空間の制約はなく、変換器・文法・機械検証はない。 | https://doi.org/10.1016/j.tcs.2015.03.003 ; http://www-sop.inria.fr/members/Martin.Avanzini/publications/AEM:APLAS:12.pdf Theorem 3, 13 | APLAS 版 PDF 全文。ジャーナル版の定理番号は未確認 |
| Marion (2009), LMCS 5(1): Article 7 | 要旨・緒言: 「Functions which are defined with $k$ tiers are exactly functions which are computable in $O(n^k)$ steps.」 Theorem 4.6: $I_k(W)$ はちょうど $\mathrm{DTIME}(n^k)$（レジスタ機械の関数）。階層は計算モデルに依存すると明記。 | レジスタ機械上の厳密な時間次数の階層。線形空間の同時制約、空間乗数保存、変換器・文法、機械検証なし。 | https://doi.org/10.2168/LMCS-5(1:7)2009 ; Theorem 4.6, 緒言 | PDF 全文で確認 |
| Bellantoni and Niggl (1999), SICOMP 29(2):401-415 | 要旨: 原始再帰関数全体の ranking $\rho$ を定義し、その階層は線形空間レベル以上で Grzegorczyk 階層と一致する。primitive recursion を recursion on notation に替えると同じ列が得られ、第一レベルが多項式時間関数になる。 | Grzegorczyk 階層と線形空間・多項式時間のクラス全体。個別の $n^h$ レベルではない。変換器・文法・機械検証なし。 | https://doi.org/10.1137/S009753979528175X ; 要旨 | 要旨（OpenAlex）と Crossref。定理番号未確認 |
| Meyer and Ritchie (1967), ACM National Conference:465-469 | Theorem 5: $n\ge 2$ に対し $L_n$ は実行時間が $f_n^{(k)}$（ある $k$）で抑えられる関数のクラス。$f_1(x)=2x$, $f_2(x)=2^x$, $f_3$ は高さ $x$ の塔。$L_2$ は初等関数。Theorem 7: LOOP プログラムは原始再帰関数と一致。 | 深さは Grzegorczyk 的・指数階層を与え、多項式の次数 $n^h$ は区別しない。整数上の計算、空間制約・変換器なし。 | https://people.csail.mit.edu/meyer/meyer-ritchie.pdf ; Theorem 5, 7 | PDF 全文で確認 |
| Kasai and Adachi (1980), JCSS 20(1):1-17 | simple loop programs を導入し、Kalmàr 初等関数のクラス $L$ と、$O(n^k)$ 時間で認識される言語の階層 $B_k$、$g^\kappa(p(n))$ 時間の階層を特徴付ける（Semantic Scholar の TLDR による要約。正確な定義は未確認）。 | 言語の時間クラスであり、関数・線形空間・変換器ではない。定理番号と正確な主張は未確認。 | https://doi.org/10.1016/0022-0000(80)90001-X | 書誌は Crossref。要旨は取得できず、TLDR のみ。定理番号未確認 |
| Kristiansen and Niggl (2004), TCS 318(1-2):139-161; Niggl (2001) habilitation | 要旨の断片: ループプログラムの $\mu$-measure $n$ はちょうど $E^{n+2}$ を計算し、Meyer-Ritchie の入れ子深さと Grzegorczyk 階層の関係を改良する。Niggl (2001) Thm 4.4.4: スタックプログラムの $\mu$-measure $n$ は $L^n=G^{n+2}$（時間が $E^{n+2}$ の TM）。Thm 4.5.9: ループプログラムの $\mu$-measure $n$ は $E^{n+2}$。$\mu=0$ のスタックは P、$\mu=0$ のループは LINSPACE。Niggl-Wunderlich (2006) の要旨が、Kristiansen-Niggl の以前の結果として「stack programs of μ-measure 0 characterise P, loop programs of μ-measure 0 characterise LINSPACE」と述べる。 | 多項式全体を次数別に分けず、$E^{n+2}$ の粗い階層。線形空間と時間 $n^h$ の同時レベルの厳密な対応はない。構文的測度であり意味的認証ではない。機械検証なし。 | https://doi.org/10.1016/j.tcs.2003.10.016 ; https://www.db-thueringen.de/servlets/MCRFileNodeServlet/dbt_derivate_00004965/habil.pdf Thm 4.4.4, 4.5.9 | habilitation PDF 全文。TCS 版の要旨は検索断片、定理番号は未確認 |
| Niggl and Wunderlich (2006), SICOMP 35(5):1122-1147 | 要旨: 任意の基本命令（代入、if-then-else、for-do）と任意のデータ構造（スタック、レジスタ、木、グラフ）を持つ命令型プログラムに、多項式時間・線形/多項式空間の認証法を拡張。以前の Kristiansen-Niggl ではスタックの $\mu$-measure 0 が P、ループの $\mu$-measure 0 が LINSPACE。 | P と LINSPACE のクラス全体であり、時間指数 $h$ ごとのレベルではない。変換器・文法・機械検証なし。 | https://doi.org/10.1137/S0097539704445597 ; 要旨 | 要旨（OpenAlex）のみ。定理番号未確認 |
| Caporaso, Zito and Galesi (2001), TCS 250(1-2):83-99 | 検索スニペット: PTIME, PSPACE, polynomial hierarchy とその要素の、プログラムの構文検査で判定可能な特徴付け。 | 言語クラスであり、多項式次数 $h$ の関数や線形空間の同時レベルではない。機械検証なし。 | https://doi.org/10.1016/S0304-3975(99)00116-4 | 書誌は Crossref。要旨は IRIS の検索スニペットのみ、本文未確認 |
| Caporaso (1996), IJFCS 7(3):241-252 | 要旨: スタックと読み取り専用入力テープ上の structured while/if-then-else プログラムを持つ safe Turing machine を導入。loop-depth $i$ のクラス $S_i$ について $S_1=$ Lintime, $S_2=$ Polytime, $i\ge 3$ で $S_i$ は第 $i$ Grzegorczyk クラス。非決定選択を加えると $S_2$ は NP 相当。 | 機械モデルは近いが、loop-depth は時間指数ではなく粗いクラス（$S_2$ が既に P 全体）。厳密な $n^h$、空間乗数保存、形式検証なし。 | https://doi.org/10.1142/S012905419600018X ; 要旨 | 要旨（OpenAlex）のみ |
| Leivant (1995), Feasible Mathematics II:320-343 | 要旨: 自由代数上の ramified recurrence は 2 段で足り、単語代数では入力長の多項式時間でレジスタ機械が計算できる関数とちょうど一致する。二文字アルファベットでは通常の P。Marion (2009, p. 6) は同じ論文が「入れ子再帰の次数を数えることで $\mathrm{DTIME}(n^k)$ を捉える」と述べる。 | $\mathrm{DTIME}(n^k)$ の入れ子次数による把握は既にある（Marion の記述による。原典の定理番号は未確認）。線形空間の同時制約、空間乗数保存、変換器・文法、機械検証はない。 | https://doi.org/10.1007/978-1-4612-2566-9_11 ; 要旨; Marion (2009) p. 6 | 要旨（OpenAlex）; 原典の $\mathrm{DTIME}(n^k)$ 定理は Marion (2009) 経由で、本文未確認 |
| Hofmann (2002), POPL 2002:260-269 | 要旨: リスト上の non-size-increasing な再帰定義で定義可能な特性関数は、時間 $O(2^{p(n)})$（ある多項式 $p$）で計算可能なものとちょうど一致。primitive recursion だけに制限すると P。 | 初等時間であり、線形空間・$n^h$ のレベル対応ではない。変換器、文法、機械検証なし。 | https://doi.org/10.1145/503272.503297 ; 要旨 | 要旨（OpenAlex）のみ |
| Jones (1999), TCS 228(1-2):151-174; Jones (2001), JFP 11(1):55-94 | 1999: 外部資源限界を課さない PTIME と LOGSPACE の内在的特徴付け。2001: 高階型・cons-free・読み取り専用プログラムの表現力と複雑性クラスの対応。 | クラス全体、決定問題であり、次数 $h$ の関数や線形空間の同時レベルではない。機械検証なし。 | https://doi.org/10.1016/S0304-3975(98)00357-0 ; https://doi.org/10.1017/S0956796800003889 | 1999 は書誌と要旨断片（ScienceDirect 検索）、2001 は要旨（OpenAlex） |
| Clote (1999), Handbook of Computability Theory:589-681 | Theorem 3.20: $\mathrm{GTimeSpace}(n^{O(1)},O(n)) = [0,I,s_0,s_1,*;\mathrm{comp},\mathrm{brn}]$（線形成長の関数、Thompson による）。Theorem 3.45（Wagner）: 増加関数 $f$ に対し $\mathrm{DTimeSpace}(G,F)$ を $[0,I,s_0,s_1,\max,f;\mathrm{comp},\mathrm{brn}]$ などで特徴付け、$f(x)=x^2$ で $\mathrm{DTimeSpace}(n^{O(1)},O(n))$ を得る。 | 多項式時間・線形空間のクラス全体の和であり、次数 $h$ ごとの厳密なレベルではない。空間乗数・時間定数の保存なし。文法・変換器・機械検証なし。 | https://doi.org/10.1016/S0049-237X(99)80033-0 ; Theorem 3.20, 3.45 | PDF 全文で確認。Wagner (1979) と Thompson (1972) は Clote 経由で、原典は未確認 |
| Grandjean (1984), SICOMP 13(2):356-373 | 要旨: $d\ge 2$ に対し $A\in\mathrm{NTIME}(n^d)\Rightarrow A\in\mathrm{Sp}(d\forall)\Rightarrow A\in\mathrm{NTIME}(n^d(\log n)^2)$。 | 非決定性の言語クラスとスペクトル。決定的変換器ではなく、線形空間の同時制約もない。$\log^2 n$ の差がある。 | https://doi.org/10.1137/0213025 ; 要旨 | 要旨（OpenAlex）のみ |
| Durand (2002), Inf. Comput. 178(1):12-22; Lautemann, Schweikardt and Schwentick (1999), STACS 99:143-152 | 非決定性線形時間 NLIN の論理的特徴付け（要旨の断片による）。 | 非決定性・線形時間・言語であり、決定的な $n^h$・関数・線形空間ではない。 | https://doi.org/10.1006/inco.2002.3027 ; https://doi.org/10.1007/3-540-49116-3_13 | 書誌と要旨断片のみ。論理式・定理番号未確認 |
| Immerman (1986), Inf. Control 68:86-104; Grädel (1992), TCS 101(1):35-57 | Immerman: 関係クエリの多項式時間計算可能性の論理的特徴付け（P = FO(lfp) として知られる）。Grädel: 二階論理の断片が P, L, NL, co-SL を特徴付ける（検索スニペット）。 | クラス全体であり、次数 $h$ の個別レベルや線形空間の同時レベルではない。変換器ではない。 | https://doi.org/10.1016/S0019-9958(86)80029-8 ; https://doi.org/10.1016/0304-3975(92)90149-A | 書誌は Crossref。Immerman 本文未確認、Grädel は要旨スニペットのみ |
| Ben-Amram, Jones and Kristiansen (2008), CiE 2008, LNCS 5028:67-76 | Ben-Amram and Hamilton (2020) の要旨によれば、有界ループと加算・乗算からなる単純な命令型言語で、計算値や実行時間が多項式成長するか等の成長率性質を決定できる。 | プログラム解析の決定手続きであり、深さによるクラス特徴付けではない。線形空間・変換器・文法・機械検証なし。 | https://doi.org/10.1007/978-3-540-69407-6_7 ; 内容は 2020 の要旨経由 | 書誌 Crossref。本文未確認（2020 の要旨による間接確認） |
| Ben-Amram and Hamilton (2020), LMCS 16(2): Article 4 | 要旨: Ben-Amram-Jones-Kristiansen (2008) の単純ループ言語に対し、漸近的に tight な多変数多項式界を計算する。多項式界が存在するときは必ず見つかる。 | プログラム解析アルゴリズムであり、深さによるクラス特徴付けではない。線形空間・変換器・文法・機械検証なし。 | https://doi.org/10.23638/LMCS-16(2:4)2020 ; 要旨 | 要旨（OpenAlex）と LMCS ページ。ページ範囲未確認のため Article 4 のみ |

## 2. 同時時間・線形空間の言語階層

**判定: 未解決（本ノートで探した範囲）。** 言語に対する無条件の $\mathrm{DTISP}(n^h,n)\subsetneq \mathrm{DTISP}(n^{h+1},n)$ は見つからなかった。Fish et al. (2015) は固定空間クラス内の時間階層を明示的に未解決問題と述べ、ETH の下で $\mathrm{TIME}(n^a)\subsetneq\mathrm{TISP}(n^b,n)$（ある $b>a$）を示すに留まる。通常の対角化は、万能シミュレータの空間定数が模擬される機械に依存するため、厳密な線形空間 $K(n+1)$ の枠内では閉じないと考える。$\mathrm{DTISP}(n^h,n)\subseteq\mathrm{DTIME}(n^h)$ であり、時間だけの階層からは線形空間の分離は出ない。本研究の `depth_hierarchy` は出力長 $\binom{n}{h}$ を使うため変換（関数）の分離であり、言語（出力長 1）には同じ議論が使えない。したがって C4 を言語クラスの厳密性として書いてはならない。

| 文献 | 正確な主張 | 本研究との差 | 出典URL・定理番号 | 確認状況 |
|---|---|---|---|---|
| Fish, Kun, Lelkes, Reyzin and Turán (2015), DISC 2015, LNCS 9363:1-15 | Lemma 1: ETH が定数 $c$ で成り立つなら、任意の正整数 $a$ に対し $b>a$ が存在し $\mathrm{TIME}(n^a)\subsetneq\mathrm{TISP}(n^b,n)$。本文: 「finding time hierarchies in fixed-space complexity classes was posed as an open question by [21]」、および仮定を外すことは未解決と明記。 | 条件下・非連続な指数差 $b>a$。$h$ と $h+1$ の厳密な段階分離ではない。無条件の言語階層ではない。 | https://doi.org/10.1007/978-3-662-48653-5_1 ; Lemma 1 と p. 10 の該当文 | PDF 全文で確認 |
| Wagner and Wechsung (1986), Computational Complexity（Fish et al. の文献 [21]） | Fish et al. によれば、固定空間クラスでの時間階層の存在を未解決問題として提示した。 | 原典の該当箇所は未確認。 | https://doi.org/10.1007/978-3-662-48653-5_1 ; 参考文献 [21] | 未確認（原書未購入。Fish et al. 経由） |
| Hartmanis and Stearns (1965), Trans. AMS 117:285-306 | 多テープ機械の時間階層（$S_U$ が $S_T$ を真に含む条件）を与える。同時に一定の線形空間に収める対角化は主張しない。 | 時間階層の証明は空間を線形に保証しない。本研究の関数階層とは対象が違う。 | https://doi.org/10.1090/S0002-9947-1965-0170805-7 ; §II の時間階層 | PDF 全文で確認（定理番号は未確認） |
| 本研究 `depth_hierarchy` (`research/arithmetic/Depth_Hierarchy.thy`:249) | `certified G` かつ `grammar_nesting G < h` なら、`subset_grammar h`（入力 $()^n$ に長さ $\binom{n}{h}$ の出力）は認証済み・深さ $h$ で $G$ と異なる関数を生成する。 | 出力長が $\binom{n}{h}$ であるため関数の分離。言語は出力長が高々 1 で、同じ議論は分離を与えない。 | 同ファイル 239, 249 行 | ソースで確認 |

## 3. 1 テープ対複数テープ

**判定: 言語レベルでは $h=1$ は $\Theta(n^2)$、$h>1$ は上界 $O(n^{h+1})$ のみ既知。** 複数テープ $T=n^h$・空間 $S=O(n)$ を 1 テープで模擬すると、Hartmanis-Stearns の $O(T^2)$ を空間有界向けに改良した掃引で $O(TS)=O(n^{h+1})$ になる。$h=1$ の下界 $\Omega(n^2)$ は Hennie (1965) のパリンドローム型の集合（入力が 1 テープに初期配置される off-line モデル）で一致する。$h>1$ で $O(n^{h+1})$ に対応する下界は見つからず、Hartmanis-Stearns (1965) の問 2（$T^2$ 対 $T$）はより粗い $\Omega(n^{2h})$ の下界が未解決であることを意味する。$h>1$ の下界を $n^{h+1}$ として主張してはならない。

| 文献 | 正確な主張 | 本研究との差 | 出典URL・定理番号 | 確認状況 |
|---|---|---|---|---|
| Hartmanis and Stearns (1965), Trans. AMS 117:285-306 | Theorem 6: 多テープ機械で $T$-computable な列は 1 テープ機械で $T^2$-computable。緒言は one-tape/multitape の「square law」と述べる。最終節の問 2: 「Are there problems which need time $T^2$ on a one-tape machine, but which can be done in time $T$ using several tapes?」 | 一般の $T$ に対する上界。空間 $S=O(n)$ を使う証明の細部は書かれていないが、証明の走査を $O(S)$ に置くと $O(TS)=O(n^{h+1})$ が従う。$h>1$ の一致する下界は未解決。 | https://doi.org/10.1090/S0002-9947-1965-0170805-7 ; Theorem 6, 緒言, 最終節問 2 | PDF 全文で確認 |
| Hennie (1965), Information and Control 8(6):553-578 | §III.A: 認識時間が $C_1 n^2/\log Q$ を超え、$C_2 n^2/\log Q$ 以下で足りる集合がある。Theorem 4: 有理数 $1<p\le 2$ に対し、$C_1(p,Q)n^p$ 未満で認識でき、$C_2(p,Q)n^p$ 未満では認識できない集合 $S_p$ が存在。Corollary 4: 実数 $1\le q<p\le 2$ に対し $O(n^p)$ で認識でき $O(n^q)$ では認識できない集合。 | 入力が 1 テープに初期配置される off-line モデルで、本研究の 1 テープモデルに近い。下界は $n^2$ までで、$h>1$ の $n^{h+1}$ は出ない。言語であり変換ではない。 | https://doi.org/10.1016/S0019-9958(65)90399-2 ; Theorem 4, Corollary 4, §III.A | PDF 全文で確認 |
| Maass (1984), STOC 1984:401-408; Maass (1985), Trans. AMS 292(2):675-693 | STOC 要旨: 追加の一方向入力テープを持つ 1 テープ機械について二次下界を与え、2 テープから 1 テープへの模擬の二次下界を導く。AMS 版の zbMATH レビュー: Theorem 2.1 は一方向入力・1 作業テープの決定性機械で対称語に $\Omega(n^2)$、Theorem 3.3 は非決定性で $\Omega(n^2/(\log^2 n\log\log n))$。 | 一方向入力テープを持つモデルであり、入力が作業テープに初期配置される本研究のモデルとは異なる。二次までで、$h>1$ の $n^{h+1}$ はない。 | https://doi.org/10.1145/800057.808706 ; https://doi.org/10.1090/S0002-9947-1985-0808746-4 ; Theorem 2.1, 3.3（zbMATH） | STOC PDF の要旨・緒言、MaRDI 上の zbMATH レビューで確認。AMS 本文は未確認 |
| Rabin (1963), Israel J. Math. 1(4):203-211 | Maass (1984) の記述: 実時間で動く決定性 2 テープ機械の中に、実時間の決定性 1 テープ機械では模擬できないものがある。 | 実時間の分離であり、二次下界や同時線形空間の下界ではない。 | https://doi.org/10.1007/BF02759719 ; Maass (1984) 緒言経由 | 間接（Maass STOC PDF）。Rabin 本文未確認 |
| Li and Vitányi (1988), Information and Computation 78(1):56-85 | 一方向入力を持つ off-line 機械の模擬の下界。検索スニペットでは「Simulating 2 tapes by 1 tape requires $\Omega(n^2/(\log\ldots))$」（Section 3.3）とある。 | 一方向入力モデル。対数因子付き。入力初期配置の 1 テープモデルではなく、$h>1$ の下界でもない。 | https://doi.org/10.1016/0890-5401(88)90003-X ; Section 3.3 | 書誌は Crossref。本文未確認（検索スニペットのみ） |
| 導出（本ノート） | 空間 $S$ の多テープ機械の 1 テープ模擬は、各模擬ステップで $O(S)$ セルを走査すればよいので $O(TS)$ 時間。$T=n^h$, $S=O(n)$ なら $O(n^{h+1})$。 | 本研究の 1 テープ化の上界。$h=1$ では Hennie の $\Omega(n^2)$ と一致。$h>1$ では一致する下界なし。 | Hartmanis-Stearns (1965) Theorem 6 の証明の空間有界版 | 導出。論文としての明示的記述は未確認 |

## 4. 変換器と出力成長

**判定: 一般の polyregular 関数では、出力成長の次数と pebble 数は一致しない（level 1 を除く）。** Bojańczyk (2023) は成長 $O(n^k)$ と MSO 解釈の次元 $k$ の同値を示す一方、任意の $k$ に対し二次成長なのに $k$ 個以上の pebble を要する polyregular 関数を構成し、Lhote (2020) の Theorem 10 の誤りを明示的に訂正する。もっとも、制限された pebble 変換器（blind、last-pebble、comparison-free）では成長次数と入れ子深さが一致し、最小化が可能である（Douéneau-Tabot 2023; Nguyên, Noûs and Pradic 2021）。pebble 数の規約は文献でずれる（Bojanczyk 2023 脚注 1 はヘッドを 1 pebble に数える）。本研究の `depth_hierarchy` は、文法の出力長上界 $\mathrm{grammar\_work}(G)(2K(n+1))^d$ と $\binom{n}{h}$ を比べることで深さ $h$ を強制する。この議論は multi-stack 文法モデルに固有であり、pebble 変換器の最小化には移植できない。また認証済み RTG は逆像で正則性を保証しない。`counter_second` と `nonhalting_to_certification` は、認証済み深さ 1 文法の逆像の正則性や認証可能性が非停止問題を符号化することを示す。文脈自由・正則変換の最小化手法をそのまま持ち込めない。

| 文献 | 正確な主張 | 本研究との差 | 出典URL・定理番号 | 確認状況 |
|---|---|---|---|---|
| Bojańczyk, Kiefer and Lhote (2019), ICALP 2019, LIPIcs 132:106:1-106:14 | Theorem 7: string-to-string MSO 解釈（出力位置を入力位置の $k$ 組で表す）は polyregular 関数とちょうど一致する。したがって polyregular 関数は合成で閉じる。 | 論理・変換器モデルであり、線形空間機械や認証文法ではない。出力は多項式長。pebble 最小化は主張しない。 | https://doi.org/10.4230/LIPIcs.ICALP.2019.106 ; Theorem 7 | PDF 全文で確認 |
| Bojańczyk (2022), LICS 2022:1-27 | 要旨: polyregular 関数の 5 つの同値な定義と最近の結果のサーベイ。決定問題と部分クラスも扱う。 | サーベイであり、本研究の文法モデルとの同値や包含関係は扱わない。 | https://doi.org/10.1145/3531130.3533326 ; 要旨 | 要旨（OpenAlex）のみ |
| Bojańczyk (2023), LICS 2023:1-13 | 要旨: polyregular 関数の出力長が $O(n^k)$ であることと、次元 $k$ の MSO 解釈で定義できることは同値。pebble 変換器ではこれが成り立たず、任意の $k$ に対し二次成長で $k$ 個以上の pebble を要する関数がある。Theorem 3.3。本文は Lhote (2020) の Theorem 10 の誤りを訂正すると明記。 | 成長と pebble の非一致。本研究の深さ下界は文法の出力長上界から出るが、pebble 変換器には同様の下界定理がない。 | https://doi.org/10.1109/LICS56636.2023.10175808 ; Theorem 2.3, 3.3, 要旨 | arXiv:2212.11631 と OpenAlex 要旨で確認 |
| Lhote (2020), LICS 2020:703-712 | 要旨（当時）: polyregular 関数が正則であることと出力が線形であることは同値。2 pebble と二次、3 pebble と三次も同値で、最小 pebble 数を計算できると主張。 | 一般の pebble 変換器については Bojańczyk (2023) が誤りを明記。確立した結果として引用してはならない。level 1（正則）の部分は残る。 | https://doi.org/10.1145/3373718.3394804 ; Theorem 10（Bojańczyk 2023 が言及） | 要旨（OpenAlex）と Bojańczyk (2023) の訂正で確認。原文 Theorem 10 は未確認 |
| Douéneau-Tabot (2023), FoSSaCS 2023, LNCS 13992:436-455 | 要旨: blind pebble 変換器と last-pebble 変換器では、再帰高さの最小化が計算可能。出力が線形・二次・三次なら再帰高さを 1, 2, 3 にできる。この性質は 2 個以上の mark を見る機械では失敗する。 | 制限モデルでのアルゴリズム。本研究の文法深さの最小化アルゴリズムはなく、逆に最小化・認証の決定不能性が導かれる（`counter_second`）。 | https://doi.org/10.1007/978-3-031-30829-1_21 ; 要旨 | 要旨（OpenAlex）と arXiv:2210.02426 冒頭で確認。定理番号未確認 |
| Kiefer, Nguyên and Pradic (2023), arXiv:2301.09234 | 要旨: 二次成長の polyregular 関数で 3 pebble を要するものを初等的方法で示す。任意の $k$ に対し二次成長で、$k$ 重合成の macro tree transducer の出力言語と異なる出力言語を持つ関数が存在し、$k$-pebble 変換器では計算できない。 | 出力言語による下界。本研究の深さ階層は出力長による下界であり、モデルも文法である。逆像の正則性を仮定しない。 | https://doi.org/10.48550/arXiv.2301.09234 ; 要旨 | arXiv 要旨で確認。定理番号未確認 |
| Nguyên, Noûs and Pradic (2021), ICALP 2021, LIPIcs 198:139:1-139:20 | 要旨: comparison-free polyregular 関数を導入し、pebble 変換器の制限モデルなど複数の同値な定義を与える。polyregular の真部分クラス、HDT0L と比較不能、通常の合成で閉じるが「map」では閉じない。comparison-free pebble minimization を満たす。本文 Theorem 7.1。 | 制限クラスであり、本研究の multi-stack 文法とはモデルが違う。一般の pebble 変換器の最小化ではない。 | https://doi.org/10.4230/LIPIcs.ICALP.2021.139 ; Theorem 7.1 | 要旨と PDF 冒頭で確認 |
| 本研究 `depth_hierarchy` / `counter_second` / `nonhalting_to_certification` | `subset_minimal`: 長さ $\binom{n}{h}$ の出力を生成する認証済み文法は深さ $h$ 以上。`counter_second`: 認証済み深さ 1 の one-bit 文法 `bit_index a` について、出力 `[True]` の逆像（unary 言語）の正則性が最終沈黙と同値。`nonhalting_to_certification`: 深さ 1 の trap 文法の認証が、番号付き 4 カウンタプログラムの 0 上での非停止と同値。 | 出力成長から深さを強制できるのは本モデルの性質。逆像の正則性は保たれず、最小化・認証の決定不能性が伴う。 | `research/arithmetic/Depth_Hierarchy.thy`:239, 249; `research/reductions/Index_Set_Reductions.thy`:15; `research/reductions/Counter_Program_Codes.thy`:39 | ソースで確認 |

## 5. 論文の位置づけ（草案、箇条書き）

- 主定理: 認証済み RTG の反復深さ $h$ は、有限制御多スタック機械の時間指数 $h$ と段階ごとに一致する。空間乗数 $K$ を双方向で保存し、高さは厳密に $K(n+1)-2$、操作数は $c(n+1)^h$。$h\ge 0$ を扱い、単一ルール正規形を持つ。Isabelle/HOL で証明済み。
- 既知の類別: 関数に対する同時時間 $O(n^h)$・線形空間の再帰深さ別特徴付けは Covino-Pani (2002) Thm 25（$q=1$）と Covino-Pani-Caporaso (2000) Thm 1 にある。時間指数を入れ子深さに一致させる点は Leivant (1995; Marion 2009 p. 6 の記述)、Marion (2009) Thm 4.6、Avanzini-Eguchi-Moser (2015) にもある。したがって「初めての特徴付け」ではなく、同時線形空間で空間乗数 $K$ を保存する認証文法・単一ルール正規形・厳密資源対応・機械検証・階層・CommonMark が貢献。
- 構文的測度との差: Kristiansen-Niggl の $\mu$-measure や Caporaso の loop-depth は多項式全体を Grzegorczyk クラスにまとめる。本研究は $h$ ごとに多項式次数を分け、空間乗数を保存する。
- 階層: 深さ階層の厳密性は出力長 $\binom{n}{h}$ による関数の分離。言語に対する $\mathrm{DTISP}(n^h,n)$ の厳密な時間階層は未解決（Fish et al. 2015 が固定空間時間階層を未解決と明記）。C4 は変換の階層として提示する。
- 1 テープ: $h=1$ の指数 1 の損失は Hennie (1965) の二次下界と Hartmanis-Stearns (1965) の二次模擬で一致する。$h>1$ は $O(n^{h+1})$ の上界のみで、対応する下界は未解決。
- 変換器: polyregular では成長次数と pebble 数が level 1 を除き一致しない（Bojańczyk 2023）。Lhote (2020) の一般 pebble minimization は訂正済み。本研究の深さ下界は文法モデル固有で、逆像の正則性も保証しない。
- 事例: CommonMark 0.31.2 の認証文法は深さが 2 以上 $D$ 以下。深さ $D$ から時間 $O(n^D)$ の機械が得られるが、CommonMark の最小深さや厳密な時間指数は主張しない。英語仕様への適合証明でもない。
- 検証形態: 主要な既存結果は紙上の定理であり、本研究は同等の資源対応を Isabelle/HOL で機械検証した点が異なる。

## 6. 論文が主張してはならないこと

- 「RTG の深さによる $\mathrm{DTISP}(n^h,n)$ の特徴付けは新規」: クラスレベルの同値は Covino-Pani (2002) と Covino-Pani-Caporaso (2000) に既にある。新規性は認証文法、空間乗数保存、厳密高さ、単一ルール正規形、階層、CommonMark、機械検証に限定する。
- 「多項式時間の水準をループ・再帰の入れ子で特徴付けた最初の結果」: Leivant (1995) が入れ子再帰の次数で $\mathrm{DTIME}(n^k)$ を捉え（Marion 2009 p. 6）、Marion (2009) Thm 4.6 が $I_k(W)=\mathrm{DTIME}(n^k)$ を示す。Avanzini-Eguchi-Moser (2015)、Kristiansen-Niggl (2004)、Caporaso (1996) もある。少なくとも「初めて」とは書かない。
- 「深さ階層は言語クラス $\mathrm{DTISP}(n^h,n)$ の厳密性を示す」: `depth_hierarchy` の証人は出力長 $\binom{n}{h}$ の関数。言語の出力長は有界なので同じ議論は使えない。言語階層は未解決（Fish et al. 2015）。
- 「一般の polyregular 関数では出力成長の次数が pebble 数と一致する」: Bojańczyk (2023) の反例がある。level 1 と制限モデル（blind、last-pebble、comparison-free）だけが一致する。
- 「Lhote (2020) により一般の pebble 変換器の最小化が可能」: Bojańczyk (2023) が Theorem 10 の誤りを明記している。
- 「$h>1$ で 1 テープ化に $\Omega(n^{h+1})$ の下界がある」: 既知の明示的下界は二次まで。$O(n^{h+1})$ は上界であり、Hartmanis-Stearns (1965) の問 2 は未解決。
- 「$h=1$ の二次下界が出力長だけで出る」: 出力長は $n$ 程度。二次下界は Hennie (1965) 型の言語・交差列の議論による。`research/one_tape` の証明内容を確認して記述する。
- 「多スタック機械の定理が通常のオフライン多テープ変換器をすでに含む」: `research/offline` の現状を確認し、C3 が完了するまでは条件付きで書く。
- 「認証文法の最小深さや認証可能性が計算可能」: `counter_second` と `nonhalting_to_certification` は非停止問題を含む。決定可能とは書かない。
- 「認証済み RTG は逆像で正則性を保つ」: `counter_second`、`paired_second` により正則性が算術的述語を符号化する。保たない。
- 「CommonMark の時間指数は $D$ で厳密」: 得られるのは上界 $O(n^D)$。最小深さと厳密な時間指数は未確定。
- 「Grandjean や Immerman/Grädel の論理的特徴付けが決定的 $\mathrm{DTIME}(n^h)$ を捉える」: Grandjean は非決定性 $\mathrm{NTIME}(n^d)$ を $\log^2 n$ の差で挟む。Immerman/Grädel は P/PSPACE/LOGSPACE などのクラス全体。
- 「Kristiansen-Niggl や Hofmann が個別の多項式次数 $h$ を特徴付ける」: Kristiansen-Niggl は $E^{n+2}$、Hofmann は $O(2^{p(n)})$ と P。次数別ではない。
- 「本研究のクラスと polyregular 関数の包含関係が確定している」: 本ノートでは包含関係を証明していない。両者の関係を主張するなら別途証明が必要。
