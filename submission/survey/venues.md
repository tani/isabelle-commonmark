# 投稿先の比較（2027〜2028）

調査日: 2026-12-25。締切はすべて AoE（指定があるもの）。日付は公式 CFP から取得し、未発表は「未発表」と書く。各会議の AI 規定は原文を引用する（節末に全文）。

## 判定

- **第一候補は ITP 2027**（要旨 2027-02-08、本文 2027-02-15、2027-08-03〜06、Glasgow）。LIPIcs 16 頁（参考文献除く）、軽量二重盲検、匿名化した形式化ソースの添付が期待され、C1–C7 の形式化と C8 の実証がそのまま評価軸に一致する。唯一の大きな制約は、AI 開示を本文に含め頁数に算入する点と、実質的な AI 生成文を禁止する点。
- 理論寄りの代替は **LICS 2027**（2027-01-21、22 頁、単盲検）、**ICALP 2027 Track B round 2**（2027-02-10、頁制限なし、匿名、AI methodology 節と AI 査読許可が必須）、**FSCD 2027**（2027-04-26、15 頁）、**DLT 2027**（2027-03-25、LNCS 12 頁）、**CSL 2028**（未発表）。C1–C5・C7 の定理は合うが、C8 の実験・artifact の比重は小さい。
- 形式手法・形式化寄りの代替は **CPP 2028**（未発表、前回 CPP 2027 は 2026-09-10 本文）、**FM 2027**（2027-04-15、LNCS 15 頁、二重匿名）、**CICM 2027**（2027-03-24、LNAI 15 頁＋参考文献）、**CAV 2027**（2027-01-20、LNCS 18 頁）。ITP に落ちた場合の次点は FM 2027 か CICM 2027、CPP 2028 は時期が合えば本命級。
- **DocEng 2027**（2027-04-20、ACM 10 頁）は文書工学の応用会場で、C7 の Markdown 複雑性・C8 の実装は合うが、定理証明の新規性は伝わりにくい。**MFCS 2027** は公式 CFP 未発表（理論寄り、形式化の評価は薄い）。
- 締切順: CAV 2027（1/20）、LICS 2027（1/21）、ICALP Track B round 2（2/10）、ITP 2027（2/15）、CADE 2027（2/22）、CICM 2027（3/24）、DLT 2027（3/25）、FM 2027（4/15）、DocEng 2027（4/20）、FSCD 2027（4/26）、MFCS 2027（未発表）、CPP 2028（未発表）、CSL 2028（未発表）。
- AI 規定の厳しさ: ITP 2027 が最も厳しく、本文への開示（頁数算入）と実質的な AI 生成文の禁止がある。LICS 2027 は末尾見出しでの開示、ICALP 2027 Track B は AI methodology 節と AI 査読許可、FM 2027 は本文末の宣言、DLT 2027 は参考文献直前の「Declaration of use of Generative AI」節を要求。ACM 系（CPP・DocEng）は ACM ポリシー参照、Springer 系（FM・CAV・DLT・CICM）は出版社ガイドライン参照だが、ACM と Springer の本文は 403/503 で取得できなかった（後述）。

## 比較表

| 会議 | 締切 | 形式・頁数 | 匿名性 | 補足資料 | 生成AIの規定 | 適合度と理由 | 出典URL |
|---|---|---|---|---|---|---|---|
| **ITP 2027**（第18回、2027-08-03〜06、University of Strathclyde） | 要旨 2027-02-08、本文 2027-02-15（AoE） | LIPIcs `lipics-v2021` v2021.1.3。regular ≤16 頁（参考文献除く、付録なし）、short ≤6 頁（参考文献除く、副題 "Short paper"、付録なし） | lightweight double-blind（匿名オプション、自己引用は第三人称） | 匿名化した検証可能な証拠（形式化ソース）の添付が期待される。本文からの相互参照を推奨 | 実質的な AI 利用の開示が必須で、本文に含め頁数に算入。実質的な AI 生成文は禁止（原文引用を参照） | **◎ 第一候補**。C1–C7 の形式化、C8 の artifact が評価軸に一致。16 頁に収める必要。short paper 6 頁も可 | [CFP](https://itp-conference-2027.github.io/call-for/papers.html) |
| **LICS 2027**（第42回、2027-06-21〜24、Montréal） | タイトル・要旨 2027-01-14、本文 2027-01-21（AoE）。採録後 1 週間以内に arXiv 公開必須 | LIPIcs。22 頁（参考文献除く）。明確に印をつけた付録可（査読者の裁量） | single-blind（2027 年から。匿名化しない） | 付録可。コード・artifact の規定は CFP に明文なし（未確認） | 実質的な AI 利用は論文末尾（参考文献の前）の明確な見出しで開示。軽微な編集は不要 | ○ C1–C5・C7 の理論（論理・オートマトン・計算量）に合う。C8 の実験は評価軸から外れやすい。単盲検、22 頁 | [CFP](https://lics.siglog.org/lics27/cfp.php) |
| **CPP 2028**（CPP 2027 の次回） | 未発表（CPP 2027 は要旨 2026-09-03、本文 2026-09-10） | 未発表（前回 CPP 2027: ACM `acmart` `sigplan,10pt,anonymous,review`、12 頁（表・図含む、参考文献・付録除く）） | 未発表（前回: lightweight double-blind） | 未発表（前回: 匿名 supplementary archive を強く推奨、URL 不可） | 未発表（前回 CPP 2027 は ACM ポリシーに従う。ACM 本文は 403 で未取得） | ○ 形式化・証明の主要会場。ITP に次ぐ適合。9 月頃の締切が見込まれるが未発表 | [シリーズ](https://sigplan.github.io/Conferences/CPP) / [CPP 2027](https://popl27.sigplan.org/home/CPP-2027) |
| **FSCD 2027**（第12回、2027-08-23〜26、Nijmegen、CADE と併設） | 要旨 2027-04-19、本文 2027-04-26（AoE） | LIPIcs。regular 15 頁（参考文献・付録除く）、system description 15 頁（参考文献除く） | CFP に記載なし（未確認） | 付録は査読者の裁量。ソフトウェア・データが関連する場合はリンク必須 | CFP に明文なし。LIPIcs の GenAI 方針が適用される（推論） | ○ C1–C5（書換え・文法・計算量）と C7 の認証。C8 の実験は比重小。15 頁 | [CFP](https://fscd-cade.science.ru.nl/calls/papers-fscd) |
| **MFCS 2027**（第52回） | 未発表（Confu の予測は 2027-04-23 ±1 週。非公式） | 未発表（2026 は LIPIcs・single-blind との検索結果。公式未確認） | 未発表 | 未発表 | 未発表 | △ 理論（階層・下界・オートマトン）には合うが、形式化・artifact の評価はない。C8 は不利 | [Confu 予測](https://confu.org/MFCS/2027/) |
| **CADE 2027**（第31回、2027-08-22〜25、Nijmegen） | 要旨 2027-02-15、本文 2027-02-22（AoE） | LIPIcs。regular 16 頁（参考文献除く、付録可）、short 10 頁（参考文献除く） | single-blind | 理論証明の付録可。ソフトウェア・データのリンク必須 | 実質的な AI 利用は LIPIcs の AI 方針に従い開示（原文引用を参照） | △ 自動推論寄り。形式化・検証ツールのケーススタディとして C1–C7・C8 は可。short 10 頁 | [CFP](https://fscd-cade.science.ru.nl/calls/papers-cade) |
| **CICM 2027**（第20回、2027-07-19〜23、Erlangen） | 要旨 2027-03-14、本文 2027-03-24。presentation-only 2027-05-19 | Springer LNAI（confirmed）。regular 15 頁＋参考文献、project/survey 15 頁＋参考文献、system/dataset 4–5 頁＋参考文献、WIP 2 頁＋参考文献（proceedings なし） | CFP に記載なし（未確認） | ソフトウェア・データが関連する場合はリンク必須 | CFP に明文なし。Springer LNAI の出版社方針（本文は 503 で未取得） | ○ 形式化・ケーススタディ・システム記述。C7 の CommonMark 形式化と C8 の実装を「方法・システムの新規性」として説明する必要。15 頁＋参考文献 | [CFP](https://cicm-conference.org/2027/cicm.php?event=&menu=cfp) |
| **FM 2027**（第28回、2027-10-18〜22、Athens） | 要旨 2027-04-08、本文 2027-04-15（AoE） | Springer LNCS。regular 15 頁（参考文献・付録除く）、long tool 15 頁、case study 15 頁、short 6 頁 | Regular Paper と work-in-progress Short Paper は double-anonymous。Long Tool、Case Study、tool demonstration Short は single-anonymous | 頁制限を超える付録は査読者の裁量、採録時は proceedings に含まれない。採録後に artifact evaluation へ招待 | 本文末・参考文献の前に、研究・執筆での generative AI/LLM 利用の宣言が必須（原文引用を参照） | ○ 形式手法と実務的関連（C7・C8）を評価。理論的下界はやや弱い。15 頁 | [CFP](https://conf.researchr.org/track/fm-2027/fm-2027-event-track-fm2027) |
| **CSL 2028**（第36回） | 未発表（CSL 2027 は 2026-07-15 本文） | 未発表（CSL 2027 基準: LIPIcs 15 頁（付録・参考文献除く）、double-blind） | 未発表（CSL 2027 は double-blind） | 未発表（CSL 2027 は研究 artifact の提出が必須で、generative tools の開示文書が必要） | 未発表（CSL 2027 は LIPIcs 方針に従い、artifact の generative tool 開示を要求） | △/○ 論理・計算量・オートマトン。C1–C5・C7 に合う。締切・会期未発表 | [CSL 2027](https://csl2027.github.io/) / [EACSL](https://www.eacsl.org/csl-conferences/) |
| **ICALP 2027 Track B（Round 2）**（Kraków） | 2027-02-10（AoE）。rebuttal 2027-04-01〜05、通知 2027-04-20 | 頁制限なし。LIPIcs 推奨、PDF、11pt 単欄。タイトルページ後の最初の 10 頁で貢献・鍵技術・概念を提示。証明必須。残りは査読者の裁量 | 投稿時匿名。議論中必要なら開示、決定後 single-blind | full version 推奨。付録・証明は査読者の裁量。rebuttal あり | AI methodology 節が必須（未使用でもその旨を記載）。投稿条件として AI 支援査読を許可する必要。著者・PC・査読者の AI 利用は可 | ○ C1–C5・C7 の理論（オートマトン、論理、計算量）。C8 の実験は中心でない。頁制限なし | [CFP](https://2027.icalp.org/track-b) |
| **DocEng 2027**（第27回、2027-08-24〜27、Calgary） | full: abstract 2027-04-13、manuscript 2027-04-20（AoE）。short/demo: abstract 2027-05-28、manuscript 2027-06-04 | ACM `acmart` `sigconf,review`。full ≤10 頁、short ≤5 頁、demo ≤2 頁 abstract | single-blind | `aux`/`auxiliary` zip に code・data・README を入れ ACM DL に掲載可（full/short）。demo は `sup`/`supplementary` | CFP に明文なし。ACM Publications Policies に従う（ACM 本文は 403 で未取得） | △ 文書工学・応用。C7 の Markdown 複雑性と C8 の実装は合うが、定理証明の新規性は伝わりにくい。10 頁 | [CFP](https://www.documentengineering.org/doceng2027/cfp) / [提出](https://www.documentengineering.org/doceng2027/submission) |
| **CAV 2027**（第39回、2027-07-19〜23、Amsterdam） | 2027-01-20（AoE） | Springer LNCS。regular/tool 18 頁（投稿時、カメラ可 20 頁）、application/industrial/case study 10 頁（投稿時、カメラ可 12 頁）。参考文献・付録・data availability statement・AI declaration を除く | regular は double-blind。tool と application は single-blind | 明確に印をつけた付録可（査読者に義務なし）。artifact evaluation: regular は任意、tool は必須 | CFP に引用可能な規定文なし。「Springer's guidelines regarding AI Authorship」を参照。Springer 本文は 503 で未取得。AI declaration は頁数から除外 | △ 検証・自動解析。C1–C5・C7 の検証は合うが、CAV のツール発表とはやや違う。regular 18 頁 | [CFP](https://conferences.i-cav.org/2027/cfp/) |
| **DLT 2027**（第31回、2027-07-27〜30、Saskatoon） | 2027-03-25 | Springer LNCS。12 頁（参考文献除く）。省略証明は 4 頁以内の付録または安定リンク | CFP に記載なし（未確認） | 短い付録（≤4 頁）または preprint へのリンク | 参考文献の直前に「Declaration of use of Generative AI」節が必須。Springer の generative AI 方針に適合しない投稿は拒否され得る（原文引用を参照） | ○ 形式言語・変換器。C1–C5・C7 に合う。12 頁は C8 には厳しい。LNCS | [CFP](https://www.cs.usask.ca/DLT2027/call-for-papers/) |

## 生成 AI 規定の原文引用

### ITP 2027

> The policy for ITP 2027 is that *all AI use must be critically reviewed and verified by humans, and any substantive use must be disclosed*. The AI use disclosure should be *part of the paper’s main text and is included in the page limit*. Submissions that violate this policy may be rejected without review.

> For the *submissions’ text*, ITP papers may not include substantial passages of AI generated text. GenAI may be employed for author-reviewed copy-editing and typesetting, e.g., authors may use AI to typeset diagrams, render formal code (e.g., as Latex math), fix typos and language issues, and obtain feedback on a draft, as long as the result is reviewed by the authors. Following the [policy of our publisher LIPIcs](https://drops.dagstuhl.de/docs/gen-ai), substantial use for these purposes must be disclosed.

> We permit use of GenAI for the *development of formalizations and of proof assistants’ tooling*, but note that any use of this technology for this purpose must be *explicitly and precisely disclosed as part of the research methodology*.

出典: [ITP 2027 CFP](https://itp-conference-2027.github.io/call-for/papers.html)

### LICS 2027

> Authors may use large language models (LLMs) and other generative AI tools when preparing their papers. Any substantive use, such as generating text, proofs, code, or ideas, must be disclosed in the paper, in a well-marked heading at the end of the paper (before references). Minor edits to the authors’ own text, such as correcting grammar or improving clarity, do not need to be disclosed.

出典: [LICS 2027 CFP](https://lics.siglog.org/lics27/cfp.php)

### CADE 2027

> The use of AI is allowed, provided the authors review the results. Substantial use of AI, such as generating text, proofs, code, or ideas, must be disclosed in accordance with the LIPIcs AI policy: https://drops.dagstuhl.de/docs/gen-ai

出典: [CADE 2027 CFP](https://fscd-cade.science.ru.nl/calls/papers-cade)

### FM 2027

> Authors are required to declare in a note placed at the end of the main text of the paper and before the references any use of generative AI or LLM systems in the conduct of their research and in the writing of their paper. Whatever the use, the authors remain responsible and accountable for all aspects of the contents of the paper.

出典: [FM 2027 Research Track](https://conf.researchr.org/track/fm-2027/fm-2027-event-track-fm2027)

### ICALP 2027 Track B

> For transparency, all papers must include an *AI methodology section* explaining how AI tools were used; if no AI tools were used, the section should say so. Reviews will likewise include a statement describing how, if at all, AI tools were used. Authors remain fully responsible for the correctness, originality, integrity, and presentation of their submissions, and reviewers remain fully responsible for their reviews and recommendations.

> As a condition of submission, *authors must permit AI-assisted reviewing* of their paper by PC members and reviewers (including the use of third-party AI services). The use of such tools is optional for PC members and reviewers; no reviewer is required to use them.

> Authors, PC members, and reviewers may use large language models (LLMs) and other *artificial intelligence (AI) tools*. Such tools may support research, exposition, correctness checks, comparison with previous work, and understanding technical aspects of a submission, but they must not replace human scientific judgment.

出典: [ICALP 2027 Track B](https://2027.icalp.org/track-b/)

### DLT 2027

> All papers must conform to the Policy on the Use of Generative AI, and to Springer’s Generative AI policy: https://group.springernature.com/gp/group/ai/ai-guidance-for-our-researchers-and-communities. Non-compliant submissions may result in rejection. Each submission must include a section entitled “Declaration of use of Generative AI” placed immediately before the references, where authors should briefly describe how Generative AI was used.

出典: [DLT 2027 CFP](https://www.cs.usask.ca/DLT2027/call-for-papers/)

### CPP 2027（CPP 2028 の参考）

> CPP will follow the ACM policy on the use of AI in preparing papers [...] Notably, authors can use AI tools in preparing their papers, with the conditions: - That these systems do not plagiarize, misrepresent, or falsify content in ACM submissions. - That the resulting work in its totality is an accurate representation of the authors’ underlying work and novel intellectual contributions and is not primarily the result of the tool’s generative capabilities. - That the authors accept responsibility for the veracity and correctness of all material in their Work

> Especially with the rapid growth in AI-assisted proofs and autoformalization, we expect that you, like us, are concerned about the volume and quality of papers submitted to CPP. We thus ask authors to strictly respect the above mentioned policies, as the PC is entitled to desk reject papers that fail them.

出典: [CPP 2027 CFP](https://popl27.sigplan.org/home/CPP-2027)

### CSL 2027（CSL 2028 の参考）

> Tools, including tools based on generative technology, cannot be listed as co-authors, and papers are expected to be written by their authors.

> If papers describe a research artifact such as software or formal proofs, the artifact needs to be submitted for review. All artifacts have to be accompanied by a disclosure statement, detailing any use of generative tools and the parts of the artefact to which this applies.

出典: [CSL 2027](https://csl2027.github.io/)

### LIPIcs（Dagstuhl Publishing）の GenAI 方針

ITP、CADE、FSCD、LICS、ICALP の LIPIcs 論文に適用される出版社方針（会議 CFP からの参照を確認）:

> General rule: All GenAI use must be critically reviewed and verified by humans, and authors remain responsible for the accuracy, traceability, and sourcing of all content.

> Any substantive use of Generative AI -- such as for generating text, analyzing data, creating images, or interpreting scientific findings -- must be fully disclosed.

> Examples of GenAI uses that are not permitted include: - generating references and citations, or - generating substantial text without review.

出典: [Dagstuhl Publishing GenAI Statement](https://drops.dagstuhl.de/docs/gen-ai)

### CAV 2027 / CICM 2027 / DocEng 2027 / MFCS 2027

- CAV 2027: CFP に規定文の引用はなく、「Note [Springer’s guidelines regarding AI Authorship](https://www.springer.com/gp/editorial-policies/artificial-intelligence--ai-/25428500)」とある。Springer のページは 503 で取得できなかった（未確認）。頁数から AI declaration を除外するとは明記されている。
- CICM 2027: CFP に AI 規定の明文なし。Springer LNAI の出版社方針（ページは 503 で未取得）。
- DocEng 2027: CFP に AI 規定の明文なし。「you and your co-authors are subject to all ACM Publications Policies」とある。ACM のポリシー本文は 403 で取得できなかった（未確認）。
- MFCS 2027: 公式 CFP 未発表。2026 の CFP の AI 規定は未確認。

## 未確認

- ACM のポリシー本文（`https://www.acm.org/publications/policies/frequently-asked-questions`、`new-acm-policy-on-authorship`）は 403。
- Springer の AI ポリシー本文（`https://link.springer.com/brands/springer/journal-policies`、`https://group.springernature.com/gp/group/ai/ai-guidance-for-researchers-editors-reviewers`、CAV が指す `springer.com/gp/editorial-policies/artificial-intelligence--ai-/25428500`）は 503。
- MFCS 2027、CPP 2028、CSL 2028 の公式 CFP は未発表。
- CIAA 2027 は公式サイトがタイムアウトし、CFP 未確認。
- FSCD 2027・CICM 2027・DLT 2027 の匿名性の明記は CFP になく未確認。
- LICS 2027 のコード・artifact 規定は CFP に明文がなく未確認。
