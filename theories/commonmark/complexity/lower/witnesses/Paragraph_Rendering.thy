theory Paragraph_Rendering
  imports CommonMark.CommonMark
begin

section \<open>Paragraph and inline rendering lemmas\<close>

abbreviation a where "a \<equiv> scalar_of 97"
abbreviation b where "b \<equiv> scalar_of 96"
abbreviation cmark where "cmark \<equiv> scalar_of 99"
abbreviation lf where "lf \<equiv> scalar_of 10"
lemmas nums = point_scalar_of scalar_valid_def horizontal_def
lemma no_html:
  "html_start (a # xs) = None"
  "html_start (scalar_of 91 # xs) = None"
  by (cases xs; simp add: html_start_def hx_c1_def hx_c2_def hx_c3_def hx_c4_def
     hx_c5_def hx_c6_def hx_c7_def hx_prefix_def hx_lt_def hx_ch_def ascii_def
     hx_open_def hx_close_def split: list.splits)+

lemmas block_simps = bc_general_def bc_underlined_def bc_is_para_def
  bc_start_def bc_keep_def bc_term_eff_def bc_flag_def bc_rest_def bc_ind_def
  bc_blank_def bc_thematic_def bc_marker_def ascii_digit_def bc_item_def bc_term_def
  bc_quote_def bc_atx_def bc_fence_open_def no_html nums

lemma doc_step:
 assumes "continue_view leaf = None"
 shows "bc_step (BCfg [BFDoc []] leaf rf) l (bc_general (BCfg [BFDoc []] leaf rf) 1 (0,l))"
 by (rule bc_step_general[where j=1 and col=0 and xs=l]) (use assms in simp_all)

lemma start_step:
 "bc_step (BCfg [BFDoc []] BLNone []) (a # r) (BCfg [BFDoc []] (BLPara [a # r]) [])"
 "bc_step (BCfg [BFDoc []] BLNone []) (scalar_of 91 # r) (BCfg [BFDoc []] (BLPara [scalar_of 91 # r]) [])"
proof -
 have g: "bc_general (BCfg [BFDoc []] BLNone []) 1 (0, a # r) = BCfg [BFDoc []] (BLPara [a # r]) []"
   "bc_general (BCfg [BFDoc []] BLNone []) 1 (0, scalar_of 91 # r) =
    BCfg [BFDoc []] (BLPara [scalar_of 91 # r]) []"
   by (simp_all add: block_simps Let_def)
 show "bc_step (BCfg [BFDoc []] BLNone []) (a # r) (BCfg [BFDoc []] (BLPara [a # r]) [])"
   using doc_step[of BLNone "[]" "a # r"] unfolding g(1) by simp
 show "bc_step (BCfg [BFDoc []] BLNone []) (scalar_of 91 # r) (BCfg [BFDoc []] (BLPara [scalar_of 91 # r]) [])"
   using doc_step[of BLNone "[]" "scalar_of 91 # r"] unfolding g(2) by simp
qed

lemma next_step:
 "bc_step (BCfg [BFDoc []] (BLPara ls) []) (a # r) (BCfg [BFDoc []] (BLPara ((a # r) # ls)) [])"
proof -
 have g: "bc_general (BCfg [BFDoc []] (BLPara ls) []) 1 (0, a # r) =
    BCfg [BFDoc []] (BLPara ((a # r) # ls)) []"
   by (simp add: block_simps bc_underline_def Let_def)
 show ?thesis using doc_step[of "BLPara ls" "[]" "a # r"] unfolding g by simp
qed

definition simple where "simple xs \<longleftrightarrow> (\<forall>x\<in>set xs. x \<in> {a,b,scalar_of 100})"

lemma scan_clean:
 "(\<forall>x\<in>set xs. point x \<notin> {0,10,13}) \<Longrightarrow>
  scan_lines (xs @ ys) buf acc = scan_lines ys (rev xs @ buf) acc"
 by (induction xs arbitrary: buf) auto

lemma close_para:
 "bc_close_to 1 (BCfg [BFDoc []] (BLPara [a # r]) []) = BCfg [BFDoc [Paragraph (a # r)]] BLNone []"
 if "simple r" for r
proof -
 have dh: "dropWhile horizontal (rev r @ [a]) = rev r @ [a]"
   using that by (cases r rule: rev_cases) (auto simp: simple_def nums)
 have rd: "read_defs (a#r) = ([],a#r)"
   by (subst read_defs_def, subst rd_defs.simps) (simp add: rd_def_def rd_label_scan_def nums)
 show ?thesis by (simp add: bc_close_leaf_def bc_ptext_def dh rd)
qed

lemma plain_block:
 assumes "simple r"
 shows "bc_result (normalize (a#r)) [Paragraph (a#r)] []"
proof -
 have sc: "\<forall>x\<in>set (a#r). point x \<notin> {0,10,13}" using assms by (auto simp: simple_def nums)
 have nm: "normalize (a#r) = [a#r]" using scan_clean[OF sc, of "[]" "[]" "[]"]
   by (simp add: normalize_def del: scan_lines_simps(2))
 have run: "bc_run bc_init [a#r] (BCfg [BFDoc []] (BLPara [a#r]) [])"
   unfolding bc_init_def by (rule bc_run_line[OF start_step(1) bc_run_nil])
 show ?thesis using bc_result_intro[OF run close_para[OF assms]] by (simp add: nm)
qed


lemma resolve_nodes: "resolve_runs (map Node xs) = xs"
proof -
 have e: "ec_loop st EcIdle (map Node ys) = rev (map ec_inline st) @ ys" for st ys
 proof -
   have p: "ec_collect t zs = rev (map ec_inline t) @ zs" for t zs
     by (induction t arbitrary: zs) (simp_all)
   show ?thesis by (induction ys arbitrary: st) (simp_all add: p ec_inline_def)
 qed
 show ?thesis by (simp add: resolve_runs_def e)
qed

section \<open>Emitted bytes of an inline event word\<close>

text \<open>Output is read off the event word by @{const walk}. Inline events never
ask for a fresh line, so the freshness flag is irrelevant inside a paragraph.\<close>

definition ebytes :: "event list \<Rightarrow> html" where
 "ebytes es = concat (map (event_bytes False) es)"

lemma ebytes_simps [simp]:
 "ebytes [] = []" "ebytes (e # es) = event_bytes False e @ ebytes es"
 "ebytes (es @ fs) = ebytes es @ ebytes fs" "ebytes (map Verbatim s) = s"
 by (simp_all add: ebytes_def, induction s) simp_all

lemma stream_free:
 "(\<forall>x\<in>set xs. FreshLine \<notin> set (inline_events p x)) \<Longrightarrow> FreshLine \<notin> set (inline_stream p xs)"
 by (induction xs) auto

lemma inline_free: "FreshLine \<notin> set (inline_events p x)"
proof (induction x arbitrary: p rule: inline.induct)
 case (Emphasis xs)
 have "\<And>q. FreshLine \<notin> set (inline_stream q xs)" by (rule stream_free) (use Emphasis in blast)
 then show ?case by simp
next
 case (Strong xs)
 have "\<And>q. FreshLine \<notin> set (inline_stream q xs)" by (rule stream_free) (use Strong in blast)
 then show ?case by simp
next
 case (Link t xs)
 have "\<And>q. FreshLine \<notin> set (inline_stream q xs)" by (rule stream_free) (use Link in blast)
 then show ?case by (auto simp: title_events_def split: option.splits)
next
 case (Image t xs)
 have "\<And>q. FreshLine \<notin> set (inline_stream q xs)" by (rule stream_free) (use Image in blast)
 then show ?case by (auto simp: title_events_def split: option.splits)
qed (auto simp: image_iff)

lemma inline_free_stream: "FreshLine \<notin> set (inline_stream p xs)"
 by (rule stream_free) (simp add: inline_free)

lemma walk_free: "FreshLine \<notin> set es \<Longrightarrow> walk f es = ebytes es"
 by (induction es arbitrary: f) (auto, case_tac a, auto)

definition para where "para y = ascii ''<p>'' @ y @ ascii ''</p>'' @ [lf]"

lemma para_walk:
 "(\<And>xs. FreshLine \<notin> set (F xs)) \<Longrightarrow>
  walk True (block_stream F False [Paragraph ins]) = para (ebytes (F ins))"
 by (simp add: walk_append walk_free para_def event_fresh_def del: ebytes_simps(3))

lemma cons_events: "inline_stream p (cvi_cons x r) = inline_events p x @ inline_stream p r"
 by (cases x; simp add: cvi_cons_def split: list.split inline.split)

lemma stream_merge:
 "(\<forall>x\<in>set xs. \<forall>p. inline_events p (cvi_merge x) = inline_events p x) \<Longrightarrow>
  inline_stream p (cvi_merges xs) = inline_stream p xs"
 by (induction xs) (auto simp: cons_events)

lemma merge_events: "inline_events p (cvi_merge x) = inline_events p x"
 by (induction x arbitrary: p rule: inline.induct) (simp_all add: stream_merge)

lemma merges_events: "inline_stream p (cvi_merges xs) = inline_stream p xs"
 by (rule stream_merge) (simp add: merge_events)

lemma simples [simp]:
 "simple []" "simple (x#xs) = (x\<in>{a,b,scalar_of 100} \<and> simple xs)"
 "simple (xs@ys) = (simple xs \<and> simple ys)" "simple (replicate n b)"
 by (auto simp: simple_def)

lemma glyph_bytes: "simple s \<Longrightarrow> ebytes (map Glyph s) = s"
 by (induction s) (auto simp: simple_def event_text_def nums)

lemma glyph_rep: "c \<in> {a,b,scalar_of 100} \<Longrightarrow> ebytes (replicate n (Glyph c)) = replicate n c"
 by (induction n) (auto simp: event_text_def nums)

lemma simple_code_text: "simple s \<Longrightarrow> cvi_code_text s = s"
proof -
 assume h: "simple s"
 have "map (\<lambda>c. if c = cvi_lf then cvi_sp else c) s = s"
   using h by (induction s) (auto simp: cvi_defs)
 with h show ?thesis by (cases s) (auto simp: cvi_code_text_def Let_def cvi_defs)
qed

section \<open>Chains of local scan steps\<close>

text \<open>@{text "emits refs s y"}: from every scan configuration over @{text s}
whose bracket stack is empty there is a chain of local steps, as in
@{const cvi_runs}, whose pieces are plain nodes and whose events print as
@{text y}. The chain is assembled from step contracts only.\<close>

definition emits where
 "emits refs s y \<longleftrightarrow> (\<forall>q acc. \<exists>xs. cvi_runs refs q s acc [] (rev (map Node xs) @ acc) \<and>
       ebytes (inline_stream False xs) = y)"

lemma emit_empty: "emits refs [] []"
 unfolding emits_def by (intro allI exI[of _ "[]"]) (simp add: cvi_unwind_def)

lemma emit_step:
 assumes "s \<noteq> []" "\<And>q acc. cvi_move refs q s acc [] (p, t, Node x # acc, [])"
 "ebytes (inline_events False x) = u" "emits refs t v"
 shows "emits refs s (u@v)"
proof (unfold emits_def, intro allI)
 fix q acc
 obtain xs where eq: "cvi_runs refs p t (Node x#acc) [] (rev (map Node xs) @ Node x # acc)"
   "ebytes (inline_stream False xs) = v"
   using assms(4) unfolding emits_def by blast
 obtain c r where s: "s = c # r" using assms(1) by (cases s) auto
 have run: "cvi_runs refs q s acc [] (rev (map Node xs) @ Node x # acc)"
   unfolding s by (rule cvi_runs.step[OF assms(2)[of q acc, unfolded s] eq(1)[unfolded s]]) 
 show "\<exists>xs. cvi_runs refs q s acc [] (rev (map Node xs) @ acc) \<and>
       ebytes (inline_stream False xs) = u @ v"
   by (rule exI[of _ "x#xs"]) (use run eq(2) assms(3) in simp)
qed

lemma emit_a: "emits refs r y \<Longrightarrow> emits refs (a#r) (a#y)"
 by (rule emit_step[where u="[a]" and v=y and x="Text [a]" and p="Some a" and t=r, unfolded append_Cons append_Nil])
    (simp_all add: cvi_move_Cons cvi_lex_def cvi_text_def cvi_defs nums event_text_def)

lemma commonmark_emit:
 assumes "bc_result (normalize x) [Paragraph s] refs" "emits refs s y"
 shows "commonmark x (para y)"
proof -
 obtain xs where eq: "cvi_runs refs None s [] [] (rev (map Node xs) @ [])"
   "ebytes (inline_stream False xs) = y"
   using assms(2) unfolding emits_def by blast
 have f: "cvi_field refs s (cvi_merges xs)"
   unfolding cvi_field_def using eq(1) resolve_nodes by auto
 have c: "commonmark x (walk True (block_stream (inline_stream False) False [Paragraph (cvi_merges xs)]))"
   by (rule commonmark_paragraph[OF assms(1) f])
 have pw: "walk True (block_stream (inline_stream False) False [Paragraph (cvi_merges xs)]) = para y"
   using para_walk[where F="inline_stream False" and ins="cvi_merges xs", OF inline_free_stream]
   by (simp only: merges_events eq(2))
 show ?thesis using c unfolding pw .
qed

lemma convert_emit:
 assumes "bc_result (normalize x) [Paragraph s] refs" "emits refs s y"
 shows "convert x = para y"
 using commonmark_emit[OF assms] by (simp add: commonmark_convert)

section \<open>Reading the specification relationally\<close>

text \<open>The theorems of this session are stated for any relation that is
equivalent to @{const commonmark}. The converter appears only through
@{thm commonmark_convert}.\<close>

lemma spec_self: "commonmark x (convert x)"
  by (simp add: commonmark_convert)

definition spec_preimage :: "html set \<Rightarrow> source set" where
  "spec_preimage R = {x. \<exists>y. commonmark x y \<and> y \<in> R}"

lemma spec_preimage_eq: "spec_preimage R = convert -` R"
  by (auto simp: spec_preimage_def commonmark_convert)

end
