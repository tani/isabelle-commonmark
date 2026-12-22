theory Witness
  imports Convert.Converter Correspondence.Equivalence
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

lemmas block_simps = bc_line_def bc_general_def bc_underlined_def bc_is_para_def
  bc_start_def bc_keep_def bc_term_eff_def bc_flag_def bc_rest_def bc_ind_def
  bc_blank_def bc_thematic_def bc_marker_def ascii_digit_def bc_item_def bc_term_def
  bc_quote_def bc_atx_def bc_fence_open_def no_html nums

lemma start_line:
 "bc_line (BCfg [BFDoc []] BLNone []) (a # r) =
  BCfg [BFDoc []] (BLPara [a # r]) []"
 "bc_line (BCfg [BFDoc []] BLNone []) (scalar_of 91 # r) =
  BCfg [BFDoc []] (BLPara [scalar_of 91 # r]) []"
 by (simp_all add: block_simps Let_def)

lemma next_line:
 "bc_line (BCfg [BFDoc []] (BLPara ls) []) (a # r) =
  BCfg [BFDoc []] (BLPara ((a # r) # ls)) []"
 by (simp add: block_simps bc_underline_def Let_def)

definition simple where "simple xs \<longleftrightarrow> (\<forall>x\<in>set xs. x \<in> {a,b,scalar_of 100})"

lemma scan_clean:
 "(\<forall>x\<in>set xs. point x \<notin> {0,10,13}) \<Longrightarrow>
  scan_lines (xs @ ys) buf acc = scan_lines ys (rev xs @ buf) acc"
 by (induction xs arbitrary: buf) auto

lemma plain_block:
 assumes "simple r"
 shows "read_blocks (normalize (a#r)) = ([Paragraph (a#r)],[])"
proof -
 have sc: "\<forall>x\<in>set (a#r). point x \<notin> {0,10,13}" using assms by (auto simp: simple_def nums)
 have nm: "normalize (a#r) = [a#r]" using scan_clean[OF sc, of "[]" "[]" "[]"]
   by (simp add: normalize_def del: scan_lines.simps(2))
 have dh: "dropWhile horizontal (rev r @ [a]) = rev r @ [a]"
   using assms by (cases r rule: rev_cases) (auto simp: simple_def nums)
 have rd: "read_defs (a#r) = ([],a#r)"
   by (subst read_defs_def, subst rd_defs.simps) (simp add: rd_def_def rd_label_scan_def nums)
 show ?thesis by (simp add: nm read_blocks_def bc_blocks_def start_line bc_close_leaf_def
    bc_ptext_def dh rd)
qed

lemma text_join: "cvr_text (x@y) z = cvr_text y (cvr_text x z)"
 by (simp add: cvr_text_def)

lemma no_merge: "cvr_inlines False (cvi_cons x xs) z = cvr_inlines False xs (cvr_inline False x z)"
 by (cases x; cases xs; simp add: cvi_cons_def text_join split: inline.splits)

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

definition emits where
 "emits refs s y \<longleftrightarrow> (\<forall>q acc. \<exists>xs. cvi_run refs q s acc [] = rev (map Node xs) @ acc \<and>
       (\<forall>z. cvr_inlines False (cvi_merges xs) z = rev y @ z))"

lemma emit_empty: "emits refs [] []"
 unfolding emits_def by (intro allI exI[of _ "[]"]) (simp add: cvi_unwind_def)

lemma emit_step:
 assumes "s \<noteq> []" "\<And>q acc. cvi_step refs q s acc [] = (p, t, Node x # acc, [])"
 "\<And>z. cvr_inline False (cvi_merge x) z = rev u @ z"
 "emits refs t v"
 shows "emits refs s (u@v)"
proof (unfold emits_def, intro allI)
 fix q acc
 obtain xs where eq: "cvi_run refs p t (Node x#acc) [] = rev (map Node xs) @ (Node x#acc)"
   "\<forall>z. cvr_inlines False (cvi_merges xs) z = rev v @ z"
   using assms(4) unfolding emits_def by blast
 have run: "cvi_run refs q s acc [] = cvi_run refs p t (Node x#acc) []"
   using assms(1,2) by (cases s) (simp_all only: cvi_run.simps prod.case, auto)
 show "\<exists>xs. cvi_run refs q s acc [] = rev (map Node xs) @ acc \<and>
       (\<forall>z. cvr_inlines False (cvi_merges xs) z = rev (u@v) @ z)"
   by (rule exI[of _ "x#xs"]) (simp add: no_merge run eq assms(3) del: cvi_run.simps)
qed

definition para where "para y = ascii ''<p>'' @ y @ ascii ''</p>'' @ [lf]"
lemma convert_emit:
 assumes "read_blocks (normalize x) = ([Paragraph s],refs)" "emits refs s y"
 shows "convert x = para y"
proof -
 obtain xs where eq: "cvi_run refs None s [] [] = rev (map Node xs) @ []"
   "\<forall>z. cvr_inlines False (cvi_merges xs) z = rev y @ z"
   using assms(2) unfolding emits_def by blast
 show ?thesis
   by (simp add: convert_def parse_doc_def assms(1) parse_inlines_def eq resolve_nodes
    emit_doc_def para_def cvr_eol_def cvr_nl_def cvr_lit_def cvr_put_def cvr_line_def cvr_fresh_def)
qed

lemma simples [simp]:
 "simple []" "simple (x#xs) = (x\<in>{a,b,scalar_of 100} \<and> simple xs)"
 "simple (xs@ys) = (simple xs \<and> simple ys)" "simple (replicate n b)"
 by (auto simp: simple_def)

lemma txt_lb: "simple s \<Longrightarrow> cvr_text s z = rev s @ z"
 unfolding cvr_text_def
 by (induction s arbitrary: z) (auto simp: cvr_text_char_def nums Let_def)

lemma code: "simple s \<Longrightarrow> cvi_code_text s = s"
proof -
 assume h: "simple s"
 have "map (\<lambda>c. if c = cvi_lf then cvi_sp else c) s = s"
   using h by (induction s) (auto simp: cvi_defs)
 with h show ?thesis by (cases s) (auto simp: cvi_code_text_def Let_def cvi_defs)
qed

lemma emit_a: "emits refs r y \<Longrightarrow> emits refs (a#r) (a#y)"
 by (rule emit_step[where u="[a]" and v=y and x="Text [a]" and p="Some a" and t=r, unfolded append_Cons append_Nil])
    (simp_all add: cvi_step_def cvi_lex_def cvi_text_def cvi_defs nums txt_lb)

section \<open>Reading the specification relationally\<close>

text \<open>The theorems of this session are stated for any relation that is
equivalent to @{const commonmark}. The converter is only a convenient
witness: by @{thm commonmark_convert} the specification is functional and
agrees with it.\<close>

lemma spec_self: "commonmark x (convert x)"
  by (simp add: commonmark_convert)

definition spec_preimage :: "html set \<Rightarrow> source set" where
  "spec_preimage R = {x. \<exists>y. commonmark x y \<and> y \<in> R}"

lemma spec_preimage_eq: "spec_preimage R = convert -` R"
  by (auto simp: spec_preimage_def commonmark_convert)

end
