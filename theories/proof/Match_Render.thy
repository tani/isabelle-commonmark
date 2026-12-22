theory Match_Render
  imports CommonMark_Convert.Convert_Render CommonMark_Spec.Spec_Render
begin

section \<open>Correspondence of the serializer with the declarative HTML rendering rendering\<close>

subsection \<open>Lexical data\<close>

lemma cvr_nl_eq: "cvr_nl = cmr_lf"
  by (simp add: cvr_nl_def cmr_lf_def)

lemma cvr_lit_eq: "cvr_lit s acc = rev (ascii s) @ acc"
  by (simp add: cvr_lit_def cvr_put_def)

lemma cvr_text_char_eq: "cvr_text_char c acc = rev (cmr_html_char c) @ acc"
  by (simp add: cvr_text_char_def cmr_html_char_def cvr_lit_eq)

lemma cvr_text_eq: "cvr_text s acc = rev (cmr_esc_html s) @ acc"
  by (induction s arbitrary: acc) (simp_all add: cvr_text_def cmr_esc_html_def cvr_text_char_eq)

lemma cvr_octets_eq: "cvr_octets n = cmr_utf8 n"
  by (simp add: cvr_octets_def cmr_utf8_def)

lemma cvr_percent_eq: "cvr_percent acc b = rev (cmr_pct_byte b) @ acc"
  by (simp add: cvr_percent_def cmr_pct_byte_def cvr_hex_def cmr_hex_digit_def)

lemma cvr_percents_eq: "foldl cvr_percent acc bs = rev (concat (map cmr_pct_byte bs)) @ acc"
  by (induction bs arbitrary: acc) (simp_all add: cvr_percent_eq)

lemma cvr_url_safe_eq: "cvr_url_safe c = cmr_href_safe c"
  unfolding cvr_url_safe_def cmr_href_safe_def Let_def
  by (cases "ascii_alnum c") auto

lemma cvr_url_char_eq: "cvr_url_char c acc = rev (cmr_href_char c) @ acc"
  by (simp add: cvr_url_char_def cmr_href_char_def cvr_url_safe_eq cvr_lit_eq
      cvr_octets_eq cvr_percents_eq)

lemma cvr_url_eq: "cvr_url s acc = rev (cmr_esc_href s) @ acc"
  by (induction s arbitrary: acc) (simp_all add: cvr_url_def cmr_esc_href_def cvr_url_char_eq)

lemma cvr_digits_eq: "cvr_digits n ds = cmr_decimal n @ ds"
proof (induction n ds rule: cvr_digits.induct)
  case (1 n ds)
  show ?case
  proof (cases "n < 10")
    case True
    then show ?thesis by (simp add: cmr_decimal.simps[of n])
  next
    case False
    then show ?thesis using 1 by (simp add: cmr_decimal.simps[of n])
  qed
qed

lemma cvr_dec_eq: "cvr_dec n acc = rev (cmr_decimal n) @ acc"
  by (simp only: cvr_dec_def cvr_put_def cvr_digits_eq append_Nil2)

subsection \<open>Titles and inline content\<close>

lemma cvr_title_sound:
  "cmr_title t ti \<Longrightarrow> cvr_title t acc = rev ti @ acc"
proof (induction rule: cmr_title.induct)
  case (title_some t)
  then obtain a w where "t = a # w" by (cases t) auto
  with title_some show ?case by (simp add: cvr_title_def cvr_lit_eq cvr_text_eq)
qed (simp_all add: cvr_title_def)

lemma cvr_title_exists: "\<exists>ti. cmr_title t ti"
proof (cases t)
  case None
  then show ?thesis by (auto intro: title_none)
next
  case (Some w)
  then show ?thesis by (cases "w = []") (auto intro: title_empty title_some)
qed

lemma cvr_alt_sound:
  "cmr_alt i h \<Longrightarrow> cvr_inline True i acc = rev h @ acc"
  "cmr_alts xs h \<Longrightarrow> cvr_inlines True xs acc = rev h @ acc"
proof (induction arbitrary: acc and acc rule: cmr_alt_cmr_alts.inducts)
  case (alts_cons i h1 xs h2)
  then show ?case by simp
qed (simp_all add: cvr_text_eq)

lemma cvr_inl_sound:
  "cmr_inl i h \<Longrightarrow> cvr_inline False i acc = rev h @ acc"
  "cmr_inls xs h \<Longrightarrow> cvr_inlines False xs acc = rev h @ acc"
proof (induction arbitrary: acc and acc rule: cmr_inl_cmr_inls.inducts)
  case (inl_link xs h t ti)
  then show ?case
    by (simp add: cvr_lit_eq cvr_url_eq cvr_title_sound)
next
  case (inl_image xs a t ti)
  then show ?case
    by (simp add: cvr_lit_eq cvr_url_eq cvr_title_sound cvr_alt_sound)
next
  case (inls_cons i h1 xs h2)
  then show ?case by simp
qed (simp_all add: cvr_text_eq cvr_lit_eq cvr_nl_eq cvr_eol_def cvr_put_def)

lemma cvr_alts_exists:
  "\<forall>x\<in>set xs. \<exists>h. cmr_alt x h \<Longrightarrow> \<exists>h. cmr_alts xs h"
proof (induction xs)
  case Nil then show ?case by (blast intro: alts_nil)
next
  case (Cons x xs)
  then obtain h1 h2 where "cmr_alt x h1" "cmr_alts xs h2" by auto
  then show ?case by (blast intro: alts_cons)
qed

lemma cvr_alt_exists: "\<exists>h. cmr_alt i h"
proof (induction i)
  case (Emphasis xs)
  then have "\<forall>x\<in>set xs. \<exists>h. cmr_alt x h" by blast
  from cvr_alts_exists[OF this] obtain h where "cmr_alts xs h" by blast
  then show ?case by (blast intro: alt_emph)
next
  case (Strong xs)
  then have "\<forall>x\<in>set xs. \<exists>h. cmr_alt x h" by blast
  from cvr_alts_exists[OF this] obtain h where "cmr_alts xs h" by blast
  then show ?case by (blast intro: alt_strong)
next
  case (Link t xs)
  then have "\<forall>x\<in>set xs. \<exists>h. cmr_alt x h" by blast
  from cvr_alts_exists[OF this] obtain h where "cmr_alts xs h" by blast
  then show ?case by (blast intro: alt_link)
next
  case (Image t xs)
  then have "\<forall>x\<in>set xs. \<exists>h. cmr_alt x h" by blast
  from cvr_alts_exists[OF this] obtain h where "cmr_alts xs h" by blast
  then show ?case by (blast intro: alt_image)
qed (blast intro: alt_text alt_soft alt_hard alt_code alt_raw)+

lemma cvr_inls_exists:
  "\<forall>x\<in>set xs. \<exists>h. cmr_inl x h \<Longrightarrow> \<exists>h. cmr_inls xs h"
proof (induction xs)
  case Nil then show ?case by (blast intro: inls_nil)
next
  case (Cons x xs)
  then obtain h1 h2 where "cmr_inl x h1" "cmr_inls xs h2" by auto
  then show ?case by (blast intro: inls_cons)
qed

lemma cvr_inl_exists: "\<exists>h. cmr_inl i h"
proof (induction i)
  case (Emphasis xs)
  then have "\<forall>x\<in>set xs. \<exists>h. cmr_inl x h" by blast
  from cvr_inls_exists[OF this] obtain h where "cmr_inls xs h" by blast
  then show ?case by (blast intro: inl_emph)
next
  case (Strong xs)
  then have "\<forall>x\<in>set xs. \<exists>h. cmr_inl x h" by blast
  from cvr_inls_exists[OF this] obtain h where "cmr_inls xs h" by blast
  then show ?case by (blast intro: inl_strong)
next
  case (Link t xs)
  then have "\<forall>x\<in>set xs. \<exists>h. cmr_inl x h" by blast
  from cvr_inls_exists[OF this] obtain h where "cmr_inls xs h" by blast
  moreover obtain ti where "cmr_title (link_title t) ti" using cvr_title_exists by blast
  ultimately show ?case by (blast intro: inl_link)
next
  case (Image t xs)
  obtain a where "cmr_alts xs a"
    using cvr_alts_exists[OF ballI[OF cvr_alt_exists]] by blast
  moreover obtain ti where "cmr_title (link_title t) ti" using cvr_title_exists by blast
  ultimately show ?case by (blast intro: inl_image)
qed (blast intro: inl_text inl_soft inl_hard inl_code inl_raw)+

subsection \<open>Fresh-line discipline\<close>

lemma cvr_fresh_app:
  "cvr_fresh (rev s @ acc) = cmr_ends_nl (cvr_fresh acc) s"
proof (cases "s = []")
  case True
  then show ?thesis by (simp add: cmr_ends_nl_def)
next
  case False
  then obtain zs z where s: "s = zs @ [z]" by (metis rev_exhaust)
  show ?thesis by (simp add: s cvr_fresh_def cmr_ends_nl_def cvr_nl_eq)
qed

lemma cvr_line_eq: "cvr_line acc = rev (cmr_cr (cvr_fresh acc)) @ acc"
  by (simp add: cvr_line_def cmr_cr_def cvr_nl_eq)

lemma cvr_fresh_eol [simp]: "cvr_fresh (cvr_eol acc)"
  by (simp add: cvr_fresh_def cvr_eol_def)

lemma cvr_eol_eq: "cvr_eol acc = rev [cmr_lf] @ acc"
  by (simp add: cvr_eol_def cvr_nl_eq)

lemma cvr_not_fresh_lit:
  "cvr_fresh (rev (ascii s) @ acc) = False" if "s = ''<li>'' \<or> s = ''<ol start=\"''"
  using that
  by (auto simp: cvr_fresh_def ascii_def cvr_nl_def point_inject[symmetric]
      point_scalar_of scalar_valid_def)

subsection \<open>Code classes and list tags\<close>

lemma cvr_blank_eq: "cvr_blank = cmr_space"
proof
  fix c show "cvr_blank c = cmr_space c"
    by (auto simp: cvr_blank_def cmr_space_def Let_def)
qed

lemma cvr_class_sound:
  "cmr_code_class info c \<Longrightarrow> cvr_class info acc = rev c @ acc"
proof (induction rule: cmr_code_class.induct)
  case (class_none info)
  then show ?case by (simp add: cvr_class_def cvr_blank_eq)
next
  case (class_some w info)
  then obtain a ws where e: "takeWhile (\<lambda>c. \<not> cmr_space c) info = a # ws"
    by (cases "takeWhile (\<lambda>c. \<not> cmr_space c) info") auto
  with class_some show ?case by (simp add: cvr_class_def cvr_blank_eq cvr_lit_eq cvr_text_eq)
qed

lemma cvr_class_exists: "\<exists>c. cmr_code_class info c"
proof (cases "takeWhile (\<lambda>c. \<not> cmr_space c) info = []")
  case True
  then show ?thesis by (blast intro: class_none)
next
  case False
  then show ?thesis by (blast intro: class_some)
qed

lemma cvr_tags_sound:
  "cmr_list_tags st op cl \<Longrightarrow>
    cvr_list_open st acc = rev op @ acc \<and> cvr_list_close st acc = rev cl @ acc"
proof (induction rule: cmr_list_tags.induct)
  case tags_bullet
  then show ?case by (simp add: cvr_list_open_def cvr_list_close_def cvr_lit_eq cvr_eol_eq)
next
  case tags_one
  then show ?case by (simp add: cvr_list_open_def cvr_list_close_def cvr_lit_eq cvr_eol_eq)
next
  case (tags_start n)
  then show ?case
    by (simp add: cvr_list_open_def cvr_list_close_def cvr_lit_eq cvr_eol_eq cvr_dec_eq del: cmr_decimal.simps)
qed

lemma cvr_tags_fresh:
  "cmr_list_tags st op cl \<Longrightarrow> cvr_fresh (rev op @ acc)"
  by (induction rule: cmr_list_tags.induct)
     (simp_all add: cvr_fresh_def cvr_nl_eq del: cmr_decimal.simps)

lemma cvr_tags_exists: "\<exists>op cl. cmr_list_tags st op cl"
proof (cases st)
  case None
  then show ?thesis by (blast intro: tags_bullet)
next
  case (Some n)
  then show ?thesis by (cases "n = 1") (blast intro: tags_one tags_start)+
qed

subsection \<open>Blocks: soundness\<close>

lemma cvr_block_sound:
  "cmr_bl t ls b h \<Longrightarrow> cvr_fresh acc = ls \<Longrightarrow> cvr_block t b acc = rev h @ acc"
  "cmr_bls t ls bs h \<Longrightarrow> cvr_fresh acc = ls \<Longrightarrow> cvr_blocks t bs acc = rev h @ acc"
  "cmr_items tight its h \<Longrightarrow> cvr_items tight its acc = rev h @ acc"
proof (induction arbitrary: acc and acc and acc rule: cmr_bl_cmr_bls_cmr_items.inducts)
  case (bl_para_tight xs h ls)
  then show ?case by (simp add: cvr_inl_sound)
next
  case (bl_para xs h ls)
  then show ?case
    by (simp add: cvr_inl_sound cvr_line_eq cvr_lit_eq cvr_eol_eq)
next
  case (bl_heading n xs h t ls)
  then show ?case
    by (simp add: cvr_inl_sound cvr_line_eq cvr_lit_eq cvr_eol_eq cvr_dec_eq
        del: cmr_decimal.simps)
next
  case (bl_break t ls)
  then show ?case by (simp add: cvr_line_eq cvr_lit_eq cvr_eol_eq)
next
  case (bl_code info c t ls body)
  then show ?case
    by (simp add: cvr_class_sound cvr_line_eq cvr_lit_eq cvr_eol_eq cvr_text_eq)
next
  case (bl_raw t ls s)
  have "cvr_fresh (cvr_line acc)" by (simp add: cvr_line_def cvr_fresh_def)
  with bl_raw show ?case
    by (simp add: cvr_put_def cvr_line_eq cvr_fresh_app cmr_ends_nl_def)
       (simp add: cvr_line_def cmr_cr_def cvr_fresh_def cvr_nl_eq cmr_ends_nl_def)
next
  case (bl_quote bs h t ls)
  let ?X = "cvr_eol (cvr_lit ''<blockquote>'' (cvr_line acc))"
  have f: "cvr_fresh ?X = True" by simp
  have e: "cvr_blocks False bs ?X = rev h @ ?X" by (rule bl_quote.IH[OF f])
  have fr: "cvr_fresh (rev h @ ?X) = cmr_ends_nl True h" by (simp add: cvr_fresh_app f)
  have "cvr_block t (BlockQuote bs) acc =
      cvr_eol (cvr_lit ''</blockquote>'' (cvr_line (rev h @ ?X)))"
    by (simp only: cvr_block.simps e)
  also have "\<dots> =
      cvr_eol (cvr_lit ''</blockquote>'' (rev (cmr_cr (cmr_ends_nl True h)) @ rev h @ ?X))"
    by (simp only: cvr_line_eq[of "rev h @ ?X"] fr)
  finally show ?case
    by (simp add: cvr_line_eq cvr_lit_eq cvr_eol_eq bl_quote.prems)
next
  case (bl_list st op cl tight its h t ls)
  let ?X = "cvr_line acc"
  from bl_list.hyps(1) have tg: "cvr_list_open st ?X = rev op @ ?X"
    "cvr_list_close st acc' = rev cl @ acc'" for acc'
    using cvr_tags_sound by blast+
  have e: "cvr_items tight its (rev op @ ?X) = rev h @ rev op @ ?X" by (rule bl_list.IH)
  have t1: "cvr_fresh (rev op @ ?X) = True" using cvr_tags_fresh[OF bl_list.hyps(1)] by simp
  have fr: "cvr_fresh (rev h @ rev op @ ?X) = cmr_ends_nl True h"
    using cvr_fresh_app[of h "rev op @ ?X"] t1 by simp
  have "cvr_block t (ListBlock st tight its) acc =
      cvr_list_close st (cvr_line (rev h @ rev op @ ?X))"
    by (simp only: cvr_block.simps tg e)
  also have "\<dots> = rev cl @ rev (cmr_cr (cmr_ends_nl True h)) @ rev h @ rev op @ ?X"
    by (simp only: tg cvr_line_eq[of "rev h @ rev op @ ?X"] fr)
  finally show ?case
    by (simp add: cvr_line_eq bl_list.prems)
next
  case (bls_nil t ls)
  then show ?case by simp
next
  case (bls_cons t ls b h1 bs h2)
  then show ?case by (simp add: cvr_fresh_app)
next
  case (items_nil tight)
  then show ?case by simp
next
  case (items_cons tight bs h1 its h2)
  then show ?case by (simp add: cvr_lit_eq cvr_eol_eq cvr_not_fresh_lit)
qed

subsection \<open>Blocks: completeness\<close>

lemma cvr_ok_blocks_iff: "cvr_ok_blocks bs \<longleftrightarrow> list_all cvr_ok_block bs"
  by (induction bs) simp_all

lemma cvr_ok_items_iff: "cvr_ok_items its \<longleftrightarrow> list_all cvr_ok_blocks its"
  by (induction its) simp_all

lemma cvr_bls_exists:
  "\<forall>x\<in>set bs. \<forall>t ls. \<exists>h. cmr_bl t ls x h \<Longrightarrow> \<forall>t ls. \<exists>h. cmr_bls t ls bs h"
proof (induction bs)
  case Nil then show ?case by (blast intro: bls_nil)
next
  case (Cons x bs)
  show ?case
  proof (intro allI)
    fix t ls
    from Cons.prems have px: "\<forall>t ls. \<exists>h. cmr_bl t ls x h"
      and pbs: "\<forall>x\<in>set bs. \<forall>t ls. \<exists>h. cmr_bl t ls x h" by simp_all
    from px obtain h1 where h1: "cmr_bl t ls x h1" by blast
    from Cons.IH[OF pbs] obtain h2 where "cmr_bls t (cmr_ends_nl ls h1) bs h2" by blast
    with h1 show "\<exists>h. cmr_bls t ls (x # bs) h" by (blast intro: bls_cons)
  qed
qed

lemma cvr_items_exists:
  "\<forall>bs\<in>set its. \<forall>t ls. \<exists>h. cmr_bls t ls bs h \<Longrightarrow> \<forall>tight. \<exists>h. cmr_items tight its h"
proof (induction its)
  case Nil then show ?case by (blast intro: items_nil)
next
  case (Cons bs its)
  show ?case
  proof (intro allI)
    fix tight
    from Cons.prems have pb: "\<forall>t ls. \<exists>h. cmr_bls t ls bs h"
      and pits: "\<forall>bs\<in>set its. \<forall>t ls. \<exists>h. cmr_bls t ls bs h" by simp_all
    from pb obtain h1 where "cmr_bls tight False bs h1" by blast
    moreover from Cons.IH[OF pits] obtain h2 where "cmr_items tight its h2" by blast
    ultimately show "\<exists>h. cmr_items tight (bs # its) h" by (blast intro: items_cons)
  qed
qed

lemma cvr_block_exists:
  "cvr_ok_block b \<Longrightarrow> \<forall>t ls. \<exists>h. cmr_bl (t :: bool) ls (b :: inline list block) h"
proof (induction b)
  case (Paragraph xs)
  show ?case
  proof (intro allI)
    fix t ls
    obtain h where "cmr_inls xs h" using cvr_inl_exists cvr_inls_exists by blast
    then show "\<exists>h. cmr_bl t ls (Paragraph xs) h"
      using bl_para_tight[of xs h ls] bl_para[of xs h ls] by (cases t) auto
  qed
next
  case (Heading n xs)
  then have "1 \<le> n" "n \<le> 6" by simp_all
  moreover obtain h where "cmr_inls xs h" using cvr_inl_exists cvr_inls_exists by blast
  ultimately show ?case by (blast intro: bl_heading)
next
  case ThematicBreak then show ?case by (blast intro: bl_break)
next
  case (CodeBlock info body)
  then show ?case using cvr_class_exists by (blast intro: bl_code)
next
  case (RawBlock s) then show ?case by (blast intro: bl_raw)
next
  case (BlockQuote bs)
  then have "\<forall>x\<in>set bs. \<forall>t ls. \<exists>h. cmr_bl t ls x h"
    by (simp add: cvr_ok_blocks_iff list_all_iff)
  from cvr_bls_exists[OF this] show ?case by (blast intro: bl_quote)
next
  case (ListBlock st tg its)
  then have "\<forall>bs\<in>set its. \<forall>x\<in>set bs. \<forall>t ls. \<exists>h. cmr_bl t ls x h"
    by (simp add: cvr_ok_items_iff cvr_ok_blocks_iff list_all_iff)
  then have "\<forall>bs\<in>set its. \<forall>t ls. \<exists>h. cmr_bls t ls bs h"
    using cvr_bls_exists by blast
  from cvr_items_exists[OF this] cvr_tags_exists[of st] show ?case
    by (blast intro: bl_list)
qed

subsection \<open>Agreement\<close>

theorem emit_doc_sound: "spec_render d h \<Longrightarrow> emit_doc d = h"
  using cvr_block_sound(2)[of False True d h "[]"]
  by (simp add: spec_render_def emit_doc_def cvr_fresh_def)

theorem emit_doc_complete:
  "cvr_ok_blocks d \<Longrightarrow> spec_render d (emit_doc d)"
proof -
  assume ok: "cvr_ok_blocks d"
  then have "\<forall>x\<in>set d. \<forall>t ls. \<exists>h. cmr_bl t ls x h"
    using cvr_block_exists by (simp add: cvr_ok_blocks_iff list_all_iff)
  from cvr_bls_exists[OF this] obtain h where "cmr_bls False True d h" by blast
  then show ?thesis
    using emit_doc_sound by (simp add: spec_render_def)
qed

theorem render_agreement:
  "cvr_ok_blocks d \<Longrightarrow> spec_render d h \<longleftrightarrow> emit_doc d = h"
  using emit_doc_sound emit_doc_complete by blast

end
