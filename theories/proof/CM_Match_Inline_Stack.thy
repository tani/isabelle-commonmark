theory CM_Match_Inline_Stack
  imports CM_Match_Brackets CM_Match_Inline_Base
begin

section \<open>Simulation of a nested inline derivation by the bracket stack\<close>

text \<open>When a suffix remains, the next delimiter must see the class of
  the last consumed scalar. At EOF the saved previous character is dead.\<close>

lemma rbr_paren_class: "mi_pe (Some cvi_rbr) (Some (scalar_of 41))"
  unfolding mi_pe_space cvi_rbr_def
  by (simp add: unicode_space_def ascii_punct_def row_lookup_def row_table_def rows_0_def rows_0_chunk_0_def
         point_scalar_of scalar_valid_def)

lemma closer_prev:
  assumes "s = p @ c # r"
  shows "inl_prev prev s r = Some c"
proof -
  have eq: "s = (p @ [c]) @ r" using assms by simp
  show ?thesis using mi_prev_last[OF eq, of prev] by simp
qed

lemma link_prev:
  assumes "spec_link_tail defs raw after t rest"
  shows "mi_pe (Some cvi_rbr) (inl_prev prev (p @ inl_rbr # after) rest)"
proof -
  from link_tail_extent[OF assms] show ?thesis
  proof (elim disjE exE)
    assume "after = rest"
    then show ?thesis by (simp only: closer_prev[OF refl] mi_consts mi_pe_refl)
  next
    fix u assume e: "after = u @ inl_rbr # rest"
    have eq: "p @ inl_rbr # after = (p @ inl_rbr # u) @ inl_rbr # rest" by (simp add: e)
    show ?thesis unfolding closer_prev[OF eq] by simp
  next
    fix u assume e: "after = u @ scalar_of 41 # rest"
    have eq: "p @ inl_rbr # after = (p @ inl_rbr # u) @ scalar_of 41 # rest" by (simp add: e)
    show ?thesis by (simp only: closer_prev[OF eq] rbr_paren_class)
  qed
qed

lemma prev_chain:
  assumes "length r \<le> length u" "length u \<le> length s" "\<exists>p. s = p @ u"
  shows "inl_prev (inl_prev prev s u) u r = inl_prev prev s r"
proof -
  obtain p where p: "s = p @ u" using assms(3) by blast
  show ?thesis
  proof (cases "length u = length r")
    case True
    then show ?thesis by (simp add: inl_prev_def)
  next
    case False
    then have lt: "length r < length u" using assms(1) by simp
    have eq: "length (p @ u) - length r - 1 = length p + (length u - length r - 1)"
      using lt by (simp; arith)
    show ?thesis using lt unfolding p inl_prev_def by (simp only: eq nth_append; simp; arith)
  qed
qed

definition advances :: "references \<Rightarrow> scalar option \<Rightarrow> source \<Rightarrow> spec_piece list \<Rightarrow>
    bool \<Rightarrow> source \<Rightarrow> cvi_bracket list \<Rightarrow> bool" where
  "advances defs prev s ps lk r st \<longleftrightarrow> (\<forall>q acc. mi_pe q prev \<longrightarrow>
    (\<exists>q'. cvi_run defs q s acc st =
      cvi_run defs q' r (rev (map mi_conv ps) @ acc) (deactivate lk st) \<and>
      (r \<noteq> [] \<longrightarrow> mi_pe q' (inl_prev prev s r))))"

lemma advance_empty: "advances defs prev s [] False s st"
  unfolding advances_def by (simp add: inl_prev_def del: cvi_run.simps) blast

lemma advance_compose:
  assumes first: "advances defs prev s ps lk u st"
      and second: "advances defs (inl_prev prev s u) u qs flag r (deactivate lk st)"
      and consumed: "\<exists>p. s = p @ u" and remaining: "\<exists>p. u = p @ r"
  shows "advances defs prev s (ps @ qs) (lk \<or> flag) r st"
proof (unfold advances_def, intro allI impI)
  fix q acc assume pe: "mi_pe q prev"
  let ?acc = "rev (map mi_conv ps) @ acc"
  obtain q1 where eq: "cvi_run defs q s acc st = cvi_run defs q1 u ?acc (deactivate lk st)"
      and cl: "u \<noteq> [] \<longrightarrow> mi_pe q1 (inl_prev prev s u)"
    using first pe unfolding advances_def by blast
  obtain mid where mid: "mi_pe mid (inl_prev prev s u)"
      "cvi_run defs q1 u ?acc (deactivate lk st) = cvi_run defs mid u ?acc (deactivate lk st)"
  proof (cases "u = []")
    case True
    then show thesis by (intro that[of "inl_prev prev s u"]) simp_all
  next
    case False
    with cl show thesis by (intro that[of q1]) auto
  qed
  obtain q2 where run: "cvi_run defs mid u ?acc (deactivate lk st) =
       cvi_run defs q2 r (rev (map mi_conv qs) @ ?acc) (deactivate flag (deactivate lk st))"
    and cl2: "r \<noteq> [] \<longrightarrow> mi_pe q2 (inl_prev (inl_prev prev s u) u r)"
    using second mid(1) unfolding advances_def by blast
  have lens: "length r \<le> length u" "length u \<le> length s" using remaining consumed by auto
  show "\<exists>q'. cvi_run defs q s acc st = cvi_run defs q' r (rev (map mi_conv (ps @ qs)) @ acc)
            (deactivate (lk \<or> flag) st) \<and> (r \<noteq> [] \<longrightarrow> mi_pe q' (inl_prev prev s r))"
    by (rule exI[of _ q2], rule conjI)
       (simp only: eq mid(2) run deactivate_comp map_append rev_append append_assoc,
        rule cl2[unfolded prev_chain[OF lens consumed]])
qed

definition seq_scan where
  "seq_scan defs nested prev s ps lk r \<longleftrightarrow>
    (\<forall>st. nested \<or> st = [] \<longrightarrow> advances defs prev s ps lk r st)"

definition item_scan where
  "item_scan defs prev s ps lk r \<longleftrightarrow>
    (\<forall>st. (st \<noteq> [] \<longrightarrow> hd s \<noteq> inl_rbr) \<longrightarrow> advances defs prev s ps lk r st)"

lemma seq_scan_step:
  assumes guard: "\<not> (nested \<and> hd s = inl_rbr)"
    and item: "inl_item defs prev s ps lk u" and a: "item_scan defs prev s ps lk u"
    and items: "inl_items defs nested (inl_prev prev s u) u qs flag r"
    and b: "seq_scan defs nested (inl_prev prev s u) u qs flag r"
  shows "seq_scan defs nested prev s (ps @ qs) (lk \<or> flag) r"
  unfolding seq_scan_def
proof (intro allI impI)
  fix st :: "cvi_bracket list" assume st: "nested \<or> st = []"
  show "advances defs prev s (ps @ qs) (lk \<or> flag) r st"
  proof (rule advance_compose[OF _ _ inl_item_suffix[OF item] inl_items_suffix[OF items]])
    show "advances defs prev s ps lk u st" using a guard st unfolding item_scan_def by blast
    have "nested \<or> deactivate lk st = []" using st by simp
    then show "advances defs (inl_prev prev s u) u qs flag r (deactivate lk st)"
      using b unfolding seq_scan_def by blast
  qed
qed

lemma nested_scan:
  assumes seq: "seq_scan defs True (Some inl_lbr) s ps lk r"
  obtains q where "cvi_run defs (Some inl_lbr) s [] (Bracket img True s acc # st) =
    cvi_run defs q r (rev (map mi_conv ps)) (Bracket img (img \<or> \<not> lk) s acc # deactivate lk st)"
proof -
  have h: "advances defs (Some inl_lbr) s ps lk r (Bracket img True s acc # st)"
    using seq unfolding seq_scan_def by blast
  from h[unfolded advances_def, rule_format, OF mi_pe_refl, of "[]"] obtain q where
    eq: "cvi_run defs (Some inl_lbr) s [] (Bracket img True s acc # st) =
      cvi_run defs q r (rev (map mi_conv ps) @ []) (deactivate lk (Bracket img True s acc # st))"
    by blast
  show thesis by (rule that[of q]) (simp only: eq append_Nil2 deactivate_Cons)
qed

lemma nested_content:
  "inl_items defs nest prev s ps lk r \<Longrightarrow> spec_emphasis ps content \<Longrightarrow>
    resolve_runs (map mi_conv ps) = content"
  by (rule sym, rule resolve_runs_complete) (simp_all add: mi_positive mi_item_valid del: map_map)

subsection \<open>Successful bracket groups\<close>

lemma scan_groupI:
  assumes run: "\<And>q acc st. cvi_run defs q s acc st =
        cvi_run defs (Some cvi_rbr) r (rev (map mi_conv ps) @ acc) (deactivate lk st)"
    and prev: "r \<noteq> [] \<Longrightarrow> mi_pe (Some cvi_rbr) (inl_prev prev s r)"
  shows "item_scan defs prev s ps lk r"
  unfolding item_scan_def advances_def
  by (intro allI impI exI[of _ "Some cvi_rbr"] conjI run prev) assumption

lemma scan_link:
  assumes inner: "seq_scan defs True (Some inl_lbr) s ps lk (inl_rbr # after)"
    and span: "s = raw @ inl_rbr # after" and active: "\<not> lk"
    and tail: "spec_link_tail defs raw after t r"
    and content: "resolve_runs (map mi_conv ps) = xs"
  shows "item_scan defs prev (inl_lbr # s) [Atom (Link t xs)] True r"
proof (rule scan_groupI)
  fix q acc st
  obtain q' where eq: "cvi_run defs (Some inl_lbr) s [] (Bracket False True s acc # st) =
    cvi_run defs q' (inl_rbr # after) (rev (map mi_conv ps)) (Bracket False True s acc # st)"
    using nested_scan[OF inner, where img=False and acc=acc and st=st] active
    by (simp only: active deactivate_false simp_thms) blast
  show "cvi_run defs q (inl_lbr # s) acc st = cvi_run defs (Some cvi_rbr) r
        (rev (map mi_conv [Atom (Link t xs)]) @ acc) (deactivate True st)"
    unfolding cvi_open_link eq[unfolded span] span cvi_link_success[OF tail] content by simp
next
  show "mi_pe (Some cvi_rbr) (inl_prev prev (inl_lbr # s) r)"
    using link_prev[OF tail, of prev "inl_lbr # raw"] unfolding span by simp
qed

lemma scan_image:
  assumes inner: "seq_scan defs True (Some inl_lbr) s ps lk (inl_rbr # after)"
    and span: "s = raw @ inl_rbr # after" and tail: "spec_link_tail defs raw after t r"
    and content: "resolve_runs (map mi_conv ps) = xs"
  shows "item_scan defs prev (inl_bang # inl_lbr # s) [Atom (Image t xs)] lk r"
proof (rule scan_groupI)
  fix q acc st
  obtain q' where eq: "cvi_run defs (Some inl_lbr) s [] (Bracket True True s acc # st) =
    cvi_run defs q' (inl_rbr # after) (rev (map mi_conv ps)) (Bracket True True s acc # deactivate lk st)"
    using nested_scan[OF inner, where img=True and acc=acc and st=st] by (simp only: simp_thms) blast
  show "cvi_run defs q (inl_bang # inl_lbr # s) acc st = cvi_run defs (Some cvi_rbr) r
        (rev (map mi_conv [Atom (Image t xs)]) @ acc) (deactivate lk st)"
    unfolding cvi_open_image eq[unfolded span] span cvi_image_success[OF tail] content by simp
next
  show "mi_pe (Some cvi_rbr) (inl_prev prev (inl_bang # inl_lbr # s) r)"
    using link_prev[OF tail, of prev "inl_bang # inl_lbr # raw"] unfolding span by simp
qed

subsection \<open>Literal fallback for failed and unmatched openers\<close>

lemma scan_link_fail:
  assumes inner: "seq_scan defs True (Some inl_lbr) s ps lk (inl_rbr # after)"
    and span: "s = raw @ inl_rbr # after" and fail: "lk \<or> \<not> (\<exists>t r. spec_link_tail defs raw after t r)"
  shows "item_scan defs prev (inl_lbr # s) ([Atom (Text [inl_lbr])] @ ps @ [Atom (Text [inl_rbr])]) lk after"
proof (rule scan_groupI)
  fix q acc st
  obtain q' where eq: "cvi_run defs (Some inl_lbr) s [] (Bracket False True s acc # st) =
    cvi_run defs q' (inl_rbr # after) (rev (map mi_conv ps))
      (Bracket False (\<not> lk) s acc # deactivate lk st)"
    using nested_scan[OF inner, where img=False and acc=acc and st=st] by (simp only: simp_thms) blast
  have no: "(\<not> False \<and> \<not> (\<not> lk)) \<or> \<not> (\<exists>t r. spec_link_tail defs raw after t r)" using fail by simp
  show "cvi_run defs q (inl_lbr # s) acc st = cvi_run defs (Some cvi_rbr) after
        (rev (map mi_conv ([Atom (Text [inl_lbr])] @ ps @ [Atom (Text [inl_rbr])])) @ acc) (deactivate lk st)"
    unfolding cvi_open_link eq[unfolded span] span cvi_pair_fail[OF no]
    by (simp add: cvi_opener_def cvi_text_def)
next
  have e: "inl_lbr # s = (inl_lbr # raw) @ inl_rbr # after" by (simp add: span)
  show "mi_pe (Some cvi_rbr) (inl_prev prev (inl_lbr # s) after)" unfolding closer_prev[OF e] by simp
qed

lemma scan_link_open:
  assumes inner: "seq_scan defs True (Some inl_lbr) s ps lk []"
  shows "item_scan defs prev (inl_lbr # s) ([Atom (Text [inl_lbr])] @ ps) lk []"
proof (rule scan_groupI)
  fix q acc st
  obtain q' where eq: "cvi_run defs (Some inl_lbr) s [] (Bracket False True s acc # st) =
    cvi_run defs q' [] (rev (map mi_conv ps)) (Bracket False (\<not> lk) s acc # deactivate lk st)"
    using nested_scan[OF inner, where img=False and acc=acc and st=st] by (simp only: simp_thms) blast
  show "cvi_run defs q (inl_lbr # s) acc st = cvi_run defs (Some cvi_rbr) []
        (rev (map mi_conv ([Atom (Text [inl_lbr])] @ ps)) @ acc) (deactivate lk st)"
    unfolding cvi_open_link eq by (simp add: cvi_unwind_def cvi_opener_def cvi_text_def)
qed simp

lemma scan_image_fail:
  assumes inner: "seq_scan defs True (Some inl_lbr) s ps lk (inl_rbr # after)"
    and span: "s = raw @ inl_rbr # after" and fail: "\<not> (\<exists>t r. spec_link_tail defs raw after t r)"
  shows "item_scan defs prev (inl_bang # inl_lbr # s) ([Atom (Text [inl_bang]), Atom (Text [inl_lbr])] @ ps @ [Atom (Text [inl_rbr])]) lk after"
proof (rule scan_groupI)
  fix q acc st
  obtain q' where eq: "cvi_run defs (Some inl_lbr) s [] (Bracket True True s acc # st) =
    cvi_run defs q' (inl_rbr # after) (rev (map mi_conv ps))
      (Bracket True (True) s acc # deactivate lk st)"
    using nested_scan[OF inner, where img=True and acc=acc and st=st] by (simp only: simp_thms) blast
  have no: "(\<not> True \<and> \<not> (True)) \<or> \<not> (\<exists>t r. spec_link_tail defs raw after t r)" using fail by simp
  show "cvi_run defs q (inl_bang # inl_lbr # s) acc st = cvi_run defs (Some cvi_rbr) after
        (rev (map mi_conv ([Atom (Text [inl_bang]), Atom (Text [inl_lbr])] @ ps @ [Atom (Text [inl_rbr])])) @ acc) (deactivate lk st)"
    unfolding cvi_open_image eq[unfolded span] span cvi_pair_fail[OF no]
    by (simp add: cvi_opener_def cvi_text_def)
next
  have e: "inl_bang # inl_lbr # s = (inl_bang # inl_lbr # raw) @ inl_rbr # after" by (simp add: span)
  show "mi_pe (Some cvi_rbr) (inl_prev prev (inl_bang # inl_lbr # s) after)" unfolding closer_prev[OF e] by simp
qed

lemma scan_image_open:
  assumes inner: "seq_scan defs True (Some inl_lbr) s ps lk []"
  shows "item_scan defs prev (inl_bang # inl_lbr # s) ([Atom (Text [inl_bang]), Atom (Text [inl_lbr])] @ ps) lk []"
proof (rule scan_groupI)
  fix q acc st
  obtain q' where eq: "cvi_run defs (Some inl_lbr) s [] (Bracket True True s acc # st) =
    cvi_run defs q' [] (rev (map mi_conv ps)) (Bracket True (True) s acc # deactivate lk st)"
    using nested_scan[OF inner, where img=True and acc=acc and st=st] by (simp only: simp_thms) blast
  show "cvi_run defs q (inl_bang # inl_lbr # s) acc st = cvi_run defs (Some cvi_rbr) []
        (rev (map mi_conv ([Atom (Text [inl_bang]), Atom (Text [inl_lbr])] @ ps)) @ acc) (deactivate lk st)"
    unfolding cvi_open_image eq by (simp add: cvi_unwind_def cvi_opener_def cvi_text_def)
qed simp

subsection \<open>Domain of the ordinary lexical step\<close>

definition ordinary_start :: "source \<Rightarrow> bool" where
  "ordinary_start s = ((\<forall>r. s \<noteq> inl_lbr # r) \<and> (\<forall>r. s \<noteq> inl_bang # inl_lbr # r))"

lemma ordinary_Cons:
  "c \<noteq> inl_lbr \<Longrightarrow> c \<noteq> inl_bang \<Longrightarrow> ordinary_start (c # r)"
  by (simp add: ordinary_start_def)

lemma ordinary_fixed:
  "ordinary_start (inl_tick # xs)" "ordinary_start (inl_bslash # xs)"
  "ordinary_start (inl_amp # xs)" "ordinary_start (inl_lt # xs)"
  "ordinary_start (inl_rbr # xs)" "ordinary_start (inl_lf # xs)"
  by (simp_all add: ordinary_start_def cvi_tick_def cvi_bslash_def cvi_amp_def cvi_lt_def
    cvi_rbr_def cvi_lf_def cvi_bang_def cvi_lbr_def point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma ordinary_tick: "inl_tick_run s n s1 \<Longrightarrow> ordinary_start s"
  by (cases n) (auto simp only: inl_tick_run_def replicate.simps append_Cons ordinary_fixed)

lemma ordinary_code: "inl_code_span s n b r \<Longrightarrow> ordinary_start s"
  unfolding inl_code_span_def by (blast intro: ordinary_tick)

lemma ordinary_entity: "inl_entity s l d r \<Longrightarrow> ordinary_start s"
proof -
  have head: "spec_entity l d \<Longrightarrow> \<exists>u. l = inl_amp # u"
    by (cases rule: spec_entity.cases) (auto simp: ascii_def cvi_amp_def)
  show "inl_entity s l d r \<Longrightarrow> ordinary_start s" unfolding inl_entity_def
    by (auto simp only: append_Cons ordinary_fixed dest!: head)
qed

lemma ordinary_html: "inl_html s l r \<Longrightarrow> ordinary_start s"
proof -
  have head: "spec_html_inline l \<Longrightarrow> \<exists>u. l = inl_lt # u"
    by (auto simp: spec_html_inline_def html_open_tag_def html_open_named_def html_closing_tag_def
        html_comment_def html_pi_def html_declaration_def html_cdata_def ascii_def cvi_lt_def)
  show "inl_html s l r \<Longrightarrow> ordinary_start s" unfolding inl_html_def inl_shortest_def
    by (elim conjE, drule head, elim exE) (simp only: append_Cons ordinary_fixed)
qed

lemma ordinary_delim:
  "emph_delim c \<Longrightarrow> 0 < n \<Longrightarrow> s = replicate n c @ r \<Longrightarrow> ordinary_start s"
  by (cases n) (auto simp: mi_delim ordinary_start_def cvi_star_def cvi_under_def cvi_bang_def
       cvi_lbr_def point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma ordinary_horizontal: "horizontal c \<Longrightarrow> ordinary_start (c # xs)"
  by (rule ordinary_Cons) (auto simp: horizontal_def cvi_lbr_def cvi_bang_def
    point_scalar_of scalar_valid_def)

lemma ordinary_eol: "dropWhile horizontal s = inl_lf # r \<Longrightarrow> ordinary_start s"
  by (cases s) (auto simp only: dropWhile.simps list.inject ordinary_fixed split: if_splits
    intro: ordinary_horizontal)

lemma ordinary_htail: "s \<noteq> [] \<Longrightarrow> dropWhile horizontal s = [] \<Longrightarrow> ordinary_start s"
  by (cases s) (auto intro: ordinary_horizontal split: if_splits)

lemma ordinary_bang:
  "s = [] \<or> hd s \<noteq> inl_lbr \<Longrightarrow> ordinary_start (inl_bang # s)"
  by (cases s) (auto simp: ordinary_start_def cvi_bang_def cvi_lbr_def
    point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma ordinary_autolink: "inl_autolink s d b r \<Longrightarrow> ordinary_start s"
  unfolding inl_autolink_def by (simp only: ordinary_fixed)

lemma ordinary_plain: "inl_plain c \<Longrightarrow> ordinary_start (c # r)"
  by (rule ordinary_Cons) (auto simp: inl_plain_def)

text \<open>Only the lexical step is abstract here. The bracket rules are proved
  by mutual induction, independently of how those lexemes were recognized.\<close>

locale scan_lexemes =
  assumes lex: "\<And>defs prev s ps lk r q. inl_item defs prev s ps lk r \<Longrightarrow> mi_pe q prev \<Longrightarrow>
    (\<forall>u. s \<noteq> inl_lbr # u) \<Longrightarrow> (\<forall>u. s \<noteq> inl_bang # inl_lbr # u) \<Longrightarrow>
    \<not> lk \<and> (\<exists>q'. cvi_lex q s = (map mi_conv ps, q', r) \<and> mi_pe q' (inl_prev prev s r))"
begin

lemma scan_ordinary:
  assumes item: "inl_item defs prev s ps lk r" and ordinary: "ordinary_start s"
  shows "item_scan defs prev s ps lk r"
proof (unfold item_scan_def advances_def, intro allI impI)
  fix st :: "cvi_bracket list" and q acc
  assume close: "st \<noteq> [] \<longrightarrow> hd s \<noteq> inl_rbr" and pe: "mi_pe q prev"
  have nl: "\<forall>u. s \<noteq> inl_lbr # u" and nb: "\<forall>u. s \<noteq> inl_bang # inl_lbr # u"
    using ordinary unfolding ordinary_start_def by auto
  from lex[OF item pe nl nb] obtain q' where flag: "\<not> lk" and step: "cvi_lex q s = (map mi_conv ps, q', r)"
    and post: "mi_pe q' (inl_prev prev s r)" by blast
  have ne: "s \<noteq> []" using inl_item_bounds(2)[OF item] by auto
  show "\<exists>q'. cvi_run defs q s acc st = cvi_run defs q' r (rev (map mi_conv ps) @ acc) (deactivate lk st) \<and>
      (r \<noteq> [] \<longrightarrow> mi_pe q' (inl_prev prev s r))"
    by (rule exI[of _ q']) (simp only: flag deactivate_false cvi_ordinary[OF step ne nl nb close] post simp_thms)
qed

lemma scan_derivation:
  "inl_items defs nested prev s ps lk r \<Longrightarrow> seq_scan defs nested prev s ps lk r"
  "inl_item defs q u qs flag v \<Longrightarrow> item_scan defs q u qs flag v"
proof (induction rule: inl_items_inl_item.inducts)
  case items_end
  show ?case by (simp only: seq_scan_def advance_empty simp_thms)
next
  case items_stop
  show ?case by (simp only: seq_scan_def advance_empty simp_thms)
next
  case items_step
  show ?case by (rule seq_scan_step[OF items_step(2-6)])
next
  case item_code
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_code | rule ordinary_code); fact)
next
  case item_ticks
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_ticks | rule ordinary_tick); fact)
next
  case item_escape
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_escape | rule ordinary_fixed(2)); fact)
next
  case item_bs_break
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_bs_break | rule ordinary_fixed(2)); fact)
next
  case item_bs_literal
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_bs_literal | rule ordinary_fixed(2)); fact)
next
  case item_entity
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_entity | rule ordinary_entity); fact)
next
  case item_amp
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_amp | rule ordinary_fixed(3)); fact)
next
  case item_autolink
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_autolink | rule ordinary_autolink); fact)
next
  case item_html
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_html | rule ordinary_html); fact)
next
  case item_lt
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_lt | rule ordinary_fixed(4)); fact)
next
  case item_run
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_run | rule ordinary_delim); fact)
next
  case item_plain
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_plain | rule ordinary_plain); fact)
next
  case item_bang
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_bang | rule ordinary_bang); fact)
next
  case item_rbr
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_rbr | rule ordinary_fixed(5)); fact)
next
  case item_eol
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_eol | rule ordinary_eol); fact)
next
  case item_hspace
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_hspace | rule ordinary_horizontal); fact)
next
  case item_htail
  show ?case by (rule scan_ordinary; (rule inl_items_inl_item.item_htail | rule ordinary_htail); fact)
next
  case item_link
  then show ?case by (intro scan_link) (assumption | rule nested_content)+
next
  case item_image
  then show ?case by (intro scan_image) (assumption | rule nested_content)+
next
  case item_link_fail
  show ?case by (rule scan_link_fail[OF item_link_fail(2,4,3)])
next
  case item_image_fail
  show ?case by (rule scan_image_fail[OF item_image_fail(2,4,3)])
next
  case item_link_open
  show ?case by (rule scan_link_open[OF item_link_open(2), simplified append_Cons append_Nil])
next
  case item_image_open
  show ?case by (rule scan_image_open[OF item_image_open(2), simplified append_Cons append_Nil])
qed

lemma top_level_scan:
  assumes parsed: "inl_items defs False None s ps lk []"
  shows "rev (cvi_run defs None s [] []) = map mi_conv ps"
proof -
  have a: "advances defs None s ps lk [] []"
    using scan_derivation(1)[OF parsed] unfolding seq_scan_def by blast
  from a[unfolded advances_def, rule_format, OF mi_pe_refl, of "[]"] show ?thesis
    by (auto simp: cvi_unwind_def)
qed

theorem inline_scan_sound:
  assumes "spec_inlines defs s out"
  shows "parse_inlines defs s = out"
proof -
  obtain ps lk xs where parsed: "inl_items defs False None s ps lk []"
    and emph: "spec_emphasis ps xs" and out: "out = inl_norms xs"
    using assms unfolding spec_inlines_def by blast
  show ?thesis unfolding parse_inlines_def top_level_scan[OF parsed] nested_content[OF parsed emph] out
    by (rule mi_merge_eq[THEN conjunct2])
qed

end

end
