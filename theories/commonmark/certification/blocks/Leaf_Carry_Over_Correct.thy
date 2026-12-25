theory Leaf_Carry_Over_Correct
  imports CommonMark_Grammar.Leaf_Carry_Over CommonMark_Frames.Block_Bank_Representation
begin

fun carried :: "bc_leaf \<Rightarrow> source \<Rightarrow> bc_leaf" where
  "carried BLNone l = BLNone"
| "carried (BLPara ls) l = BLPara (l # ls)"
| "carried (BLFence c m a info ls) l = BLFence c m a info (l # ls)"
| "carried (BLHtml ty ls) l = BLHtml ty (l # ls)"
| "carried (BLIndent ls) l = BLIndent (l # ls)"

lemma bk_continue_derives:
  assumes clean: "bk_clean s" and pos: "0 < n" and room: "indent_weight xs \<le> n"
    and run: "length (bk_run lf) \<le> n" and ok: "leaf_ok lf"
    and view: "continue_view lf = Some tag"
    and call: "derives n (k (continued_decision lf (col,xs)))
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink (continued_payload lf (col,xs)))) [] t"
  shows "derives n (bk_continue col tag k) ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink xs)) [] t"
proof -
  let ?s = "(bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink xs)"
  have valid: "continue_valid lf (length (?s BkRun))"
    using ok view by (cases lf) (auto simp: bk_cfg_def bk_leaf_def bk_base_def)
  show ?thesis unfolding bk_continue_def
    apply (rule continue_line_agreement[where s="?s" and enc=BkChar and dec=bk_char and xs=xs and lf=lf])
    using clean pos room run view valid call
    by (simp_all add: bk_cfg_def bk_leaf_def bk_base_def bk_clean_def)
qed


lemma bk_carry_add:
  assumes kind: "s BkKind = [BkLeaf tag]"
    and tag: "tag = PlainLine \<or> (\<exists>c a. tag = FenceLine c a) \<or> (\<exists>ty. tag = HtmlLine ty)"
    and call: "derives n (add_leaf_line BkLine BkBody BkChar) s [] t"
  shows "derives n bk_carry s [] t"
  unfolding bk_carry_def
  by (rule derives.inspect) (use kind tag call in \<open>cases tag; auto simp: peek_def\<close>)

lemma bk_carry_indent:
  assumes kind: "s BkKind = [BkLeaf IndentLine]"
    and call: "derives n (indent_leaf_line BkLine BkWait BkA BkBody (\<lambda>x. horizontal (bk_char x)) BkChar) s [] t"
  shows "derives n bk_carry s [] t"
  unfolding bk_carry_def by (rule derives.inspect) (use kind call in \<open>simp add: peek_def\<close>)

lemma bk_carry_derives:
  assumes clean: "bk_clean s" and active: "lf \<noteq> BLNone"
    and cap: "64 * (leaf_weight lf + length l + 1) \<le> n"
  shows "derives n bk_carry ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)) []
    ((bk_cfg s (BCfg fs (carried lf l) rf))(BkLine := []))"
proof -
  let ?s = "(bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)"
  show ?thesis
  proof (cases lf)
    case BLNone
    then show ?thesis using active by simp
  next
    case (BLPara ls)
    have room: "line_budget (l # ls) \<le> n" using cap by (simp add: BLPara)
    have run: "derives n (add_leaf_line BkLine BkBody BkChar) ?s []
        (?s(BkLine := [], BkBody := bk_ink (rev (bc_lines (l # ls)))))"
      by (rule add_bc_leaf_line[where ls=ls]) (use room in \<open>simp_all add: BLPara bk_cfg_def bk_leaf_def bk_base_def\<close>)
    have eq: "?s(BkLine := [], BkBody := bk_ink (rev (bc_lines (l # ls)))) =
        (bk_cfg s (BCfg fs (carried lf l) rf))(BkLine := [])"
      by (rule ext) (simp add: BLPara bk_cfg_def bk_leaf_def bk_base_def)
    show ?thesis unfolding eq[symmetric]
      by (rule bk_carry_add[where tag=PlainLine]) (use run in \<open>simp_all add: BLPara bk_cfg_def bk_leaf_def bk_base_def\<close>)
  next
    case (BLFence c m a info ls)
    have room: "line_budget (l # ls) \<le> n" using cap by (simp add: BLFence)
    have run: "derives n (add_leaf_line BkLine BkBody BkChar) ?s []
        (?s(BkLine := [], BkBody := bk_ink (rev (bc_lines (l # ls)))))"
      by (rule add_bc_leaf_line[where ls=ls]) (use room in \<open>simp_all add: BLFence bk_cfg_def bk_leaf_def bk_base_def\<close>)
    have eq: "?s(BkLine := [], BkBody := bk_ink (rev (bc_lines (l # ls)))) =
        (bk_cfg s (BCfg fs (carried lf l) rf))(BkLine := [])"
      by (rule ext) (simp add: BLFence bk_cfg_def bk_leaf_def bk_base_def)
    show ?thesis unfolding eq[symmetric]
      by (rule bk_carry_add[where tag="FenceLine c (scalar_of a)"]) (use run in \<open>simp_all add: BLFence bk_cfg_def bk_leaf_def bk_base_def\<close>)
  next
    case (BLHtml ty ls)
    have room: "line_budget (l # ls) \<le> n" using cap by (simp add: BLHtml)
    have run: "derives n (add_leaf_line BkLine BkBody BkChar) ?s []
        (?s(BkLine := [], BkBody := bk_ink (rev (bc_lines (l # ls)))))"
      by (rule add_bc_leaf_line[where ls=ls]) (use room in \<open>simp_all add: BLHtml bk_cfg_def bk_leaf_def bk_base_def\<close>)
    have eq: "?s(BkLine := [], BkBody := bk_ink (rev (bc_lines (l # ls)))) =
        (bk_cfg s (BCfg fs (carried lf l) rf))(BkLine := [])"
      by (rule ext) (simp add: BLHtml bk_cfg_def bk_leaf_def bk_base_def)
    show ?thesis unfolding eq[symmetric]
      by (rule bk_carry_add[where tag="HtmlLine (scalar_of ty)"]) (use run in \<open>simp_all add: BLHtml bk_cfg_def bk_leaf_def bk_base_def\<close>)
  next
    case (BLIndent ls)
    have room: "line_budget (l # ls) \<le> n" using cap by (simp add: BLIndent)
    have run: "derives n (indent_leaf_line BkLine BkWait BkA BkBody (\<lambda>x. horizontal (bk_char x)) BkChar) ?s []
        (?s(BkLine := [], BkWait := bk_ink (rev (bc_lines (takeWhile bc_blank (l # ls)))),
          BkBody := bk_ink (rev (bc_lines (dropWhile bc_blank (l # ls))))))"
      by (rule indent_leaf_line_invariant[where ls=ls])
         (use room clean in \<open>simp_all add: BLIndent bk_cfg_def bk_leaf_def bk_base_def bk_clean_def\<close>)
    have eq: "?s(BkLine := [], BkWait := bk_ink (rev (bc_lines (takeWhile bc_blank (l # ls)))),
          BkBody := bk_ink (rev (bc_lines (dropWhile bc_blank (l # ls))))) =
        (bk_cfg s (BCfg fs (carried lf l) rf))(BkLine := [])"
      by (rule ext) (simp add: BLIndent bk_cfg_def bk_leaf_def bk_base_def)
    show ?thesis unfolding eq[symmetric]
      by (rule bk_carry_indent) (use run in \<open>simp_all add: BLIndent bk_cfg_def bk_leaf_def bk_base_def\<close>)
  qed
qed

end