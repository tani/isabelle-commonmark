theory Match_Autolink
  imports CommonMark_Convert.Convert_Inline CommonMark_Spec.Spec_Inline
begin

section \<open>CommonMark 6.5: autolink boundaries\<close>

text \<open>The specification quantifies over splits. In every successful split,
  the character before the suffix is the first one not in the preceding
  character class. Hence taking a maximal prefix loses no valid parse.\<close>

lemma maximal_prefix:
  assumes "xs = a @ c # b" "list_all P a" "\<not> P c"
  shows "takeWhile P xs = a" "dropWhile P xs = c # b"
  using assms by (simp_all add: list_all_iff takeWhile_append dropWhile_append)

lemma split_on_char:
  "dropWhile (\<lambda>x. x \<noteq> c) xs = d # r \<Longrightarrow>
   xs = takeWhile (\<lambda>x. x \<noteq> c) xs @ c # r"
  by (simp only: dropWhile_eq_Cons_conv) auto

lemma domain_label_iff: "inl_dom_label xs \<longleftrightarrow> cvi_label xs"
  by (cases xs) (simp_all add: inl_dom_label_def cvi_label_def inl_hyphen_def cvi_hyphen_def)

lemma domain_label_chars:
  assumes "inl_dom_label xs"
  shows "list_all (\<lambda>c. c \<noteq> cvi_dot) xs" "list_all (\<lambda>c. c \<noteq> cvi_gt) xs"
  using assms unfolding inl_dom_label_def list_all_iff
  by (auto simp: inl_hyphen_def cvi_dot_def cvi_gt_def ascii_alnum_def ascii_alpha_def
        ascii_digit_def point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma domain_complete: "inl_domain d \<Longrightarrow> cvi_domain d"
proof (induction rule: inl_domain.induct)
  case (dom_one l)
  have chars: "\<forall>x\<in>set l. x \<noteq> cvi_dot" using domain_label_chars(1)[OF dom_one] by (simp add: list_all_iff)
  have take: "takeWhile (\<lambda>x. x \<noteq> cvi_dot) l = l" using chars by (rule takeWhile_eq_all_conv[THEN iffD2])
  have drop: "dropWhile (\<lambda>x. x \<noteq> cvi_dot) l = []" using chars by (rule dropWhile_eq_Nil_conv[THEN iffD2])
  show ?case by (subst cvi_domain.simps) (simp only: take drop domain_label_iff[symmetric] dom_one list.case simp_thms)
next
  case (dom_more l r)
  have a: "inl_dot = cvi_dot" by (simp add: inl_dot_def cvi_dot_def)
  have split: "takeWhile (\<lambda>x. x \<noteq> cvi_dot) (l @ inl_dot # r) = l"
    "dropWhile (\<lambda>x. x \<noteq> cvi_dot) (l @ inl_dot # r) = inl_dot # r"
    by (rule maximal_prefix[OF refl domain_label_chars(1)[OF dom_more.hyps(1)]]; simp add: a)+
  show ?case by (subst cvi_domain.simps)
    (simp only: split domain_label_iff[symmetric] dom_more.hyps dom_more.IH list.case simp_thms)
qed

lemma domain_sound: "cvi_domain d \<Longrightarrow> inl_domain d"
proof (induction d rule: cvi_domain.induct)
  case (1 d)
  let ?p = "\<lambda>x. x \<noteq> cvi_dot"
  have first: "inl_dom_label (takeWhile ?p d)"
    using "1.prems" by (subst (asm) cvi_domain.simps) (simp only: domain_label_iff; blast)
  show ?case
  proof (cases "dropWhile ?p d")
    case Nil
    then have "takeWhile ?p d = d" by (simp only: takeWhile_eq_all_conv dropWhile_eq_Nil_conv)
    with first show ?thesis by (auto intro: inl_domain.dom_one)
  next
    case (Cons x xs)
    have "cvi_domain xs" using "1.prems" by (subst (asm) cvi_domain.simps) (simp only: Cons list.case; blast)
    then have "inl_domain xs" using Cons "1.IH" by blast
    with first have "inl_domain (takeWhile ?p d @ inl_dot # xs)" by (rule inl_domain.dom_more)
    then show ?thesis using split_on_char[OF Cons] unfolding inl_dot_def cvi_dot_def by metis
  qed
qed

lemma local_excludes:
  "\<not> inl_local_char cvi_at" "\<not> inl_local_char cvi_gt" "\<not> inl_local_char inl_colon"
  by (simp_all add: inl_local_char_def cvi_at_def cvi_gt_def inl_colon_def ascii_def
    ascii_alnum_def ascii_digit_def ascii_alpha_def point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma email_iff: "inl_email body \<longleftrightarrow> cvi_is_email body"
proof -
  have same: "cvi_local_ch = inl_local_char" by (rule ext) (simp add: cvi_local_ch_def inl_local_char_def)
  let ?p = "\<lambda>x. x \<noteq> cvi_at"
  show ?thesis
  proof
    assume "inl_email body"
    then obtain loc dom where eq: "body = loc @ cvi_at # dom" and clr: "loc \<noteq> []"
        "list_all inl_local_char loc" "inl_domain dom"
      unfolding inl_email_def inl_at_def cvi_at_def by blast
    have chars: "list_all ?p loc" using clr(2) local_excludes(1) unfolding list_all_iff by blast
    show "cvi_is_email body" unfolding cvi_is_email_def Let_def
      by (simp only: maximal_prefix[OF eq chars, simplified] same clr domain_complete[OF clr(3)] list.case simp_thms)
  next
    assume "cvi_is_email body"
    then obtain x dom where e: "dropWhile ?p body = x # dom" and "cvi_domain dom"
      "takeWhile ?p body \<noteq> []" "list_all inl_local_char (takeWhile ?p body)"
      by (auto simp: cvi_is_email_def Let_def same split: list.splits)
    with split_on_char[OF e] show "inl_email body"
      unfolding inl_email_def inl_at_def cvi_at_def by (blast intro: domain_sound)
  qed
qed

lemma scheme_excludes:
  "\<not> inl_scheme_char inl_colon" "\<not> inl_scheme_char cvi_gt" "\<not> inl_scheme_char cvi_at"
  by (simp_all add: inl_scheme_char_def inl_colon_def inl_dot_def inl_hyphen_def cvi_gt_def cvi_at_def
    ascii_alnum_def ascii_digit_def ascii_alpha_def point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma uri_iff: "inl_uri body \<longleftrightarrow> cvi_is_uri body"
proof -
  have sc: "cvi_scheme_ch = inl_scheme_char"
    by (rule ext) (simp add: cvi_scheme_ch_def inl_scheme_char_def cvi_plus_def cvi_dot_def
        inl_dot_def cvi_hyphen_def inl_hyphen_def)
  have uri: "cvi_uri_ch = inl_uri_char"
    by (rule ext) (simp add: cvi_uri_ch_def inl_uri_char_def cvi_lt_def inl_lt_def cvi_gt_def
        inl_gt_def cvi_sp_def inl_sp_def)
  have colon: "cvi_colon = inl_colon" by (simp add: cvi_colon_def inl_colon_def)
  show ?thesis
  proof
    assume "inl_uri body"
    then obtain sch tail where eq: "body = sch @ inl_colon # tail" and props:
      "sch \<noteq> []" "ascii_alpha (hd sch)" "2 \<le> length sch" "length sch \<le> 32"
      "list_all inl_scheme_char sch" "list_all inl_uri_char tail"
      unfolding inl_uri_def by blast
    have h: "ascii_alpha (hd body)" using props eq by (cases sch) auto
    have ne: "body \<noteq> []" using eq by simp
    show "cvi_is_uri body" unfolding cvi_is_uri_def sc uri colon
      using h ne maximal_prefix[OF eq props(5) scheme_excludes(1)] props
      by (cases body) (simp_all del: takeWhile.simps dropWhile.simps)
  next
    assume "cvi_is_uri body"
    then obtain c cs tail where rest: "dropWhile inl_scheme_char body = inl_colon # tail"
      and props: "body = c # cs" "ascii_alpha c" "2 \<le> length (takeWhile inl_scheme_char body)"
        "length (takeWhile inl_scheme_char body) \<le> 32" "list_all inl_uri_char tail"
      unfolding cvi_is_uri_def sc uri colon by (auto split: list.splits)
    let ?p = "takeWhile inl_scheme_char body"
    have eq: "body = ?p @ inl_colon # tail" using rest by (simp only: dropWhile_eq_Cons_conv; blast)
    have ne: "?p \<noteq> []" using props(3) by auto
    have head: "hd ?p = c" using arg_cong[OF eq, of hd] arg_cong[OF props(1), of hd] ne
      by (simp only: hd_append list.sel if_False)
    have valid: "list_all inl_scheme_char ?p" by (auto simp: list_all_iff dest: set_takeWhileD)
    show "inl_uri body" unfolding inl_uri_def using head props eq valid ne by metis
  qed
qed

lemma domain_no_gt: "inl_domain d \<Longrightarrow> cvi_gt \<notin> set d"
proof -
  have diff: "cvi_gt \<noteq> inl_dot" by (simp add: cvi_gt_def inl_dot_def
    point_inject[symmetric] point_scalar_of scalar_valid_def)
  show "inl_domain d \<Longrightarrow> cvi_gt \<notin> set d" by (induction rule: inl_domain.induct)
    (auto dest!: domain_label_chars(2) simp: list_all_iff diff)
qed

lemma email_no_gt: "inl_email b \<Longrightarrow> cvi_gt \<notin> set b"
proof -
  have "cvi_gt \<noteq> inl_at" by (simp add: cvi_gt_def inl_at_def point_inject[symmetric]
    point_scalar_of scalar_valid_def)
  with local_excludes(2) show "inl_email b \<Longrightarrow> cvi_gt \<notin> set b"
    by (auto simp: inl_email_def list_all_iff dest: domain_no_gt)
qed

lemma uri_no_gt: "inl_uri b \<Longrightarrow> cvi_gt \<notin> set b"
proof -
  have "cvi_gt \<noteq> inl_colon" "cvi_gt = inl_gt" by (simp_all add: cvi_gt_def inl_colon_def
    inl_gt_def point_inject[symmetric] point_scalar_of scalar_valid_def)
  with scheme_excludes(2) show "inl_uri b \<Longrightarrow> cvi_gt \<notin> set b"
    unfolding inl_uri_def list_all_iff inl_uri_char_def by (metis set_append Un_iff set_ConsD)
qed

lemma uri_not_email: "inl_uri body \<Longrightarrow> inl_email body \<Longrightarrow> False"
proof -
  assume "inl_uri body" "inl_email body"
  then obtain sch r loc d where
    eq: "sch @ inl_colon # r = loc @ cvi_at # d" and sc: "list_all inl_scheme_char sch"
    and lc: "list_all inl_local_char loc"
    unfolding inl_uri_def inl_email_def cvi_at_def inl_at_def by metis
  have diff: "inl_colon \<noteq> cvi_at"
    by (simp add: inl_colon_def cvi_at_def point_inject[symmetric] point_scalar_of scalar_valid_def)
  let ?p = "\<lambda>x. x \<noteq> inl_colon \<and> x \<noteq> cvi_at"
  have sch: "list_all ?p sch" using sc scheme_excludes(1,3) unfolding list_all_iff by blast
  have loc: "list_all ?p loc" using lc local_excludes(1,3) unfolding list_all_iff by blast
  have "sch = loc" using arg_cong[OF eq, of "takeWhile ?p"] sch loc
    by (simp add: list_all_iff takeWhile_append)
  with eq diff show False by simp
qed

theorem autolink_iff:
  "inl_autolink s dest body rest \<longleftrightarrow> cvi_autolink s = Some (dest,body,rest)"
proof -
  have lt: "inl_lt = cvi_lt" and gt: "inl_gt = cvi_gt"
    by (simp_all add: inl_lt_def cvi_lt_def inl_gt_def cvi_gt_def)
  let ?p = "\<lambda>x. x \<noteq> cvi_gt"
  show ?thesis
  proof
    assume "inl_autolink s dest body rest"
    then have eq: "s = cvi_lt # body @ cvi_gt # rest" and alt:
      "(inl_uri body \<and> dest = body) \<or> (inl_email body \<and> dest = ascii ''mailto:'' @ body)"
      unfolding inl_autolink_def lt gt by auto
    have p: "list_all ?p body" using alt uri_no_gt email_no_gt unfolding list_all_iff by blast
    show "cvi_autolink s = Some (dest,body,rest)" unfolding eq cvi_autolink_def Let_def
      using alt by (auto simp: takeWhile_append dropWhile_append p[unfolded list_all_iff]
        uri_iff[symmetric] email_iff[symmetric] dest: uri_not_email)
  next
    assume h: "cvi_autolink s = Some (dest,body,rest)"
    then obtain r where eq: "s = cvi_lt # r" by (cases s) (auto simp: cvi_autolink_def split: if_splits)
    obtain x where d: "dropWhile ?p r = x # rest" and b: "body = takeWhile ?p r"
        and a: "(inl_uri body \<and> dest = body) \<or> (inl_email body \<and> dest = ascii ''mailto:'' @ body)"
      using h by (auto simp: eq cvi_autolink_def Let_def uri_iff email_iff split: list.splits if_splits)
    show "inl_autolink s dest body rest" unfolding inl_autolink_def lt gt
      using split_on_char[OF d] eq b a by metis
  qed
qed

end
