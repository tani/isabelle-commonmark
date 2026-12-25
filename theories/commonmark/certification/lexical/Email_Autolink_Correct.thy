theory Email_Autolink_Correct
  imports CommonMark_Grammar.Email_Autolink CommonMark_Attributes.Inline_Attributes
begin

section \<open>The email probe against the local email test\<close>

lemma em_consts:
  "em_gt = cvi_gt" "em_at = cvi_at" "em_dot = cvi_dot" "em_hyphen = cvi_hyphen"
  by (simp_all add: em_gt_def cvi_gt_def em_at_def cvi_at_def em_dot_def cvi_dot_def
    em_hyphen_def cvi_hyphen_def)

lemma em_local_eq: "em_local = cvi_local_ch"
  by (rule ext) (simp add: em_local_def cvi_local_ch_def)

lemma em_label_eq: "em_label = cvi_label"
proof
  fix l show "em_label l = cvi_label l"
    by (cases l) (simp_all add: em_label_def cvi_label_def em_hyphen_def cvi_hyphen_def)
qed

declare cvi_domain.simps [simp del]

lemma em_dom_eq: "em_dom d = cvi_domain d"
proof (induction d rule: em_dom.induct)
  case (1 d)
  have e1: "em_dom d = (em_label (takeWhile (\<lambda>x. x \<noteq> em_dot) d) \<and>
      (case dropWhile (\<lambda>x. x \<noteq> em_dot) d of [] \<Rightarrow> True | _ # r \<Rightarrow> em_dom r))"
    by (rule em_dom.simps)
  have e2: "cvi_domain d = (cvi_label (takeWhile (\<lambda>x. x \<noteq> cvi_dot) d) \<and>
      (case dropWhile (\<lambda>x. x \<noteq> cvi_dot) d of [] \<Rightarrow> True | _ # r \<Rightarrow> cvi_domain r))"
    by (rule cvi_domain.simps)
  show ?case
  proof (cases "dropWhile (\<lambda>x. x \<noteq> em_dot) d")
    case Nil
    then show ?thesis by (simp only: e1 e2 em_consts em_label_eq list.case)
  next
    case (Cons a r)
    have ih: "em_dom r = cvi_domain r" by (rule 1[OF Cons])
    show ?thesis using Cons ih by (simp only: e1 e2 em_consts em_label_eq list.case)
  qed
qed

lemma em_local_not_at: "em_local c \<Longrightarrow> c \<noteq> em_at"
  by (auto simp: em_local_def em_at_def ascii_alnum_def ascii_alpha_def ascii_digit_def
    ascii_def point_inject[symmetric] point_scalar_of scalar_valid_def)

lemma em_drop_head: "dropWhile (\<lambda>x. x \<noteq> c) b = x # r \<Longrightarrow> x = c"
  by (induction b) (auto split: if_splits)

lemma em_G2:
  "dropWhile em_local b = em_at # dm \<Longrightarrow>
    takeWhile em_local b = takeWhile (\<lambda>x. x \<noteq> em_at) b \<and>
    dropWhile (\<lambda>x. x \<noteq> em_at) b = em_at # dm"
proof (induction b)
  case Nil then show ?case by simp
next
  case (Cons a b)
  show ?case
  proof (cases "em_local a")
    case True
    with Cons show ?thesis using em_local_not_at[OF True] by simp
  next
    case False
    with Cons.prems have "a = em_at" "b = dm" by simp_all
    with False show ?thesis by simp
  qed
qed

lemma em_G3:
  "list_all em_local (takeWhile (\<lambda>x. x \<noteq> em_at) b) \<Longrightarrow>
    dropWhile (\<lambda>x. x \<noteq> em_at) b = em_at # dm \<Longrightarrow> dropWhile em_local b = em_at # dm"
proof (induction b)
  case Nil then show ?case by simp
next
  case (Cons a b)
  show ?case
  proof (cases "a = em_at")
    case True
    have "\<not> em_local a" using True em_local_not_at by blast
    with True Cons.prems show ?thesis by simp
  next
    case False
    with Cons show ?thesis by simp
  qed
qed

lemma em_body_eq: "em_body b = cvi_is_email b"
proof
  assume h: "em_body b"
  then obtain dm where d: "dropWhile em_local b = em_at # dm" and dd: "em_dom dm"
    and ne: "takeWhile em_local b \<noteq> []"
    by (auto simp: em_body_def split: list.splits)
  from em_G2[OF d] have t: "takeWhile em_local b = takeWhile (\<lambda>x. x \<noteq> em_at) b"
    and d2: "dropWhile (\<lambda>x. x \<noteq> em_at) b = em_at # dm" by simp_all
  have la: "list_all em_local (takeWhile em_local b)"
    by (auto simp: list_all_iff dest: set_takeWhileD)
  show "cvi_is_email b"
    using ne la dd t d2
    by (simp add: cvi_is_email_def Let_def em_dom_eq em_local_eq em_consts)
next
  assume h: "cvi_is_email b"
  then obtain x dm where d: "dropWhile (\<lambda>x. x \<noteq> cvi_at) b = x # dm" and dd: "cvi_domain dm"
    and ne: "takeWhile (\<lambda>x. x \<noteq> cvi_at) b \<noteq> []"
    and la: "list_all cvi_local_ch (takeWhile (\<lambda>x. x \<noteq> cvi_at) b)"
    by (auto simp: cvi_is_email_def Let_def split: list.splits)
  have x: "x = em_at" using em_drop_head d by (simp add: em_consts)
  have d2: "dropWhile (\<lambda>x. x \<noteq> em_at) b = em_at # dm" using d x by (simp add: em_consts)
  have la2: "list_all em_local (takeWhile (\<lambda>x. x \<noteq> em_at) b)" using la by (simp add: em_local_eq em_consts)
  from em_G3[OF la2 d2] have d3: "dropWhile em_local b = em_at # dm" .
  from em_G2[OF d3] have t: "takeWhile em_local b = takeWhile (\<lambda>x. x \<noteq> em_at) b" by simp
  show "em_body b"
    using ne dd d3 t by (simp add: em_body_def em_dom_eq em_consts)
qed

theorem em_answer_eq:
  "em_answer xs = (cvi_gt \<in> set xs \<and> cvi_is_email (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs))"
proof -
  have mem: "(dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs = []) = (cvi_gt \<notin> set xs)"
    by auto
  have eb: "em_body (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs) = cvi_is_email (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs)"
    by (rule em_body_eq)
  have ea: "em_answer xs = (case dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs of [] \<Rightarrow> False
      | _ \<Rightarrow> em_body (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs))"
    unfolding em_answer_def em_gt_def cvi_gt_def by (rule HOL.refl)
  show ?thesis
  proof (cases "dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs")
    case Nil
    have a1: "em_answer xs = False" using ea Nil by simp
    have a2: "cvi_gt \<notin> set xs" using mem Nil by simp
    show ?thesis using a1 a2 by simp
  next
    case (Cons a r)
    then have "cvi_gt \<in> set xs" using mem by auto
    have a1: "em_answer xs = em_body (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs)" using ea Cons by simp
    show ?thesis using a1 eb \<open>cvi_gt \<in> set xs\<close> by simp
  qed
qed

theorem em_probe_agrees:
  assumes "0 < n" "length xs \<le> n"
  shows "observes n em_probe (em_store xs)
    (cvi_gt \<in> set xs \<and> cvi_is_email (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs))"
  using em_probe_observes[OF assms] em_answer_eq by simp

end
