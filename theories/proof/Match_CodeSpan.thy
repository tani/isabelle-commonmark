theory Match_CodeSpan
  imports CommonMark_Convert.Convert_Inline CommonMark_Spec.Spec_Inline
begin

section \<open>First closing run of the opening width (CommonMark 6.1)\<close>

lemma code_text_eq: "cvi_code_text body = inl_code_text body"
  unfolding cvi_code_text_def inl_code_text_def cvi_sp_def inl_sp_def cvi_lf_def inl_lf_def Let_def
  by (auto split: list.splits)

lemma hard_eq: "cvi_hard h \<longleftrightarrow> inl_hard h"
proof -
  have rev: "drop (length h - 2) h = rev (take 2 (rev h))" by (simp add: rev_take)
  have "cvi_hard h \<longleftrightarrow> 2 \<le> length (rev h) \<and> rev (take 2 (rev h)) = [cvi_sp, cvi_sp]"
    unfolding cvi_hard_def by (cases "rev h"; auto simp: numeral_2_eq_2 split: list.splits)
  then show ?thesis unfolding inl_hard_def rev inl_sp_def cvi_sp_def by simp
qed

abbreviation tick_front :: "source \<Rightarrow> bool" where
  "tick_front xs \<equiv> xs = [] \<or> hd xs \<noteq> inl_tick"

abbreviation tick_back :: "source \<Rightarrow> bool" where
  "tick_back xs \<equiv> xs = [] \<or> last xs \<noteq> inl_tick"

lemma tick_prefix:
  assumes "tick_front r"
  shows "takeWhile (\<lambda>x. x = inl_tick) (replicate n inl_tick @ r) = replicate n inl_tick"
    and "dropWhile (\<lambda>x. x = inl_tick) (replicate n inl_tick @ r) = r"
  using assms by (cases r; simp_all add: takeWhile_append dropWhile_append)+

lemma tick_split:
  "s = replicate (length (takeWhile (\<lambda>x. x = inl_tick) s)) inl_tick @ dropWhile (\<lambda>x. x = inl_tick) s"
  "tick_front (dropWhile (\<lambda>x. x = inl_tick) s)"
  by (induction s; auto)+

lemma tick_run_iff:
  assumes "c = cvi_tick" "s = c # r"
  shows "inl_tick_run s n s1 \<longleftrightarrow>
    n = length (takeWhile (\<lambda>x. x = cvi_tick) s) \<and> s1 = dropWhile (\<lambda>x. x = cvi_tick) s"
proof -
  have tick: "cvi_tick = inl_tick" by (simp add: cvi_tick_def inl_tick_def)
  have pos: "0 < length (takeWhile (\<lambda>x. x = inl_tick) s)" by (simp add: assms tick)
  show ?thesis unfolding tick inl_tick_run_def
  proof
    assume "0 < n \<and> s = replicate n inl_tick @ s1 \<and> tick_front s1"
    then show "n = length (takeWhile (\<lambda>x. x = inl_tick) s) \<and> s1 = dropWhile (\<lambda>x. x = inl_tick) s"
      by (auto simp only: tick_prefix length_replicate)
  next
    assume "n = length (takeWhile (\<lambda>x. x = inl_tick) s) \<and> s1 = dropWhile (\<lambda>x. x = inl_tick) s"
    then show "0 < n \<and> s = replicate n inl_tick @ s1 \<and> tick_front s1" using pos tick_split[of s] by blast
  qed
qed

text \<open>A candidate is maximal at both ends. Only candidates that have no
  earlier run of the same width in their body can close a code span.\<close>

definition tick_candidate :: "nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool" where
  "tick_candidate n xs b r = (xs = b @ replicate n inl_tick @ r \<and> tick_back b \<and> tick_front r)"

lemma no_tick_iff:
  "0 < n \<Longrightarrow> inl_no_run n s \<longleftrightarrow> \<not> (\<exists>b r. tick_candidate n s b r)"
  unfolding inl_no_run_def tick_candidate_def by blast

lemma tick_candidate_char:
  assumes "c \<noteq> inl_tick" "0 < n"
  shows "tick_candidate n (c # xs) b r \<longleftrightarrow> (\<exists>p. b = c # p \<and> tick_candidate n xs p r)"
  using assms unfolding tick_candidate_def by (cases b; cases n; auto)

lemma no_tick_char:
  assumes "c \<noteq> inl_tick" "0 < n"
  shows "inl_no_run n (c # xs) \<longleftrightarrow> inl_no_run n xs"
  unfolding no_tick_iff[OF assms(2)] tick_candidate_char[OF assms] by blast

lemma tick_candidate_run:
  assumes m: "0 < m" and n: "0 < n" and sep: "tick_front xs"
  shows "tick_candidate n (replicate m inl_tick @ xs) b r \<longleftrightarrow>
    (b = [] \<and> m = n \<and> xs = r) \<or>
    (\<exists>p. b = replicate m inl_tick @ p \<and> tick_candidate n xs p r)"
proof
  assume h: "tick_candidate n (replicate m inl_tick @ xs) b r"
  then have eq: "replicate m inl_tick @ xs = b @ replicate n inl_tick @ r" and
    bk: "tick_back b" and fr: "tick_front r" unfolding tick_candidate_def by auto
  show "(b = [] \<and> m = n \<and> xs = r) \<or>
    (\<exists>p. b = replicate m inl_tick @ p \<and> tick_candidate n xs p r)"
  proof (cases "b = []")
    case True
    have sizes: "m = n" using arg_cong[OF eq, of "\<lambda>s. length (takeWhile (\<lambda>x. x = inl_tick) s)"]
      by (simp only: True append_Nil tick_prefix[OF sep] tick_prefix[OF fr] length_replicate)
    with eq True show ?thesis by simp
  next
    case False
    have "\<not> (\<exists>u. replicate m inl_tick = b @ u)"
    proof
      assume "\<exists>u. replicate m inl_tick = b @ u"
      then have "last b \<in> set (replicate m inl_tick)" using last_in_set[OF False] by (metis set_append Un_iff)
      with bk False m show False by simp
    qed
    then obtain p where b: "b = replicate m inl_tick @ p" and xs: "xs = p @ replicate n inl_tick @ r"
      using eq unfolding append_eq_append_conv2 by blast
    with fr bk show ?thesis unfolding tick_candidate_def by (cases p) auto
  qed
next
  assume "(b = [] \<and> m = n \<and> xs = r) \<or>
    (\<exists>p. b = replicate m inl_tick @ p \<and> tick_candidate n xs p r)"
  moreover have "\<not> tick_candidate n xs [] r" using sep n by (cases n) (auto simp: tick_candidate_def)
  ultimately show "tick_candidate n (replicate m inl_tick @ xs) b r"
    using sep by (auto simp: tick_candidate_def split: if_splits)
qed

lemma no_tick_run:
  assumes "0 < m" "0 < n" "tick_front xs"
  shows "inl_no_run n (replicate m inl_tick @ xs) \<longleftrightarrow> m \<noteq> n \<and> inl_no_run n xs"
  unfolding no_tick_iff[OF assms(2)] tick_candidate_run[OF assms] by blast

definition tick_first :: "nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool" where
  "tick_first n xs b r = (tick_candidate n xs b r \<and> inl_no_run n b)"

lemma tick_first_char:
  "c \<noteq> inl_tick \<Longrightarrow> 0 < n \<Longrightarrow>
    tick_first n (c # xs) b r \<longleftrightarrow> (\<exists>p. b = c # p \<and> tick_first n xs p r)"
  unfolding tick_first_def by (auto simp: tick_candidate_char no_tick_char)

lemma tick_first_run:
  assumes m: "0 < m" and n: "0 < n" and sep: "tick_front xs"
  shows "tick_first n (replicate m inl_tick @ xs) b r \<longleftrightarrow>
    (if m = n then b = [] \<and> xs = r else \<exists>p. b = replicate m inl_tick @ p \<and> tick_first n xs p r)"
proof -
  have front: "tick_front p" if "tick_candidate n xs p r" for p
    using sep that by (cases p) (auto simp: tick_candidate_def)
  have no: "inl_no_run n []" unfolding no_tick_iff[OF n] tick_candidate_def using n by auto
  have iff: "inl_no_run n (replicate m inl_tick @ p) \<longleftrightarrow> m \<noteq> n \<and> inl_no_run n p"
    if "tick_candidate n xs p r" for p by (rule no_tick_run[OF m n front[OF that]])
  show ?thesis unfolding tick_first_def tick_candidate_run[OF assms]
    by (auto simp: no iff split: if_splits) (metis iff)+
qed

lemma close_run_iff:
  assumes "0 < n"
  shows "cvi_close_run n acc xs = Some (body,r) \<longleftrightarrow>
    (\<exists>b. body = rev acc @ b \<and> tick_first n xs b r)"
  using assms
proof (induction n acc xs rule: cvi_close_run.induct)
  case (1 n acc)
  then show ?case by (auto simp: tick_first_def tick_candidate_def)
next
  case (2 n acc c xs)
  have tick: "cvi_tick = inl_tick" by (simp add: cvi_tick_def inl_tick_def)
  show ?case
  proof (cases "c = cvi_tick")
    case False
    then have diff: "c \<noteq> inl_tick" using tick by simp
    show ?thesis by (subst cvi_close_run.simps) (auto simp: False "2.IH" "2.prems" tick_first_char[OF diff "2.prems"])
  next
    case True
    let ?s = "c # xs"
    let ?k = "length (takeWhile (\<lambda>x. x = cvi_tick) ?s)"
    let ?t = "dropWhile (\<lambda>x. x = cvi_tick) ?s"
    have k: "0 < ?k" by (simp add: True)
    have split: "?s = replicate ?k inl_tick @ ?t" and front: "tick_front ?t"
      using tick_split[of ?s] unfolding tick by auto
    have first: "tick_first n ?s b r \<longleftrightarrow>
      (if ?k = n then b = [] \<and> ?t = r else \<exists>p. b = replicate ?k cvi_tick @ p \<and> tick_first n ?t p r)" for b
      using tick_first_run[OF k "2.prems" front, of b r] split tick by metis
    have scan: "cvi_close_run n acc ?s = (if ?k = n then Some (rev acc, ?t)
         else cvi_close_run n (replicate ?k cvi_tick @ acc) ?t)"
      by (subst cvi_close_run.simps) (simp only: if_P[OF True] Let_def)
    show ?thesis
    proof (cases "?k = n")
      case True
      show ?thesis unfolding scan first by (simp only: if_P[OF True] option.inject prod.inject; auto)
    next
      case False
      note ih = "2.IH"(1)[OF True refl refl False "2.prems"]
      show ?thesis unfolding scan first by (simp only: if_not_P[OF False] ih rev_append rev_replicate append_assoc; blast)
    qed
  qed
qed

lemma code_span_iff:
  assumes run: "inl_tick_run s n s1"
  shows "cvi_close_run n [] s1 = Some (body,s2) \<longleftrightarrow> inl_code_span s n body s2"
proof -
  have n: "0 < n" using run unfolding inl_tick_run_def by simp
  have unique: "r = s1" if "inl_tick_run s n r" for r
    using that run by (simp add: inl_tick_run_def)
  have eq: "inl_tick_run s n r \<longleftrightarrow> r = s1" for r
  proof
    assume "inl_tick_run s n r"
    then show "r = s1" by (rule unique)
  next
    assume "r = s1"
    then show "inl_tick_run s n r" by (simp only: run)
  qed
  show ?thesis unfolding close_run_iff[OF n] tick_first_def tick_candidate_def inl_code_span_def eq
    by (simp only: rev.simps append_Nil; metis)
qed

lemma code_span_none:
  assumes run: "inl_tick_run s n s1"
  shows "cvi_close_run n [] s1 = None \<longleftrightarrow> \<not> (\<exists>body s2. inl_code_span s n body s2)"
  unfolding code_span_iff[OF run, symmetric] by (cases "cvi_close_run n [] s1") auto

end
