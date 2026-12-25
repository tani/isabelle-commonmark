theory Delimited_Text_Correct
  imports CommonMark_Grammar.Delimited_Text CommonMark_Attributes.Reference_Attributes
begin

section \<open>Agreement of the delimited readers with the lexical attributes\<close>

definition qd_opt :: "scalar list \<times> source \<times> source \<Rightarrow> (source \<times> source) option" where
  "qd_opt w = (if fst w = [scalar_of 1] then Some (rev (fst (snd w)), snd (snd w)) else None)"

lemma qd_body_opt: "qd_body k bad xs = qd_opt (qd_walk k bad [] xs)"
  by (auto simp: qd_body_def qd_opt_def split: prod.splits)

lemma rd_angle_walk:
  "rd_angle acc s = qd_opt (qd_walk 62 (\<lambda>x. point x = 60 \<or> point x = 10) acc s)"
proof (induction acc s rule: rd_angle.induct)
  case (1 acc) then show ?case by (simp add: qd_opt_def)
next
  case (2 acc c cs)
  show ?case
    unfolding rd_angle.simps(2)[of acc c cs] qd_walk.simps(2)[of 62 "\<lambda>x. point x = 60 \<or> point x = 10" acc c cs]
    using 2 scalar_of_01
    by (auto simp del: rd_angle.simps(2) qd_walk.simps(2) simp: qd_opt_def
        split: if_splits list.splits)
qed

lemma rd_title_body_walk:
  "rd_title_body p q acc s = qd_opt (qd_walk q (\<lambda>x. p \<and> point x = 40) acc s)"
proof (induction p q acc s rule: rd_title_body.induct)
  case (1 p q acc) then show ?case by (simp add: qd_opt_def)
next
  case (2 p q acc c cs)
  show ?case
    unfolding rd_title_body.simps(2)[of p q acc c cs]
      qd_walk.simps(2)[of q "\<lambda>x. p \<and> point x = 40" acc c cs]
    using 2 scalar_of_01
    by (auto simp del: rd_title_body.simps(2) qd_walk.simps(2) simp: qd_opt_def
        split: if_splits list.splits)
qed

lemma qd_clean_rd: "qd_clean b cs = rd_clean b cs"
  by (induction cs arbitrary: b) simp_all

lemma qd_angle_bad_eq: "qd_angle_bad = (\<lambda>x. point x = 60 \<or> point x = 10)"
  by (auto simp: fun_eq_iff qd_angle_bad_def)

lemma qd_angle_rd:
  "qd_angle (c # cs) = (if point c = 60 then rd_angle [] cs else None)"
  by (simp add: qd_angle_def qd_body_opt rd_angle_walk qd_angle_bad_eq)

lemma qd_title_rd: "qd_title xs = rd_title xs"
proof (cases xs)
  case Nil then show ?thesis by (simp add: qd_title_def rd_title_def)
next
  case (Cons c cs)
  have quote: "point c \<noteq> 40 \<Longrightarrow> qd_title_bad c = (\<lambda>x. False \<and> point x = 40)"
    by (auto simp: qd_title_bad_def fun_eq_iff)
  have paren: "point c = 40 \<Longrightarrow> qd_title_bad c = (\<lambda>x. True \<and> point x = 40)"
    by (auto simp: qd_title_bad_def fun_eq_iff)
  show ?thesis
  proof (cases "point c = 40")
    case True
    then show ?thesis
      by (simp add: Cons qd_title_def rd_title_def qd_title_open_def qd_title_close_def paren
          qd_body_opt rd_title_body_walk qd_clean_rd split: option.splits prod.splits)
  next
    case False
    then show ?thesis
      by (cases "point c = 34 \<or> point c = 39")
        (simp_all add: Cons qd_title_def rd_title_def qd_title_open_def qd_title_close_def quote
          qd_body_opt rd_title_body_walk qd_clean_rd split: option.splits prod.splits)
  qed
qed

subsection \<open>Exact derivations\<close>

definition qd_ok :: "qd_store \<Rightarrow> (source \<times> source) option \<Rightarrow> qd_store" where
  "qd_ok s r = qd_result s r"

theorem qd_angle_exact:
  assumes "0 < n" "length (s QdSrc) \<le> n" "s QdBody = []" "s QdFlag = []"
    "s QdSrc = c # cs" "point c = 60"
  shows "derives n qd_angle_phrase s []
    (case rd_angle [] cs of None \<Rightarrow> s
     | Some (d, r) \<Rightarrow> s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1]))"
proof -
  have "derives n qd_angle_phrase s [] (qd_result s (qd_angle (s QdSrc)))"
    by (rule qd_angle_derives[OF assms(1-4)])
  moreover have "qd_result s (qd_angle (s QdSrc)) =
    (case rd_angle [] cs of None \<Rightarrow> s
     | Some (d, r) \<Rightarrow> s(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1]))"
    using assms(5,6)
  proof (cases "rd_angle [] cs")
    case None then show ?thesis using assms(5,6) by (simp add: qd_angle_rd)
  next
    case (Some pr)
    obtain d r where "pr = (d, r)" by (cases pr)
    then show ?thesis using assms(5,6) Some by (simp add: qd_angle_rd)
  qed
  ultimately show ?thesis by simp
qed

theorem qd_title_exact:
  assumes "0 < n" "length (s QdSrc) \<le> n" "s QdBody = []" "s QdFlag = []" "s QdSpare = []"
  shows "derives n qd_title_phrase s []
    (case rd_title (s QdSrc) of None \<Rightarrow> s
     | Some (t, r) \<Rightarrow> s(QdSrc := r, QdBody := rev t, QdFlag := [scalar_of 1]))"
proof -
  have "derives n qd_title_phrase s [] (qd_result s (qd_title (s QdSrc)))"
    by (rule qd_title_derives[OF assms])
  moreover have "qd_result s (qd_title (s QdSrc)) =
    (case rd_title (s QdSrc) of None \<Rightarrow> s
     | Some (t, r) \<Rightarrow> s(QdSrc := r, QdBody := rev t, QdFlag := [scalar_of 1]))"
  proof (cases "rd_title (s QdSrc)")
    case None then show ?thesis by (simp add: qd_title_rd)
  next
    case (Some pr)
    obtain t r where "pr = (t, r)" by (cases pr)
    then show ?thesis using Some by (simp add: qd_title_rd)
  qed
  ultimately show ?thesis by simp
qed

subsection \<open>Runs from the blank bank\<close>

corollary qd_angle_input_success:
  assumes "0 < n" "length xs \<le> n" "xs = c # cs" "point c = 60" "rd_angle [] cs = Some (d, r)"
  shows "derives n qd_angle_phrase (qd_input xs) []
    (qd_blank(QdSrc := r, QdBody := rev d, QdFlag := [scalar_of 1]))"
  using qd_angle_exact[of n "qd_input xs" c cs] assms by (simp add: qd_input_def qd_blank_def)

corollary qd_angle_input_failure:
  assumes "0 < n" "length xs \<le> n" "xs = c # cs" "point c = 60" "rd_angle [] cs = None"
  shows "derives n qd_angle_phrase (qd_input xs) [] (qd_input xs)"
  using qd_angle_exact[of n "qd_input xs" c cs] assms by (simp add: qd_input_def qd_blank_def)

corollary qd_title_input_success:
  assumes "0 < n" "length xs \<le> n" "rd_title xs = Some (t, r)"
  shows "derives n qd_title_phrase (qd_input xs) []
    (qd_blank(QdSrc := r, QdBody := rev t, QdFlag := [scalar_of 1]))"
  using qd_title_exact[of n "qd_input xs"] assms by (simp add: qd_input_def qd_blank_def)

corollary qd_title_input_failure:
  assumes "0 < n" "length xs \<le> n" "rd_title xs = None"
  shows "derives n qd_title_phrase (qd_input xs) [] (qd_input xs)"
  using qd_title_exact[of n "qd_input xs"] assms by (simp add: qd_input_def qd_blank_def)

end
