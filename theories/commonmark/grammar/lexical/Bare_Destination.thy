theory Bare_Destination
  imports Lookahead_Window RTG.RTG_Syntax
begin

section \<open>Scanning a bare link destination on a private bank\<close>

text \<open>The bank has four tracks over the scalar alphabet. The source track
  holds the unread input and the output track the consumed prefix in reverse
  order. The depth track stores one marker per open parenthesis. The flag
  track is empty while scanning and records the verdict at the end. The scan
  consumes one scalar, or one backslash with its escaped punctuation, per
  loop pass. Control decisions inspect only the visible heads.\<close>

datatype bare_lane = BareSrc | BareOut | BareDepth | BareFlag

instance bare_lane :: finite
proof
  have "UNIV = set [BareSrc, BareOut, BareDepth, BareFlag]"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: bare_lane set)" by (metis finite_set)
qed

abbreviation bare_yes :: scalar where "bare_yes \<equiv> scalar_of 1"
abbreviation bare_no :: scalar where "bare_no \<equiv> scalar_of 0"
abbreviation bare_mark :: scalar where "bare_mark \<equiv> scalar_of 40"

lemma bare_yes_no: "bare_yes \<noteq> bare_no"
  by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)

definition bare_store :: "source \<Rightarrow> source \<Rightarrow> nat \<Rightarrow> scalar list \<Rightarrow>
    (bare_lane, scalar) store" where
  "bare_store cs acc m fl i = (case i of
      BareSrc \<Rightarrow> cs | BareOut \<Rightarrow> acc | BareDepth \<Rightarrow> replicate m bare_mark | BareFlag \<Rightarrow> fl)"

lemma bare_store_lanes [simp]:
  "bare_store cs acc m fl BareSrc = cs"
  "bare_store cs acc m fl BareOut = acc"
  "bare_store cs acc m fl BareDepth = replicate m bare_mark"
  "bare_store cs acc m fl BareFlag = fl"
  by (simp_all add: bare_store_def)

lemma bare_store_src: "(bare_store cs acc m fl)(BareSrc := x) = bare_store x acc m fl"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

lemma bare_store_out: "(bare_store cs acc m fl)(BareOut := x) = bare_store cs x m fl"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

lemma bare_store_flag: "(bare_store cs acc m fl)(BareFlag := x) = bare_store cs acc m x"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

lemma bare_store_move:
  "(bare_store cs acc m fl)(BareSrc := cs', BareOut := c # acc) = bare_store cs' (c # acc) m fl"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

lemma bare_store_push:
  "(bare_store cs acc m fl)(BareDepth := bare_mark # replicate m bare_mark) =
    bare_store cs acc (Suc m) fl"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

lemma bare_store_pop:
  "(bare_store cs acc (Suc m) fl)(BareDepth := replicate m bare_mark) = bare_store cs acc m fl"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

lemma bare_store_depth_clear:
  "(bare_store cs acc m fl)(BareDepth := []) = bare_store cs acc 0 fl"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

lemma bare_store_drained:
  "(bare_store cs acc 0 fl)(BareOut := [], BareSrc := x) = bare_store x [] 0 fl"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

rtg_fragment bare_clear :: "(bare_lane, scalar,scalar) phrase" where
  "bare_clear" ::=
    while "\<lambda>v. v BareDepth \<noteq> None" decreases "BareDepth" (pop "BareDepth")
rtg_end

rtg_fragment bare_fail :: "(bare_lane, scalar,scalar) phrase" where
  "bare_fail" ::=
    bare_clear \<open>drain BareOut BareSrc\<close> push "BareFlag" "bare_no"
rtg_end

rtg_fragment bare_escape :: "(bare_lane, scalar,scalar) phrase" where
  "bare_escape" ::=
    \<open>move1 BareSrc BareOut\<close>
    inspect "v" (
      case_top "v BareSrc"
        on "None" (empty)
        on "Some d" (
          when_top "ascii_punct d" (\<open>move1 BareSrc BareOut\<close>) otherwise_top (empty)))
rtg_end

rtg_fragment bare_step :: "(bare_lane, scalar,scalar) phrase" where
  "bare_step" ::=
    inspect "v" (
      case_top "v BareSrc"
        on "None" (
          case_top "v BareDepth"
            on "None" (push "BareFlag" "bare_yes")
            on "Some _" (bare_fail))
        on "Some c" (
          when_top "point c = 92" (bare_escape) otherwise_top (
          when_top "point c = (ASCII ''('')" (\<open>move1 BareSrc BareOut\<close> push "BareDepth" "bare_mark") otherwise_top (
          when_top "point c = (ASCII '')'')" (
            case_top "v BareDepth"
              on "None" (push "BareFlag" "bare_yes")
              on "Some _" (\<open>move1 BareSrc BareOut\<close> pop "BareDepth")) otherwise_top (
          when_top "point c = 32 \<or> ascii_control c" (
            case_top "v BareDepth"
              on "None" (push "BareFlag" "bare_yes")
              on "Some _" (bare_fail)) otherwise_top (
            \<open>move1 BareSrc BareOut\<close>))))))
rtg_end

rtg_fragment bare_loop :: "(bare_lane, scalar,scalar) phrase" where
  "bare_loop" ::=
    while "\<lambda>v. v BareFlag = None" decreases "BareSrc" (bare_step)
rtg_end

rtg_fragment bare_tidy :: "(bare_lane, scalar,scalar) phrase" where
  "bare_tidy" ::=
    inspect "v" (
      case_top "v BareFlag"
        on "None" (empty)
        on "Some f" (when_top "f = bare_no" (pop "BareFlag") otherwise_top (empty)))
rtg_end

rtg_fragment bare_scan :: "(bare_lane, scalar,scalar) phrase" where
  "bare_scan" ::=
    bare_loop bare_tidy
rtg_end

definition bare_init :: "source \<Rightarrow> (bare_lane, scalar) store" where
  "bare_init xs = bare_store xs [] 0 []"

lemma bare_put_flag:
  assumes "0 < n"
  shows "derives n (Store BareFlag x) (bare_store cs acc m []) [] (bare_store cs acc m [x])"
proof -
  have "derives n (Store BareFlag x) (bare_store cs acc m []) []
    ((bare_store cs acc m [])(BareFlag := [x]))"
    using scalar_put[of "bare_store cs acc m []" BareFlag n x] assms by simp
  then show ?thesis by (simp only: bare_store_flag)
qed

lemma bare_clear_derives: "derives n bare_clear (bare_store cs acc m fl) [] (bare_store cs acc 0 fl)"
proof (induction m)
  case 0
  have "derives n bare_clear (bare_store cs acc 0 fl) [] (bare_store cs acc 0 fl)"
    unfolding bare_clear_def by (rule derives.stop) (simp add: peek_def)
  then show ?case .
next
  case (Suc m)
  have pop: "derives n (Discard BareDepth) (bare_store cs acc (Suc m) fl) [] (bare_store cs acc m fl)"
    using scalar_toss[of "bare_store cs acc (Suc m) fl" BareDepth bare_mark "replicate m bare_mark" n]
    by (simp add: bare_store_pop)
  have "derives n bare_clear (bare_store cs acc (Suc m) fl) [] (bare_store cs acc 0 fl)"
    unfolding bare_clear_def
  proof (rule derives_more0)
    show "(\<lambda>v. v BareDepth \<noteq> None) (peek (bare_store cs acc (Suc m) fl))" by (simp add: peek_def)
    show "derives n (Discard BareDepth) (bare_store cs acc (Suc m) fl) [] (bare_store cs acc m fl)" by (rule pop)
    show "derives n (Repeat (Consume BareDepth) (\<lambda>v. v BareDepth \<noteq> None) (Discard BareDepth))
        (bare_store cs acc m fl) [] (bare_store cs acc 0 fl)" using Suc.IH unfolding bare_clear_def .
    show "(\<lambda>v. v BareDepth \<noteq> None) (peek (bare_store cs acc m fl)) \<Longrightarrow>
        decreases (Consume BareDepth) (bare_store cs acc (Suc m) fl) (bare_store cs acc m fl)" by simp
  qed
  then show ?case .
qed


lemma bare_fail_derives:
  assumes "0 < n" "length acc + length cs \<le> n"
  shows "derives n bare_fail (bare_store cs acc m []) [] (bare_store (rev acc @ cs) [] 0 [bare_no])"
proof -
  let ?s = "bare_store cs acc 0 []"
  have clear: "derives n bare_clear (bare_store cs acc m []) [] ?s"
    by (rule bare_clear_derives)
  have drain: "derives n (drain BareOut BareSrc) ?s [] (bare_store (rev acc @ cs) [] 0 [])"
    using drain_derives[of BareOut BareSrc ?s n] assms by (simp add: bare_store_drained)
  have put: "derives n (Store BareFlag bare_no) (bare_store (rev acc @ cs) [] 0 []) []
      (bare_store (rev acc @ cs) [] 0 [bare_no])"
    by (rule bare_put_flag[OF assms(1)])
  show ?thesis unfolding bare_fail_def
    by (rule derives_seq0[OF clear derives_seq0[OF drain put]])
qed


lemma bare_peek [simp]:
  "peek (bare_store (c # cs) acc m fl) BareSrc = Some c"
  "peek (bare_store [] acc m fl) BareSrc = None"
  "peek (bare_store cs acc 0 fl) BareDepth = None"
  "peek (bare_store cs acc (Suc m) fl) BareDepth = Some bare_mark"
  "peek (bare_store cs acc m []) BareFlag = None"
  "peek (bare_store cs acc m [x]) BareFlag = Some x"
  by (simp_all add: peek_def)

lemma bare_move_derives:
  assumes "length acc < n"
  shows "derives n (move1 BareSrc BareOut) (bare_store (c # cs) acc m fl) []
    (bare_store cs (c # acc) m fl)"
  using move1_derives[of BareSrc BareOut "bare_store (c # cs) acc m fl" c cs n] assms
  by (simp add: bare_store_move)

lemma bare_step_eof_ok:
  assumes "0 < n"
  shows "derives n bare_step (bare_store [] acc 0 []) [] (bare_store [] acc 0 [bare_yes])"
  unfolding bare_step_def by (rule derives.inspect) (simp add: bare_put_flag[OF assms])

lemma bare_step_eof_bad:
  assumes "0 < n" "length acc \<le> n"
  shows "derives n bare_step (bare_store [] acc (Suc m) []) []
    (bare_store (rev acc) [] 0 [bare_no])"
  unfolding bare_step_def by (rule derives.inspect) (use bare_fail_derives[OF assms(1), of acc "[]" "Suc m"] assms(2) in simp)

lemma bare_step_plain:
  assumes "point c \<noteq> 92" "point c \<noteq> 40" "point c \<noteq> 41" "\<not> ascii_control c" "point c \<noteq> 32"
    "length acc < n"
  shows "derives n bare_step (bare_store (c # cs) acc m []) [] (bare_store cs (c # acc) m [])"
  unfolding bare_step_def by (rule derives.inspect) (use assms bare_move_derives in simp)


lemma bare_step_open:
  assumes "point c = 40" "m < n" "length acc < n"
  shows "derives n bare_step (bare_store (c # cs) acc m []) [] (bare_store cs (c # acc) (Suc m) [])"
proof -
  let ?t = "bare_store cs (c # acc) m []"
  have put: "derives n (Store BareDepth bare_mark) ?t [] (bare_store cs (c # acc) (Suc m) [])"
    using scalar_put[of ?t BareDepth n bare_mark] assms(2) by (simp add: bare_store_push)
  have seq: "derives n (move1 BareSrc BareOut ;; Store BareDepth bare_mark)
      (bare_store (c # cs) acc m []) [] (bare_store cs (c # acc) (Suc m) [])"
    by (rule derives_seq0[OF bare_move_derives[OF assms(3)] put])
  show ?thesis unfolding bare_step_def by (rule derives.inspect) (use assms seq in simp)
qed

lemma bare_step_close_in:
  assumes "point c = 41" "length acc < n"
  shows "derives n bare_step (bare_store (c # cs) acc (Suc m) []) []
    (bare_store cs (c # acc) m [])"
proof -
  let ?t = "bare_store cs (c # acc) (Suc m) []"
  have pop: "derives n (Discard BareDepth) ?t [] (bare_store cs (c # acc) m [])"
    using scalar_toss[of ?t BareDepth bare_mark "replicate m bare_mark" n]
    by (simp add: bare_store_pop)
  have seq: "derives n (move1 BareSrc BareOut ;; Discard BareDepth)
      (bare_store (c # cs) acc (Suc m) []) [] (bare_store cs (c # acc) m [])"
    by (rule derives_seq0[OF bare_move_derives[OF assms(2)] pop])
  show ?thesis unfolding bare_step_def by (rule derives.inspect) (use assms seq in simp)
qed

lemma bare_step_stop_ok:
  assumes "point c = 41 \<or> point c = 32 \<or> ascii_control c" "0 < n"
  shows "derives n bare_step (bare_store (c # cs) acc 0 []) [] (bare_store (c # cs) acc 0 [bare_yes])"
  unfolding bare_step_def by (rule derives.inspect)
    (use assms bare_put_flag[OF assms(2)] in \<open>auto simp: ascii_control_def\<close>)

lemma bare_step_stop_bad:
  assumes "point c = 32 \<or> ascii_control c" "0 < n" "length acc + length (c # cs) \<le> n"
  shows "derives n bare_step (bare_store (c # cs) acc (Suc m) []) []
    (bare_store (rev acc @ c # cs) [] 0 [bare_no])"
  unfolding bare_step_def by (rule derives.inspect)
    (use assms bare_fail_derives[OF assms(2,3), of "Suc m"] in \<open>auto simp: ascii_control_def\<close>)


lemma bare_step_escape_punct:
  assumes "point c = 92" "ascii_punct d" "length acc + 2 \<le> n"
  shows "derives n bare_step (bare_store (c # d # cs) acc m []) []
    (bare_store cs (d # c # acc) m [])"
proof -
  have one: "derives n (move1 BareSrc BareOut) (bare_store (c # d # cs) acc m []) []
      (bare_store (d # cs) (c # acc) m [])"
    by (rule bare_move_derives) (use assms(3) in simp)
  have two: "derives n (move1 BareSrc BareOut) (bare_store (d # cs) (c # acc) m []) []
      (bare_store cs (d # c # acc) m [])"
    by (rule bare_move_derives) (use assms(3) in simp)
  have look: "derives n (Predict (\<lambda>v. case v BareSrc of None \<Rightarrow> Silent
      | Some d \<Rightarrow> if ascii_punct d then move1 BareSrc BareOut else Silent))
      (bare_store (d # cs) (c # acc) m []) [] (bare_store cs (d # c # acc) m [])"
    by (rule derives.inspect) (use assms(2) two in simp)
  have esc: "derives n bare_escape (bare_store (c # d # cs) acc m []) []
      (bare_store cs (d # c # acc) m [])"
    unfolding bare_escape_def by (rule derives_seq0[OF one look])
  show ?thesis unfolding bare_step_def by (rule derives.inspect) (use assms(1) esc in simp)
qed

lemma bare_step_escape_other:
  assumes "point c = 92" "\<not> ascii_punct d" "length acc + 1 \<le> n"
  shows "derives n bare_step (bare_store (c # d # cs) acc m []) []
    (bare_store (d # cs) (c # acc) m [])"
proof -
  have one: "derives n (move1 BareSrc BareOut) (bare_store (c # d # cs) acc m []) []
      (bare_store (d # cs) (c # acc) m [])"
    by (rule bare_move_derives) (use assms(3) in simp)
  have look: "derives n (Predict (\<lambda>v. case v BareSrc of None \<Rightarrow> Silent
      | Some d \<Rightarrow> if ascii_punct d then move1 BareSrc BareOut else Silent))
      (bare_store (d # cs) (c # acc) m []) [] (bare_store (d # cs) (c # acc) m [])"
    by (rule derives.inspect) (use assms(2) derives.skip in simp)
  have esc: "derives n bare_escape (bare_store (c # d # cs) acc m []) []
      (bare_store (d # cs) (c # acc) m [])"
    unfolding bare_escape_def by (rule derives_seq0[OF one look])
  show ?thesis unfolding bare_step_def by (rule derives.inspect) (use assms(1) esc in simp)
qed

lemma bare_step_escape_end:
  assumes "point c = 92" "length acc + 1 \<le> n"
  shows "derives n bare_step (bare_store [c] acc m []) [] (bare_store [] (c # acc) m [])"
proof -
  have one: "derives n (move1 BareSrc BareOut) (bare_store [c] acc m []) []
      (bare_store [] (c # acc) m [])"
    by (rule bare_move_derives) (use assms(2) in simp)
  have look: "derives n (Predict (\<lambda>v. case v BareSrc of None \<Rightarrow> Silent
      | Some d \<Rightarrow> if ascii_punct d then move1 BareSrc BareOut else Silent))
      (bare_store [] (c # acc) m []) [] (bare_store [] (c # acc) m [])"
    by (rule derives.inspect) (use derives.skip in simp)
  have esc: "derives n bare_escape (bare_store [c] acc m []) [] (bare_store [] (c # acc) m [])"
    unfolding bare_escape_def by (rule derives_seq0[OF one look])
  show ?thesis unfolding bare_step_def by (rule derives.inspect) (use assms(1) esc in simp)
qed


lemma bare_loop_stop:
  assumes "s BareFlag \<noteq> []"
  shows "derives n bare_loop s [] s"
  unfolding bare_loop_def by (rule derives.stop) (use assms in \<open>simp add: peek_def split: list.splits\<close>)

lemma bare_loop_more:
  assumes "s BareFlag = []" "derives n bare_step s [] t" "derives n bare_loop t ys w"
    "t BareFlag = [] \<Longrightarrow> length (t BareSrc) < length (s BareSrc)"
  shows "derives n bare_loop s ys w"
  unfolding bare_loop_def
proof (rule derives_more0)
  show "(\<lambda>v. v BareFlag = None) (peek s)" using assms(1) by (simp add: peek_def)
  show "derives n bare_step s [] t" by (rule assms(2))
  show "derives n (Repeat (Consume BareSrc) (\<lambda>v. v BareFlag = None) bare_step) t ys w"
    using assms(3) by (simp only: bare_loop_def)
  show "(\<lambda>v. v BareFlag = None) (peek t) \<Longrightarrow> decreases (Consume BareSrc) s t"
    using assms(4) by (simp add: peek_def split: list.splits)
qed

lemma bare_tidy_yes: "derives n bare_tidy (bare_store cs acc m [bare_yes]) [] (bare_store cs acc m [bare_yes])"
  unfolding bare_tidy_def by (rule derives.inspect) (use bare_yes_no in \<open>simp add: derives.skip\<close>)

lemma bare_tidy_no: "derives n bare_tidy (bare_store cs acc m [bare_no]) [] (bare_store cs acc m [])"
proof -
  have "derives n (Discard BareFlag) (bare_store cs acc m [bare_no]) []
      ((bare_store cs acc m [bare_no])(BareFlag := []))"
    by (rule derives.toss) simp
  then show ?thesis unfolding bare_tidy_def by (simp add: derives.inspect bare_store_flag)
qed

lemma bare_scan_yes:
  assumes "derives n bare_loop s [] (bare_store cs acc m [bare_yes])"
  shows "derives n bare_scan s [] (bare_store cs acc m [bare_yes])"
  unfolding bare_scan_def by (rule derives_seq0[OF assms bare_tidy_yes])

lemma bare_scan_no:
  assumes "derives n bare_loop s [] (bare_store cs acc m [bare_no])"
  shows "derives n bare_scan s [] (bare_store cs acc m [])"
  unfolding bare_scan_def by (rule derives_seq0[OF assms bare_tidy_no])

end