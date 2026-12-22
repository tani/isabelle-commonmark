theory Tape_Cut
  imports Tape_Cut_Bank
begin

section \<open>Iterate a reversible prefix scanner and restore the entire field\<close>

definition cut_guard :: "(cut_lane,scalar) tops \<Rightarrow> bool" where
  "cut_guard v = (v CutFlag \<noteq> None \<and> v CutSrc \<noteq> None)"

definition cut_loop :: "cut_script \<Rightarrow> cut_script" where
  "cut_loop p = Loop (Consume CutSrc) cut_guard (Toss CutFlag ;; p)"

definition cut_probe :: "cut_script \<Rightarrow> cut_script" where
  "cut_probe p = (Put CutFlag (scalar_of 1) ;; cut_loop p ;; drain CutSaved CutSrc)"

lemma cut_test [simp]: "cut_guard (peek (cut_at xs ys f)) \<longleftrightarrow> (f \<and> xs \<noteq> [])"
  by (cases xs; cases f; simp add: cut_guard_def peek_def)

lemma cut_done:
  "\<not> f \<or> xs=[] \<Longrightarrow> runs n (cut_loop p) (cut_at xs ys f) [] (cut_at xs ys f)"
  unfolding cut_loop_def by (rule runs.stop) auto

lemma cut_more:
  assumes ne: "xs\<noteq>[]" and body: "runs n p (cut_at xs ys False) [] u" and rest: "runs n (cut_loop p) u [] v"
    and shrink: "cut_guard (peek u) \<Longrightarrow> length (u CutSrc) < length xs"
  shows "runs n (cut_loop p) (cut_at xs ys True) [] v"
  unfolding cut_loop_def
  by (rule runs_more0, simp add: ne, rule runs_seq0[OF cut_flag_toss body])
    (rule rest[unfolded cut_loop_def], use shrink in simp)

lemma cut_restore:
  assumes "length (u@xs) \<le> n"
  shows "runs n (drain CutSaved CutSrc) (cut_at xs (rev u) b) [] (cut_at (u@xs) [] b)"
proof -
  let ?s = "cut_at xs (rev u) b"
  have eq: "?s(CutSaved := [], CutSrc := u@xs) = cut_at (u@xs) [] b" by (rule ext; simp add: cut_at_def)
  show ?thesis using drain_runs[where s="?s" and src=CutSaved and dst=CutSrc and n=n] assms eq by simp
qed

section \<open>Reversible right trim on the paragraph buffer\<close>

type_synonym test_lane = "cut_lane + unit"
type_synonym test_script = "(test_lane,scalar) script"
type_synonym test_store = "(test_lane,scalar) store"

abbreviation spare_test :: test_lane where "spare_test \<equiv> Inr ()"
abbreviation test_state :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> bool \<Rightarrow> test_store" where
  "test_state xs ys tail flag \<equiv> mount id (\<lambda>_. tail) (cut_at xs ys flag)"

lemma test_rows [simp]:
  "test_state xs ys tail f (Inl CutSrc) = xs" "test_state xs ys tail f (Inl CutSaved) = ys"
  "test_state xs ys tail f (Inl CutFlag) = (if f then [scalar_of 1] else [])" "test_state xs ys tail f spare_test = tail"
  by (simp_all add: mount_def)

definition test_para :: "cut_script \<Rightarrow> test_script" where
  "test_para p = (Inspect (\<lambda>v. if v (Inl CutSaved) = None then Skip else move1 (Inl CutSaved) spare_test) ;;
     scan_while (Inl CutSaved) spare_test horizontal ;; drain (Inl CutSaved) (Inl CutSrc) ;;
     relocate Inl id id p ;; drain (Inl CutSrc) (Inl CutSaved) ;; drain spare_test (Inl CutSaved))"

lemma test_drain:
  assumes "length xs \<le> n"
  shows "runs n (drain (Inl CutSaved) (Inl CutSrc)) (test_state [] xs tail b) [] (test_state (rev xs) [] tail b)"
    and "runs n (drain (Inl CutSrc) (Inl CutSaved)) (test_state (rev xs) [] tail b) [] (test_state [] xs tail b)"
proof -
  let ?s = "test_state [] xs tail b" and ?t = "test_state (rev xs) [] tail b"
  have a: "?s(Inl CutSaved := [], Inl CutSrc := rev xs) = ?t" and z: "?t(Inl CutSrc := [], Inl CutSaved := xs) = ?s"
    by (rule ext; case_tac x; simp add: mount_def cut_at_def)+
  show "runs n (drain (Inl CutSaved) (Inl CutSrc)) ?s [] ?t"
    using drain_runs[where s="?s" and src="Inl CutSaved" and dst="Inl CutSrc" and n=n] a assms by simp
  show "runs n (drain (Inl CutSrc) (Inl CutSaved)) ?t [] ?s"
    using drain_runs[where s="?t" and src="Inl CutSrc" and dst="Inl CutSaved" and n=n] z assms by simp
qed
lemma test_skip_lf:
  assumes "length xs \<le> n"
  shows "runs n (Inspect (\<lambda>v. if v (Inl CutSaved) = None then Skip else move1 (Inl CutSaved) spare_test))
     (test_state [] xs [] False) [] (test_state [] (tl xs) (take 1 xs) False)"
proof (cases xs)
  case Nil then show ?thesis by (simp add: runs.inspect runs.skip peek_def)
next
  case (Cons a ys)
  let ?s = "test_state [] (a#ys) [] False"
  have eq: "?s(Inl CutSaved := ys, spare_test := [a]) = test_state [] ys [a] False"
    by (rule ext; case_tac x; simp add: mount_def cut_at_def)
  have b: "runs n (move1 (Inl CutSaved) spare_test) ?s [] (test_state [] ys [a] False)"
    using move1_runs[where s="?s" and src="Inl CutSaved" and dst=spare_test and n=n and x=a and xs=ys] assms Cons eq by simp
  show ?thesis unfolding Cons by (rule runs.inspect) (simp add: peek_def b)
qed

lemma test_trim:
  assumes "length xs + length a \<le> n"
  shows "runs n (scan_while (Inl CutSaved) spare_test horizontal) (test_state [] xs a False) []
     (test_state [] (dropWhile horizontal xs) (rev (takeWhile horizontal xs) @ a) False)"
proof -
  let ?s = "test_state [] xs a False"
  have eq: "?s(Inl CutSaved := dropWhile horizontal xs, spare_test := rev (takeWhile horizontal xs) @ a) =
     test_state [] (dropWhile horizontal xs) (rev (takeWhile horizontal xs) @ a) False"
    by (rule ext; case_tac x; simp add: mount_def cut_at_def)
  show ?thesis using scan_while_runs[where s="?s" and src="Inl CutSaved" and dst=spare_test and n=n and p=horizontal]
    eq assms by simp
qed

lemma test_finish:
  assumes "length (rev a @ xs) \<le> n"
  shows "runs n (drain spare_test (Inl CutSaved)) (test_state [] xs a b) [] (test_state [] (rev a @ xs) [] b)"
proof -
  let ?s = "test_state [] xs a b"
  have eq: "?s(spare_test := [], Inl CutSaved := rev a @ xs) = test_state [] (rev a @ xs) [] b"
    by (rule ext; case_tac x; simp add: mount_def cut_at_def)
  show ?thesis using drain_runs[where s="?s" and src=spare_test and dst="Inl CutSaved" and n=n] assms eq by simp
qed

lemma test_para_runs:
  assumes cap: "length xs \<le> n"
    and p: "runs n p (cut_at (rev (dropWhile horizontal (tl xs))) [] False) []
                     (cut_at (rev (dropWhile horizontal (tl xs))) [] b)"
  shows "runs n (test_para p) (test_state [] xs [] False) [] (test_state [] xs [] b)"
proof -
  let ?a = "rev (takeWhile horizontal (tl xs)) @ take 1 xs"
  let ?r = "dropWhile horizontal (tl xs)"
  have eq: "rev ?a @ ?r = xs" by (cases xs; simp)
  have len: "length (tl xs) + length (take 1 xs) \<le> n" using cap by (cases xs; simp)
  have size: "length ?r \<le> n" using cap length_dropWhile_le[of horizontal "tl xs"] by simp
  have run: "runs n (relocate Inl id id p) (test_state (rev ?r) [] ?a False) [] (test_state (rev ?r) [] ?a b)"
    by (rule mount_runs[OF _ p]) simp
  have endp: "runs n (drain spare_test (Inl CutSaved)) (test_state [] ?r ?a b) [] (test_state [] xs [] b)"
    using test_finish[where xs="?r" and a="?a" and b=b and n=n] cap by (simp only: eq)
  show ?thesis unfolding test_para_def by (rule runs_seq0[OF test_skip_lf[OF cap]
    runs_seq0[OF test_trim[OF len] runs_seq0[OF test_drain(1)[OF size] runs_seq0[OF run
      runs_seq0[OF test_drain(2)[OF size] endp]]]]])
qed

end
