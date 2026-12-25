theory Two_Sided_Trimming_Correct
  imports CommonMark_Grammar.Two_Sided_Trimming CommonMark_Attributes.Block_Attributes
begin

lemma trim_word_map:
  assumes "\<And>x. p (enc x) = q x"
  shows "trim_word p (map enc xs) = map enc (trim_word q xs)"
  unfolding trim_word_def
  using assms by (simp only: rev_map dropWhile_map comp_def)

lemma trim_word_agrees:
  "trim_word horizontal xs = bc_trim xs"
  by (simp add: trim_word_def bc_trim_def)

lemma atx_word_agrees:
  "atx_word horizontal (\<lambda>x. point x = 35) xs = bc_atx_body xs"
proof -
  define t where "t = rev (dropWhile horizontal (rev xs))"
  define h where "h = takeWhile (\<lambda>x. point x = 35) (rev t)"
  define u where "u = dropWhile (\<lambda>x. point x = 35) (rev t)"
  have split: "t = rev u @ rev h"
    using takeWhile_dropWhile_id[of "\<lambda>x. point x = 35" "rev t"]
    unfolding h_def u_def by (metis rev_append rev_rev_ident)
  have take: "take (length t - length h) t = rev u" using split by simp
  have cond: "(0 < length h \<and> rev u \<noteq> [] \<and> horizontal (last (rev u))) =
      (h \<noteq> [] \<and> (case u of [] \<Rightarrow> False | c # _ \<Rightarrow> horizontal c))"
    by (cases u) simp_all
  have revt: "dropWhile horizontal (rev xs) = rev t" unfolding t_def by simp
  have spec: "bc_atx_body xs = (if 0 < length h \<and> rev u \<noteq> [] \<and> horizontal (last (rev u))
      then bc_trim (rev u) else bc_trim t)"
    by (simp only: bc_atx_body_def Let_def t_def[symmetric] h_def[symmetric] take)
  have machine: "atx_word horizontal (\<lambda>x. point x = 35) xs =
      trim_word horizontal (rev (if h \<noteq> [] \<and>
        (case u of [] \<Rightarrow> False | c # _ \<Rightarrow> horizontal c) then u else rev t))"
    by (simp only: atx_word_def Let_def revt h_def[symmetric] u_def[symmetric])
  show ?thesis using cond unfolding spec machine trim_word_agrees by simp
qed

lemma atx_remainder_map:
  assumes space: "\<And>x. p (enc x) = q x" and hash: "\<And>x. a (enc x) = b x"
  shows "atx_remainder p a (map enc xs) = map enc (atx_remainder q b xs)"
proof -
  have test: "\<And>ys. (case map enc ys of [] \<Rightarrow> False | c # _ \<Rightarrow> p c) =
      (case ys of [] \<Rightarrow> False | c # _ \<Rightarrow> q c)"
    using space by (case_tac ys) simp_all
  have nil: "\<And>ys. (map enc ys = []) = (ys = [])" by simp
  show ?thesis unfolding atx_remainder_def
    using hash by (simp only: dropWhile_map takeWhile_map comp_def nil test) (split if_splits; simp)
qed

lemma atx_word_map:
  assumes space: "\<And>x. p (enc x) = q x" and hash: "\<And>x. a (enc x) = b x"
  shows "atx_word p a (map enc xs) = map enc (atx_word q b xs)"
proof -
  have form: "\<And>p a xs. atx_word p a xs = trim_word p (rev (atx_remainder p a (dropWhile p (rev xs))))"
    by (simp add: atx_word_def atx_remainder_def Let_def)
  show ?thesis unfolding form
    using space hash by (simp only: rev_map dropWhile_map comp_def atx_remainder_map trim_word_map)
qed

lemma trim_phrase_bc_runs:
  assumes "i \<noteq> j" "s j = []" "s i = map enc xs" "length xs \<le> n"
    and dec: "\<And>x. dec (enc x) = x"
  shows "derives n (trim_phrase i j (\<lambda>c. horizontal (dec c))) s []
    (s(i := map enc (bc_trim xs)))"
  using trim_phrase_runs[of i j s n "\<lambda>c. horizontal (dec c)"] assms
  by (simp add: trim_word_map[where q=horizontal] trim_word_agrees)

lemma atx_phrase_bc_runs:
  assumes "i \<noteq> j" "s j = []" "s i = map enc xs" "length xs \<le> n"
    and dec: "\<And>x. dec (enc x) = x"
  shows "derives n (atx_phrase i j (\<lambda>c. horizontal (dec c)) (\<lambda>c. point (dec c) = 35)) s []
    (s(i := map enc (bc_atx_body xs)))"
  using atx_phrase_runs[of i j s n "\<lambda>c. horizontal (dec c)" "\<lambda>c. point (dec c) = 35"] assms
  by (simp add: atx_word_map[where q=horizontal and b="\<lambda>x. point x = 35"] atx_word_agrees)

lemma bc_atx_no_preceding_whitespace:
  assumes "dropWhile (\<lambda>x. point x = 35) (dropWhile horizontal (rev xs)) = c # cs"
    and "\<not> horizontal c"
  shows "bc_atx_body xs = bc_trim (rev (dropWhile horizontal (rev xs)))"
  using assms atx_word_agrees[of xs]
  by (simp add: atx_word_def Let_def trim_word_agrees)

end
