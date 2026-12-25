theory Thematic_Break_Correct
  imports CommonMark_Grammar.Thematic_Break CommonMark_Attributes.Block_Attributes
begin

lemma tape_horizontal_agrees [simp]: "tape_horizontal c = horizontal c"
  by (simp add: tape_horizontal_def horizontal_def)

lemma underline_result_map:
  "underline_result dec ys = underline_result id (map dec ys)"
  unfolding underline_result_def
  by (cases ys) (simp_all add: dropWhile_map o_def Let_def)

lemma underline_identity_agrees:
  "underline_result id xs = bc_underline xs"
  unfolding underline_result_def bc_underline_def
  by (simp only: tape_horizontal_agrees id_apply dropWhile_eq_drop[symmetric]
      dropWhile_eq_Nil_conv list_all_iff; cases xs; simp)

lemma underline_result_agrees:
  assumes "\<And>c. dec (enc c) = c"
  shows "underline_result dec (map enc xs) = bc_underline xs"
  using underline_result_map[of dec "map enc xs"] assms underline_identity_agrees[of xs]
  by (simp add: o_def)

lemma underline_probe_agrees:
  assumes "i \<noteq> j" "s j = []" "s i = map enc xs" "length (s i) \<le> n"
    "\<And>c. dec (enc c) = c" "derives n (k (bc_underline xs)) s out t"
  shows "derives n (underline_probe i j dec k) s out t"
proof -
  have eq: "underline_result dec (s i) = bc_underline xs"
    unfolding assms(3) by (rule underline_result_agrees) (rule assms(5))
  show ?thesis by (rule underline_probe_derives[OF assms(1,2,4)]) (simp only: eq assms(6))
qed

lemma thematic_count_correct:
  assumes nonblank: "\<not> horizontal c"
  shows "thematic_count_result m id c xs =
    (list_all (\<lambda>x. x = c \<or> horizontal x) xs \<and> m \<le> length (filter (\<lambda>x. x = c) xs))"
  using assms
proof (induction xs arbitrary: m)
  case Nil
  then show ?case by (cases m) simp_all
next
  case (Cons x xs)
  show ?case
  proof (cases "horizontal x")
    case True
    have ne: "x \<noteq> c" using True Cons.prems by auto
    have h: "thematic_count_result m id c (x # xs) = thematic_count_result m id c xs"
      using True by (cases m) (simp_all only: thematic_count_result.simps id_apply tape_horizontal_agrees dropWhile.simps if_True HOL.simp_thms)
    show ?thesis using Cons.IH[OF Cons.prems, of m] True ne h by (simp only: h list_all_iff set_simps filter.simps True ne HOL.simp_thms if_False; auto)
  next
    case False
    show ?thesis
    proof (cases "x = c")
      case True
      then show ?thesis using Cons.IH[of "m - 1"] False
        by (cases m) (auto simp: list_all_iff)
    next
      case FalseX: False
      then show ?thesis using False by (cases m) (simp_all add: list_all_iff)
    qed
  qed
qed

lemma thematic_count_map:
  "thematic_count_result m dec c ys = thematic_count_result m id c (map dec ys)"
proof (induction m arbitrary: ys)
  case 0
  then show ?case by (simp add: dropWhile_map o_def)
next
  case (Suc m)
  show ?case
    by (simp only: thematic_count_result.simps tape_horizontal_agrees id_apply dropWhile_map o_def;
        cases "dropWhile (\<lambda>x. horizontal (dec x)) ys";
        simp only: list.map list.case Suc.IH id_def)
qed

lemma thematic_result_map:
  "thematic_result dec ys = thematic_result id (map dec ys)"
  unfolding thematic_result_def
  by (subst thematic_count_map; simp only: tape_horizontal_agrees id_apply dropWhile_map o_def;
      cases "dropWhile (\<lambda>x. horizontal (dec x)) ys";
      simp only: list.map list.case id_def)

lemma thematic_identity_agrees:
  "thematic_result id xs = bc_thematic xs"
proof (cases "dropWhile horizontal xs")
  case Nil
  then show ?thesis by (simp only: thematic_result_def bc_thematic_def id_apply tape_horizontal_agrees list.case)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "point c = 45 \<or> point c = 95 \<or> point c = 42")
    case True
    have nb: "\<not> horizontal c" using True by (auto simp: horizontal_def)
    show ?thesis using Cons True thematic_count_correct[OF nb, of 3 xs]
      by (simp add: thematic_result_def bc_thematic_def Let_def)
  next
    case False
    then show ?thesis using Cons by (simp add: thematic_result_def bc_thematic_def Let_def)
  qed
qed

lemma thematic_result_agrees:
  assumes "\<And>c. dec (enc c) = c"
  shows "thematic_result dec (map enc xs) = bc_thematic xs"
  using thematic_result_map[of dec "map enc xs"] assms thematic_identity_agrees[of xs]
  by (simp add: o_def)

lemma thematic_probe_agrees:
  assumes "i \<noteq> j" "s j = []" "s i = map enc xs" "length (s i) \<le> n"
    "\<And>c. dec (enc c) = c" "derives n (k (bc_thematic xs)) s out t"
  shows "derives n (thematic_probe i j dec k) s out t"
proof -
  have eq: "thematic_result dec (s i) = bc_thematic xs"
    unfolding assms(3) by (rule thematic_result_agrees) (rule assms(5))
  show ?thesis by (rule thematic_probe_derives[OF assms(1,2,4)]) (simp only: eq assms(6))
qed

end
