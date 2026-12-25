theory Leaf_Lines_Correct
  imports CommonMark_Grammar.Leaf_Lines Block_Budget
begin

section \<open>Leaf line buffer agreement\<close>

lemma line_step_bc: "line_step = (\<lambda>acc l. l @ bc_lf # acc)"
  by (rule ext)+ (simp add: line_step_def bc_lf_def)

lemma lines_text_agree: "lines_text ls = bc_lines ls"
  by (simp add: lines_text_def bc_lines_def line_step_bc)

lemma para_text_agree: "para_text horizontal ls = bc_ptext ls"
  by (simp add: para_text_def bc_ptext_def line_step_bc split: list.splits)

lemma bc_lines_cons_buffer:
  "rev (bc_lines (l # ls)) = bc_lf # rev l @ rev (bc_lines ls)"
  using rev_lines_text_cons[of l ls] by (simp add: lines_text_agree bc_lf_def)

lemma add_bc_leaf_line:
  assumes "src \<noteq> dst" "s src = map enc l"
    "s dst = map enc (rev (bc_lines ls))" "line_budget (l # ls) \<le> n"
  shows "derives n (add_leaf_line src dst enc) s []
    (s(src := [], dst := map enc (rev (bc_lines (l # ls)))))"
  using add_leaf_line_buffer[of src dst s enc l ls n] assms
  by (simp add: lines_text_agree)

lemma bc_ptext_nonempty:
  "bc_ptext (l # ls) = rev (dropWhile horizontal (rev l @ rev (bc_lines ls)))"
proof -
  have "foldl line_step l ls = lines_text ls @ l" by (rule lines_text_fold)
  then show ?thesis by (simp add: bc_ptext_def line_step_bc lines_text_agree)
qed

lemma finish_bc_para:
  assumes ne: "src \<noteq> dst" and dec: "\<And>x. dec (enc x) = x"
    and src: "s src = map enc (rev (bc_lines ls))" and dst: "s dst = []"
    and cap: "line_budget ls \<le> n"
  shows "derives n (finish_para src dst (\<lambda>x. horizontal (dec x))) s []
    (s(src := [], dst := map enc (bc_ptext ls)))"
proof (cases ls)
  case Nil
  have emp: "s src = []" using src Nil by (simp add: bc_lines_def)
  have eq: "s(src := [], dst := map enc (bc_ptext ls)) = s"
    using emp dst Nil by (auto simp: bc_ptext_def fun_eq_iff)
  show ?thesis unfolding eq by (rule finish_para_empty) (use ne emp dst in simp_all)
next
  case (Cons l rest)
  define xs where "xs = rev l @ rev (bc_lines rest)"
  have sc: "s src = enc bc_lf # map enc xs"
    using src Cons by (simp add: bc_lines_cons_buffer xs_def)
  have len: "length (map enc xs) + length (s dst) \<le> n"
    using cap Cons dst by (simp add: xs_def)
  have run: "derives n (finish_para src dst (\<lambda>x. horizontal (dec x))) s []
    (s(src := [], dst := rev (dropWhile (\<lambda>x. horizontal (dec x)) (map enc xs)) @ s dst))"
    by (rule finish_para_nonempty) (use ne sc len in simp_all)
  have drop: "dropWhile (\<lambda>x. horizontal (dec x)) (map enc xs) = map enc (dropWhile horizontal xs)"
    using dec by (induction xs) simp_all
  have eq: "rev (dropWhile (\<lambda>x. horizontal (dec x)) (map enc xs)) @ s dst = map enc (bc_ptext ls)"
    using drop Cons dst by (simp only: append.right_neutral rev_map bc_ptext_nonempty xs_def)
  show ?thesis using run eq by simp
qed

lemma bc_lines_append_buffer:
  "bc_lines (xs @ ys) = bc_lines ys @ bc_lines xs"
  using lines_text_append[of xs ys] by (simp add: lines_text_agree)

lemma indent_blank_agreement:
  assumes sp: "src \<noteq> pending" and dec: "\<And>x. dec (enc x) = x"
    and src: "s src = map enc l" and pen: "s pending = map enc (rev (bc_lines ps))"
    and blank: "bc_blank l" and cap: "line_budget (l # ps) \<le> n"
  shows "derives n (indent_leaf_line src pending scratch dst (\<lambda>x. horizontal (dec x)) enc) s []
    (s(src := [], pending := map enc (rev (bc_lines (l # ps)))))"
proof -
  have all: "list_all (\<lambda>x. horizontal (dec x)) (map enc l)"
    using blank dec by (induction l) (simp_all add: bc_blank_def)
  have room: "length (map enc l) + length (s pending) + 1 \<le> n"
    using pen cap by simp
  have run: "derives n (indent_leaf_line src pending scratch dst (\<lambda>x. horizontal (dec x)) enc) s []
    (s(src := [], pending := enc (scalar_of 10) # rev (map enc l) @ s pending))"
    by (rule indent_leaf_line_blank) (use sp src all room in simp_all)
  show ?thesis using run pen by (simp add: bc_lines_cons_buffer bc_lf_def rev_map)
qed

lemma indent_nonblank_agreement:
  assumes sp: "src \<noteq> pending" and ss: "src \<noteq> scratch" and sd: "src \<noteq> dst"
    and ps: "pending \<noteq> scratch" and pd: "pending \<noteq> dst" and td: "scratch \<noteq> dst"
    and dec: "\<And>x. dec (enc x) = x" and src: "s src = map enc l" and scratch: "s scratch = []"
    and pen: "s pending = map enc (rev (bc_lines bs))"
    and dst: "s dst = map enc (rev (bc_lines cs))"
    and nonblank: "\<not> bc_blank l" and cap: "line_budget (l # bs @ cs) \<le> n"
  shows "derives n (indent_leaf_line src pending scratch dst (\<lambda>x. horizontal (dec x)) enc) s []
    (s(src := [], pending := [], dst := map enc (rev (bc_lines (l # bs @ cs)))))"
proof -
  have all: "list_all (\<lambda>x. horizontal (dec x)) (map enc l) = bc_blank l"
    using dec by (induction l) (simp_all add: bc_blank_def)
  have room: "length (map enc l) + length (s pending) + length (s dst) + 1 \<le> n"
    using pen dst cap by (simp add: add.assoc add.commute add.left_commute)
  have run: "derives n (indent_leaf_line src pending scratch dst (\<lambda>x. horizontal (dec x)) enc) s []
    (s(src := [], pending := [], dst := enc (scalar_of 10) # rev (map enc l) @ s pending @ s dst))"
    by (rule indent_leaf_line_nonblank) (use sp ss sd ps pd td src scratch nonblank all room in simp_all)
  show ?thesis using run pen dst by (simp add: bc_lines_cons_buffer bc_lines_append_buffer bc_lf_def rev_map)
qed

lemma indent_discard_blank_prefix:
  assumes "list_all bc_blank bs" "cs = [] \<or> \<not> bc_blank (hd cs)"
  shows "dropWhile bc_blank (bs @ cs) = cs"
proof -
  have d: "dropWhile bc_blank cs = cs" using assms(2) by (cases cs) simp_all
  show ?thesis using assms(1) d by (induction bs) simp_all
qed

lemma finish_bc_indent:
  assumes pb: "pending \<noteq> buf" and pd: "pending \<noteq> dst" and bd: "buf \<noteq> dst"
    and buf: "s buf = map enc (rev (bc_lines (dropWhile bc_blank ls)))"
    and dst: "s dst = []" and cap: "line_budget ls \<le> n"
  shows "derives n (finish_indent pending buf dst) s []
    (s(pending := [], buf := [], dst := map enc (bc_lines (dropWhile bc_blank ls))))"
proof -
  have room: "length (s buf) + length (s dst) \<le> n"
    using buf dst cap line_budget_dropWhile[of bc_blank ls] by simp
  have run: "derives n (finish_indent pending buf dst) s []
    (s(pending := [], buf := [], dst := rev (s buf) @ s dst))"
    by (rule finish_indent_derives) (use pb pd bd room in simp_all)
  show ?thesis using run buf dst by (simp add: rev_map)
qed
text \<open>The pending lane is exactly the newest blank prefix. Its characters
  are retained, rather than represented by a count, until a nonblank line
  commits them to the code buffer.\<close>

lemma indent_lanes_budget:
  "length (map enc (rev (bc_lines (takeWhile bc_blank ls)))) +
   length (map enc (rev (bc_lines (dropWhile bc_blank ls)))) = line_budget ls"
proof -
  have split: "takeWhile bc_blank ls @ dropWhile bc_blank ls = ls"
    by (rule takeWhile_dropWhile_id)
  have "line_budget (takeWhile bc_blank ls) + line_budget (dropWhile bc_blank ls) = line_budget ls"
    using line_budget_append[of "takeWhile bc_blank ls" "dropWhile bc_blank ls"] split by simp
  then show ?thesis by simp
qed

corollary indent_lanes_fit:
  assumes "line_budget ls \<le> n"
  shows "length (map enc (rev (bc_lines (takeWhile bc_blank ls)))) \<le> n"
    and "length (map enc (rev (bc_lines (dropWhile bc_blank ls)))) \<le> n"
  using indent_lanes_budget[of enc ls] assms by auto

theorem indent_leaf_line_invariant:
  assumes sp: "src \<noteq> pending" and ss: "src \<noteq> scratch" and sd: "src \<noteq> dst"
    and ps: "pending \<noteq> scratch" and pd: "pending \<noteq> dst" and td: "scratch \<noteq> dst"
    and dec: "\<And>x. dec (enc x) = x" and src: "s src = map enc l" and scratch: "s scratch = []"
    and pen: "s pending = map enc (rev (bc_lines (takeWhile bc_blank ls)))"
    and dst: "s dst = map enc (rev (bc_lines (dropWhile bc_blank ls)))"
    and cap: "line_budget (l # ls) \<le> n"
  shows "derives n (indent_leaf_line src pending scratch dst (\<lambda>x. horizontal (dec x)) enc) s []
    (s(src := [], pending := map enc (rev (bc_lines (takeWhile bc_blank (l # ls)))),
       dst := map enc (rev (bc_lines (dropWhile bc_blank (l # ls))))))"
proof -
  define bs where "bs = takeWhile bc_blank ls"
  define cs where "cs = dropWhile bc_blank ls"
  have split: "bs @ cs = ls" by (simp add: bs_def cs_def)
  have pen': "s pending = map enc (rev (bc_lines bs))" using pen by (simp add: bs_def)
  have dst': "s dst = map enc (rev (bc_lines cs))" using dst by (simp add: cs_def)
  have cap': "line_budget (l # bs @ cs) \<le> n" using cap split by simp
  show ?thesis
  proof (cases "bc_blank l")
    case True
    have small: "line_budget (l # bs) \<le> n" using cap' by simp
    have run: "derives n (indent_leaf_line src pending scratch dst (\<lambda>x. horizontal (dec x)) enc) s []
      (s(src := [], pending := map enc (rev (bc_lines (l # bs)))))"
      by (rule indent_blank_agreement) (use sp dec src pen' True small in simp_all)
    have eq: "s(src := [], pending := map enc (rev (bc_lines (l # bs))), dst := map enc (rev (bc_lines cs))) = s(src := [], pending := map enc (rev (bc_lines (l # bs))))"
      using sd pd dst' by (auto simp: fun_eq_iff)
    show ?thesis using run True eq by (simp add: bs_def cs_def)
  next
    case False
    have run: "derives n (indent_leaf_line src pending scratch dst (\<lambda>x. horizontal (dec x)) enc) s []
      (s(src := [], pending := [], dst := map enc (rev (bc_lines (l # bs @ cs)))))"
      by (rule indent_nonblank_agreement) (use sp ss sd ps pd td dec src scratch pen' dst' False cap' in simp_all)
    show ?thesis using run False split by (simp add: bc_lines_def)
  qed
qed
end