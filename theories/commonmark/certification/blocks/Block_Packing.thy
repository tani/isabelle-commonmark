theory Block_Packing
  imports CommonMark_Cuts.Block_Budget CommonMark_Frames.Ordered_Start_Bound CommonMark_Attributes.Heading_Range Inline_Packing
begin

section \<open>Structural packing costs\<close>

text \<open>The cost includes lookup boundaries and key characters. Expanding
  a packet states what it emits, not the size of its representation.\<close>

lemma budget_literal: "length es \<le> n \<Longrightarrow> bounded_events rs es n"
  by (rule bounded_mono[OF bounded_direct])

lemma digit_space:
  assumes "0 < k" "n < 10 ^ k"
  shows "length (event_digits n) \<le> k"
  using assms
proof (induction k arbitrary: n)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "n < 10")
    case True then show ?thesis by (subst event_digits.simps) simp
  next
    case False
    have positive: "0 < k" using Suc.prems False by (cases k) auto
    have small: "n div 10 < 10 ^ k" using Suc.prems(2)
      by (simp add: div_less_iff_less_mult mult.commute)
    from Suc.IH[OF positive small] False show ?thesis by (subst event_digits.simps) simp
  qed
qed

lemma class_space: "length (class_events info) \<le> length info + 2"
  unfolding class_events_def using length_takeWhile_le[of "\<lambda>c. \<not> event_blank c" info]
  by (cases "takeWhile (\<lambda>c. \<not> event_blank c) info") auto

lemma list_open_space: "ordered_start st \<Longrightarrow> length (list_open_events st) \<le> 13"
proof (cases st)
  case None then show ?thesis by (simp add: list_open_events_def)
next
  case (Some n)
  assume "ordered_start st"
  then have "n < 10 ^ 9" by (simp add: ordered_start_def Some)
  then have lim: "length (event_digits n) \<le> 9" by (rule digit_space[rotated]) simp
  show ?thesis using lim by (simp add: Some list_open_events_def)
qed

lemma list_close_space [simp]: "length (list_close_events st) = 2"
  by (simp add: list_close_events_def)

lemma reference_symbols: "length (ref_tape rs) \<le> 2 * reference_weight rs"
proof (induction rs)
  case Nil show ?case by (simp add: ref_tape_def)
next
  case (Cons r rs)
  obtain k d t where eq: "r = (k,Target d t)" by (cases r; case_tac b) simp
  show ?case using Cons.IH by (cases t; simp add: eq ref_payload_def reference_weight_def def_cost_def; linarith)
qed

lemma budget_box:
  assumes middle: "bounded_events rs ys (48160 * n)" and len: "length xs + length zs \<le> 48160"
  shows "bounded_events rs (xs @ ys @ zs) (48160 * Suc n)"
  by (rule bounded_mono[OF bounded_wrap[OF middle]]) (use len in \<open>simp; linarith\<close>)

lemma budget_plus:
  "bounded_events rs xs (48160 * n) \<Longrightarrow> bounded_events rs ys (48160 * m) \<Longrightarrow>
   bounded_events rs (xs @ ys) (48160 * (n + m))"
  by (simp only: distrib_left, rule bounded_append)

lemma budget_list_box:
  assumes inner: "bounded_events rs xs (48160 * n)" and ord: "ordered_start st"
  shows "bounded_events rs ([FreshLine] @ list_open_events st @ xs @ [FreshLine] @ list_close_events st)
    (48160 * Suc n)"
  by (subst append_assoc[symmetric], rule budget_box[OF inner]) (use list_open_space[OF ord] in simp)

lemma budget_item:
  "bounded_events rs xs (48160 * n) \<Longrightarrow> bounded_events rs ys (48160 * m) \<Longrightarrow>
   bounded_events rs ([Mark ItemOpen] @ xs @ [Mark ItemClose, Verbatim (scalar_of 10)] @ ys)
    (48160 * (Suc n + m))"
  using budget_plus[OF budget_box[where xs="[Mark ItemOpen]" and zs="[Mark ItemClose, Verbatim (scalar_of 10)]"
          and ys=xs and n=n and rs=rs], where m=m and ys=ys] by simp

lemma structural_packing:
  assumes leaf: "\<And>x. bounded_events rs (f x) (48160 * length x)"
  shows "(\<forall>tight. cvr_ok_block b \<longrightarrow> ordered_ok b \<longrightarrow>
    bounded_events rs (block_events f tight b) (48160 * block_weight b)) \<and>
    (\<forall>tight. cvr_ok_blocks bs \<longrightarrow> list_all ordered_ok bs \<longrightarrow>
    bounded_events rs (block_stream f tight bs) (48160 * outline_weight bs)) \<and>
    (\<forall>tight. cvr_ok_items its \<longrightarrow> list_all (list_all ordered_ok) its \<longrightarrow>
    bounded_events rs (item_stream f tight its) (48160 * sum_list (map (\<lambda>xs. Suc (outline_weight xs)) its)))"
proof (rule block_events_block_stream_item_stream.induct, goal_cases)
  case (1 x)
  show ?case
  proof (intro allI impI)
    fix tight
    show "bounded_events rs (block_events f tight (Paragraph x)) (48160 * block_weight (Paragraph x))"
      unfolding block_events.simps block_weight.simps
      by (split if_split, intro conjI impI)
         (rule bounded_mono[OF leaf], simp, rule budget_box[OF leaf], simp)
  qed
next
  case (2 n x)
  show ?case
  proof (intro allI impI)
    fix tight assume "cvr_ok_block (Heading n x)"
    then have len: "length (event_digits n) \<le> 1" by (intro digit_space) auto
    show "bounded_events rs (block_events f tight (Heading n x)) (48160 * block_weight (Heading n x))"
      unfolding block_events.simps block_weight.simps
      by (subst append_assoc[symmetric], subst append_assoc[symmetric], rule budget_box[OF leaf])
         (use len in simp)
  qed
next
  case 3 show ?case by (intro allI impI budget_literal) simp
next
  case (4 info body)
  show ?case by (intro allI impI budget_literal) (use class_space[of info] in \<open>simp; linarith\<close>)
next
  case (5 s) show ?case by (intro allI impI budget_literal) simp
next
  case (6 bs)
  show ?case
    by (intro allI impI, unfold block_events.simps block_weight.simps,
        rule budget_box[OF "6"[rule_format, unfolded outline_weight_def]]) simp_all
next
  case (7 st tg items)
  show ?case by (intro allI impI, unfold block_events.simps block_weight.simps,
      rule budget_list_box[OF "7"[rule_format, unfolded outline_weight_def]]) simp_all
next
  case 8 show ?case by (intro allI impI budget_literal) simp
next
  case (9 b bs)
  show ?case by (intro allI impI, simp only: outline_weight_def block_stream.simps list.map sum_list.Cons,
      rule budget_plus[OF "9"(1)[rule_format] "9"(2)[rule_format, unfolded outline_weight_def]]) simp_all
next
  case 10 show ?case by (intro allI impI budget_literal) simp
next
  case (11 bs its)
  show ?case by (intro allI impI, simp only: item_stream.simps list.map sum_list.Cons,
      rule budget_item[OF "11"(1)[rule_format] "11"(2)[rule_format]]) simp_all
qed

end
