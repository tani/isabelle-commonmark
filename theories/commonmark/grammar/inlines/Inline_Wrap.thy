theory Inline_Wrap
  imports RTG.RTG_Syntax Inline_Bank
begin

rtg_fragment i_wrap_join :: "bool \<Rightarrow> bool \<Rightarrow> in_phrase" where
  "i_wrap_join img cite" ::=
    \<open>use_wrap (wrap img cite)\<close>
    \<open>join_tmp b_join\<close>
rtg_end

definition i_wrap_mid where
  "i_wrap_mid xs q ar ws zs out = (i_live xs q ar ws zs)(i_tmp := map i_piece out)"

lemma i_wrap_lift:
  assumes run: "derives n p (wrap_at d t k body []) [] (wrap_at [] [] [] [] out)"
  shows "derives n (use_wrap p) (i_full xs q ar ws zs body d t k) []
    (i_wrap_mid xs q ar ws zs out)"
proof (rule relocate_shared[where f=i_w_lane and enc=i_wrap and dec=i_get_w, OF i_inj(6) i_decode_w run])
  show "i_full xs q ar ws zs body d t k (i_w_lane i) = map i_wrap (wrap_at d t k body [] i)" for i
    by (cases i) (simp_all add: i_full_def)
  show "i_wrap_mid xs q ar ws zs out (i_w_lane i) = map i_wrap (wrap_at [] [] [] [] out i)" for i
    by (cases i) (simp_all add: i_wrap_mid_def i_full_def)
  fix j assume a: "\<And>i. j \<noteq> i_w_lane i"
  have "j \<noteq> i_dest" "j \<noteq> i_title" "j \<noteq> i_key" "j \<noteq> i_now" "j \<noteq> i_tmp"
    using a[of WD] a[of WT] a[of WK] a[of WBody] a[of WOut] by simp_all
  then show "i_wrap_mid xs q ar ws zs out j = i_full xs q ar ws zs body d t k j"
    by (simp add: i_wrap_mid_def i_full_def)
qed

lemma i_join_lift:
  assumes "length zs + length out \<le> n"
  shows "derives n (join_tmp b_join) (i_wrap_mid xs q ar ws zs out) []
    (i_live xs q ar ws (b_word out @ zs))"
proof (rule relocate_shared[OF i_inj(7) _ b_join_derives[OF assms]])
  show "i_get_b (IStack x) = x" for x by simp
  show "i_wrap_mid xs q ar ws zs out (i_join_lane i) = map IStack (b_at zs out i)" for i
    by (cases i) (simp_all add: i_wrap_mid_def i_full_def)
  show "i_live xs q ar ws (b_word out @ zs) (i_join_lane i) = map IStack (b_at (b_word out @ zs) [] i)" for i
    by (cases i) (simp_all add: i_full_def)
  fix j assume a: "\<And>i. j \<noteq> i_join_lane i"
  have "j \<noteq> i_acc" "j \<noteq> i_tmp" using a[of BAcc] a[of BNow] by simp_all
  then show "i_live xs q ar ws (b_word out @ zs) j = i_wrap_mid xs q ar ws zs out j"
    by (simp add: i_wrap_mid_def i_full_def)
qed

lemma i_wrap_join_lift:
  assumes "derives n (wrap img cite) (wrap_at d t k body []) [] (wrap_at [] [] [] [] out)"
    and "length zs + length out \<le> n"
  shows "derives n (i_wrap_join img cite) (i_full xs q ar ws zs body d t k) []
    (i_live xs q ar ws (b_word out @ zs))"
  unfolding i_wrap_join_def by (rule derives_seq0[OF i_wrap_lift[OF assms(1)] i_join_lift[OF assms(2)]])

end
