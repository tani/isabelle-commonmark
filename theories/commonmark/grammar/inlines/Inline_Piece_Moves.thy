theory Inline_Piece_Moves
  imports RTG.RTG_Syntax Inline_Bank
begin

section \<open>Moving complete piece intervals between the shared lanes\<close>

lemma use_b_derives:
  assumes r: "derives n p (b_at zs w) [] (b_at zs' w')"
  shows "derives n (use_b p) (i_full xs q ar ws zs w d t k) [] (i_full xs q ar ws zs' w' d t k)"
proof (rule relocate_shared[where enc=IStack and dec=i_get_b, OF i_inj(2) i_get_b.simps(1) r])
  fix i show "i_full xs q ar ws zs w d t k (IB i) = map IStack (b_at zs w i)"
    by (cases i; simp add: i_full_def comp_def)
next
  fix i show "i_full xs q ar ws zs' w' d t k (IB i) = map IStack (b_at zs' w' i)"
    by (cases i; simp add: i_full_def comp_def)
next
  fix j assume no: "\<And>i. j \<noteq> IB i"
  show "i_full xs q ar ws zs' w' d t k j = i_full xs q ar ws zs w d t k j" by (simp add: i_full_def no)
qed

lemma use_e_derives:
  assumes r: "derives n p (e_idle w []) [] (e_idle w' [])"
  shows "derives n (use_e p) (i_full xs q ar ws zs w d t k) [] (i_full xs q ar ws zs w' d t k)"
proof (rule relocate_shared[where enc=i_piece and dec=i_get_e, OF i_inj(3) i_get_e.simps(1) r])
  fix i show "i_full xs q ar ws zs w d t k (i_e_lane i) = map i_piece (e_idle w [] i)"
    by (cases i; simp add: i_full_def)
next
  fix i show "i_full xs q ar ws zs w' d t k (i_e_lane i) = map i_piece (e_idle w' [] i)"
    by (cases i; simp add: i_full_def)
next
  fix j assume no: "\<And>i. j \<noteq> i_e_lane i"
  show "i_full xs q ar ws zs w' d t k j = i_full xs q ar ws zs w d t k j" using no[of EInput] by (simp add: i_full_def)
qed

text \<open>Only the fixed one- and two-character bracket prefixes use this operation.\<close>

rtg_fragment i_eat :: "nat \<Rightarrow> scalar \<Rightarrow> in_phrase" where
  "i_eat m c" ::=
    \<open>discard i_src m\<close>
    \<open>clear_stack i_prev\<close>
    push "i_prev" "ISrc c"
rtg_end

abbreviation i_out where "i_out xs q ar ws zs w out \<equiv> (i_at xs q ar ws zs w)(IC CkOut := map i_ck out)"

lemma i_eat_derives:
  assumes pos: "0 < n" and len: "length pre = m"
  shows "derives n (i_eat m c) (i_out (pre @ xs) q ar ws zs w out) [] (i_out xs (Some c) ar ws zs w out)"
proof -
  let ?s = "i_out (pre @ xs) q ar ws zs w out"
  let ?t = "i_out xs q ar ws zs w out"
  let ?u = "i_out xs None ar ws zs w out"
  have eq: "?s(i_src := map ISrc xs) = ?t" by (rule ext; simp add: i_full_def)
  have eat: "derives n (discard i_src m) ?s [] ?t"
    using discard_take[where i=i_src and k=m and s="?s" and n=n] eq by (simp add: len[symmetric])
  have clear: "derives n (clear_stack i_prev) ?t [] ?u"
  proof -
    have "?t(i_prev := []) = ?u" by (rule ext; simp add: i_full_def)
    then show ?thesis using clear_stack_derives[where i=i_prev and s="?t" and n=n] by simp
  qed
  have put: "derives n (Store i_prev (ISrc c)) ?u [] (i_out xs (Some c) ar ws zs w out)"
  proof -
    have "?u(i_prev := [ISrc c]) = i_out xs (Some c) ar ws zs w out" by (rule ext; simp add: i_full_def)
    then show ?thesis using scalar_put[where i=i_prev and s="?u" and n=n and a="ISrc c"] pos by simp
  qed
  show ?thesis unfolding i_eat_def by (rule derives_seq0[OF eat derives_seq0[OF clear put]])
qed

lemma i_out_empty [simp]: "i_out xs q ar ws zs w [] = i_at xs q ar ws zs w"
  by (rule ext; simp add: i_full_def)

lemma i_eat_blank:
  assumes "0<n" "length pre = m"
  shows "derives n (i_eat m c) (i_at (pre@xs) q ar ws zs w) [] (i_at xs (Some c) ar ws zs w)"
  using i_eat_derives[OF assms, where c=c and xs=xs and q=q and ar=ar and ws=ws and zs=zs and w=w and out="[]"]
  by (simp only: i_out_empty)

lemma i_clear_candidate:
  "derives n (clear_stack (IC CkOut)) (i_out xs q ar ws zs w out) [] (i_at xs q ar ws zs w)"
  using clear_stack_derives[where n=n and i="IC CkOut" and s="i_out xs q ar ws zs w out"]
    i_out_empty[of xs q ar ws zs w] by simp

lemma i_push_marker:
  assumes "length zs < n"
  shows "derives n (Store i_acc (IStack (BO img True))) (i_live xs q ar ws zs) [] (i_live xs q ar ws (BO img True#zs))"
proof -
  let ?s = "i_live xs q ar ws zs"
  have eq: "?s(i_acc := IStack (BO img True) # map IStack zs) = i_live xs q ar ws (BO img True#zs)"
    by (rule ext; simp add: i_full_def)
  show ?thesis using scalar_put[where n=n and i=i_acc and s="?s" and a="IStack (BO img True)"] assms eq by simp
qed

rtg_fragment i_clean :: in_phrase where
  "i_clean" ::=
    \<open>clear_stack (IC CkLine)\<close>
    \<open>clear_stack i_prev\<close>
rtg_end

lemma i_clean_derives:
  "derives n i_clean (i_live xs q ar ws zs) [] (i_live xs None ar [] zs)"
proof -
  let ?s = "i_live xs q ar ws zs"
  have c: "?s(IC CkLine := [], i_prev := []) = i_live xs None ar [] zs" by (rule ext; simp add: i_full_def)
  show ?thesis unfolding i_clean_def by (subst c[symmetric], rule derives_seq0[OF clear_stack_derives clear_stack_derives])
qed

end
