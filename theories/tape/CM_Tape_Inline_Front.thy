theory CM_Tape_Inline_Front
  imports CM_Tape_Inline_Bank
begin

definition i_lex :: in_script where
  "i_lex = use_lx lex_one ;; drain i_tmp i_now"

lemma i_clock_runs:
  assumes run: "runs n prog (clock xs ws) [] (ck_at xs [] ws' 0 out)"
  shows "runs n (use_ck prog) (i_at xs q ar ws zs now) []
    ((i_at xs q ar ws' zs now)(IC CkOut := map i_ck out))"
proof (rule relocate_shared[where f=i_c_lane and enc=i_ck and dec=i_get_ck, OF i_inj(4) i_decode_c run])
  show "i_at xs q ar ws zs now (i_c_lane i) = map i_ck (clock xs ws i)" for i
    by (cases i; simp add: i_full_def)
  show "((i_at xs q ar ws' zs now)(IC CkOut := map i_ck out)) (i_c_lane i) =
    map i_ck (ck_at xs [] ws' 0 out i)" for i
    by (cases i; simp add: i_full_def)
  show "((i_at xs q ar ws' zs now)(IC CkOut := map i_ck out)) j = i_at xs q ar ws zs now j"
    if other: "\<And>i. j \<noteq> i_c_lane i" for j
  proof -
    have "j \<noteq> i_src" "j \<noteq> IC CkLine" "j \<noteq> IC CkOut"
      using other[of CkIn] other[of CkLine] other[of CkOut] by simp_all
    then show ?thesis by (simp add: i_full_def)
  qed
qed

corollary i_clock_blank:
  assumes "runs n prog (clock xs ws) [] (clock xs ws')"
  shows "runs n (use_ck prog) (i_at xs q ar ws zs now) [] (i_at xs q ar ws' zs now)"
  using i_clock_runs[OF assms, where q=q and ar=ar and zs=zs and now=now]
  by (simp add: fun_upd_idem)

end
