theory Block_Result
  imports Pass
begin

section \<open>The block outline of a document, for witnesses\<close>

text \<open>The certificate of the block pass (@{thm block_certificate}) does not mention the
  line-by-line description of its result. This theory names it for the lower-bound
  witnesses: the result of a document is the outline and the reference definitions left in the
  document frame after a run of line steps and the end-of-input closure.\<close>

inductive bc_result :: "source list \<Rightarrow> outline \<Rightarrow> references \<Rightarrow> bool" where
  bc_result_intro: "bc_run bc_init ls c \<Longrightarrow> bc_close_to 1 c = BCfg [BFDoc ks] BLNone rf \<Longrightarrow>
    bc_result ls (rev ks) (rev rf)"

lemma bc_resultE:
  assumes "bc_result ls bs rs"
  obtains c ks rf where "bc_run bc_init ls c" "bc_close_to 1 c = BCfg [BFDoc ks] BLNone rf"
    "bs = rev ks" "rs = rev rf"
  using assms by (cases rule: bc_result.cases) blast

lemma bc_step_unique: "bc_step c line c' \<Longrightarrow> bc_step c line c'' \<Longrightarrow> c' = c''"
  by (elim bc_stepE) auto

lemma bc_run_unique: "bc_run c ls d \<Longrightarrow> bc_run c ls d' \<Longrightarrow> d = d'"
proof (induction ls arbitrary: c)
  case Nil then show ?case by (auto elim: bc_run.cases)
next
  case (Cons l ls)
  from Cons.prems obtain c1 where s1: "bc_step c l c1" "bc_run c1 ls d"
    by (auto elim: bc_run.cases)
  from Cons.prems obtain c2 where s2: "bc_step c l c2" "bc_run c2 ls d'"
    by (auto elim: bc_run.cases)
  show ?case using Cons.IH s1 s2 bc_step_unique by blast
qed

lemma bc_result_unique: "bc_result ls bs rs \<Longrightarrow> bc_result ls bs' rs' \<Longrightarrow> bs = bs' \<and> rs = rs'"
  by (elim bc_resultE) (use bc_run_unique in force)

lemma bc_result_core:
  obtains c xb xr where "bc_run bc_init ls c" "line_inv c" "config_weight c \<le> 40 * line_budget ls"
    "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr" "bc_result ls (rev xb) (rev xr)"
    "derives (65536 * (line_budget ls + 1)) (bk_stream ;; bk_eof)
      ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
proof -
  obtain c xb xr where "bc_run bc_init ls c" "line_inv c" "config_weight c \<le> 40 * line_budget ls"
    "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr"
    "derives (65536 * (line_budget ls + 1)) (bk_stream ;; bk_eof)
      ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
    by (rule block_pass_exists[OF order_refl])
  then show thesis by (intro that bc_result_intro) assumption+
qed

theorem bc_result_exists: "\<exists>bs rs. bc_result ls bs rs"
  by (rule bc_result_core[of ls]) blast

theorem bc_result_valid:
  assumes "bc_result ls bs rs"
  shows "cvr_ok_blocks bs" "list_all ordered_ok bs"
proof -
  obtain c xb xr where inv: "line_inv c" and eof: "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr"
    and r: "bc_result ls (rev xb) (rev xr)" by (rule bc_result_core[of ls])
  have bs: "bs = rev xb" using bc_result_unique[OF assms r] by simp
  show "cvr_ok_blocks bs" "list_all ordered_ok bs"
    using bc_eof_sound[OF eof line_invD(3)[OF inv]] by (simp_all add: bs)
qed

theorem bc_result_budget:
  assumes "bc_result ls bs rs"
  shows "outline_weight bs + reference_weight rs \<le> 40 * line_budget ls"
proof -
  obtain c xb xr where weight: "config_weight c \<le> 40 * line_budget ls"
    and eof: "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr"
    and r: "bc_result ls (rev xb) (rev xr)" by (rule bc_result_core[of ls])
  have "bs = rev xb" "rs = rev xr" using bc_result_unique[OF assms r] by simp_all
  then show ?thesis using bc_eof_weight[OF eof] weight by simp
qed

theorem bc_result_normalized_budget:
  assumes "bc_result (normalize xs) bs rs"
  shows "outline_weight bs + reference_weight rs \<le> 40 * (length xs + 1)"
proof -
  have "40 * line_budget (normalize xs) \<le> 40 * (length xs + 1)"
    by (rule mult_le_mono2[OF normalize_budget])
  then show ?thesis by (rule order_trans[OF bc_result_budget[OF assms]])
qed

theorem block_pass_derives:
  assumes budget: "65536 * (line_budget ls + 1) \<le> n" and result: "bc_result ls bs rs"
  shows "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
proof -
  obtain c xb xr where eof: "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr"
    and r: "bc_result ls (rev xb) (rev xr)"
    and der: "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
      (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
  proof -
    obtain c xb xr where "bc_run bc_init ls c" "line_inv c" "config_weight c \<le> 40 * line_budget ls"
      "bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr"
      "derives n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken (tokens_of_lines ls)))) []
        (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
      by (rule block_pass_exists[OF budget])
    then show thesis by (intro that bc_result_intro) assumption+
  qed
  then show ?thesis using bc_result_unique[OF r result] by blast
qed

end
