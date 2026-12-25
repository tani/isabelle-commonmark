theory Block_Stream_Correct
  imports CommonMark_Grammar.Block_Stream Dispatch_Preconditions Opening_Bounds Effect_Dispatch
begin

lemma bk_stream_loop:
  assumes step: "\<And>ts c line. \<lbrakk>line_inv c; length (bk_run (blf c)) \<le> n;
      2997 \<le> n; 512 * (config_weight c + source_capacity line + 1) \<le> n\<rbrakk> \<Longrightarrow>
    \<exists>c'. bc_step c line c' \<and> derives n bk_line ((bk_cfg (bk_idle ts) c)(BkLine := bk_ink line)) []
      (bk_cfg (bk_idle ts) c')"
    and inv: "line_inv c"
    and run: "length (bk_run (blf c)) \<le> n" and floor: "2997 \<le> n"
    and room: "512 * (config_weight c + 40 * line_budget ls + 1) \<le> n"
  shows "\<exists>d. bc_run c ls d \<and> line_inv d \<and> config_weight d \<le> config_weight c + 40 * line_budget ls \<and>
    length (bk_run (blf d)) \<le> max (length (bk_run (blf c))) (4 * line_budget ls) \<and>
    derives n (Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line))
    (bk_cfg (bk_idle (tokens_of_lines ls)) c) [] (bk_cfg (bk_idle []) d)"
  using inv run room
proof (induction ls arbitrary: c)
  case Nil
  have stop: "derives n (Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line))
    (bk_cfg (bk_idle (tokens_of_lines [])) c) [] (bk_cfg (bk_idle []) c)"
    by (simp add: peek_def bk_cfg_def bk_leaf_def bk_base_def derives.stop)
  show ?case
    by (rule exI[of _ c], intro conjI bc_run_nil Nil.prems(1) stop) (simp_all add: line_budget_def)
next
  case (Cons l ls)
  let ?s = "bk_cfg (bk_idle (tokens_of_lines (l # ls))) c"
  let ?t = "(bk_cfg (bk_idle (tokens_of_lines ls)) c)(BkLine := bk_ink l)"
  have cap: "source_capacity l \<le> 4 * length l" using source_capacity_length[of l] by simp
  have lr: "length l \<le> n" using Cons.prems(3) by simp
  have rd: "derives n (read_line BkFeed BkA BkLine bk_token BkChar) ?s [] ?t"
  proof -
    have r: "derives n (read_line BkFeed BkA BkLine bk_token BkChar) ?s []
      (?s(BkFeed := map BkToken (tokens_of_lines ls), BkLine := bk_ink l @ ?s BkLine))"
      by (rule read_line_derives_lines) (use lr in \<open>simp_all add: bk_cfg_def bk_leaf_def bk_base_def\<close>)
    have eq: "?s(BkFeed := map BkToken (tokens_of_lines ls), BkLine := bk_ink l @ ?s BkLine) = ?t"
      by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def fun_upd_def)
    show ?thesis using r eq by simp
  qed
  have line_room: "512 * (config_weight c + source_capacity l + 1) \<le> n"
    using cap Cons.prems(3) by (simp add: algebra_simps; linarith)
  obtain c1 where st: "bc_step c l c1"
    and line: "derives n bk_line ((bk_cfg (bk_idle (tokens_of_lines ls)) c)(BkLine := bk_ink l)) []
      (bk_cfg (bk_idle (tokens_of_lines ls)) c1)"
    using step[OF Cons.prems(1,2) floor line_room] by blast
  have body: "derives n (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line) ?s []
      (bk_cfg (bk_idle (tokens_of_lines ls)) c1)"
    by (rule derives_seq0[OF rd line])
  have w1: "config_weight c1 \<le> config_weight c + 40 * Suc (length l)"
    using bc_step_weight[OF st] cap by (simp add: algebra_simps; linarith)
  have r1: "length (bk_run (blf c1)) \<le> max (length (bk_run (blf c))) (4 * length l)"
    using bk_step_run_size[OF st] cap by (simp add: max_def; linarith)
  have next_run: "length (bk_run (blf c1)) \<le> n"
    using bk_step_run_size[OF st] Cons.prems(2) line_room by (simp add: algebra_simps; linarith)
  have next_room: "512 * (config_weight c1 + 40 * line_budget ls + 1) \<le> n"
    using w1 Cons.prems(3) by (simp add: algebra_simps; linarith)
  obtain d where run: "bc_run c1 ls d" and invd: "line_inv d"
    and wd: "config_weight d \<le> config_weight c1 + 40 * line_budget ls"
    and rd': "length (bk_run (blf d)) \<le> max (length (bk_run (blf c1))) (4 * line_budget ls)"
    and tail: "derives n (Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line))
    (bk_cfg (bk_idle (tokens_of_lines ls)) c1) [] (bk_cfg (bk_idle []) d)"
    using Cons.IH[OF bc_step_inv[OF st Cons.prems(1)] next_run next_room] by blast
  have guard: "(\<lambda>v. v BkFeed \<noteq> None) (peek ?s)"
    by (cases l; simp add: peek_def bk_cfg_def bk_leaf_def bk_base_def)
  have dec: "(\<lambda>v. v BkFeed \<noteq> None) (peek (bk_cfg (bk_idle (tokens_of_lines ls)) c1)) \<Longrightarrow>
      decreases (Consume BkFeed) ?s (bk_cfg (bk_idle (tokens_of_lines ls)) c1)"
    by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
  have wtot: "config_weight d \<le> config_weight c + 40 * line_budget (l # ls)"
    using wd w1 by (simp; linarith)
  have rtot: "length (bk_run (blf d)) \<le> max (length (bk_run (blf c))) (4 * line_budget (l # ls))"
    using rd' r1 by (simp add: max_def split: if_splits; linarith)
  show ?case
    by (rule exI[of _ d], intro conjI bc_run_line[OF st run] invd wtot rtot)
       (rule derives_more0[OF guard body tail], rule dec)
qed

theorem bk_stream_derives:
  assumes budget: "65536 * (line_budget ls + 1) \<le> n"
    and step: "\<And>ts c line. \<lbrakk>line_inv c; length (bk_run (blf c)) \<le> n;
      2997 \<le> n; 512 * (config_weight c + source_capacity line + 1) \<le> n\<rbrakk> \<Longrightarrow>
      \<exists>c'. bc_step c line c' \<and> derives n bk_line ((bk_cfg (bk_idle ts) c)(BkLine := bk_ink line)) []
        (bk_cfg (bk_idle ts) c')"
  shows "\<exists>d. bc_run bc_init ls d \<and> line_inv d \<and> config_weight d \<le> 40 * line_budget ls \<and>
    length (bk_run (blf d)) \<le> n \<and> derives n bk_stream ((\<lambda>_. [])(BkStream := rev (map BkToken (tokens_of_lines ls)))) []
    (bk_cfg (bk_idle []) d)"
proof -
  let ?c = bc_init
  let ?s = "(\<lambda>_. [])(BkStream := rev (map BkToken (tokens_of_lines ls)))"
  let ?t = "bk_idle (tokens_of_lines ls)"
  have size: "length (tokens_of_lines ls) = line_budget ls"
    by (induction ls) (simp_all add: line_budget_def)
  have floor: "2997 \<le> n" using budget by simp
  have unw: "derives n (unwind_lines BkStream BkFeed) ?s [] ?t"
  proof -
    have a: "derives n (unwind_lines BkStream BkFeed) ?s []
      (?s(BkStream := [], BkFeed := map BkToken (tokens_of_lines ls) @ ?s BkFeed))"
      by (rule unwind_lines_derives) (use budget size in simp_all)
    have eq: "?s(BkStream := [], BkFeed := map BkToken (tokens_of_lines ls) @ ?s BkFeed) = ?t"
      by (rule ext; simp add: fun_upd_def)
    show ?thesis using a eq by simp
  qed
  have put: "derives n (Store BkFrames (BkFr FSDoc)) ?t [] (bk_cfg ?t ?c)"
  proof -
    have a0: "derives n (Store BkFrames (BkFr FSDoc)) ?t [] (?t(BkFrames := BkFr FSDoc # ?t BkFrames))"
      by (rule derives.put) (use floor in simp)
    have a: "derives n (Store BkFrames (BkFr FSDoc)) ?t [] (?t(BkFrames := [BkFr FSDoc]))"
      using a0 by simp
    have eq: "?t(BkFrames := [BkFr FSDoc]) = bk_cfg ?t ?c"
      by (rule ext; simp add: bc_init_def bk_cfg_def bk_leaf_def bk_base_def fr_sums_def frame_beams_def ref_tape_def)
    show ?thesis using a eq by simp
  qed
  have room: "512 * (config_weight ?c + 40 * line_budget ls + 1) \<le> n"
    using budget by (simp add: bc_init_def config_weight_def frames_weight_def reference_weight_def algebra_simps; linarith)
  have loops: "\<exists>d. bc_run ?c ls d \<and> line_inv d \<and> config_weight d \<le> config_weight ?c + 40 * line_budget ls \<and>
      length (bk_run (blf d)) \<le> max (length (bk_run (blf ?c))) (4 * line_budget ls) \<and>
      derives n (Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line)) (bk_cfg ?t ?c) []
      (bk_cfg (bk_idle []) d)"
    by (rule bk_stream_loop[OF step _ _ floor room]) (simp_all add: bc_init_def)
  then obtain d where run: "bc_run ?c ls d" and invd: "line_inv d"
    and wd: "config_weight d \<le> config_weight ?c + 40 * line_budget ls"
    and rd: "length (bk_run (blf d)) \<le> max (length (bk_run (blf ?c))) (4 * line_budget ls)"
    and loop: "derives n (Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line)) (bk_cfg ?t ?c) []
      (bk_cfg (bk_idle []) d)" by blast
  have fin_w: "config_weight d \<le> 40 * line_budget ls"
    using wd by (simp add: bc_init_def config_weight_def frames_weight_def reference_weight_def)
  have fin_r: "length (bk_run (blf d)) \<le> n"
    using rd budget by (simp add: bc_init_def max_def; linarith)
  have der: "derives n bk_stream ?s [] (bk_cfg (bk_idle []) d)"
    unfolding bk_stream_def by (rule derives_seq0[OF unw derives_seq0[OF put loop]])
  show ?thesis by (rule exI[of _ d]) (intro conjI run invd fin_w fin_r der)
qed
end
