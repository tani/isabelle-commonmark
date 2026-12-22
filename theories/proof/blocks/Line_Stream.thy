theory Line_Stream
  imports Markdown.Block_Stream Dispatch_Bounds Opening_Bounds
begin

lemma bk_stream_loop:
  assumes step: "\<And>ts c line. \<lbrakk>bc_wf (bfs c); cfg_ok c; length (bk_run (blf c)) \<le> n;
      2997 \<le> n; 512 * (config_weight c + source_capacity line + 1) \<le> n\<rbrakk> \<Longrightarrow>
    derives n bk_line ((bk_cfg (bk_idle ts) c)(BkLine := bk_ink line)) []
      (bk_cfg (bk_idle ts) (bc_line c line))"
    and wf: "bc_wf (bfs c)" and ok: "cfg_ok c"
    and run: "length (bk_run (blf c)) \<le> n" and floor: "2997 \<le> n"
    and room: "512 * (config_weight c + 40 * line_budget ls + 1) \<le> n"
  shows "derives n (Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line))
    (bk_cfg (bk_idle (tokens_of_lines ls)) c) []
    (bk_cfg (bk_idle []) (fold (\<lambda>l c. bc_line c l) ls c))"
  using wf ok run room
proof (induction ls arbitrary: c)
  case Nil
  then show ?case by (simp add: peek_def bk_cfg_def bk_leaf_def bk_base_def derives.stop)
next
  case (Cons l ls)
  let ?s = "bk_cfg (bk_idle (tokens_of_lines (l # ls))) c"
  let ?t = "(bk_cfg (bk_idle (tokens_of_lines ls)) c)(BkLine := bk_ink l)"
  have cap: "source_capacity l \<le> 4 * length l" using source_capacity_length[of l] by simp
  have lr: "length l \<le> n" using Cons.prems(4) by simp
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
    using cap Cons.prems(4) by (simp add: algebra_simps; linarith)
  have body: "derives n (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line) ?s []
      (bk_cfg (bk_idle (tokens_of_lines ls)) (bc_line c l))"
    by (rule derives_seq0[OF rd step[OF Cons.prems(1,2,3) floor line_room]])
  have next_run: "length (bk_run (blf (bc_line c l))) \<le> n"
    using bk_line_run_size[of c l] Cons.prems(3) line_room by (simp add: algebra_simps; linarith)
  have next_room: "512 * (config_weight (bc_line c l) + 40 * line_budget ls + 1) \<le> n"
    using bc_line_length_budget[of c l] Cons.prems(4) by (simp add: algebra_simps; linarith)
  have tail: "derives n (Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line))
    (bk_cfg (bk_idle (tokens_of_lines ls)) (bc_line c l)) []
    (bk_cfg (bk_idle []) (fold (\<lambda>l c. bc_line c l) ls (bc_line c l)))"
    by (rule Cons.IH[OF bc_line_wf[OF Cons.prems(1)] cfg_ok_line[OF Cons.prems(2)] next_run next_room])
  have guard: "(\<lambda>v. v BkFeed \<noteq> None) (peek ?s)"
    by (cases l; simp add: peek_def bk_cfg_def bk_leaf_def bk_base_def)
  have dec: "(\<lambda>v. v BkFeed \<noteq> None) (peek (bk_cfg (bk_idle (tokens_of_lines ls)) (bc_line c l))) \<Longrightarrow>
      decreases (Consume BkFeed) ?s (bk_cfg (bk_idle (tokens_of_lines ls)) (bc_line c l))"
    by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
  show ?case unfolding fold_simps by (rule derives_more0[OF guard body tail]) (rule dec)
qed



lemma bk_fold_run_size:
  "length (bk_run (blf (fold (\<lambda>l c. bc_line c l) ls c))) \<le>
    max (length (bk_run (blf c))) (4 * line_budget ls)"
proof (induction ls arbitrary: c)
  case Nil then show ?case by (simp add: line_budget_def)
next
  case (Cons l ls)
  have a: "length (bk_run (blf (bc_line c l))) \<le>
      max (length (bk_run (blf c))) (4 * length l)"
    using bk_line_run_size[of c l] source_capacity_length[of l] by (auto simp: max_def; linarith)
  show ?case using Cons.IH[of "bc_line c l"] a by (simp; linarith)
qed

theorem bk_stream_final_run_size:
  assumes "65536 * (line_budget ls + 1) \<le> n"
  shows "length (bk_run (blf (fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone [])))) \<le> n"
  using bk_fold_run_size[of ls "BCfg [BFDoc []] BLNone []"] assms by simp

theorem bk_stream_derives:
  assumes budget: "65536 * (line_budget ls + 1) \<le> n"
    and step: "\<And>ts c line. \<lbrakk>bc_wf (bfs c); cfg_ok c; length (bk_run (blf c)) \<le> n;
      2997 \<le> n; 512 * (config_weight c + source_capacity line + 1) \<le> n\<rbrakk> \<Longrightarrow>
      derives n bk_line ((bk_cfg (bk_idle ts) c)(BkLine := bk_ink line)) []
        (bk_cfg (bk_idle ts) (bc_line c line))"
  shows "derives n bk_stream ((\<lambda>_. [])(BkStream := rev (map BkToken (tokens_of_lines ls)))) []
    (bk_cfg (bk_idle []) (fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone [])))"
proof -
  let ?c = "BCfg [BFDoc []] BLNone []"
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
      by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def fr_sums_def frame_beams_def ref_tape_def)
    show ?thesis using a eq by simp
  qed
  have room: "512 * (config_weight ?c + 40 * line_budget ls + 1) \<le> n"
    using budget by (simp add: config_weight_def frames_weight_def reference_weight_def algebra_simps; linarith)
  have loop: "derives n (Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line)) (bk_cfg ?t ?c) []
      (bk_cfg (bk_idle []) (fold (\<lambda>l c. bc_line c l) ls ?c))"
    by (rule bk_stream_loop[OF step _ _ _ floor room]) (simp_all add: bc_wf_def)
  show ?thesis unfolding bk_stream_def by (rule derives_seq0[OF unw derives_seq0[OF put loop]])
qed
end
