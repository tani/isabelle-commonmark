theory EOF
  imports Markdown.Block_EOF Closures Join_Line Line_Stream
begin

context bk_machine begin

theorem bk_eof_derives:
  assumes budget: "65536 * (line_budget ls + 1) \<le> n"
    and result: "read_blocks ls = (bs,rs)"
  shows "derives n bk_eof (bk_cfg (bk_idle []) (fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone []))) []
    (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
proof -
  let ?c = "fold (\<lambda>l c. bc_line c l) ls (BCfg [BFDoc []] BLNone [])"
  let ?s = "bk_idle []"
  have wf: "bc_wf (bfs ?c)" by (rule bc_fold_wf) (simp add: bc_wf_def)
  have nonempty: "bfs ?c \<noteq> []" using bc_wf_nonempty[OF wf] .
  have one: "1 \<le> length (bfs ?c)" using nonempty by (cases "bfs ?c"; simp)
  have free: "bk_free ?s" by (simp add: bk_free_def bk_clean_def)
  have weight: "config_weight ?c \<le> 40 * line_budget ls"
    using bc_fold_budget[of ls "BCfg [BFDoc []] BLNone []"]
    by (simp add: config_weight_def frames_weight_def reference_weight_def)
  have count: "length (bfs ?c) \<le> n"
    using reachable_frame_length[of ls] weight budget
    by (simp add: config_weight_def algebra_simps; linarith)
  have floor: "2997 \<le> n" using budget by simp
  have cap: "64 * (config_weight ?c + 1) \<le> n" using weight budget by (simp add: algebra_simps; linarith)
  have width: "length (bk_run (blf ?c)) \<le> n" by (rule bk_stream_final_run_size[OF budget])
  obtain xb xr where eof: "bc_close_to 1 ?c = BCfg [BFDoc xb] BLNone xr" using bc_eof[OF wf] by blast
  have br: "bs = rev xb" "rs = rev xr" using read_blocks_closed[of ls] result eof by auto
  let ?q = "bk_cfg ?s ?c"
  let ?d = "?q(BkFrames := [], BkOuter := rev (?q BkFrames) @ ?q BkOuter)"
  obtain x xs where frames: "rev (?q BkFrames) = x # xs"
    using nonempty by (cases "rev (?q BkFrames)") (auto simp: bk_cfg_def bk_leaf_def bk_base_def fr_sums_def)
  have drain: "derives n (drain BkFrames BkOuter) ?q [] ?d"
    by (rule drain_derives) (use count in \<open>simp_all add: bk_cfg_def bk_leaf_def bk_base_def fr_sums_def\<close>)
  have move: "derives n (move1 BkOuter BkFrames) ?d [] (?d(BkOuter := xs, BkFrames := [x]))"
  proof -
    have a: "derives n (move1 BkOuter BkFrames) ?d [] (?d(BkOuter := xs, BkFrames := x # ?d BkFrames))"
      by (rule move1_derives) (use frames floor in \<open>simp_all add: bk_cfg_def bk_leaf_def bk_base_def\<close>)
    show ?thesis using a by simp
  qed
  have outer: "bk_sums (drop 1 (rev (bfs ?c))) = xs"
    using arg_cong[OF frames, of "drop 1"]
    by (simp add: bk_cfg_def bk_leaf_def bk_base_def fr_sums_def rev_map drop_map)
  have inner: "bk_sums (drop (length (bfs ?c) - 1) (bfs ?c)) = [x]"
    using arg_cong[OF frames, of "\<lambda>ys. rev (take 1 ys)"]
    by (simp add: bk_cfg_def bk_leaf_def bk_base_def fr_sums_def rev_map take_map rev_take)
  have split: "?d(BkOuter := xs, BkFrames := [x]) = bk_split ?s ?c 1"
    by (rule ext; simp add: bk_split_def outer[symmetric] inner[symmetric])
  have join: "derives n bk_join (bk_split ?s ?c 1) [] (bk_debt ?s ?c 1)"
    by (rule bk_join_derives[OF free one count])
  have close: "derives n bk_close (bk_debt ?s ?c 1) [] (bk_cfg ?s (bc_close_to 1 ?c))"
    by (rule close) (use free wf one count floor cap width in \<open>simp_all add: bk_free_def\<close>)
  have toss: "derives n (Discard BkFrames) (bk_cfg ?s (bc_close_to 1 ?c)) []
      (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
  proof -
    let ?t = "bk_cfg ?s (BCfg [BFDoc xb] BLNone xr)"
    have a: "derives n (Discard BkFrames) ?t [] (?t(BkFrames := []))"
      by (rule derives.toss[where a="BkFr FSDoc" and xs="[]"]) (simp add: bk_cfg_def bk_leaf_def bk_base_def fr_sums_def)
    have eq: "?t(BkFrames := []) = bk_result (rev (outline_beams bs)) (rev (ref_tape rs))"
      by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def bk_result_def fr_sums_def frame_beams_def br rev_map)
    show ?thesis using a by (simp only: eof eq)
  qed
  show ?thesis unfolding bk_eof_def
    by (rule derives_seq0[OF drain]) (rule derives_seq0[OF _ derives_seq0[OF join derives_seq0[OF close toss]]], use move split in simp)
qed

end
end
