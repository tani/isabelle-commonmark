theory Block_EOF_Correct
  imports CommonMark_Grammar.Block_EOF Block_Closing Join_Line Block_Stream_Correct
begin

context bk_machine begin

theorem bk_eof_derives:
  assumes budget: "65536 * (line_budget ls + 1) \<le> n"
    and inv: "line_inv c" and weight: "config_weight c \<le> 40 * line_budget ls"
    and width: "length (bk_run (blf c)) \<le> n"
  shows "\<exists>xb xr. bc_close_to 1 c = BCfg [BFDoc xb] BLNone xr \<and>
    derives n bk_eof (bk_cfg (bk_idle []) c) []
      (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
proof -
  let ?c = c
  let ?s = "bk_idle []"
  have wf: "bc_wf (bfs ?c)" by (rule line_invD[OF inv])
  have nonempty: "bfs ?c \<noteq> []" using bc_wf_nonempty[OF wf] .
  have one: "1 \<le> length (bfs ?c)" using nonempty by (cases "bfs ?c"; simp)
  have free: "bk_free ?s" by (simp add: bk_free_def bk_clean_def)
  have count: "length (bfs ?c) \<le> n"
    using wf_frames_weight[OF wf] weight budget
    by (simp add: config_weight_def algebra_simps; linarith)
  have floor: "2997 \<le> n" using budget by simp
  have cap: "64 * (config_weight ?c + 1) \<le> n" using weight budget by (simp add: algebra_simps; linarith)
  obtain xb xr where eof: "bc_close_to 1 ?c = BCfg [BFDoc xb] BLNone xr" by (rule bc_eof[OF wf])
  define bs where "bs = rev xb"
  define rs where "rs = rev xr"
  have br: "bs = rev xb" "rs = rev xr" by (simp_all add: bs_def rs_def)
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
    by (rule bk_close_derives) (use free wf one count floor cap width in \<open>simp_all add: bk_free_def\<close>)
  have toss: "derives n (Discard BkFrames) (bk_cfg ?s (bc_close_to 1 ?c)) []
      (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
  proof -
    let ?t = "bk_cfg ?s (BCfg [BFDoc xb] BLNone xr)"
    have a: "derives n (Discard BkFrames) ?t [] (?t(BkFrames := []))"
      by (rule scalar_toss[where a="BkFr FSDoc" and xs="[]"]) (simp add: bk_cfg_def bk_leaf_def bk_base_def fr_sums_def)
    have eq: "?t(BkFrames := []) = bk_result (rev (outline_beams bs)) (rev (ref_tape rs))"
      by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def bk_result_def fr_sums_def frame_beams_def br rev_map)
    show ?thesis using a by (simp only: eof eq)
  qed
  have "derives n bk_eof ?q [] (bk_result (rev (outline_beams bs)) (rev (ref_tape rs)))"
    unfolding bk_eof_def
    by (rule derives_seq0[OF drain]) (rule derives_seq0[OF _ derives_seq0[OF join derives_seq0[OF close toss]]], use move split in simp)
  then have d: "derives n bk_eof ?q [] (bk_result (rev (outline_beams (rev xb))) (rev (ref_tape (rev xr))))"
    by (simp add: bs_def rs_def)
  show ?thesis by (rule exI[of _ xb], rule exI[of _ xr], rule conjI[OF eof d])
qed

end
end
