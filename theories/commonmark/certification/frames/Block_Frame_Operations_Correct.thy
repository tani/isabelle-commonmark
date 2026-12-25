theory Block_Frame_Operations_Correct
  imports CommonMark_Grammar.Block_Frame_Operations Block_Bank_Representation
begin

lemma bk_gap_derives:
  assumes clean: "bk_clean s" and size: "length (bfs c) \<le> n"
  shows "derives n (bk_gap b) (bk_cfg s c) [] (bk_cfg s (bc_flag b c))"
proof -
  have src: "bk_cfg s c BkFrames = bk_sums (bfs c)"
    "bk_cfg s c BkA = []"
    using clean by (simp_all add: bk_cfg_def bk_leaf_def bk_base_def bk_clean_rows)
  have run: "derives n (bk.map_gap BkFrames BkA b) (bk_cfg s c) []
      ((bk_cfg s c)(BkFrames := bk_sums (bfs (bc_flag b c))))"
    by (rule frame_codec.map_gap_flag[where enc=BkFr and dec=bk_frame and A=BkFrames and B=BkA and s="bk_cfg s c" and c=c and n=n and b=b, OF bk.frame_codec_axioms _ src size]) simp
  have eq: "(bk_cfg s c)(BkFrames := bk_sums (bfs (bc_flag b c))) = bk_cfg s (bc_flag b c)"
    by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def bc_flag_def frame_beams_def comp_def)
  show ?thesis using run unfolding bk_gap_def eq .
qed


lemma close_to_none_shape:
  "bc_close_to k (BCfg fs BLNone rf) = BCfg (bfs (bc_close_to k (BCfg fs BLNone rf))) BLNone rf"
  by (induction k "BCfg fs BLNone rf" arbitrary: fs rule: bc_close_to.induct)
     (subst bc_close_to.simps; auto)

lemma bk_pay_derives:
  assumes wf: "bc_wf fs" and k: "0 < k" "k \<le> length fs"
    and size: "length fs \<le> n" and bound: "7 * frames_weight fs \<le> n"
  shows "derives n bk_pay ((bk_cfg s (BCfg fs BLNone rf))(BkDebt := replicate (length fs-k) bk_tick)) []
    ((bk_cfg s (bc_close_to k (BCfg fs BLNone rf)))(BkDebt := []))"
proof -
  let ?xs = "replicate (length fs-k) bk_tick"
  let ?base = "bk_cfg s (BCfg fs BLNone rf)"
  have debt: "length ?xs + k = length fs" using k by simp
  have dis: "distinct [BkFrames,BkTree,BkDebt]" by simp
  have r: "derives n (bk.pay_frames BkFrames BkTree BkDebt)
      (close_codec.framed BkFr BkBeam BkFrames BkTree (?base(BkDebt := ?xs)) fs) []
      (close_codec.framed BkFr BkBeam BkFrames BkTree (?base(BkDebt := [])) (bfs (bc_close_to k (BCfg fs BLNone rf))))"
    by (rule close_codec.pay_frames_derives[where enc=BkFr and dec=bk_frame and raw=BkBeam,
      OF bk.close_codec_axioms wf k size bound dis debt])
  have a: "close_codec.framed BkFr BkBeam BkFrames BkTree (?base(BkDebt := ?xs)) fs = ?base(BkDebt := ?xs)"
    by (rule ext; simp add: close_codec.framed_def[OF bk.close_codec_axioms] bk_cfg_def bk_leaf_def bk_base_def)
  have shape: "blf (bc_close_to k (BCfg fs BLNone rf)) = BLNone"
    "brf (bc_close_to k (BCfg fs BLNone rf)) = rf"
    using arg_cong[OF close_to_none_shape[of k fs rf], of blf]
      arg_cong[OF close_to_none_shape[of k fs rf], of brf]
    by (simp_all only: bc_cfg.sel)
  have z: "close_codec.framed BkFr BkBeam BkFrames BkTree (?base(BkDebt := [])) (bfs (bc_close_to k (BCfg fs BLNone rf))) =
      (bk_cfg s (bc_close_to k (BCfg fs BLNone rf)))(BkDebt := [])"
    by (rule ext; simp add: close_codec.framed_def[OF bk.close_codec_axioms] bk_cfg_def bk_leaf_def bk_base_def shape del: bc_close_to.simps)
  show ?thesis using r unfolding bk_pay_def a z .
qed


lemma bk_record_derives:
  assumes ok: "list_all bc_open_ok os"
    and size: "length (f#fs) + 2 * length os \<le> n"
    and bound: "7 * frames_weight (f#fs) + 2 * length os \<le> n"
  shows "derives n bk_record ((bk_cfg s (BCfg (f#fs) BLNone rf))(BkOpens := bk_starts os)) []
    ((bk_cfg s (BCfg (bc_push os (bc_mark f#fs)) BLNone rf))(BkOpens := []))"
proof -
  let ?base = "(bk_cfg s (BCfg (f#fs) BLNone rf))(BkOpens := bk_starts os)"
  let ?mid = "(bk_cfg s (BCfg (bc_mark f#fs) BLNone rf))(BkOpens := bk_starts os)"
  have src: "?base BkFrames = bk_sums (f#fs)" by (simp add: bk_cfg_def bk_leaf_def bk_base_def)
  have mark: "derives n (bk.mark_top BkFrames) ?base [] (?base(BkFrames := bk_sums (bc_mark f#fs)))"
    by (rule frame_codec.mark_top_bc[where enc=BkFr and dec=bk_frame and s="?base" and A=BkFrames and f=f and fs=fs and n=n,
      OF bk.frame_codec_axioms src]) (use size in simp)
  have mid: "?base(BkFrames := bk_sums (bc_mark f#fs)) = ?mid"
    by (rule ext; simp add: bk_cfg_def bk_leaf_def bk_base_def)
  have cap: "length (frame_beams (bc_mark f#fs)) + 2 * length os \<le> n"
    using frame_beams_budget[of "f#fs"] bound by simp
  have room: "length (bc_mark f#fs) + 2 * length os \<le> n" using size by simp
  have dis: "distinct [BkFrames,BkTree,BkOpens]" by simp
  have chain: "derives n (bk.record_chain BkOpens BkFrames BkTree)
      (record_codec.waiting BkFr (\<lambda>x. bk_open x) BkBeam BkFrames BkTree BkOpens ?mid (bc_mark f#fs) os) []
      (close_codec.framed BkFr BkBeam BkFrames BkTree (?mid(BkOpens := [])) (bc_push os (bc_mark f#fs)))"
    by (rule record_codec.record_chain_derives[where enc=BkFr and dec=bk_frame and raw=BkBeam and oenc="\<lambda>x. bk_open x" and odec=bk_marker,
      OF bk.record_codec_axioms dis ok room cap])
  have a: "record_codec.waiting BkFr (\<lambda>x. bk_open x) BkBeam BkFrames BkTree BkOpens ?mid (bc_mark f#fs) os = ?mid"
    by (rule ext; simp add: record_codec.waiting_def[OF bk.record_codec_axioms]
      close_codec.framed_def[OF bk.close_codec_axioms] bk_cfg_def bk_leaf_def bk_base_def)
  have z: "close_codec.framed BkFr BkBeam BkFrames BkTree (?mid(BkOpens := [])) (bc_push os (bc_mark f#fs)) =
      (bk_cfg s (BCfg (bc_push os (bc_mark f#fs)) BLNone rf))(BkOpens := [])"
    by (rule ext; simp add: close_codec.framed_def[OF bk.close_codec_axioms] bk_cfg_def bk_leaf_def bk_base_def)
  show ?thesis unfolding bk_record_def by (rule derives_seq0[OF mark[unfolded mid] chain[unfolded a z]])
qed

end
