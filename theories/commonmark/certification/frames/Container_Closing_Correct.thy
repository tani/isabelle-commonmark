theory Container_Closing_Correct
  imports CommonMark_Grammar.Container_Closing Outline
begin

section \<open>Each unmatched frame produces one closing marker\<close>

context close_codec
begin

definition framed :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a) store \<Rightarrow> bc_frame list \<Rightarrow> ('i,'a) store" where
  "framed i j s fs = s(i := map enc (fr_sums fs), j := map raw (frame_beams fs))"

lemma close_frame_derives:
  assumes wf: "bc_wf fs" and deep: "1 < length fs" and size: "length fs \<le> n"
    and bound: "7 * frames_weight fs \<le> n" and dis: "i \<noteq> j"
  shows "derives n (close_frame i j) (framed i j s fs) [] (framed i j s (bc_pop fs))"
proof -
  obtain f g ts where eq: "fs=f#g#ts" using deep by (cases fs; simp; case_tac list; auto)
  have e: "frame_beams (bc_pop fs) = frame_end (fr_sum f) # frame_beams fs"
    unfolding eq by (rule pop_beams[OF wf[unfolded eq]])
  have room: "length (frame_beams fs) < n"
    using frame_beams_budget[of "bc_pop fs"] frame_pop_budget[of fs] bound by (simp only: e length_Cons; arith)
  let ?s = "framed i j s fs"
  let ?t = "?s(j := map raw (frame_beams (bc_pop fs)))"
  have p: "peek ?s i = Some (enc (fr_sum f))" using eq dis by (simp add: framed_def fr_sums_def peek_def)
  have a: "derives n (Store j (raw (frame_end (fr_sum f)))) ?s [] ?t"
    using scalar_put[where s="?s" and i=j and n=n and a="raw (frame_end (fr_sum f))"] room
    by (simp add: framed_def e)
  have b: "derives n (pop_frame i) ?t [] (framed i j s (bc_pop fs))"
    using pop_frame_bc[where s="?t" and A=i and fs=fs and n=n, OF _ size] dis
    by (simp add: framed_def fun_upd_twist)
  show ?thesis unfolding close_frame_def by (rule derives_seq0[OF _ b], rule derives.inspect) (simp only: p option.case dec_enc a)
qed

lemma pay_frames_derives:
  assumes wf: "bc_wf fs" and k: "0 < k" "k \<le> length fs" and size: "length fs \<le> n"
    and bound: "7 * frames_weight fs \<le> n" and dis: "distinct [i,j,d]"
    and debt: "length xs + k = length fs"
  shows "derives n (pay_frames i j d) (framed i j (s(d := xs)) fs) []
     (framed i j (s(d := [])) (bfs (bc_close_to k (BCfg fs BLNone rf))))"
  using wf k(2) size bound debt
proof (induction xs arbitrary: fs)
  case Nil
  have e: "bc_close_to k (BCfg fs BLNone rf) = BCfg fs BLNone rf"
    using Nil.prems(5) by (subst bc_close_to.simps) simp
  show ?case unfolding e bc_cfg.sel pay_frames_def
    by (rule derives.stop) (use dis in \<open>auto simp: peek_def framed_def\<close>)
next
  case (Cons a xs)
  have deep: "1 < length fs" using Cons.prems(5) k(1) by simp
  note pop = bc_pop_length[OF Cons.prems(1) deep]
  have eq: "bc_close_to k (BCfg fs BLNone rf) = bc_close_to k (BCfg (bc_pop fs) BLNone rf)"
    using Cons.prems(5) bc_pop_progress[OF Cons.prems(1) deep] by (subst bc_close_to.simps) simp
  let ?s = "framed i j (s(d := a#xs)) fs"
  have guard: "peek ?s d \<noteq> None" using dis by (auto simp: peek_def framed_def)
  have a: "derives n (Discard d) ?s [] (framed i j (s(d := xs)) fs)"
  proof -
    have src: "?s d = a # xs" using dis by (auto simp: framed_def)
    have e: "?s(d := xs) = framed i j (s(d := xs)) fs" using dis by (auto simp: fun_eq_iff framed_def)
    show ?thesis by (subst e[symmetric], rule scalar_toss[where s="?s" and i=d, OF src])
  qed
  have b: "derives n (close_frame i j) (framed i j (s(d := xs)) fs) [] (framed i j (s(d := xs)) (bc_pop fs))"
    by (rule close_frame_derives[OF Cons.prems(1) deep Cons.prems(3,4)]) (use dis in simp)
  have c1: "k \<le> length (bc_pop fs)" using Cons.prems(5) pop by simp
  have c2: "length (bc_pop fs) \<le> n" using Cons.prems(3) pop by simp
  have c3: "7 * frames_weight (bc_pop fs) \<le> n"
    using order_trans[OF mult_left_mono[OF frame_pop_budget[of fs] le0] Cons.prems(4)] .
  have c4: "length xs + k = length (bc_pop fs)" using Cons.prems(5) pop by simp
  have tail: "derives n (pay_frames i j d) (framed i j (s(d := xs)) (bc_pop fs)) []
      (framed i j (s(d := [])) (bfs (bc_close_to k (BCfg (bc_pop fs) BLNone rf))))"
    by (rule Cons.IH[OF bc_pop_wf[OF Cons.prems(1) deep] c1 c2 c3 c4])
  show ?case unfolding eq pay_frames_def
    by (rule derives_more0[where g="\<lambda>v. v d \<noteq> None", OF guard derives_seq0[OF a b] tail[unfolded pay_frames_def]])
      (use dis in \<open>auto simp: framed_def\<close>)
qed

end

end
