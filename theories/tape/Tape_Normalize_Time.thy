theory Tape_Normalize_Time
  imports Tape_Normalize Tape_Sweeps
begin

section \<open>Cost of the normalization pass\<close>

lemma norm_pass_scan_time:
  assumes dec: "\<And>c. decode (inject c) = c" and ne: "src \<noteq> dst" and pos: "0 < n"
  shows "s src = map inject ys \<Longrightarrow> fits n s \<Longrightarrow>
    length (s dst) + length (line_scan m ys) \<le> n \<Longrightarrow>
    withinL (sweep (norm_pass src dst inject decode tok q0 p))
      ((2 * length ys + 1) * (2 * n + 3))
      (at_front n (Ready (Inl (Scan m))) s out)
      (at_front n (Ready (Inr q0))
        (s(src := [], dst := rev (map tok (line_scan m ys)) @ s dst)) out)"
proof (induction ys arbitrary: m s)
  case Nil
  note P = norm_pass_def[of src dst inject decode tok q0 p]
  have s0: "s src = []" using Nil.prems(1) by simp
  show ?case
  proof (cases "scan_end m")
    case None
    then have st: "s(src := [], dst := s dst) = s" using s0 by auto
    have "withinL (sweep (norm_pass src dst inject decode tok q0 p)) (2 * n + 3)
      (at_front n (Ready (Inl (Scan m))) s out) (at_front n (Ready (Inr q0)) s out)"
      by (rule timed_jump[OF pos]) (simp add: P peek_def s0 None)
    note W = this
    have e: "s(src := [], dst := rev (map tok (line_scan m [])) @ s dst) = s"
      by (simp only: line_scan.simps None opt_list_simps list.map rev.simps append_Nil append_Cons)
         (use s0 ne in \<open>auto simp: fun_eq_iff\<close>)
    show ?thesis unfolding e by (rule withinL_mono[OF W]) (simp add: algebra_simps)
  next
    case (Some x)
    have st: "s(src := [], dst := rev [tok x] @ s dst) = s(dst := tok x # s dst)"
      using s0 ne by (auto simp: fun_eq_iff)
    have "withinL (sweep (norm_pass src dst inject decode tok q0 p)) (2 * n + 3)
      (at_front n (Ready (Inl (Scan m))) s out)
      (at_front n (Ready (Inr q0)) (s(dst := tok x # s dst)) out)"
    proof (rule timed_push[OF pos])
      show "norm_pass src dst inject decode tok q0 p (Inl (Scan m)) (peek s) =
        Push (Inr q0) dst (tok x)" by (simp add: P peek_def s0 Some)
      show "length (s dst) < n" using Nil.prems(3) Some by (simp add: scan_end_def split: if_splits)
    qed
    note W = this
    have e: "s(src := [], dst := rev (map tok (line_scan m [])) @ s dst) =
        s(dst := tok x # s dst)"
      by (simp only: line_scan.simps Some opt_list_simps list.map rev.simps append_Nil append_Cons)
         (use s0 ne in \<open>auto simp: fun_eq_iff\<close>)
    show ?thesis unfolding e by (rule withinL_mono[OF W]) (simp add: algebra_simps)
  qed
next
  case (Cons c cs)
  note P = norm_pass_def[of src dst inject decode tok q0 p]
  have top: "peek s src = Some (inject c)" using Cons.prems(1) by (simp add: peek_def)
  have dc: "decode (inject c) = c" by (rule dec)
  have in1: "s src = inject c # map inject cs" using Cons.prems(1) by simp
  note fit = Cons.prems(2)
  show ?case
  proof (cases "scan_out m c")
    case None
    let ?s' = "s(src := map inject cs)"
    have a: "withinL (sweep (norm_pass src dst inject decode tok q0 p)) (2 * n + 3)
      (at_front n (Ready (Inl (Scan m))) s out)
      (at_front n (Ready (Inl (Scan (scan_next m c)))) ?s' out)"
    proof (rule timed_pop[OF pos _ fit in1])
      show "norm_pass src dst inject decode tok q0 p (Inl (Scan m)) (peek s) =
        Pop (Inl (Scan (scan_next m c))) src" using top None dc by (simp add: P)
    qed
    have b: "withinL (sweep (norm_pass src dst inject decode tok q0 p))
      ((2 * length cs + 1) * (2 * n + 3))
      (at_front n (Ready (Inl (Scan (scan_next m c)))) ?s' out)
      (at_front n (Ready (Inr q0))
        (?s'(src := [], dst := rev (map tok (line_scan (scan_next m c) cs)) @ ?s' dst)) out)"
    proof (rule Cons.IH)
      show "?s' src = map inject cs" by simp
      show "fits n ?s'" by (rule fits_pop[OF fit in1])
      show "length (?s' dst) + length (line_scan (scan_next m c) cs) \<le> n"
        using Cons.prems(3) None ne by simp
    qed
    have "withinL (sweep (norm_pass src dst inject decode tok q0 p))
      ((2 * n + 3) + (2 * length cs + 1) * (2 * n + 3)) 
      (at_front n (Ready (Inl (Scan m))) s out)
      (at_front n (Ready (Inr q0))
        (?s'(src := [], dst := rev (map tok (line_scan (scan_next m c) cs)) @ ?s' dst)) out)"
      by (rule withinL_trans[OF a b])
    note W = this
    have e: "s(src := [], dst := rev (map tok (line_scan m (c # cs))) @ s dst) =
      ?s'(src := [], dst := rev (map tok (line_scan (scan_next m c) cs)) @ ?s' dst)"
      by (simp only: line_scan.simps None opt_list_simps append_Nil
            fun_upd_other[OF not_sym[OF ne]] norm_update[OF ne])
    show ?thesis unfolding e by (rule withinL_mono[OF W]) (simp add: algebra_simps)
  next
    case (Some x)
    let ?s1 = "s(dst := tok x # s dst)"
    let ?s2 = "?s1(src := map inject cs)"
    have s1src: "?s1 src = inject c # map inject cs" using Cons.prems(1) ne by simp
    have a: "withinL (sweep (norm_pass src dst inject decode tok q0 p)) (2 * n + 3)
      (at_front n (Ready (Inl (Scan m))) s out)
      (at_front n (Ready (Inl (Drop (scan_next m c)))) ?s1 out)"
    proof (rule timed_push[OF pos])
      show "norm_pass src dst inject decode tok q0 p (Inl (Scan m)) (peek s) =
        Push (Inl (Drop (scan_next m c))) dst (tok x)" using top Some dc by (simp add: P)
      show "length (s dst) < n" using Cons.prems(3) Some by simp
    qed
    have fit1: "fits n ?s1" by (rule fits_push[OF fit]) (use Cons.prems(3) Some in simp)
    have a2: "withinL (sweep (norm_pass src dst inject decode tok q0 p)) (2 * n + 3)
      (at_front n (Ready (Inl (Drop (scan_next m c)))) ?s1 out)
      (at_front n (Ready (Inl (Scan (scan_next m c)))) ?s2 out)"
    proof (rule timed_pop[OF pos _ fit1 s1src])
      show "norm_pass src dst inject decode tok q0 p (Inl (Drop (scan_next m c))) (peek ?s1) =
        Pop (Inl (Scan (scan_next m c))) src" by (simp add: P)
    qed
    have b: "withinL (sweep (norm_pass src dst inject decode tok q0 p))
      ((2 * length cs + 1) * (2 * n + 3))
      (at_front n (Ready (Inl (Scan (scan_next m c)))) ?s2 out)
      (at_front n (Ready (Inr q0))
        (?s2(src := [], dst := rev (map tok (line_scan (scan_next m c) cs)) @ ?s2 dst)) out)"
    proof (rule Cons.IH)
      show "?s2 src = map inject cs" by simp
      show "fits n ?s2" by (rule fits_pop[OF fit1 s1src])
      show "length (?s2 dst) + length (line_scan (scan_next m c) cs) \<le> n"
        using Cons.prems(3) Some ne by simp
    qed
    have "withinL (sweep (norm_pass src dst inject decode tok q0 p))
      ((2 * n + 3) + ((2 * n + 3) + (2 * length cs + 1) * (2 * n + 3)))
      (at_front n (Ready (Inl (Scan m))) s out)
      (at_front n (Ready (Inr q0))
        (?s2(src := [], dst := rev (map tok (line_scan (scan_next m c) cs)) @ ?s2 dst)) out)"
      by (rule withinL_trans[OF a withinL_trans[OF a2 b]])
    note W = this
    have e: "s(src := [], dst := rev (map tok (line_scan m (c # cs))) @ s dst) =
      ?s2(src := [], dst := rev (map tok (line_scan (scan_next m c) cs)) @ ?s2 dst)"
      by (simp only: line_scan.simps Some opt_list_simps map_append rev_append list.map rev.simps
            append_assoc append_Nil append_Cons fun_upd_other[OF not_sym[OF ne]]
            fun_upd_same norm_updates[OF ne])
    show ?thesis unfolding e by (rule withinL_mono[OF W]) (simp add: algebra_simps)
  qed
qed

theorem norm_pass_time:
  assumes dec: "\<And>c. decode (inject c) = c" and ne: "src \<noteq> dst" and pos: "0 < n"
    and input: "s src = map inject xs" and fit: "fits n s"
    and room: "length (s dst) + length (line_tokens xs) \<le> n"
  shows "withinL (sweep (norm_pass src dst inject decode tok q0 p))
      ((2 * length xs + 1) * (2 * n + 3))
      (at_front n (Ready (Inl (Scan AtStart))) s out)
      (at_front n (Ready (Inr q0))
        (s(src := [], dst := rev (map tok (line_tokens xs)) @ s dst)) out)"
  unfolding line_tokens_def
  by (rule norm_pass_scan_time[OF dec ne pos input fit])
     (use room in \<open>simp only: line_tokens_def\<close>)

end
