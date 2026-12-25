theory Effect_Dispatch
  imports Dispatch_Preconditions CommonMark_Frames.Line_Step
begin

lemma continued_payload_capacity:
  "source_capacity (continued_payload lf (col,xs)) \<le> source_capacity xs"
proof -
  have cap: "source_capacity (snd (bc_skip a (col,xs))) \<le> source_capacity xs" for a
    using bc_skip_capacity[of a "(col,xs)"] by simp
  show ?thesis by (cases lf) (auto intro: cap split: if_splits)
qed

lemma continued_empty_column:
  "continued_decision lf (col,[]) = continued_decision lf (0,[])"
  "continued_payload lf (col,[]) = continued_payload lf (0,[])"
  by (cases lf; simp add: bc_skip_nil)+

lemma bk_continue_column:
  "bk_continue (col mod 4) tag k = bk_continue col tag k"
  by (simp only: bk_continue_def continue_line_def mod_mod_trivial)

lemma carried_weight_bound:
  "config_weight (BCfg fs (carried lf l) rf) \<le>
    config_weight (BCfg fs lf rf) + 4 * (length l + 1)"
  by (cases lf) (simp_all add: config_weight_def algebra_simps)

lemma carried_run_length [simp]: "length (bk_run (carried lf l)) = length (bk_run lf)"
  by (cases lf) simp_all

lemma continue_effect_weight:
  assumes "length p \<le> k" "source_capacity (snd l) \<le> k"
  shows "config_weight (continue_effect (BCfg fs lf rf) (length fs) l d p) \<le>
    config_weight (BCfg fs lf rf) + 10 * (k + 1)"
proof -
  let ?c = "BCfg fs lf rf"
  have gen: "config_weight (bc_general ?c (length fs) l) \<le> config_weight ?c + 10 * (k + 1)"
    using bc_general_budget[of ?c "length fs" l] assms(2) by simp
  have close: "config_weight (bc_close_leaf ?c) \<le> config_weight ?c" by (rule bc_close_leaf_budget)
  have ext: "config_weight (BCfg fs (carried lf p) rf) \<le> config_weight ?c + 10 * (k + 1)"
    using carried_weight_bound[of fs lf p rf] assms(1) by (simp add: algebra_simps; linarith)
  have closed_ext: "config_weight (bc_close_leaf (BCfg fs (carried lf p) rf)) \<le>
      config_weight ?c + 10 * (k + 1)"
    using bc_close_leaf_budget[of "BCfg fs (carried lf p) rf"] ext by linarith
  show ?thesis
    by (cases lf; cases d) (use gen close ext closed_ext in \<open>simp_all add: continue_effect_def bc_flag_budget\<close>)
qed

lemma bc_step_weight:
  assumes "bc_step c line c'"
  shows "config_weight c' \<le> config_weight c + 10 * (source_capacity line + 1)"
  using assms
proof (cases rule: bc_stepE)
  case (general fs lf j col xs rf)
  have cap: "source_capacity xs \<le> source_capacity line"
    using bc_matchl_capacity[OF general(2)] by simp
  have "config_weight (bc_general c j (col,xs)) \<le> config_weight c + 10 * (source_capacity xs + 1)"
    using bc_general_budget[of c j "(col,xs)"] by simp
  then show ?thesis using general(4) cap by simp
next
  case (continue fs lf col xs rf)
  have cap: "source_capacity xs \<le> source_capacity line"
    using bc_matchl_capacity[OF continue(2)] by simp
  have len: "length (continued_payload lf (col,xs)) \<le> source_capacity line"
    using source_capacity_length[of "continued_payload lf (col,xs)"]
      continued_payload_capacity[of lf col xs] cap by linarith
  show ?thesis
    using continue_effect_weight[OF len, of "(col,xs)" fs lf rf "continued_decision lf (col,xs)"] cap continue(1,4)
    by simp
qed

lemma bk_extend_effect_derives:
  assumes clean: "bk_clean s" and line: "s BkLine = []" and active: "lf \<noteq> BLNone"
    and cap: "64 * (leaf_weight lf + length l + 1) \<le> n"
    and size: "length fs \<le> n"
  shows "derives n (bk_carry ;; bk_gap b) ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)) []
    (bk_cfg s (bc_flag b (BCfg fs (carried lf l) rf)))"
proof -
  have eq: "(bk_cfg s (BCfg fs (carried lf l) rf))(BkLine := []) =
      bk_cfg s (BCfg fs (carried lf l) rf)"
    by (rule ext; cases lf; simp add: line bk_cfg_def bk_leaf_def bk_base_def)
  have carry: "derives n bk_carry ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)) []
      (bk_cfg s (BCfg fs (carried lf l) rf))"
    using bk_carry_derives[OF clean active cap, of fs rf] by (simp only: eq)
  have gap: "derives n (bk_gap b) (bk_cfg s (BCfg fs (carried lf l) rf)) []
      (bk_cfg s (bc_flag b (BCfg fs (carried lf l) rf)))"
    by (rule bk_gap_derives[OF clean]) (simp add: size)
  show ?thesis by (rule derives_seq0[OF carry gap])
qed

lemma bk_finish_gap_derives:
  assumes clean: "bk_clean s" and size: "length (bfs c) \<le> n"
    and finish: "derives n bk_finish (bk_cfg s c) [] (bk_cfg s (bc_close_leaf c))"
  shows "derives n (bk_finish ;; bk_gap False) (bk_cfg s c) []
    (bk_cfg s (bc_flag False (bc_close_leaf c)))"
  by (rule derives_seq0[OF finish bk_gap_derives[OF clean]]) (simp add: bk_closed_leaf size)

lemma bk_fence_effect_derives:
  assumes clean: "bk_clean s" and line: "s BkLine = []" and size: "length fs \<le> n"
    and finish: "derives n bk_finish (bk_cfg s (BCfg fs lf rf)) []
      (bk_cfg s (bc_close_leaf (BCfg fs lf rf)))"
  shows "derives n (clear_stack BkLine ;; bk_finish ;; bk_gap False)
    ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)) []
    (bk_cfg s (bc_flag False (bc_close_leaf (BCfg fs lf rf))))"
proof -
  have eq: "((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l))(BkLine := []) = bk_cfg s (BCfg fs lf rf)"
    by (rule ext; cases lf; simp add: line bk_cfg_def bk_leaf_def bk_base_def)
  have clear: "derives n (clear_stack BkLine) ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)) [] (bk_cfg s (BCfg fs lf rf))"
    using clear_stack_derives[where n=n and i=BkLine and s="(bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)"] by (simp only: eq)
  show ?thesis by (rule derives_seq0[OF clear bk_finish_gap_derives[OF clean _ finish]]) (simp add: size)
qed

lemma bk_carry_finish_derives:
  assumes clean: "bk_clean s" and line: "s BkLine = []" and active: "lf \<noteq> BLNone"
    and cap: "64 * (leaf_weight lf + length l + 1) \<le> n" and size: "length fs \<le> n"
    and finish: "derives n bk_finish (bk_cfg s (BCfg fs (carried lf l) rf)) []
      (bk_cfg s (bc_close_leaf (BCfg fs (carried lf l) rf)))"
  shows "derives n (bk_carry ;; bk_finish ;; bk_gap False)
    ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)) []
    (bk_cfg s (bc_flag False (bc_close_leaf (BCfg fs (carried lf l) rf))))"
proof -
  have eq: "(bk_cfg s (BCfg fs (carried lf l) rf))(BkLine := []) = bk_cfg s (BCfg fs (carried lf l) rf)"
    by (rule ext; cases lf; simp add: line bk_cfg_def bk_leaf_def bk_base_def)
  have carry: "derives n bk_carry ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink l)) []
      (bk_cfg s (BCfg fs (carried lf l) rf))"
    using bk_carry_derives[OF clean active cap, of fs rf] by (simp only: eq)
  show ?thesis by (rule derives_seq0[OF carry bk_finish_gap_derives[OF clean _ finish]]) (simp add: size)
qed

lemma bk_effect_derives:
  assumes clean: "bk_clean s" and line: "s BkLine = []" and size: "length fs \<le> n"
    and view: "continue_view lf = Some tag"
    and cap: "64 * (leaf_weight lf + length (continued_payload lf (col,xs)) + 1) \<le> n"
    and general: "derives n (bk_general (bk_col col xs) True False)
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink xs)) []
      (bk_cfg s (bc_general (BCfg fs lf rf) (length fs) (col,xs)))"
    and finish: "derives n bk_finish (bk_cfg s (BCfg fs lf rf)) []
      (bk_cfg s (bc_close_leaf (BCfg fs lf rf)))"
    and finish_carry: "derives n bk_finish (bk_cfg s (BCfg fs (carried lf (continued_payload lf (col,xs))) rf)) []
      (bk_cfg s (bc_close_leaf (BCfg fs (carried lf (continued_payload lf (col,xs))) rf)))"
  shows "derives n (bk_effect (bk_col col xs) (continued_decision lf (col,xs)))
    ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink (continued_payload lf (col,xs)))) []
    (bk_cfg s (continue_effect (BCfg fs lf rf) (length fs) (col,xs)
      (continued_decision lf (col,xs)) (continued_payload lf (col,xs))))"
proof -
  have active: "lf \<noteq> BLNone" using view by (cases lf) auto
  show ?thesis
  proof (cases "continued_decision lf (col,xs)")
    case General
    have payload: "continued_payload lf (col,xs) = xs"
      using view General by (cases lf) (auto split: if_splits)
    show ?thesis using general General payload by (simp add: continue_effect_def)
  next
    case FenceEnd
    show ?thesis using bk_fence_effect_derives[OF clean line size finish, of "continued_payload lf (col,xs)"] FenceEnd
      by (simp add: continue_effect_def)
  next
    case (Extend b)
    show ?thesis using bk_extend_effect_derives[OF clean line active cap size, where rf=rf and b=b] view Extend
      by (cases lf) (auto simp: continue_effect_def)
  next
    case ExtendAndClose
    show ?thesis using bk_carry_finish_derives[OF clean line active cap size finish_carry] view ExtendAndClose
      by (cases lf) (auto simp: continue_effect_def split: if_splits)
  qed
qed

lemma bk_continue_normalized_derives:
  assumes clean: "bk_clean s" and pos: "0 < n" and room: "indent_weight xs \<le> n"
    and run: "length (bk_run lf) \<le> n" and ok: "leaf_ok lf" and view: "continue_view lf = Some tag"
    and call: "derives n (k (continued_decision lf (col,xs)))
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink (continued_payload lf (col,xs)))) [] t"
  shows "derives n (bk_continue (bk_col col xs) tag k)
    ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink xs)) [] t"
proof (cases "xs = []")
  case True
  have call0: "derives n (k (continued_decision lf (0,xs)))
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink (continued_payload lf (0,xs)))) [] t"
    using call True by (simp only: True continued_empty_column[where col=col])
  show ?thesis using bk_continue_derives[where col=0 and k=k and fs=fs and rf=rf, OF clean pos room run ok view call0] True by simp
next
  case False
  show ?thesis using bk_continue_derives[where col=col and k=k and fs=fs and rf=rf, OF clean pos room run ok view call] False
    by (simp only: if_False bk_continue_column)
qed

lemma bk_dispatch_literal_derives:
  assumes view: "continue_view lf = Some tag"
    and call: "derives n (bk_continue col tag (bk_effect col))
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink xs)) [] t"
  shows "derives n (bk_dispatch col True)
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink xs)) [] t"
  unfolding bk_dispatch_def
  by (rule derives.inspect) (use view call in \<open>cases lf; simp_all add: peek_def bk_cfg_def bk_leaf_def bk_base_def\<close>)

lemma bk_dispatch_general_derives:
  assumes branch: "\<not> full \<or> continue_view lf = None"
    and call: "derives n (bk_general col full (bc_is_para lf))
      ((bk_split s (BCfg fs lf rf) j)(BkLine := bk_ink xs)) [] t"
  shows "derives n (bk_dispatch col full)
      ((bk_split s (BCfg fs lf rf) j)(BkLine := bk_ink xs)) [] t"
  unfolding bk_dispatch_def
  by (rule derives.inspect) (use branch call in \<open>cases full; cases lf; simp_all add: peek_def bk_split_def bk_cfg_def bk_leaf_def bk_base_def bc_is_para_def\<close>)

theorem bk_dispatch_derives:
  assumes ready: "bk_ready n s (BCfg fs lf rf) j xs"
    and match: "bc_matchl (rev fs) lf (0,line) = (j,(col,xs))"
    and general: "derives n (bk_general (bk_col col xs) (j=length fs) (bc_is_para lf))
      ((bk_split s (BCfg fs lf rf) j)(BkLine:=bk_ink xs)) []
      (bk_cfg s (bc_general (BCfg fs lf rf) j (col,xs)))"
    and finish: "\<And>c. bk_clean s \<Longrightarrow> bfs c \<noteq> [] \<Longrightarrow> length (bfs c) \<le> n \<Longrightarrow> 2997 \<le> n \<Longrightarrow>
      64 * (config_weight c + 1) \<le> n \<Longrightarrow> length (bk_run (blf c)) \<le> n \<Longrightarrow>
      derives n bk_finish (bk_cfg s c) [] (bk_cfg s (bc_close_leaf c))"
  shows "\<exists>c'. bc_step (BCfg fs lf rf) line c' \<and>
      derives n (bk_dispatch (bk_col col xs) (j=length fs))
        ((bk_split s (BCfg fs lf rf) j)(BkLine:=bk_ink xs)) [] (bk_cfg s c')"
proof (cases "j = length fs \<and> continue_view lf \<noteq> None")
  case False
  then have branch: "j \<noteq> length fs \<or> continue_view lf = None" by blast
  show ?thesis
    by (rule exI[of _ "bc_general (BCfg fs lf rf) j (col,xs)"], rule conjI[OF bc_step_general[OF match branch]])
       (rule bk_dispatch_general_derives[OF _ general], use branch in simp)
next
  case True
  then have full: "j = length fs" by simp
  from True obtain tag where view: "continue_view lf = Some tag" by (cases "continue_view lf") auto
  have clean: "bk_clean s" and free: "bk_free s" and size: "length fs \<le> n"
    and nonempty: "fs \<noteq> []" and floor: "2997 \<le> n" and run: "length (bk_run lf) \<le> n"
    and pos: "0 < n" and room: "indent_weight xs \<le> n" and ok: "leaf_ok lf"
    and budget: "512 * (config_weight (BCfg fs lf rf) + source_capacity xs + 1) \<le> n"
    using bk_readyD[OF ready] by simp_all
  have line0: "s BkLine = []" by (rule bk_free_rows[OF free])
  have split: "bk_split s (BCfg fs lf rf) j = bk_cfg s (BCfg fs lf rf)"
    using bk_split_full[OF free, of "BCfg fs lf rf"] full by simp
  have gen: "derives n (bk_general (bk_col col xs) True False)
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink xs)) []
      (bk_cfg s (bc_general (BCfg fs lf rf) (length fs) (col,xs)))"
    using general full split view by (cases lf) (simp_all add: bc_is_para_def)
  let ?l = "continued_payload lf (col,xs)"
  have len: "length ?l \<le> source_capacity xs"
    using source_capacity_length[of ?l] continued_payload_capacity[of lf col xs] by linarith
  have leaf: "leaf_weight lf \<le> config_weight (BCfg fs lf rf)" by (simp add: config_weight_def)
  have cap: "64 * (leaf_weight lf + length ?l + 1) \<le> n"
    using budget len leaf by (simp add: distrib_left; linarith)
  have w: "config_weight (BCfg fs (carried lf ?l) rf) \<le>
      config_weight (BCfg fs lf rf) + 4*(length ?l + 1)" by (rule carried_weight_bound)
  have cap0: "64 * (config_weight (BCfg fs lf rf) + 1) \<le> n"
    using budget by (simp add: distrib_left; linarith)
  have cap1: "64 * (config_weight (BCfg fs (carried lf ?l) rf) + 1) \<le> n"
    using budget len w by (simp add: distrib_left; linarith)
  have fin0: "derives n bk_finish (bk_cfg s (BCfg fs lf rf)) []
      (bk_cfg s (bc_close_leaf (BCfg fs lf rf)))"
    by (rule finish) (use clean nonempty size floor cap0 run in simp_all)
  have fin1: "derives n bk_finish (bk_cfg s (BCfg fs (carried lf ?l) rf)) []
      (bk_cfg s (bc_close_leaf (BCfg fs (carried lf ?l) rf)))"
    by (rule finish) (use clean nonempty size floor cap1 run in simp_all)
  have effect: "derives n (bk_effect (bk_col col xs) (continued_decision lf (col,xs)))
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink ?l)) []
      (bk_cfg s (continue_effect (BCfg fs lf rf) (length fs) (col,xs)
        (continued_decision lf (col,xs)) ?l))"
    by (rule bk_effect_derives[OF clean line0 size view cap gen fin0 fin1])
  have cont: "derives n (bk_continue (bk_col col xs) tag (bk_effect (bk_col col xs)))
      ((bk_cfg s (BCfg fs lf rf))(BkLine := bk_ink xs)) []
      (bk_cfg s (continue_effect (BCfg fs lf rf) (length fs) (col,xs)
        (continued_decision lf (col,xs)) ?l))"
    by (rule bk_continue_normalized_derives[where col=col and k="bk_effect (bk_col col xs)" and fs=fs and rf=rf, OF clean pos room run ok view effect])
  have step: "bc_step (BCfg fs lf rf) line (continue_effect (BCfg fs lf rf) (length fs) (col,xs)
        (continued_decision lf (col,xs)) ?l)"
    by (rule bc_step_continue) (use match full view in simp_all)
  show ?thesis
    by (rule exI[of _ "continue_effect (BCfg fs lf rf) (length fs) (col,xs)
        (continued_decision lf (col,xs)) ?l"], rule conjI[OF step])
       (use bk_dispatch_literal_derives[OF view cont] full split in simp)
qed

end
