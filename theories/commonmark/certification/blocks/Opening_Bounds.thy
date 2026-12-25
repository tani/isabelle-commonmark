theory Opening_Bounds
  imports Block_Step_Stores CommonMark_Frames.Line_Step
begin

lemma bk_fence_open_run_size:
  "bc_fence_open xs = Some (c,n,info) \<Longrightarrow> n \<le> length xs"
  by (cases xs) (auto simp: bc_fence_open_def Let_def split: if_splits intro: length_takeWhile_le)

lemma bk_final_run_size:
  "length (leaf_run (final_leaf ip l)) \<le> source_capacity (snd l)"
proof -
  have r: "length (bc_rest l) \<le> source_capacity (snd l)"
    using source_capacity_length[of "bc_rest l"] bc_rest_capacity[of l] by linarith
  show ?thesis using r bk_fence_open_run_size
    unfolding final_leaf_def bc_term_def
    by (auto simp: Let_def split: option.splits prod.splits if_splits; fastforce dest: bk_fence_open_run_size)
qed

lemma bk_chain_sizes:
  assumes chain: "bc_chain [] ip it l = (os,t,z)"
  shows "length os \<le> source_capacity (snd l) \<and>
    length (leaf_run t) \<le> source_capacity (snd l) \<and>
    length (leaf_payload t z) \<le> source_capacity (snd l)"
proof -
  have cap: "source_capacity (snd z) \<le> source_capacity (snd l)"
    by (rule bc_chain_capacity[OF chain])
  have size: "length os \<le> source_capacity (snd l)"
    using bc_chain_markers[OF chain] bc_weight_length[of "snd l"]
      source_capacity_length[of "snd l"] by simp
  obtain b where eq_final: "final_leaf b z = t" using chain_terminal[OF chain] by blast
  have run: "length (leaf_run t) \<le> source_capacity (snd z)"
    using eq_final bk_final_run_size[of b z] by simp
  have rest: "length (bc_rest z) \<le> source_capacity (snd z)"
    using source_capacity_length[of "bc_rest z"] bc_rest_capacity[of z] by linarith
  have skip: "length (snd (bc_skip 4 z)) \<le> source_capacity (snd z)"
    using source_capacity_length[of "snd (bc_skip 4 z)"] bc_skip_capacity[of 4 z] by linarith
  have payload: "length (leaf_payload t z) \<le> source_capacity (snd z)"
    using bc_chain_term_payload[OF chain] source_capacity_length[of "snd z"] rest skip
    by (cases t) auto
  show ?thesis using size run payload cap by linarith
qed


lemma bk_close_leaf_run [simp]:
  "bk_run (blf (bc_close_leaf c)) = []"
proof (cases c)
  case (BCfg fs lf rf)
  then show ?thesis
    by (cases fs; cases lf)
       (auto simp: bc_close_leaf_def split: prod.splits if_splits)
qed

lemma bk_close_to_run_size:
  "length (bk_run (blf (bc_close_to k c))) \<le> length (bk_run (blf c))"
proof (induction k c rule: bc_close_to.induct)
  case (1 n fs lf rf)
  show ?case using 1
    by (subst bc_close_to.simps) (cases lf; auto simp del: bc_close_to.simps split: if_splits)
qed

lemma bk_start_run_size:
  "length (bk_run (blf (bc_start c k os t l))) \<le>
    max (length (bk_run (blf c))) (length (leaf_run t))"
proof -
  let ?d = "bc_close_to (bc_keep (bfs c) k os) c"
  have bound: "length (bk_run (blf ?d)) \<le> length (bk_run (blf c))"
    by (rule bk_close_to_run_size)
  obtain fs lf rf where d: "?d = BCfg fs lf rf" by (cases ?d)
  show ?thesis using bound
    unfolding bc_start_def d
    by (cases fs; cases t)
       (auto simp: bc_flag_def bc_term_eff_def split: list.splits if_splits)
qed

lemma bk_general_run_size:
  "length (bk_run (blf (bc_general c k l))) \<le>
    max (length (bk_run (blf c))) (source_capacity (snd l))"
proof (cases c)
  case (BCfg fs lf rf)
  obtain os t z where chain:
    "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l = (os,t,z)"
    by (cases "bc_chain [] (bc_is_para lf \<and> k = length fs) (bc_is_para lf) l")
       (auto split: prod.splits)
  have size: "length (leaf_run t) \<le> source_capacity (snd l)"
    using bk_chain_sizes[OF chain] by blast
  have start: "length (bk_run (blf (bc_start c k (rev os) t z))) \<le>
    max (length (bk_run (blf c))) (source_capacity (snd l))"
    using bk_start_run_size[of c k "rev os" t z] size by simp
  have close: "length (bk_run (blf (bc_close_to k c))) \<le> length (bk_run (blf c))"
    by (rule bk_close_to_run_size)
  show ?thesis
  proof (cases "bc_underlined lf (k = length fs) l")
    case (Some u)
    obtain lev body ds where u: "u = (lev,body,ds)"
      by (cases u) (auto split: prod.splits)
    show ?thesis using Some
      by (cases fs) (simp_all add: BCfg bc_general_def u Let_def bc_flag_def)
  next
    case None
    show ?thesis using start[unfolded BCfg] close[unfolded BCfg]
      by (simp only: BCfg bc_general_def bc_cfg.case Let_def None option.case
          chain prod.case bc_flag_def bc_cfg.sel;
          cases lf; auto simp del: bc_chain.simps bc_close_to.simps
            split: if_splits)
  qed
qed

lemma bk_step_run_size:
  assumes "bc_step c line c'"
  shows "length (bk_run (blf c')) \<le> max (length (bk_run (blf c))) (source_capacity line)"
  using assms
proof (cases rule: bc_stepE)
  case (general fs lf j col xs rf)
  have cap: "source_capacity xs \<le> source_capacity line"
    using bc_matchl_capacity[OF general(2)] by simp
  show ?thesis using bk_general_run_size[of c j "(col,xs)"] cap general(1,4) by simp
next
  case (continue fs lf col xs rf)
  have cap: "source_capacity xs \<le> source_capacity line"
    using bc_matchl_capacity[OF continue(2)] by simp
  have gen: "length (bk_run (blf (bc_general (BCfg fs lf rf) (length fs) (col,xs)))) \<le>
      max (length (bk_run lf)) (source_capacity line)"
    using bk_general_run_size[of "BCfg fs lf rf" "length fs" "(col,xs)"] cap by simp
  show ?thesis using continue gen
    by (cases lf; cases "continued_decision lf (col,xs)")
       (auto simp: continue_effect_def bc_flag_def)
qed

end
