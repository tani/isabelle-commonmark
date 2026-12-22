theory Converter_Agreement
  imports CommonMark_Convert.Converter Match_Pipeline Match_Blocks Match_Inlines Match_Render
begin

section \<open>All lines, including the EOF transition\<close>

lemma mb_run_iff:
  assumes "bc_wf (bfs c)"
  shows "blk_run (mb_cfg c) ls d \<longleftrightarrow> mb_cfg (fold (\<lambda>l c. bc_line c l) ls c) = d"
  using assms
proof (induction ls arbitrary: c)
  case Nil
  then show ?case by (auto elim: blk_run.cases intro: blk_run.run_nil)
next
  case (Cons l ls)
  have wf: "bc_wf (bfs (bc_line c l))" by (rule bc_line_wf[OF Cons.prems])
  have run: "blk_run (mb_cfg c) (l # ls) d \<longleftrightarrow> blk_run (mb_cfg (bc_line c l)) ls d"
  proof
    assume "blk_run (mb_cfg c) (l # ls) d"
    then obtain c' where step: "blk_line (mb_cfg c) l c'" and tail: "blk_run c' ls d"
      by (cases rule: blk_run.cases) auto
    have "mb_cfg (bc_line c l) = c'" using step by (rule mb_line_iff[OF Cons.prems, THEN iffD1])
    with tail show "blk_run (mb_cfg (bc_line c l)) ls d" by simp
  next
    assume rest: "blk_run (mb_cfg (bc_line c l)) ls d"
    show "blk_run (mb_cfg c) (l # ls) d"
      by (rule blk_run.run_cons[OF _ rest], rule mb_line_iff[OF Cons.prems, THEN iffD2]) simp
  qed
  show ?case by (simp only: run Cons.IH[OF wf] fold.simps comp_apply)
qed

lemma mb_eof_iff:
  assumes wf: "bc_wf (bfs c)"
  shows "blk_close_to 1 (mb_cfg c) d \<longleftrightarrow> mb_cfg (bc_close_to 1 c) = d"
proof
  assume "blk_close_to 1 (mb_cfg c) d"
  then show "mb_cfg (bc_close_to 1 c) = d" by (rule mb_close_to_complete[THEN sym])
next
  assume eq: "mb_cfg (bc_close_to 1 c) = d"
  obtain fs lf rf where c: "c = BCfg fs lf rf" by (cases c)
  have ok: "bc_wf fs" using wf c by simp
  have "1 \<le> length fs" using bc_wf_nonempty[OF ok] by (cases fs) auto
  then show "blk_close_to 1 (mb_cfg c) d" unfolding eq[symmetric] c
    by (rule mb_close_to_sound[OF ok order_refl])
qed

theorem read_blocks_iff:
  "spec_blocks ls bs defs \<longleftrightarrow> read_blocks ls = (bs, defs)"
proof -
  let ?init = "BCfg [BFDoc []] BLNone []"
  let ?c = "fold (\<lambda>l c. bc_line c l) ls ?init"
  have start: "Cfg [FDoc []] LNone [] = mb_cfg ?init" by simp
  have initial: "bc_wf (bfs ?init)" by simp
  have ok: "bc_wf (bfs ?c)" by (rule bc_fold_wf[OF initial])
  obtain ks rs where endc: "bc_close_to 1 ?c = BCfg [BFDoc ks] BLNone rs"
    and result: "read_blocks ls = (rev ks, rev rs)" by (rule read_blocks_closed)
  have eq: "spec_blocks ls bs defs \<longleftrightarrow> blk_close_to 1 (mb_cfg ?c) (Cfg [FDoc bs] LNone defs)"
    unfolding spec_blocks_def start mb_run_iff[OF initial] by blast
  show ?thesis unfolding eq mb_eof_iff[OF ok] endc result by simp
qed


text \<open>In particular the scanner retains the first definition in source
  order; the predicate excludes earlier occurrences of the normalized key,
  not just earlier occurrences of the same destination.\<close>

lemma earliest_definition:
  assumes parsed: "spec_blocks ls bs defs"
  shows "find_target (snd (read_blocks ls)) (label_key raw) = Some t \<longleftrightarrow>
    (\<exists>k pre post. spec_label raw k \<and> defs = pre @ (k,t) # post \<and> (\<forall>u. (k,u) \<notin> set pre))"
  using parsed by (simp add: read_blocks_iff find_target_iff[symmetric] spec_first_iff label_key_iff)

lemma parse_doc_iff:
  "parse_doc xs = d \<longleftrightarrow> (\<exists>ls bs defs. spec_normalize xs ls \<and>
    spec_blocks ls bs defs \<and> spec_resolve defs bs d)"
  by (cases "read_blocks (normalize xs)")
     (simp add: parse_doc_def normalize_agreement read_blocks_iff resolve_graph[OF parse_inlines_iff])

lemma parse_doc_headings: "cvr_ok_blocks (parse_doc xs)"
proof -
  obtain bs defs where eq: "read_blocks (normalize xs) = (bs,defs)"
    by (cases "read_blocks (normalize xs)")
  have "spec_blocks (normalize xs) bs defs" by (simp only: read_blocks_iff eq)
  then show ?thesis using headings_in_range by (simp add: parse_doc_def eq cvr_ok_map_blocks)
qed

section \<open>The converter computes exactly the specified output\<close>

theorem commonmark_convert:
  "commonmark xs ys \<longleftrightarrow> convert xs = ys"
  using pipeline_composition[OF read_blocks_iff parse_inlines_iff render_agreement, of xs ys]
  by (cases "read_blocks (normalize xs)") (simp add: convert_def parse_doc_def)

theorem commonmark_unique: "\<exists>!ys. commonmark xs ys"
  unfolding commonmark_convert by blast

end
