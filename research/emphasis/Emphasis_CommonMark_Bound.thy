theory Emphasis_CommonMark_Bound imports Emphasis_Output_Length begin

lemma normalized:
  "bc_result (normalize (G.doc x g y)) [Paragraph (G.doc x g y)] []"
proof -
  let ?s = "G.doc x g y"
  define r where "r = [spc,mark False,aa,spc] @
       concat (map (\<lambda>b. [if b then mark True else mark False,aa,spc]) x) @
       replicate g aa @ concat (map (\<lambda>b. [spc,aa,if b then mark True else mark False]) (rev y)) @ [spc]"
  have r: "?s = aa # r @ [aa]"
    by (simp add: r_def G.doc_def G.left_word_def G.right_word_def)
  have sc: "\<forall>c\<in>set ?s. point c \<notin> {0,10,13}"
    unfolding G.doc_def G.left_word_def G.right_word_def by (auto simp: mark_def nums set_replicate split: if_splits)
  have nm: "normalize ?s = [?s]" using scan_clean[OF sc, of "[]" "[]" "[]"]
    by (simp add: normalize_def r del: scan_lines_simps(2))
  have rd: "read_defs (aa # r @ [aa]) = ([],aa # r @ [aa])"
    by (subst read_defs_def, subst rd_defs.simps) (simp add: rd_def_def rd_label_scan_def nums)
  have cl: "bc_close_to 1 (BCfg [BFDoc []] (BLPara [?s]) []) =
          BCfg [BFDoc [Paragraph ?s]] BLNone []"
    unfolding r by (simp add: bc_close_leaf_def bc_ptext_def rd nums)
  have run: "bc_run bc_init [?s] (BCfg [BFDoc []] (BLPara [?s]) [])"
    unfolding r bc_init_def by (rule bc_run_line[OF start_step(1) bc_run_nil])
  show ?thesis using bc_result_intro[OF run cl] by (simp add: nm)
qed

theorem convert_witness:
  "0<g \<Longrightarrow> convert (G.doc x g y) = printed x g y"
  using commonmark_paragraph[OF normalized[of x g y] document_scan_field[of g x y]]
  by (simp only: commonmark_convert walk_printed)

theorem profile_of_convert:
  "G.realizes_profile convert (mark True)"
  unfolding G.realizes_profile_def by (intro allI impI; subst convert_witness, assumption, subst convert_witness, assumption, rule rendered_profile)

theorem commonmark_quadratic:
  fixes M :: "('q,'t,scalar,scalar) lbt"
  assumes v: "validL M"
    and spec: "\<And>x y. computesL M x y \<longleftrightarrow> commonmark x y"
    and big: "26 + 2 * (6 * (card (statesL M) + 1) + 1) \<le> N"
  shows "\<exists>s t. length s=N \<and> length (convert s) \<le> 3*N \<and>
               timeL M s t (convert s) \<and>
               N^2 \<le> 8 * (6 * (card (statesL M) + 1) + 1)^2 * t"
  by (rule G.quadratic_from_profile[OF v _ profile_of_convert big]) (simp add: spec commonmark_convert)
ML \<open>
  val verified = @{thms commonmark_quadratic profile_of_convert convert_witness rendered_profile
    document_scan runs_profile concrete_profile}
  val _ = if null (Thm_Deps.all_oracles verified) andalso forall (null o Thm.hyps_of) verified
          then () else error "Unexpected proof dependency"
\<close>
end
