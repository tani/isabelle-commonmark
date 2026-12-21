theory CM_Setext_Agreement
  imports CM_Tape_Setext CM_Block_Bank_Agreement CM_Cut_Agreement CM_Cut_Head_Agreement
    CM_Cut_Dest_Agreement CM_Cut_Closer_Agreement CM_Underline_Agreement
begin

section \<open>The setext decision is a read-only query\<close>

lemma def_remainder_eq:
  "def_remainder xs = Option.bind (cut_head_spec xs) (\<lambda>r.
    Option.bind (map_option snd (rd_def_dest r)) (\<lambda>z. map_option snd (cl_spec True z)))"
proof -
  have e: "map_option (\<lambda>(l,d,t,r). r) (map_option (\<lambda>(t,r). (a,b,t,r)) z) = map_option snd z"
    for a b :: source and z :: "(source option \<times> source) option"
    by (cases z; simp split: prod.splits)
  show ?thesis by (simp add: cut_head_spec_def rd_def_def cl_def e split: option.splits prod.splits list.splits if_splits)
qed

lemma definition_cut_valid:
  assumes pos: "0<n"
  shows "definition_cut cut_definition n"
proof
  show "0<n" by (rule pos)
  fix xs ys :: source assume cap: "length xs + length ys \<le> n"
  show "cuts n cut_definition xs ys (def_remainder xs)"
    unfolding cut_definition_def def_remainder_eq
    by (rule then_cut_runs[OF cap cut_head_runs[OF pos cap]],
        rule then_cut_runs[OF _ cut_dest_runs[OF pos]], assumption, assumption,
        rule cut_closer_runs[OF pos], assumption)
qed

lemma bk_test_buffer:
  assumes pos: "0<n" and cap: "line_budget ls \<le> n" and clean: "bk_clean s"
    and body: "s BkBody = bk_ink (rev (bc_lines ls))"
  shows "runs n (relocate bk_test_lane BkChar bk_char (test_para (cut_probe cut_definition))) s []
     (s(BkA := if snd (read_defs (bc_ptext ls)) = [] then [bk_tick] else []))"
proof (rule relocate_shared[OF bk_test_inj _ definition_cut.test_buffer[OF definition_cut_valid[OF pos] cap]])
  show "\<And>x. bk_char (BkChar x) = x" by simp
  show "\<And>i. s (bk_test_lane i) = map BkChar (test_state [] (rev (bc_lines ls)) [] False i)"
    by (case_tac i; rename_tac u; case_tac u; simp add: body bk_clean_rows[OF clean] mount_def)
  show "\<And>i. (s(BkA := if snd (read_defs (bc_ptext ls)) = [] then [bk_tick] else [])) (bk_test_lane i) =
       map BkChar (test_state [] (rev (bc_lines ls)) [] (snd (read_defs (bc_ptext ls)) = []) i)"
    by (case_tac i; rename_tac u; case_tac u; simp add: body bk_clean_rows[OF clean] mount_def)
  show "\<And>j. (\<And>i. j \<noteq> bk_test_lane i) \<Longrightarrow> (s(BkA := if snd (read_defs (bc_ptext ls)) = [] then [bk_tick] else [])) j = s j"
  proof -
    fix j assume a: "\<And>i. j \<noteq> bk_test_lane i"
    show "(s(BkA := if snd (read_defs (bc_ptext ls)) = [] then [bk_tick] else [])) j = s j"
      using a[of "Inl CutFlag"] by simp
  qed
qed
lemma bk_test_text_observes:
  assumes pos: "0<n" and cap: "line_budget ls \<le> n" and clean: "bk_clean s"
    and body: "s BkBody = bk_ink (rev (bc_lines ls))"
  shows "observes n bk_test_text s (snd (read_defs (bc_ptext ls)) \<noteq> [])"
proof (rule observesI)
  fix k out t
  assume last: "runs n (k (snd (read_defs (bc_ptext ls)) \<noteq> [])) s out t"
  have empty: "s BkA=[]" by (rule bk_clean_rows[OF clean])
  have eq: "s(BkA:=[]) = s" using empty by (auto simp: fun_eq_iff)
  have pop: "runs n (Toss BkA) (s(BkA:=[bk_tick])) [] s"
    using runs.toss[where s="s(BkA:=[bk_tick])" and i=BkA and a=bk_tick and xs="[]" and n=n] eq by simp
  show "runs n (bk_test_text k) s out t" unfolding bk_test_text_def
    apply (rule runs_seq0[OF bk_test_buffer[OF pos cap clean body]], rule runs.inspect)
    using last apply (cases "snd (read_defs (bc_ptext ls))=[]")
     apply (simp add: peek_def; rule runs_seq0[OF pop[simplified]]; assumption)
    apply (simp add: eq empty peek_def)
    done
qed

lemma bk_setext_observes:
  assumes pos: "0<n" and cap: "line_budget ls \<le> n" and clean: "bk_clean s"
    and body: "s BkBody = bk_ink (rev (bc_lines ls))"
    and line: "s BkLine = bk_ink xs" and size: "length xs \<le> n"
  shows "observes n (bk_setext col) s (map_option fst (bc_underlined (BLPara ls) True (col,xs)))"
proof -
  let ?v = "if \<not> bc_blank xs \<and> bc_ind (col,xs) \<le> 3 then bc_underline (bc_rest (col,xs)) else None"
  have first: "observes n (CM_Tape_Underline.underline_probe BkLine BkA BkB bk_char col) s ?v"
    by (rule underline_candidate_observes[where enc=BkChar]) (simp_all add: line size bk_clean_rows[OF clean])
  have eq: "map_option fst (bc_underlined (BLPara ls) True (col,xs)) =
      (case ?v of None \<Rightarrow> None | Some h \<Rightarrow> if snd (read_defs (bc_ptext ls)) \<noteq> [] then Some h else None)"
    by (simp add: bc_underlined_def split: option.splits prod.splits)
  show ?thesis unfolding bk_setext_def eq
    apply (rule ask_then_observes[OF first])
    apply (cases ?v)
     apply (simp only: option.case; rule immediate)
    apply (simp only: option.case; rule ask_then_observes[OF bk_test_text_observes[OF pos cap clean body]]; rule immediate)
    done
qed

end
