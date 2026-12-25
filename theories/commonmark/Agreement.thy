theory Agreement
  imports Markdown_Certification CM_Machine
begin

section \<open>Executing the start production\<close>

definition convert :: "source \<Rightarrow> html" where
  "convert xs = the (execute markdown xs)"

lemma execute_markdown: "execute markdown xs = Some (convert xs)"
  using execute_total[OF markdown_certified, of xs] by (auto simp: convert_def)

text \<open>Specialize the two static operations once: the certificate settles
  well-formedness and the grammar expansion supplies a closed phrase. The
  executable equation neither enumerates views nor allocates tape padding.\<close>

definition markdown_program :: "(cm_lane,cm_cell,scalar) phrase" where
  "markdown_program = start_phrase markdown"

lemmas markdown_program_code [code] = markdown_program_def[unfolded markdown_expansion]

lemma convert_code [code]:
  "convert xs = the (case optimized_evaluate (cm_factor * (length xs + 1) - 2)
     markdown_program (opt_of_lanes [(Inr BkLine, map raw_char xs)]) of
     None \<Rightarrow> None | Some (y, _, _) \<Rightarrow> Some y)"
  unfolding convert_def optimized_execute_correct[OF markdown_certified, symmetric]
    optimized_execute_def if_P[OF markdown_well_formed] optimized_run_def markdown_program_def
  by (simp only: markdown_def grammar.sel)

theorem commonmark_convert: "commonmark xs ys \<longleftrightarrow> convert xs = ys"
  by (simp only: commonmark_def execute_correct[OF markdown_certified, symmetric]
      execute_markdown option.inject)

theorem commonmark_unique: "\<exists>!ys. commonmark xs ys"
  by (simp only: commonmark_convert) blast

lemma markdown_result: "generates markdown xs ys \<longleftrightarrow> ys = convert xs"
  by (simp only: commonmark_grammar[symmetric] commonmark_convert eq_commute)

theorem commonmark_agreement:
  "commonmark x y \<longleftrightarrow> convert x = y"
  "commonmark x y \<longleftrightarrow> computesL (as_lbt cm_lbt) x y"
  by (simp_all only: commonmark_convert cm_lbt_def
      interpreter_compiler_agreement[OF markdown_certified, symmetric] execute_markdown option.inject)

section \<open>The compiled CommonMark transducer\<close>

theorem commonmark_machine: "computes cm_lbt xs ys \<longleftrightarrow> convert xs = ys"
  by (simp only: compile_correct[OF markdown_certified, unfolded cm_lbt_def[symmetric]]
    markdown_result eq_commute)

theorem cm_total: "computes cm_lbt xs (convert xs)"
  by (simp only: commonmark_machine)

text \<open>The machine and all three bounds are fixed before the input and output.
  Tape size excludes the write-only stream, but the step count includes
  every emission, from the raw input layout through acceptance.\<close>

theorem commonmark_three_way:
  "\<exists>M::cm_machine. \<exists>K C d::nat. proper M \<and> K = 46000000 \<and> factor M = K \<and>
    finite_control (controls M) UNIV UNIV (local_table M) \<and>
    finite (finite_table (controls M) UNIV (local_table M)) \<and>
    (\<forall>xs t. reachL (local_table M) (initial M xs) t \<longrightarrow>
       alphabet_ok (controls M) UNIV UNIV t \<and> tape_size t = K * (length xs + 1)) \<and>
    (\<forall>xs. \<exists>m z. m \<le> C * (length xs + 1) ^ d \<and>
       stepsL (local_table M) m (initial M xs) z \<and>
       control z = Accept \<and> stepL (local_table M) z = None \<and> result z = convert xs) \<and>
    (\<forall>xs. computes M xs (convert xs)) \<and>
    (\<forall>xs ys. (commonmark xs ys \<longleftrightarrow> convert xs = ys) \<and> (computes M xs ys \<longleftrightarrow> convert xs = ys))"
proof -
  note bounds = grammar_resources[OF markdown_certified, unfolded cm_lbt_def[symmetric]
      markdown_multiplier markdown_result]
  show ?thesis
    apply (rule exI[of _ cm_lbt], rule exI[of _ 46000000],
      rule exI[of _ "grammar_coefficient markdown"], rule exI[of _ "grammar_degree markdown"])
    using bounds
    apply (elim conjE)
    apply (intro conjI HOL.refl; (assumption | intro allI conjI cm_total commonmark_convert commonmark_machine))
    done
qed

end
