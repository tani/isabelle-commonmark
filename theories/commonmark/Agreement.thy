theory Agreement
  imports Certification CM_Machine Render_Run
begin

section \<open>Agreement of specification, converter and tape machine\<close>

subsection \<open>The compact intermediate interface\<close>

text \<open>The first pass starts on raw scalars. The output pass starts on a
  packed event word and an ordered definition track. The following
  result concerns that intermediate representation; existence of a
  packing is distinct from constructing it on the work tape.\<close>

theorem document_packet_budget:
  obtains ps rs where
    "rs = snd (read_blocks (normalize xs))"
    "expands rs ps (block_stream (inline_stream False) False (parse_doc xs))"
    "length (pack ps :: unit symbol list) \<le> 1926400 * (length xs + 1)"
    "length (ref_tape rs) \<le> 80 * (length xs + 1)"
proof -
  obtain bs rs where scan: "read_blocks (normalize xs) = (bs,rs)"
    by (cases "read_blocks (normalize xs)")
  have shape: "spec_blocks (normalize xs) bs rs" by (simp only: read_blocks_iff scan)
  obtain ps where facts: "expands rs ps (block_stream (inline_stream False) False (map (map_block (parse_inlines rs)) bs))"
      "length (pack ps :: unit symbol list) \<le> 1926400 * (length xs + 1)"
      "length (ref_tape rs) \<le> 80 * (length xs + 1)"
    by (rule packed_document_bound[OF scan shape])
  show thesis by (rule that[OF _ _ facts(2,3)]) (simp_all add: scan parse_doc_def facts)
qed

type_synonym output_store = "(unit channel, unit symbol) store"

theorem local_output_stage:
  obtains ps rs t where
    "rs = snd (read_blocks (normalize xs))"
    "expands rs ps (block_stream (inline_stream False) False (parse_doc xs))"
    "fits (1926400 * (length xs + 1)) (packet_store (\<lambda>_. []) rs (pack ps) True :: output_store)"
    "reachL (sweep dispatch)
        (at_front (1926400 * (length xs + 1)) (Ready [lower render_packets])
          (packet_store (\<lambda>_. []) rs (pack ps) True :: output_store) []) t"
    "control t = Accept" "result t = convert xs" "tape_size t = 1926400 * (length xs + 1) + 2"
proof -
  let ?n = "1926400 * (length xs + 1)"
  let ?blank = "(\<lambda>_. []) :: output_store"
  obtain ps rs where ref: "rs = snd (read_blocks (normalize xs))"
      and good: "expands rs ps (block_stream (inline_stream False) False (parse_doc xs))"
      and cap: "length (pack ps :: unit symbol list) \<le> ?n"
      and size: "length (ref_tape rs) \<le> 80 * (length xs + 1)"
    by (rule document_packet_budget)
  have pos: "0 < ?n" by simp
  have defs: "length (ref_tape rs) \<le> ?n" using size by linarith
  have blank: "fits ?n ?blank" by (simp add: fits_def)
  obtain t where reached: "reachL (sweep dispatch)
        (at_front ?n (Ready [lower render_packets]) (packet_store ?blank rs (pack ps) True) []) t"
      and halt: "control t = Accept"
      and out: "result t = rev [] @ walk True (block_stream (inline_stream False) False (parse_doc xs))"
      and cells: "tape_size t = ?n + 2"
    by (rule packet_local_run[OF good pos defs cap blank])
  show thesis by (rule that[OF ref good packet_store_fits[OF blank cap defs pos] reached halt _ cells])
    (simp add: out render_walk convert_def)
qed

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
