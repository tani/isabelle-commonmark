theory Agreement
  imports Correspondence.Converter_Agreement Tape.Tape Tape.Time Blocks.Block_Pass Pages.Document_Agreement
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
        (at_front (1926400 * (length xs + 1)) (Ready [render_packets])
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
        (at_front ?n (Ready [render_packets]) (packet_store ?blank rs (pack ps) True) []) t"
      and halt: "control t = Accept"
      and out: "result t = rev [] @ walk True (block_stream (inline_stream False) False (parse_doc xs))"
      and cells: "tape_size t = ?n + 2"
    by (rule packet_local_run[OF good pos defs cap blank])
  show thesis by (rule that[OF ref good packet_store_fits[OF blank cap defs pos] reached halt _ cells])
    (simp add: out render_walk convert_def)
qed

section \<open>Total simulation from the raw input layout\<close>

text \<open>The two endmarkers are inside the fixed factor. Normalization needs
  at most one additional token; the block pass uses at most 65536 times
  the line budget plus its constant reserve. The page pass composes the
  40-unit outline bound, the 140-unit planning bound and the 8192-unit
  inline bound. These are successive uses of the same columns.\<close>

lemma cm_capacity_bounds:
  assumes scan: "read_blocks (normalize xs) = (bs,rs)"
  shows "65536 * (line_budget (normalize xs) + 1) \<le> capacity cm_lbt xs"
    and "length (ref_tape rs) \<le> capacity cm_lbt xs"
    and "8192 * (140 * outline_weight bs + 1) \<le> capacity cm_lbt xs"
proof -
  have eq: "capacity cm_lbt xs = 46000000 * (length xs + 1) - 2"
    by (simp only: capacity_def cm_lbt_def cm_transducer_def transducer.sel cm_factor_def)
  have costs: "outline_weight bs + reference_weight rs \<le> 40 * (length xs + 1)"
    using read_blocks_normalized_budget[of xs] by (simp only: scan fst_conv snd_conv)
  show "65536 * (line_budget (normalize xs) + 1) \<le> capacity cm_lbt xs"
    using normalize_budget[of xs] by (simp only: eq distrib_left; linarith)
  show "length (ref_tape rs) \<le> capacity cm_lbt xs"
    using costs reference_symbols[of rs] by (simp only: eq distrib_left; linarith)
  show "8192 * (140 * outline_weight bs + 1) \<le> capacity cm_lbt xs"
    using costs by (simp only: eq distrib_left; linarith)
qed

lemma cm_body_runs:
  obtains t where "runs (capacity cm_lbt xs) (body cm_lbt)
    (line_store cm_lbt (line_tokens xs)) (convert xs) t"
proof -
  let ?n = "capacity cm_lbt xs"
  obtain bs rs where scan: "read_blocks (normalize xs) = (bs,rs)"
    by (cases "read_blocks (normalize xs)")
  have shape: "spec_blocks (normalize xs) bs rs" by (simp only: read_blocks_iff scan)
  note cap = cm_capacity_bounds[OF scan]
  note block = block_pass_runs[OF cap(1) scan]
  obtain u where walk: "runs ?n write_document (page_start (rev (outline_beams bs)) (rev (ref_tape rs)))
      (emit_doc (map (map_block (parse_inlines rs)) bs)) u"
    using write_document_runs[OF headings_in_range[OF shape] ordered_in_range[OF shape] cap(2,3)] by blast
  show ?thesis by (rule that[of "mount Inl (\<lambda>_. []) u"])
    (use cm_compose[OF block walk] in \<open>simp only: line_tokens_normalize convert_def parse_doc_def scan prod.case\<close>)
qed

theorem cm_total: "computes cm_lbt xs (convert xs)"
  by (rule cm_body_runs[of xs]) (rule compile_run[OF cm_proper])

theorem commonmark_machine: "computes cm_lbt xs ys \<longleftrightarrow> convert xs = ys"
  using cm_total[of xs] computes_unique by blast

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
  have factor: "factor cm_lbt = 46000000" by (simp add: cm_lbt_def cm_transducer_def cm_factor_def)
  have timed: "\<exists>m z. m \<le> time_coefficient cm_lbt * (length xs + 1) ^ time_degree cm_lbt \<and>
    stepsL (local_table cm_lbt) m (initial cm_lbt xs) z \<and>
    control z = Accept \<and> stepL (local_table cm_lbt) z = None \<and> result z = convert xs" for xs
  proof -
    obtain t where run: "runs (capacity cm_lbt xs) (body cm_lbt)
      (line_store cm_lbt (line_tokens xs)) (convert xs) t" by (rule cm_body_runs)
    show ?thesis by (rule compile_polynomial[OF cm_proper run]) blast
  qed
  show ?thesis
    apply (rule exI[of _ cm_lbt], rule exI[of _ "factor cm_lbt"],
      rule exI[of _ "time_coefficient cm_lbt"], rule exI[of _ "time_degree cm_lbt"])
    apply (intro conjI allI impI cm_proper factor HOL.refl machine_finite machine_table_finite
      timed cm_total commonmark_convert commonmark_machine)
     apply (erule reachable_bounds(1)[OF cm_proper])
    apply (erule reachable_bounds(2)[OF cm_proper])
    done
qed

end
