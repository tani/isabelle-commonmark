theory CommonMark
  imports Derivation_Checker Declarative_CommonMark Render_Run
begin

section \<open>One relation, two realizations\<close>

theorem commonmark_equivalence:
  "generates markdown = commonmark"
  "computes cm_lbt = commonmark"
  "computesL (as_lbt cm_lbt) = commonmark"
proof -
  show "generates markdown = commonmark" by (simp only: commonmark_def)
  show "computes cm_lbt = commonmark"
    by (intro ext) (simp only: commonmark_machine commonmark_convert)
  show "computesL (as_lbt cm_lbt) = commonmark"
    by (intro ext) (simp only: commonmark_agreement(2))
qed

section \<open>The compact intermediate interface\<close>

type_synonym output_store = "(unit channel, unit symbol) store"

theorem local_output_stage:
  obtains ps rs doc t where
    "commonmark xs (walk True (block_stream (inline_stream False) False doc))"
    "expands rs ps (block_stream (inline_stream False) False doc)"
    "fits (1926400 * (length xs + 1)) (packet_store (\<lambda>_. []) rs (pack ps) True :: output_store)"
    "reachL (sweep dispatch)
        (at_front (1926400 * (length xs + 1)) (Ready [lower render_packets])
          (packet_store (\<lambda>_. []) rs (pack ps) True :: output_store) []) t"
    "control t = Accept" "result t = convert xs" "tape_size t = 1926400 * (length xs + 1) + 2"
proof -
  let ?n = "1926400 * (length xs + 1)"
  let ?blank = "(\<lambda>_. []) :: output_store"
  obtain ps rs doc where word: "commonmark xs (walk True (block_stream (inline_stream False) False doc))"
      and good: "expands rs ps (block_stream (inline_stream False) False doc)"
      and cap: "length (pack ps :: unit symbol list) \<le> ?n"
      and size: "length (ref_tape rs) \<le> 80 * (length xs + 1)"
    by (rule document_packet_budget)
  have pos: "0 < ?n" by simp
  have defs: "length (ref_tape rs) \<le> ?n" using size by linarith
  have blank: "fits ?n ?blank" by (simp add: fits_def)
  obtain t where reached: "reachL (sweep dispatch)
        (at_front ?n (Ready [lower render_packets]) (packet_store ?blank rs (pack ps) True) []) t"
      and halt: "control t = Accept"
      and out: "result t = rev [] @ walk True (block_stream (inline_stream False) False doc)"
      and cells: "tape_size t = ?n + 2"
    by (rule packet_local_run[OF good pos defs cap blank])
  show thesis by (rule that[OF word good packet_store_fits[OF blank cap defs pos] reached halt _ cells])
    (simp add: out word[unfolded commonmark_convert])
qed

end
