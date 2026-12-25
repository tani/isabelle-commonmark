theory Packets_Correct
  imports CommonMark_Grammar.Packet_Rendering CommonMark_Grammar.Block_Events CommonMark_Grammar.Inline_Events CommonMark_Attributes.Decode_Attributes
begin

section \<open>Exact emitted HTML\<close>

lemma packet_ref_seek_target:
  "find_target rs k = Some t \<Longrightarrow> \<exists>suffix. ref_seek k rs = Some (ref_payload t @ suffix)"
  by (induction rs) (auto split: prod.splits if_splits)

theorem packet_document_derives:
  fixes s :: "('i channel, 'a symbol) store"
  assumes good: "expands rs ps (block_stream (inline_stream False) False doc)"
    and pos: "0 < n" and defs: "length (ref_tape rs) \<le> n"
    and cap: "length (pack ps :: 'a symbol list) \<le> n"
  shows "\<exists>t. derives n render_packets (packet_store s rs (pack ps) True)
      (walk True (block_stream (inline_stream False) False doc)) t"
  using render_packets_derives[where s=s and f=True, OF good pos defs cap] by blast

end
