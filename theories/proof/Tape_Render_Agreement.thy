theory Tape_Render_Agreement
  imports CommonMark_Tape.Tape_Render_Run Block_Event_Agreement Inline_Event_Agreement CommonMark_Convert.Convert_Decode
begin

section \<open>Exact emitted HTML\<close>

lemma ref_seek_target:
  "find_target rs k = Some t \<Longrightarrow> \<exists>suffix. ref_seek k rs = Some (ref_payload t @ suffix)"
  by (induction rs) (auto split: prod.splits if_splits)

lemma render_walk:
  "walk True (block_stream (inline_stream False) False doc) = emit_doc doc"
proof -
  have "cvr_put (walk (cvr_fresh []) (block_stream (inline_stream False) False doc)) [] =
       cvr_blocks False doc []"
    by (rule block_stream_correct) (rule inline_stream_correct)
  then show ?thesis by (simp add: emit_doc_def cvr_fresh_def cvr_put_def rev_swap)
qed

theorem packet_document_runs:
  fixes s :: "('i channel, 'a symbol) store"
  assumes good: "expands rs ps (block_stream (inline_stream False) False doc)"
    and pos: "0 < n" and defs: "length (ref_tape rs) \<le> n"
    and cap: "length (pack ps :: 'a symbol list) \<le> n"
  shows "\<exists>t. runs n render_packets (packet_store s rs (pack ps) True) (emit_doc doc) t"
  using render_packets_runs[where s=s and f=True, OF good pos defs cap]
  unfolding render_walk by blast

end
