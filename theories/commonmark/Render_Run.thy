theory Render_Run
  imports CommonMark_Grammar.Packet_Rendering RTG.Grammar_Compilation
begin

section \<open>Local execution of the packet stage\<close>

lemma packet_store_fits:
  "fits n s \<Longrightarrow> length xs \<le> n \<Longrightarrow> length (ref_tape rs) \<le> n \<Longrightarrow> 0 < n \<Longrightarrow> fits n (packet_store s rs xs f)"
  by (auto simp: packet_store_def fits_def fresh_flag_def)

lemma packet_effects:
  fixes s :: "('i channel, 'a symbol) store"
  assumes good: "expands rs ps es" and pos: "0 < n" and defs: "length (ref_tape rs) \<le> n"
    and cap: "length (pack ps :: 'a symbol list) \<le> n"
  shows "effects n dispatch [lower render_packets] (packet_store s rs (pack ps) f) (walk f es)
      (packet_store s rs [] (walk_end f es))"
  by (rule script_effects, rule lower_derivation, rule render_packets_derives[OF good pos defs cap])

theorem packet_local_run:
  fixes s :: "('i channel, 'a symbol) store"
  assumes good: "expands rs ps es" and pos: "0 < n" and defs: "length (ref_tape rs) \<le> n"
    and cap: "length (pack ps :: 'a symbol list) \<le> n" and fit: "fits n s"
  obtains t where "reachL (sweep dispatch)
      (at_front n (Ready [lower render_packets]) (packet_store s rs (pack ps) f) out) t"
    "control t = Accept" "result t = rev out @ walk f es" "tape_size t = n + 2"
proof -
  have ex: "executes n dispatch [lower render_packets] (packet_store s rs (pack ps) f) (walk f es)"
    by (rule effects_executes[OF packet_effects[OF good pos defs cap]])
  obtain u where r: "reachL (sweep dispatch)
      (at_front n (Ready [lower render_packets]) (packet_store s rs (pack ps) f) out)
      (at_front n Accept u (rev (walk f es) @ out))"
    using sweep_run[OF ex pos packet_store_fits[OF fit cap defs pos], of out] by blast
  show thesis by (rule that[OF r]) simp_all
qed

end
