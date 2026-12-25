theory Packet_Rendering
  imports Packet_Stream Reference_Fetch
begin

section \<open>Total streaming output for well-formed packet words\<close>

lemma packet_cite_step:
  assumes pos: "0 < n" and size: "length (ref_tape rs) \<le> n" and key: "length k \<le> n"
      and seek: "ref_seek k rs = Some (ref_payload (Target d t) @ tail)"
  shows "derives n render_cite (packet_store s rs (packet_word (Cite k gap) @ rest) f)
      (walk f (map UrlChar d @ gap @ title_events t))
      (packet_store s rs rest (walk_end f (map UrlChar d @ gap @ title_events t)))"
proof -
  let ?r = "map ev gap @ sym RefEnd # rest"
  obtain bs where fetch: "derives n fetch (packet_store s rs (rev (map (sym \<circ> KeyChar) k) @ sym KeyEnd # ?r) f) []
      (paused s rs ?r f (map sym (ref_payload (Target d t) @ tail)) bs)"
    and cursor: "rev bs @ map sym (ref_payload (Target d t) @ tail) = map sym (ref_tape rs)"
    by (rule fetch_derives[where rest="?r" and s=s and f=f, OF pos key size seek]) blast
  show ?thesis unfolding render_cite_def
    by (simp only: packet_word.simps append_assoc append_Cons append_Nil,
        rule derives_seq0[OF fetch], rule paused_read[OF pos size cursor])
qed

text \<open>The space conditions count the packed program of output events
  and the definition table separately. No bound on the length of the
  expanded events or on the output is used.\<close>

theorem render_packets_derives:
  fixes s :: "('i channel, 'a symbol) store"
  assumes expansion: "expands rs ps es" and pos: "0 < n" and size: "length (ref_tape rs) \<le> n"
    and word: "length (pack ps :: 'a symbol list) \<le> n"
  shows "derives n render_packets (packet_store s rs (pack ps) f) (walk f es)
    (packet_store s rs [] (walk_end f es))"
  using expansion word
proof (induction arbitrary: f rule: expands.induct)
  case nil then show ?case by (simp add: packets_accept_empty)
next
  case (direct ps es e)
  have cap: "length (pack ps :: 'a symbol list) \<le> n" using direct.prems by simp
  show ?case using packet_direct_more[OF pos direct.IH[OF cap, of "event_fresh f e"]]
    by simp
next
  case (cite k d t tail ps es gap)
  have cap: "length (pack ps :: 'a symbol list) \<le> n" and key: "length k \<le> n"
    using cite.prems by simp_all
  let ?events = "map UrlChar d @ gap @ title_events t"
  note first = packet_cite_step[where s=s and gap=gap and rest="pack ps" and f=f,
      OF pos size key cite.hyps(1)]
  note finish = cite.IH[OF cap, of "walk_end f ?events"]
  have ahead: "length (packet_store s rs (pack ps) (walk_end f ?events) (Inl Events)) <
      length (packet_word (Cite k gap) @ pack ps :: 'a symbol list)"
    unfolding packet_store_def by simp
  show ?case using packet_cite_more[OF first finish ahead]
    by (simp only: pack_simps walk_append walk_end_append append_assoc)
qed

end
