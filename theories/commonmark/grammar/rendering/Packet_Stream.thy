theory Packet_Stream
  imports Packet_Store Citation_Gap_Output
begin

lemma paused_read:
  assumes pos: "0 < n" and size: "length (ref_tape rs) \<le> n"
    and cursor: "rev back @ map sym (ref_payload (Target d t) @ tail) = map sym (ref_tape rs)"
  shows "derives n (stream_url (Inl Defs) (Inl DefBack) (Inl Last) marker unref ;;
      gap_output ;;
      stream_title (Inl Defs) (Inl DefBack) (Inl Last) marker unref ;;
      drain (Inl DefBack) (Inl Defs))
    (paused s rs (map ev gap @ sym RefEnd # rest) f (map sym (ref_payload (Target d t) @ tail)) back)
    (walk f (map UrlChar d @ gap @ title_events t))
    (packet_store s rs rest (walk_end f (map UrlChar d @ gap @ title_events t)))"
proof -
  let ?xs = "map ev gap @ sym RefEnd # rest"
  let ?ds = "map sym (ref_payload (Target d t) @ tail)"
  let ?r1 = "map (sym \<circ> TitleChar) (title_text t) @ sym RefEnd # map sym tail"
  let ?b1 = "rev (map (sym \<circ> DestChar) d) @ back"
  let ?r2 = "sym RefEnd # map sym tail"
  let ?b2 = "rev (map (sym \<circ> TitleChar) (title_text t)) @ ?b1"
  let ?f1 = "walk_end f (map UrlChar d)"
  let ?f2 = "walk_end ?f1 gap"
  let ?f3 = "walk_end ?f2 (title_events t)"
  have first: "rev ?b1 @ ?r1 = map sym (ref_tape rs)"
    using cursor by (simp add: title_text_def ref_payload_def)
  have last: "rev ?b2 @ ?r2 = map sym (ref_tape rs)" using first by simp
  have cap: "length ?ds + length back \<le> n" using arg_cong[OF cursor, of length] size
    by (simp only: length_append length_rev length_map length_Cons; linarith)
  have cap': "length ?r1 + length ?b1 \<le> n" using arg_cong[OF first, of length] size
    by (simp only: length_append length_rev length_map length_Cons; linarith)
  have url: "derives n (stream_url (Inl Defs) (Inl DefBack) (Inl Last) marker unref)
      (paused s rs ?xs f ?ds back) (walk f (map UrlChar d))
      (paused s rs ?xs ?f1 ?r1 ?b1)"
    by (rule paused_url[where rest="map sym tail" and t=t, OF pos cap]) simp
  have gap_run: "derives n gap_output (paused s rs ?xs ?f1 ?r1 ?b1) (walk ?f1 gap)
      (paused s rs rest ?f2 ?r1 ?b1)"
  proof -
    let ?u = "paused s rs ?xs ?f1 ?r1 ?b1"
    have run: "derives n gap_output ?u (walk ?f1 gap)
        (?u(Inl Events := rest, Inl Last := fresh_flag marker ?f2))"
      by (rule gap_output_derives[OF pos]) simp_all
    show ?thesis using run by (simp only: paused_gap)
  qed
  have title: "derives n (stream_title (Inl Defs) (Inl DefBack) (Inl Last) marker unref)
      (paused s rs rest ?f2 ?r1 ?b1) (walk ?f2 (title_events t)) (paused s rs rest ?f3 ?r2 ?b2)"
    by (rule paused_title[where rest="map sym tail", OF pos cap']) simp
  have rewind: "derives n (drain (Inl DefBack) (Inl Defs)) (paused s rs rest ?f3 ?r2 ?b2) []
      (packet_store s rs rest ?f3)" by (rule paused_restore[OF last size])
  show ?thesis using derives.seq[OF url derives.seq[OF gap_run derives_seq_end[OF title rewind]]]
    by (simp only: walk_append walk_end_append)
qed
lemma packet_direct_step:
  assumes pos: "0 < n"
  shows "derives n (Discard (Inl Events) ;; emit_one (Inl Last) marker e)
    (packet_store s rs (ev e # rest) f) (event_bytes f e)
    (packet_store s rs rest (event_fresh f e))"
proof -
  let ?u = "packet_store s rs (ev e # rest) f"
  have run: "derives n (Discard (Inl Events) ;; emit_one (Inl Last) marker e) ?u (event_bytes f e)
      (?u(Inl Events := rest, Inl Last := fresh_flag marker (event_fresh f e)))"
    by (rule direct_output_derives[OF pos]) simp_all
  show ?thesis using run by (simp only: packet_store_change)
qed

lemma packet_direct_more:
  assumes pos: "0 < n"
      and tail: "derives n render_packets (packet_store s rs rest (event_fresh f e)) ys t"
  shows "derives n render_packets (packet_store s rs (ev e # rest) f) (event_bytes f e @ ys) t"
  unfolding render_packets_def
  apply (rule derives.more[OF _ _ tail[unfolded render_packets_def]])
    apply (simp add: peek_def)
   apply (rule derives.inspect)
   apply (simp add: peek_def render_direct_def)
   apply (rule derives.inspect)
   apply (simp add: peek_def packet_direct_step[OF pos])
  apply (simp add: packet_store_def)
  done

lemma packet_cite_more:
  assumes first: "derives n render_cite (packet_store s rs (packet_word (Cite key gap) @ rest) f) xs u"
    and tail: "derives n render_packets u ys t"
    and ahead: "length (u (Inl Events)) < length (packet_word (Cite key gap) @ rest)"
  shows "derives n render_packets (packet_store s rs (packet_word (Cite key gap) @ rest) f) (xs @ ys) t"
  unfolding render_packets_def
  apply (rule derives.more[OF _ _ tail[unfolded render_packets_def]])
    apply (cases key rule: rev_cases; simp add: peek_def)
   apply (rule derives.inspect)
   using first apply (cases key rule: rev_cases; simp add: peek_def)
  using ahead apply (simp add: packet_store_def)
  done

lemma packets_accept_empty:
  "derives n render_packets (packet_store s rs [] f) [] (packet_store s rs [] f)"
  unfolding render_packets_def by (rule derives.stop) (simp add: peek_def)

end
