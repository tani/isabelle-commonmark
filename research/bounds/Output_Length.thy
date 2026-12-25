theory Output_Length
  imports CommonMark_Lower.Reference_Growth
begin

section \<open>The HTML of a document is at most quadratic\<close>

text \<open>A packet either is one event or cites one definition. Both the packet
  word and the definition table are linear in the source, and a citation
  prints at most its own table entry, so the expanded event word is bounded
  by the product. The nesting depth of the grammar plays no role here.\<close>

lemma tag_bytes_bound: "length (tag_bytes t) \<le> 17"
  by (cases t) (simp_all add: ascii_def)

lemma event_text_bound: "length (event_text c) \<le> 17"
  by (simp add: event_text_def ascii_def)

lemma event_url_bound: "length (event_url c) \<le> 17"
  by (simp add: event_url_def event_utf8_def event_percent_def ascii_def)

lemma event_bytes_bound: "length (event_bytes f e) \<le> 17"
  by (cases e) (simp_all add: tag_bytes_bound event_text_bound event_url_bound)

lemma walk_bound: "length (walk f es) \<le> 17 * length es"
proof (induction es arbitrary: f)
  case (Cons e es)
  show ?case using add_mono[OF event_bytes_bound[of f e] Cons.IH[of "event_fresh f e"]] by simp
qed simp

lemma ref_seek_length: "ref_seek k rs = Some xs \<Longrightarrow> length xs \<le> length (ref_tape rs)"
  by (induction rs) (auto split: if_splits)

lemma citation_length:
  assumes "ref_seek k rs = Some (ref_payload (Target d t) @ tail)"
  shows "length d + length (title_events t) \<le> length (ref_tape rs) + 1"
  using ref_seek_length[OF assms]
  by (cases t) (simp_all add: ref_payload_def title_events_def)

lemma expansion_length:
  "expands rs ps es \<Longrightarrow>
     length es \<le> length (pack ps :: unit symbol list) * (length (ref_tape rs) + 1)"
proof (induction rule: expands.induct)
  case nil then show ?case by simp
next
  case (direct ps es e) then show ?case by simp
next
  case (cite k d t tail ps es gap)
  let ?R = "length (ref_tape rs) + 1"
  have gap: "length gap \<le> length gap * ?R" by simp
  have "length (map UrlChar d @ gap @ title_events t @ es) =
      (length d + length (title_events t)) + length gap + length es" by simp
  also have "\<dots> \<le> ?R + length gap * ?R + length (pack ps :: unit symbol list) * ?R"
    using citation_length[OF cite.hyps(1)] gap cite.IH by linarith
  also have "\<dots> \<le> length (pack (Cite k gap # ps) :: unit symbol list) * ?R"
    by (simp add: algebra_simps)
  finally show ?case .
qed

theorem output_quadratic_upper:
  assumes "commonmark x y"
  shows "length y \<le> 2652652800 * (length x + 1)^2"
proof -
  let ?n = "length x + 1"
  obtain ps rs doc where
    out: "commonmark x (walk True (block_stream (inline_stream False) False doc))"
    and exp: "expands rs ps (block_stream (inline_stream False) False doc)"
    and word: "length (pack ps :: unit symbol list) \<le> 1926400 * ?n"
    and refs: "length (ref_tape rs) \<le> 80 * ?n"
    by (rule document_packet_budget)
  have y: "y = walk True (block_stream (inline_stream False) False doc)"
    using assms out by (simp add: commonmark_convert)
  have table: "length (ref_tape rs) + 1 \<le> 81 * ?n" using refs by simp
  have "length y \<le> 17 * length (block_stream (inline_stream False) False doc)"
    unfolding y by (rule walk_bound)
  also have "\<dots> \<le> 17 * ((1926400 * ?n) * (81 * ?n))"
    by (rule mult_le_mono2, rule order_trans[OF expansion_length[OF exp]],
        rule mult_le_mono[OF word table])
  also have "\<dots> = 2652652800 * ?n^2" by (simp add: power2_eq_square algebra_simps)
  finally show ?thesis .
qed

text \<open>Upper and lower bound together: the worst output length has order
  exactly two.\<close>

theorem output_length_tight:
  "(\<forall>x y. commonmark x y \<longrightarrow> length y \<le> 2652652800 * (length x + 1)^2) \<and>
   (\<forall>N\<ge>26. \<exists>x. length x = N \<and> (\<forall>y. commonmark x y \<longrightarrow> N^2 \<le> 100 * length y))"
  using output_quadratic_upper quadratic_worst_spec by blast

end
