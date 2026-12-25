theory Page_Walk_Correct
  imports CommonMark_Grammar.Page_Walk CommonMark_Grammar.Packet_Rendering
begin

definition pg_print_pick :: "page_lane \<Rightarrow> unit channel option" where
  "pg_print_pick j = (case j of PgField i \<Rightarrow> (if i = i_archive then Some (Inl Defs) else None)
    | PgPrint x \<Rightarrow> (if x = Inl Defs then None else Some x) | _ \<Rightarrow> None)"

lemma pg_print_pick_eq: "pg_print_pick j = Some i \<longleftrightarrow> j = pg_print_lane i"
proof (cases i)
  case (Inl a) then show ?thesis by (cases a; cases j; auto simp: pg_print_pick_def)
next
  case (Inr a) then show ?thesis by (cases j; auto simp: pg_print_pick_def)
qed

theorem page_walk_derives:
  assumes expansion: "expands rs ps es" and pos: "0 < n"
    and refs: "length (ref_tape rs) \<le> n" and packets: "length (pack ps :: unit symbol list) \<le> n"
  shows "\<exists>t. derives n page_walk (page_live [] (ref_tape rs) (rev (pack ps))) (walk True es) t"
proof -
  let ?s = "page_live [] (ref_tape rs) (rev (pack ps))"
  let ?r = "?s(PgOut := [], PgPrint (Inl Events) := map pg_put (pack ps))"
  let ?base = "(\<lambda>_. []) :: (unit channel, unit symbol) store"
  have drain: "derives n (drain PgOut (PgPrint (Inl Events))) ?s [] ?r"
    using drain_derives[where s="?s" and src=PgOut and dst="PgPrint (Inl Events)" and n=n] packets
    by (simp add: page_at_def rev_map)
  have run: "derives n (render_packets :: (unit channel, unit symbol,scalar) phrase)
      (packet_store ?base rs (pack ps) True) (walk True es)
      (packet_store ?base rs [] (walk_end True es))"
    by (rule render_packets_derives[OF expansion pos refs packets])
  have start: "?r (pg_print_lane i) = map pg_put (packet_store ?base rs (pack ps) True i)" for i
  proof (cases i)
    case (Inl a) then show ?thesis
      by (cases a; simp add: page_at_def packet_store_def fresh_flag_def o_def)
  next
    case (Inr a) then show ?thesis
      by (simp add: page_at_def packet_store_def fresh_flag_def)
  qed
  have rel: "derives n (relocate pg_print_lane pg_put pg_get
      (render_packets :: (unit channel, unit symbol,scalar) phrase)) ?r (walk True es)
      (place pg_print_pick pg_put ?r (packet_store ?base rs [] (walk_end True es)))"
    by (rule relocate_at[OF pg_print_pick_eq pg_roundtrip start run])
  show ?thesis unfolding page_walk_def using derives_seq0[OF drain rel] by blast
qed

end
