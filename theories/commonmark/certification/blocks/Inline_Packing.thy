theory Inline_Packing
  imports CommonMark_Lexical.Inline_Weight Packets_Correct
begin

lemma plain_list_aux:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> length (inline_events True x) \<le> 2 * iw rs x"
  shows "length (inline_stream True xs) \<le> 2 * iw_list rs xs"
  using assms
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  have h: "length (inline_events True a) \<le> 2 * iw rs a" using Cons.prems by simp
  have t: "length (inline_stream True xs) \<le> 2 * iw_list rs xs" using Cons by auto
  show ?case using h t by (simp; arith)
qed

lemma plain_node_bound:
  "length (inline_events True x) \<le> 2 * iw rs x"
proof (induction x rule: inline.induct)
  case (Emphasis xs)
  have "length (inline_stream True xs) \<le> 2 * iw_list rs xs"
    by (rule plain_list_aux) (rule Emphasis.IH)
  then show ?case by simp
next
  case (Strong xs)
  have "length (inline_stream True xs) \<le> 2 * iw_list rs xs"
    by (rule plain_list_aux) (rule Strong.IH)
  then show ?case by simp
next
  case (Link t xs)
  have "length (inline_stream True xs) \<le> 2 * iw_list rs xs"
    by (rule plain_list_aux) (rule Link.IH)
  then show ?case by simp
next
  case (Image t xs)
  have "length (inline_stream True xs) \<le> 2 * iw_list rs xs"
    by (rule plain_list_aux) (rule Image.IH)
  then show ?case by simp
qed auto

lemma plain_stream_bound:
  "length (inline_stream True xs) \<le> 2 * iw_list rs xs"
  by (rule plain_list_aux) (rule plain_node_bound)

lemma direct_packing:
  "expands rs (map Direct es) es \<and>
   length (pack (map Direct es) :: unit symbol list) = length es"
  by (induction es) (simp_all add: expands.nil expands.direct)

lemma packing_append:
  assumes "expands rs ps es" "expands rs qs fs"
  shows "expands rs (ps @ qs) (es @ fs) \<and>
    length (pack (ps @ qs) :: unit symbol list) =
      length (pack ps :: unit symbol list) + length (pack qs :: unit symbol list)"
  using assms by (simp add: expands_append)

lemma packing_list_aux:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> \<exists>ps. expands rs ps (inline_events False x) \<and>
     length (pack ps :: unit symbol list) \<le> 3010 * iw rs x"
  shows "\<exists>ps. expands rs ps (inline_stream False xs) \<and>
     length (pack ps :: unit symbol list) \<le> 3010 * iw_list rs xs"
  using assms
proof (induction xs)
  case Nil then show ?case by (auto intro: expands.nil)
next
  case (Cons x xs)
  obtain ps where p: "expands rs ps (inline_events False x)"
    "length (pack ps :: unit symbol list) \<le> 3010 * iw rs x"
    using Cons.prems by auto
  obtain qs where q: "expands rs qs (inline_stream False xs)"
    "length (pack qs :: unit symbol list) \<le> 3010 * iw_list rs xs"
    using Cons by auto
  show ?case using packing_append[OF p(1) q(1)] p(2) q(2)
    by (intro exI[of _ "ps @ qs"]) (simp; arith)
qed

lemma cite_packing:
  assumes "keyed rs (Target d t)" "expands rs ps es"
  shows "\<exists>qs. expands rs qs (map UrlChar d @ gap @ title_events t @ es) \<and>
    length (pack qs :: unit symbol list) \<le> 2999 + length gap +
       length (pack ps :: unit symbol list)"
proof -
  obtain k where k: "length k \<le> 2997" "find_target rs k = Some (Target d t)"
    using assms(1) unfolding keyed_def by blast
  obtain tail where tail: "ref_seek k rs = Some (ref_payload (Target d t) @ tail)"
    using packet_ref_seek_target[OF k(2)] by blast
  show ?thesis
    using expands.cite[OF tail assms(2), of gap] k(1)
    by (intro exI[of _ "Cite k gap # ps"]) simp
qed

lemma title_events_bound:
  "length (title_events t) \<le> 2 + title_cost t"
  by (cases t) (auto simp: title_events_def title_cost_def)

definition bounded_events where
  "bounded_events rs es n \<longleftrightarrow> (\<exists>ps. expands rs ps es \<and>
    length (pack ps :: unit symbol list) \<le> n)"

lemma bounded_direct: "bounded_events rs es (length es)"
  unfolding bounded_events_def
  by (intro exI[of _ "map Direct es"]) (simp add: direct_packing)

lemma bounded_append:
  "bounded_events rs es n \<Longrightarrow> bounded_events rs fs m \<Longrightarrow>
   bounded_events rs (es @ fs) (n + m)"
  unfolding bounded_events_def using packing_append by fastforce

lemma bounded_mono:
  "bounded_events rs es n \<Longrightarrow> n \<le> m \<Longrightarrow> bounded_events rs es m"
  unfolding bounded_events_def by (meson le_trans)

lemma bounded_cite:
  assumes "keyed rs (Target d t)" "bounded_events rs es n"
  shows "bounded_events rs (map UrlChar d @ gap @ title_events t @ es)
    (2999 + length gap + n)"
  using assms cite_packing unfolding bounded_events_def by fastforce

lemma bounded_wrap:
  assumes "bounded_events rs es n"
  shows "bounded_events rs (pre @ es @ post) (length pre + n + length post)"
proof -
  have a: "bounded_events rs (pre @ es) (length pre + n)"
    by (rule bounded_append[OF bounded_direct assms])
  have "bounded_events rs ((pre @ es) @ post) ((length pre + n) + length post)"
    by (rule bounded_append[OF a bounded_direct])
  then show ?thesis by (simp add: append.assoc)
qed

lemma simple_node_packing:
  "bounded_events rs (inline_events False (Text s)) (3010 * iw rs (Text s))"
  "bounded_events rs (inline_events False SoftBreak) (3010 * iw rs SoftBreak)"
  "bounded_events rs (inline_events False HardBreak) (3010 * iw rs HardBreak)"
  "bounded_events rs (inline_events False (CodeSpan s)) (3010 * iw rs (CodeSpan s))"
  "bounded_events rs (inline_events False (RawInline s)) (3010 * iw rs (RawInline s))"
  by (rule bounded_mono[OF bounded_direct]; simp)+

lemma link_node_packing:
  assumes child: "bounded_events rs (inline_stream False xs) (3010 * iw_list rs xs)"
  shows "bounded_events rs (inline_events False (Link t xs)) (3010 * iw rs (Link t xs))"
proof (cases t)
  case (Target d z)
  show ?thesis
  proof (cases "keyed rs t")
    case True
    have rest: "bounded_events rs ([Mark TagEnd] @ inline_stream False xs @ [Mark AnchorClose])
      (1 + 3010 * iw_list rs xs + 1)"
      using bounded_wrap[OF child, of "[Mark TagEnd]" "[Mark AnchorClose]"] by simp
    have cit: "bounded_events rs (map UrlChar d @ [Mark AttrClose] @ title_events z @
        ([Mark TagEnd] @ inline_stream False xs @ [Mark AnchorClose]))
        (2999 + 1 + (1 + 3010 * iw_list rs xs + 1))"
      using bounded_cite[OF _ rest, of d z "[Mark AttrClose]"] True Target by simp
    have b: "bounded_events rs (inline_events False (Link t xs)) (3003 + 3010 * iw_list rs xs)"
      using bounded_wrap[OF cit, of "[Mark LinkOpen]" "[]"] Target by simp
    show ?thesis
      apply (rule bounded_mono[OF b])
      using True Target by (simp add: target_cost_def)
  next
    case False
    note b = bounded_wrap[OF child, of "[Mark LinkOpen] @ map UrlChar d @ [Mark AttrClose] @ title_events z @ [Mark TagEnd]" "[Mark AnchorClose]"]
    have b2: "bounded_events rs (inline_events False (Link t xs))
      (length ([Mark LinkOpen] @ map UrlChar d @ [Mark AttrClose] @ title_events z @ [Mark TagEnd]) + 3010 * iw_list rs xs + length [Mark AnchorClose])"
      using b Target by simp
    show ?thesis
      apply (rule bounded_mono[OF b2])
      using title_events_bound[of z] False Target
      by (simp add: target_cost_def local_cost_def; arith)
  qed
qed

lemma image_node_packing:
  "bounded_events rs (inline_events False (Image t xs)) (3010 * iw rs (Image t xs))"
proof (cases t)
  case (Target d z)
  show ?thesis
  proof (cases "keyed rs t")
    case True
    have cit: "bounded_events rs (map UrlChar d @
        ([Mark AltOpen] @ inline_stream True xs @ [Mark AttrClose]) @ title_events z @ [])
        (2999 + length ([Mark AltOpen] @ inline_stream True xs @ [Mark AttrClose]) + 0)"
      apply (rule bounded_cite)
       using True Target apply simp
      using bounded_direct[of rs "[]"] by simp
    have b: "bounded_events rs (inline_events False (Image t xs))
       (3003 + length (inline_stream True xs))"
      using bounded_wrap[OF cit, of "[Mark ImageOpen]" "[Mark ImageClose]"] Target
      by (simp add: add.assoc add.commute add.left_commute)
    show ?thesis
      apply (rule bounded_mono[OF b])
      using plain_stream_bound[of xs rs] True Target
      by (simp add: target_cost_def; arith)
  next
    case False
    have b: "bounded_events rs (inline_events False (Image t xs))
      (length (inline_events False (Image t xs)))" by (rule bounded_direct)
    show ?thesis
      apply (rule bounded_mono[OF b])
      using title_events_bound[of z] plain_stream_bound[of xs rs] False Target
      by (simp add: target_cost_def local_cost_def; arith)
  qed
qed

lemma inline_node_packing:
  "bounded_events rs (inline_events False x) (3010 * iw rs x)"
proof (induction x rule: inline.induct)
  case (Emphasis xs)
  have child: "bounded_events rs (inline_stream False xs) (3010 * iw_list rs xs)"
    unfolding bounded_events_def by (rule packing_list_aux) (use Emphasis.IH in \<open>simp add: bounded_events_def\<close>)
  have b: "bounded_events rs (inline_events False (Emphasis xs)) (1 + 3010 * iw_list rs xs + 1)"
    using bounded_wrap[OF child, of "[Mark EmOpen]" "[Mark EmClose]"] by simp
  show ?case by (rule bounded_mono[OF b]) simp
next
  case (Strong xs)
  have child: "bounded_events rs (inline_stream False xs) (3010 * iw_list rs xs)"
    unfolding bounded_events_def by (rule packing_list_aux) (use Strong.IH in \<open>simp add: bounded_events_def\<close>)
  have b: "bounded_events rs (inline_events False (Strong xs)) (1 + 3010 * iw_list rs xs + 1)"
    using bounded_wrap[OF child, of "[Mark StrongOpen]" "[Mark StrongClose]"] by simp
  show ?case by (rule bounded_mono[OF b]) simp
next
  case (Link t xs)
  have child: "bounded_events rs (inline_stream False xs) (3010 * iw_list rs xs)"
    unfolding bounded_events_def by (rule packing_list_aux) (use Link.IH in \<open>simp add: bounded_events_def\<close>)
  show ?case by (rule link_node_packing[OF child])
next
  case (Image t xs)
  show ?case by (rule image_node_packing)
qed (rule simple_node_packing)+

theorem inline_packing:
  "\<exists>ps. expands rs ps (inline_stream False xs) \<and>
     length (pack ps :: unit symbol list) \<le> 3010 * iw_list rs xs"
  by (rule packing_list_aux) (use inline_node_packing in \<open>simp add: bounded_events_def\<close>)

end
