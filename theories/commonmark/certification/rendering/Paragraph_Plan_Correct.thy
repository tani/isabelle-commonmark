theory Paragraph_Plan_Correct
  imports CommonMark_Grammar.Paragraph_Plan CommonMark_Blocks.Block_Packing CommonMark_Frames.Outline
begin

section \<open>The forward plan has a linear bound and preserves every inline field\<close>

inductive planned :: "(source \<Rightarrow> event list) \<Rightarrow> plank list \<Rightarrow> event list \<Rightarrow> bool" for f where
  nil: "planned f [] []"
| event: "planned f ps es \<Longrightarrow> planned f (PEvent e # ps) (e # es)"
| field: "planned f ps es \<Longrightarrow> planned f (feed xs @ ps) (f xs @ es)"

lemma planned_append:
  "planned f ps es \<Longrightarrow> planned f qs ds \<Longrightarrow> planned f (ps @ qs) (es @ ds)"
  proof (induction rule: planned.induct)
  case (field ps es xs)
  then show ?case using planned.field[OF field.IH[OF field.prems], where xs=xs] by simp
qed (auto intro: planned.event)

lemma planned_fixed: "planned f (fixed es) es"
  by (induction es; simp add: planned.nil planned.event)

lemma planned_prefix:
  "planned f ps es \<Longrightarrow> planned f (fixed xs @ ps) (xs @ es)"
  by (rule planned_append[OF planned_fixed])

lemma planned_inline:
  "planned f (fixed l @ feed xs @ fixed r) (l @ f xs @ r)"
  by (rule planned_prefix, rule planned.field, rule planned_fixed)

lemma disclose_size: "length (disclose x t) \<le> 20"
proof -
  have sc: "point c \<le> 1114111" for c using point_valid[of c] by (simp add: scalar_valid_def)
  have head: "length (event_digits (point c)) \<le> 7" for c by (rule digit_space) (use sc[of c] in simp_all)
  have digits: "length (event_digits (dec_num p)) \<le> 11" for p
  proof -
    have "dec_num p \<le> 1114111 * 32768 + 1114111"
      by (simp only: dec_num_def; intro add_mono mult_right_mono sc le0)
    then show ?thesis by (intro digit_space) simp_all
  qed
  have list: "length (list_open_events (map_option dec_num st)) \<le> 15" for st
  proof (cases st)
    case None then show ?thesis by (simp add: list_open_events_def)
  next
    case (Some p) then show ?thesis using digits[of p] by (simp add: list_open_events_def)
  qed
  show ?thesis
  proof (cases x)
    case (BListStart st) then show ?thesis using list[of st] by simp
  next
    case (BHeadStart h) then show ?thesis using head[of h] by simp
  next
    case (BHeadEnd h) then show ?thesis using head[of h] by simp
  qed (simp_all split: if_splits)
qed

lemma plan_size: "length (fst (resolve_beams xs s)) \<le> 20 * length xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain ps u where r: "resolve_beams xs s = (ps,u)" by (cases "resolve_beams xs s")
  then show ?case using Cons.IH disclose_size[of x "current_tight u"] by simp
qed

definition scripted :: "(source \<Rightarrow> event list) \<Rightarrow> bool list \<Rightarrow> beam list \<Rightarrow> event list \<Rightarrow> bool" where
  "scripted f s xs es \<longleftrightarrow> (\<exists>ps. resolve_beams xs s = (ps,s) \<and> planned f ps es)"

lemma scripted_plus:
  assumes "scripted f s xs es" "scripted f s ys ds"
  shows "scripted f s (xs @ ys) (es @ ds)"
  using assms unfolding scripted_def by (auto simp: resolve_append intro: planned_append)

lemma scripted_print: "scripted f s (map BPrint es) es"
  by (simp add: scripted_def resolve_fixed planned_fixed)

lemma scripted_para: "scripted f s (beams (Paragraph xs)) (block_events f (current_tight s) (Paragraph xs))"
  using planned_inline[of f "[FreshLine,Mark POpen]" xs "[Mark PClose,linefeed]"]
    planned_inline[of f "[]" xs "[]"]
  by (cases "current_tight s"; simp add: scripted_def resolve_append resolve_source)

lemma scripted_head:
  assumes "n \<le> 6"
  shows "scripted f s (beams (Heading n xs)) (block_events f t (Heading n xs))"
proof -
  have e: "point (scalar_of n) = n" using assms by (simp add: point_scalar_of scalar_valid_def)
  show ?thesis using planned_inline[of f "[FreshLine, Mark HeadingOpen] @ map Verbatim (event_digits n) @ [Mark TagEnd]"
      xs "[Mark HeadingClose] @ map Verbatim (event_digits n) @ [Mark TagEnd,linefeed]"]
    by (simp add: scripted_def resolve_append resolve_source e)
qed

lemma scripted_quote:
  assumes "scripted f (False#s) xs es"
  shows "scripted f s (BQuoteStart # xs @ [BQuoteEnd])
      ([FreshLine,Mark QuoteOpen,linefeed] @ es @ [FreshLine,Mark QuoteClose,linefeed])"
proof -
  obtain ps where r: "resolve_beams xs (False#s) = (ps,False#s)" and p: "planned f ps es"
    using assms by (auto simp: scripted_def)
  show ?thesis using planned_prefix[OF planned_append[OF p planned_fixed[where es="[FreshLine,Mark QuoteClose,linefeed]"]],
      where xs="[FreshLine,Mark QuoteOpen,linefeed]"]
    by (simp add: scripted_def resolve_append r)
qed

lemma scripted_list:
  assumes "ordered_start st" "scripted f (tight#s) xs es"
  shows "scripted f s (b_list_start st # xs @ [BListEnd (st \<noteq> None) tight])
      ([FreshLine] @ list_open_events st @ es @ [FreshLine] @ list_close_events st)"
proof -
  have eq: "map_option dec_num (map_option enc_num st) = st"
    using assms(1) by (cases st; simp add: ordered_start_def dec_enc_num)
  have end_eq: "list_close_events st = [Mark (if st \<noteq> None then OlClose else UlClose),linefeed]"
    by (cases st; simp add: list_close_events_def)
  obtain ps where r: "resolve_beams xs (tight#s) = (ps,tight#s)" and p: "planned f ps es"
    using assms by (auto simp: scripted_def)
  show ?thesis using planned_prefix[OF planned_append[OF p planned_fixed[where es="FreshLine # list_close_events st"]],
      where xs="FreshLine # list_open_events st"]
    by (simp add: scripted_def resolve_append r eq end_eq split del: if_split)
qed
lemma scripted_item:
  "scripted f s xs es \<Longrightarrow> scripted f s ys ds \<Longrightarrow>
   scripted f s (BItemStart # xs @ BItemEnd # ys) (Mark ItemOpen # es @ Mark ItemClose # linefeed # ds)"
  unfolding scripted_def
  by (auto simp: resolve_append; rule planned.event; rule planned_append; auto intro: planned.event)

lemma plan_blocks:
  "(\<forall>s. cvr_ok_block b \<longrightarrow> ordered_ok b \<longrightarrow> scripted f s (beams b) (block_events f (current_tight s) b)) \<and>
   (\<forall>s. cvr_ok_blocks bs \<longrightarrow> list_all ordered_ok bs \<longrightarrow> scripted f s (outline_beams bs) (block_stream f (current_tight s) bs)) \<and>
   (\<forall>s. cvr_ok_items its \<longrightarrow> list_all (list_all ordered_ok) its \<longrightarrow> scripted f s (row_beams its) (item_stream f (current_tight s) its))"
proof (rule block_events_block_stream_item_stream.induct, goal_cases)
  case (1 xs) show ?case by (intro allI impI scripted_para)
next
  case (2 n xs) show ?case by (intro allI impI scripted_head) simp
next
  case 3 show ?case by (intro allI impI; simp only: beams.simps block_events.simps; rule scripted_print)
next
  case 4 show ?case by (intro allI impI; simp only: beams.simps block_events.simps; rule scripted_print)
next
  case 5 show ?case by (intro allI impI; simp only: beams.simps block_events.simps; rule scripted_print)
next
  case (6 bs)
  show ?case by (intro allI impI, unfold beams.simps block_events.simps,
    rule scripted_quote, use 6[rule_format, of "False # _"] in simp)
next
  case (7 st t its)
  show ?case by (intro allI impI, unfold beams.simps block_events.simps,
    rule scripted_list; use 7[rule_format, of "t # _"] in simp)
next
  case 8 show ?case by (simp add: scripted_def planned.nil)
next
  case 9 show ?case by (intro allI impI, unfold outline_beams.simps block_stream.simps,
    rule scripted_plus; use 9 in simp)
next
  case 10 show ?case by (simp add: scripted_def planned.nil)
next
  case 11 show ?case by (intro allI impI, simp only: row_beams.simps item_stream.simps append_Cons append_Nil,
    rule scripted_item; use 11 in simp)
qed

theorem plan_doc:
  assumes "cvr_ok_blocks bs" "list_all ordered_ok bs"
  obtains ps where "resolve_beams (outline_beams bs) [] = (ps,[])"
    "planned f ps (block_stream f False bs)" "length ps \<le> 140 * outline_weight bs"
proof -
  have sem: "scripted f [] (outline_beams bs) (block_stream f False bs)"
    using plan_blocks[where bs=bs and f=f, THEN conjunct2, THEN conjunct1, rule_format, of "[]", OF assms] by simp
  obtain ps where r: "resolve_beams (outline_beams bs) [] = (ps,[])" and ok: "planned f ps (block_stream f False bs)"
    using sem unfolding scripted_def by blast
  have n: "length ps \<le> 20 * length (outline_beams bs)" using plan_size[of "outline_beams bs" "[]"] r by simp
  have m: "length (outline_beams bs) \<le> 7 * outline_weight bs" by (rule beam_budget[THEN conjunct2, THEN conjunct1])
  show thesis by (rule that[OF r ok]) (use n m in arith)
qed

context plan_codec
begin

theorem plan_doc_derives:
  assumes dis: "distinct [i,j,k]" and valid: "cvr_ok_blocks bs" "list_all ordered_ok bs"
    and input: "s i = map put_beam (rev (outline_beams bs))" and blank: "s j = []" "s k = []"
    and room: "140 * outline_weight bs \<le> n"
  obtains ps where "planned f ps (block_stream f False bs)" "length ps \<le> 140 * outline_weight bs"
    "derives n (make_plan i j k) s [] (s(i := [], k := map put_plan ps))"
proof -
  obtain ps where r: "resolve_beams (outline_beams bs) [] = (ps,[])" and p: "planned f ps (block_stream f False bs)"
    and size: "length ps \<le> 140 * outline_weight bs" by (rule plan_doc[OF valid])
  have m: "length (outline_beams bs) \<le> 7 * outline_weight bs" by (rule beam_budget[THEN conjunct2, THEN conjunct1])
  have a: "length ([]::bool list) + length (outline_beams bs) \<le> n" using m room by (simp; arith)
  have eq: "s(i := [], k := map put_plan ps, j := []) = s(i := [], k := map put_plan ps)"
    using blank dis by (auto simp: fun_eq_iff)
  show thesis
    apply (rule that[OF p size])
    using make_plan_derives[where s=s and i=i and j=j and k=k, OF dis _ _ a _ r] input blank room size
    by (simp add: rev_map eq)
qed

end

end
