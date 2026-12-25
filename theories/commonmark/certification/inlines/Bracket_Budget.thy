theory Bracket_Budget
  imports CommonMark_Lexical.Inline_Weight Inline_Moves
begin

section \<open>Pending bracket groups and literal fallback\<close>

text \<open>Charge an unmatched opening delimiter by its literal width and
  retain only the pieces preceding it. Suffix pointers in the annotation
  are not charged as if the suffix were copied at each opening.\<close>

fun pending_weight :: "references \<Rightarrow> cvi_bracket list \<Rightarrow> nat" where
  "pending_weight rs [] = 0"
| "pending_weight rs (Bracket img act src par # st) =
     (if img then 2 else 1) + pw_list rs par + pending_weight rs st"

lemma pending_deact [simp]: "pending_weight rs (map cvi_deact st) = pending_weight rs st"
proof (induction st)
  case Nil then show ?case by simp
next
  case (Cons b st) then show ?case by (cases b) (simp add: cvi_deact_def)
qed

lemma opener_weight [simp]: "pw_list rs (cvi_opener img) = (if img then 2 else 1)"
  by (cases img) (simp_all add: cvi_opener_def cvi_text_def)

lemma unwind_weight:
  "pw_list rs (cvi_unwind acc st) = pw_list rs acc + pending_weight rs st"
proof (induction st)
  case Nil then show ?case by (simp add: cvi_unwind_def)
next
  case (Cons b st) then show ?case by (cases b) (simp add: cvi_unwind_def add.assoc)
qed

lemma cvi_cons_weight [simp]: "iw_list rs (cvi_cons x ys) = iw rs x + iw_list rs ys"
  by (cases x) (auto simp: cvi_cons_def add.assoc split: list.splits inline.splits)

lemma cvi_merge_weights:
  "iw rs (cvi_merge x) = iw rs x \<and> iw_list rs (cvi_merges xs) = iw_list rs xs"
  by (rule cvi_merge_cvi_merges.induct) simp_all

lemma cvi_merges_weight: "iw_list rs (cvi_merges xs) = iw_list rs xs"
  by (rule conjunct2[OF cvi_merge_weights])
definition bracket_load :: "references \<Rightarrow> source \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow> nat" where
  "bracket_load rs s acc st = 16 * length s + pw_list rs acc + pending_weight rs st"

lemma close_potential:
  assumes resolve: "\<And>ps. iw_list rs (resolve_runs ps) \<le> pw_list rs ps"
    and tail: "\<And>raw t r. read_tail rs raw after = Some (t,r) \<Longrightarrow>
        target_cost rs t + 16 * length r \<le> 16 * length after"
    and close: "cvi_close rs after b acc st = (q', s', acc', st')"
  shows "bracket_load rs s' acc' st' \<le> bracket_load rs (c # after) acc (b # st)"
proof (cases b)
  case (Bracket img act src par)
  have R: "iw_list rs (resolve_runs (rev acc)) \<le> pw_list rs acc" using resolve[of "rev acc"] by simp
  from close R show ?thesis unfolding Bracket cvi_close_def
    by (auto simp: bracket_load_def Let_def cvi_text_def split: if_splits option.splits prod.splits
          dest: tail; linarith)
qed

lemma step_potential:
  assumes lex: "\<And>ps q' r. cvi_lex q (c # cs) = (ps,q',r) \<Longrightarrow>
         pw_list rs ps + 16 * length r \<le> 16 * length (c # cs)"
    and close: "\<And>b st q' r ps st'. cvi_close rs cs b acc st = (q',r,ps,st') \<Longrightarrow>
         bracket_load rs r ps st' \<le> bracket_load rs (c # cs) acc (b # st)"
    and step: "cvi_move rs q (c # cs) acc st (q',r,ps,st')"
  shows "bracket_load rs r ps st' \<le> bracket_load rs (c # cs) acc st"
proof -
  have step': "(if c = cvi_lbr then (Some cvi_lbr, cs, [], Bracket False True cs acc # st)
     else if c = cvi_bang \<and> cvi_head cs = Some cvi_lbr then
       (Some cvi_lbr, tl cs, [], Bracket True True (tl cs) acc # st)
     else if c = cvi_rbr \<and> st \<noteq> [] then cvi_close rs cs (hd st) acc (tl st)
     else (case cvi_lex q (c # cs) of (ps, q', s1) \<Rightarrow> (q', s1, rev ps @ acc, st))) = (q',r,ps,st')"
    using step unfolding cvi_move_Cons by (rule sym)
  show ?thesis
proof (cases "c = cvi_rbr \<and> st \<noteq> []")
  case True
  then obtain b bs where stack: "st = b # bs" by (cases st) auto
  have call: "cvi_close rs cs b acc bs = (q',r,ps,st')"
    using step' True by (simp add: stack)
  show ?thesis unfolding stack by (rule close[OF call])
next
  case False
  have bang: "cvi_head cs = Some cvi_lbr \<Longrightarrow> length cs = Suc (length (tl cs))"
    by (cases cs) (auto simp: cvi_head_def)
  from step' False show ?thesis
    by (auto simp: bracket_load_def split: if_splits prod.splits dest: lex bang; linarith)
qed
qed

lemma scan_potential:
  assumes contract: "\<And>q c cs acc st q' r ps st'. cvi_move rs q (c # cs) acc st (q',r,ps,st') \<Longrightarrow>
      bracket_load rs r ps st' \<le> bracket_load rs (c # cs) acc st"
    and run: "cvi_runs rs q s acc st out"
  shows "pw_list rs out \<le> bracket_load rs s acc st"
  using run
proof (induction rule: cvi_runs.induct)
  case stop show ?case by (simp add: unwind_weight bracket_load_def)
next
  case step
  show ?case using step.IH contract[OF step.hyps(1)] by (rule order_trans)
qed

end
