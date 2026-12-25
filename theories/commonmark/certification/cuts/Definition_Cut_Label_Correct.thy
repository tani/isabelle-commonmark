theory Definition_Cut_Label_Correct
  imports CommonMark_Grammar.Definition_Cut_Label CommonMark_Lookahead.Link_Label_Correct Whitespace_Correct
begin

definition cut_head_spec :: "source \<Rightarrow> source option" where
  "cut_head_spec xs = (case rd_label_scan xs of Some (l,c#r) \<Rightarrow>
    if point c=58 then Some (rd_gap_a r) else None | _ \<Rightarrow> None)"

lemma cut_label_extent:
  assumes "rd_label_scan xs = Some (l,r)"
  shows "xs = (take (length xs - length r) xs) @ r"
proof -
  obtain c cs where xs: "xs = c # cs" and raw: "rd_label [] cs = Some (l,r)"
    using assms by (auto simp: rd_label_scan_def
      split: list.splits if_splits option.splits prod.splits)
  have scan: "label_body cs = Some (l,r)"
    using raw rd_label_body[of "[]" cs] by (cases "label_body cs") auto
  have "cs = l @ scalar_of 93 # r" by (rule label_body_extent[OF scan])
  then show ?thesis using xs by simp
qed

lemma cut_label_bound:
  assumes "label_decision xs = Some (key,k)"
  shows "k \<le> length xs"
  using assms by (auto simp: label_decision_def split: list.splits option.splits prod.splits if_splits)


lemma cut_gap_derives:
  assumes "length xs + length ys \<le> n"
  shows "derives n (shift_gap CutSrc CutSaved id) (cut_at xs ys False) []
    (cut_at (rd_gap_a xs) (rev (ws_gap_pre xs) @ ys) False)"
  using shift_gap_rd[where i=CutSrc and j=CutSaved and dec=id and enc=id
    and s="cut_at xs ys False" and xs=xs and n=n] assms
  by (simp add: cut_at_def fun_upd_twist)

lemma cut_head_success_derives:
  assumes cap: "length xs + length ys \<le> n" and pos: "0 < n"
      and decomp: "xs = p @ c # r" and k: "length p = k"
      and decision: "label_decision (take 1001 xs) = Some (key,k)"
      and bounded: "k \<le> 1001" and colon: "point c = 58"
  shows "cuts n cut_head xs ys (Some (rd_gap_a r))"
proof -
  have len: "length p + length (c # r) + length ys \<le> n" using cap decomp by simp
  have move: "derives n (cut_move (Suc k)) (cut_at xs ys False) []
    (cut_at r (rev (p @ [c]) @ ys) False)"
    using cut_move_derives[of "p @ [c]" r ys n] cap decomp k by simp
  have gapcap: "length r + length (rev (p @ [c]) @ ys) \<le> n"
    using cap decomp by simp
  have gap: "derives n (shift_gap CutSrc CutSaved id)
    (cut_at r (rev (p @ [c]) @ ys) False) []
    (cut_at (rd_gap_a r) (rev (ws_gap_pre r) @ rev (p @ [c]) @ ys) False)"
    using cut_gap_derives[OF gapcap] by simp
  have out: "derives n (cut_move (Suc k) ;; shift_gap CutSrc CutSaved id ;; Store CutFlag (scalar_of 1))
    (cut_at xs ys False) []
    (cut_at (rd_gap_a r) (rev ((p @ [c]) @ ws_gap_pre r) @ ys) True)"
    using derives_seq0[OF move derives_seq0[OF gap cut_flag_put[OF pos]]] by simp
  have window_dec: "label_decision (take 1001 (take 1002 xs)) = Some (key,k)"
    using decision by simp
  have select: "k < length (take 1002 xs) \<and> point (take 1002 xs ! k) = 58"
    using bounded decomp k colon by (simp add: nth_append)
  have total: "derives n cut_head (cut_at xs ys False) []
    (cut_at (rd_gap_a r) (rev ((p @ [c]) @ ws_gap_pre r) @ ys) True)"
    unfolding cut_head_def by (rule window_derives) (use cap out window_dec select decomp k colon in \<open>simp_all add: nth_append\<close>)
  have split: "xs = ((p @ [c]) @ ws_gap_pre r) @ rd_gap_a r"
    using decomp rd_gap_a_split[of r] by simp
  show ?thesis by (rule cuts_some[OF split total])
qed

lemma cut_head_failure_derives:
  assumes cap: "length xs + length ys \<le> n"
    and fail: "(case label_decision (take 1001 xs) of None \<Rightarrow> True
      | Some (key,k) \<Rightarrow> \<not> (k < length (take 1002 xs) \<and> point (take 1002 xs ! k) = 58))"
  shows "cuts n cut_head xs ys None"
proof -
  have run: "derives n cut_head (cut_at xs ys False) [] (cut_at xs ys False)"
    unfolding cut_head_def
    by (rule window_derives) (use cap fail in \<open>auto simp: derives.skip split: option.splits prod.splits\<close>)
  show ?thesis by (rule cuts_none[where u="[]" and r=xs]) (use run in simp_all)
qed

theorem cut_head_derives:
  assumes pos: "0 < n" and cap: "length xs + length ys \<le> n"
  shows "cuts n cut_head xs ys (cut_head_spec xs)"
proof (cases "rd_label_scan xs")
  case None
  then have "label_decision (take 1001 xs) = None"
    using label_decision_window[of xs] by simp
  then show ?thesis using cut_head_failure_derives[OF cap] None
    by (simp add: cut_head_spec_def)
next
  case (Some v)
  obtain l tail where v: "v = (l,tail)" by (cases v)
  have scan: "rd_label_scan xs = Some (l,tail)" using Some v by simp
  define k where "k = length xs - length tail"
  define p where "p = take k xs"
  have dec: "label_decision (take 1001 xs) = Some (label_key l,k)"
    using label_decision_window[of xs] scan by (simp add: k_def)
  have bound: "k \<le> 1001" using cut_label_bound[OF dec] by simp
  have extent: "xs = p @ tail" using cut_label_extent[OF scan] by (simp add: p_def k_def)
  have plen: "length p = k" using rd_label_scan_lt[OF scan] by (simp add: p_def k_def)
  show ?thesis
  proof (cases tail)
    case Nil
    have fail: "\<not> k < length (take 1002 xs)" using extent plen Nil by simp
    have no: "cuts n cut_head xs ys None"
      by (rule cut_head_failure_derives[OF cap]) (simp only: dec option.case prod.case; use fail in blast)
    show ?thesis using no scan Nil by (simp add: cut_head_spec_def)
  next
    case (Cons c r)
    show ?thesis
    proof (cases "point c = 58")
      case True
      have result: "cuts n cut_head xs ys (Some (rd_gap_a r))"
        by (rule cut_head_success_derives[OF cap pos _ plen dec bound True]) (use extent Cons in simp)
      show ?thesis using result scan Cons True by (simp add: cut_head_spec_def)
    next
      case False
      have fail: "point (take 1002 xs ! k) \<noteq> 58"
        using extent Cons plen bound False by (simp add: nth_append)
      have no: "cuts n cut_head xs ys None"
        by (rule cut_head_failure_derives[OF cap]) (simp only: dec option.case prod.case; use fail in blast)
      show ?thesis using no scan Cons False by (simp add: cut_head_spec_def)
    qed
  qed
qed

end
