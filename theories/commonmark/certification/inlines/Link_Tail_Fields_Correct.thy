theory Link_Tail_Fields_Correct
  imports CommonMark_Grammar.Link_Tail_Fields CommonMark_Lookahead.Entity_Correct CommonMark_Lookahead.Reference_Scan_Bounds Tail_Cost CommonMark_Frames.Link_Tail_Correct
begin


lemma ft_decode_field:
  assumes dis: "i \<noteq> j" and src: "s i = map Inl (rev xs)" and work: "s j = []"
    and raw: "length xs \<le> n" and decoded: "length (decode_markup xs) \<le> n"
  shows "derives n (drain i j ;; translate j i ft_scalar Inl) s []
    (s(i := map Inl (rev (decode_markup xs)), j := []))"
proof -
  let ?u = "s(i := [], j := map Inl xs)"
  have a: "derives n (drain i j) s [] ?u"
    using drain_derives[OF dis, of s n] src work raw by (simp add: rev_map)
  have b: "derives n (translate j i ft_scalar Inl) ?u []
    (?u(j := [], i := map Inl (rev (decode_markup xs))))"
    using translate_derives[where i=j and j=i and raw=Inl and dec=ft_scalar and enc=Inl and s="?u" and xs=xs and n=n] dis raw decoded
    by (simp add: rev_map)
  have eq: "?u(j := [], i := map Inl (rev (decode_markup xs))) =
    s(i := map Inl (rev (decode_markup xs)), j := [])"
    using dis by (auto simp: fun_eq_iff)
  show ?thesis using derives_seq0[OF a b] by (simp only: eq)
qed
lemma ft_cite_fields_derives:
  assumes "length key \<le> n"
  shows "derives n ft_cite_fields (ft_at (tl_init r) ar [] (map KeyChar key) [] [KeyEnd]) []
    (ft_fields r ar [] [] key)"
proof -
  let ?s = "ft_at (tl_init r) ar [] (map KeyChar key) [] [KeyEnd]"
  let ?u = "ft_at (tl_at r [] [] [] [] [] [] [] [] (rev key)) ar [] [] [] [KeyEnd]"
  let ?v = "ft_at (tl_at r [] [] key [] [] [] [] [] []) ar [] [] [] [KeyEnd]"
  have mapped: "concat (map ft_key_scalar (map Inr (map KeyChar key))) = map Inl key"
    by (induction key) simp_all
  have mapped2: "concat (map (ft_key_scalar \<circ> (Inr \<circ> KeyChar)) key) = map Inl key"
    by (induction key) simp_all
  have eq1: "?s(FtKey := [], FtTL TlWork := rev (map Inl key)) = ?u"
    by (rule ext; rename_tac x; case_tac x; simp add: ft_at_def tl_at_def rev_map split: tl_lane.splits)
  have eq2: "?u(FtTL TlWork := [], FtTL TlKey := map Inl key) = ?v"
    by (rule ext; rename_tac x; case_tac x; simp add: ft_at_def tl_at_def split: tl_lane.splits)
  have eq3: "?v(FtHit := []) = ft_fields r ar [] [] key"
    by (rule ext; rename_tac x; case_tac x; simp add: ft_at_def tl_at_def split: tl_lane.splits)
  have a: "derives n (route FtKey (FtTL TlWork) ft_key_scalar) ?s [] ?u"
    using route_derives[of FtKey "FtTL TlWork" ?s ft_key_scalar n] assms
    by (simp add: mapped2 eq1)
  have b: "derives n (drain (FtTL TlWork) (FtTL TlKey)) ?u [] ?v"
    using drain_derives[of "FtTL TlWork" "FtTL TlKey" ?u n] assms
    by (simp add: eq2 rev_map)
  have c: "derives n (clear_stack FtHit) ?v [] (ft_fields r ar [] [] key)"
    using clear_stack_derives[of n FtHit ?v] by (simp only: eq3)
  show ?thesis unfolding ft_cite_fields_def by (rule derives_seq0[OF a derives_seq0[OF b c]])
qed

lemma ft_direct_fields_derives:
  assumes cap: "32 * length after \<le> n" and scan: "rd_inline_tail after = Some (d,t,r)"
  shows "derives n ft_direct_fields
    (ft_at (tl_at r (rev d) (tl_tt t) [] [scalar_of 1] [] [] [] [] []) ar [] [] [] []) []
    (ft_fields r ar (rev (decode_markup d)) (rev (title_text (map_option decode_markup t))) [])"
proof -
  let ?w = "title_text t"
  have len: "length after \<le> n" using cap by linarith
  have space: "length d + title_cost t + length r \<le> length after"
    by (rule rd_inline_space[OF scan])
  have rawd: "length d \<le> n" and rawt: "length ?w \<le> n"
    using space len title_text_cost[of t] by linarith+
  have cost: "length (decode_markup d) + length (title_text (map_option decode_markup t)) \<le>
      4 * (length after - length r)" by (rule rd_inline_cost[OF scan])
  have text_eq: "decode_markup ?w = title_text (map_option decode_markup t)"
    by (cases t) (simp_all add: title_text_def decode_markup_def)
  have cost2: "length (decode_markup d) + length (decode_markup ?w) \<le>
      4 * (length after - length r)" using cost by (simp only: text_eq)
  have decd: "length (decode_markup d) \<le> n" and dect: "length (decode_markup ?w) \<le> n"
    using cost2 cap by linarith+
  let ?s = "ft_at (tl_at r (rev d) (tl_tt t) [] [scalar_of 1] [] [] [] [] []) ar [] [] [] []"
  let ?u = "ft_at (tl_at r (rev (decode_markup d)) (tl_tt t) [] [scalar_of 1] [] [] [] [] []) ar [] [] [] []"
  let ?v = "ft_at (tl_at r (rev (decode_markup d)) (rev (decode_markup ?w)) [] [scalar_of 1] [] [] [] [] []) ar [] [] [] []"
  have tt: "tl_tt t = rev ?w" by (cases t) (simp_all add: tl_tt_def title_text_def)
  have eq1: "?s(FtTL TlDest := map Inl (rev (decode_markup d)), FtTL TlWork := []) = ?u"
    by (rule ext; rename_tac x; case_tac x; simp add: ft_at_def tl_at_def split: tl_lane.splits)
  have eq2: "?u(FtTL TlTitle := map Inl (rev (decode_markup ?w)), FtTL TlWork := []) = ?v"
    by (rule ext; rename_tac x; case_tac x; simp add: ft_at_def tl_at_def split: tl_lane.splits)
  have eq3: "?v(FtTL TlFlag := []) = ft_fields r ar (rev (decode_markup d)) (rev (decode_markup ?w)) []"
    by (rule ext; rename_tac x; case_tac x; simp add: ft_at_def tl_at_def split: tl_lane.splits)
  have a: "derives n (drain (FtTL TlDest) (FtTL TlWork) ;;
      translate (FtTL TlWork) (FtTL TlDest) ft_scalar Inl) ?s [] ?u"
    using ft_decode_field[where i="FtTL TlDest" and j="FtTL TlWork" and s="?s" and xs=d and n=n] rawd decd
    by (simp only: ft_lane.inject tl_lane.distinct not_False_eq_True ft_at_tl tl_at_lanes list.map eq1 rawd decd)
  have b: "derives n (drain (FtTL TlTitle) (FtTL TlWork) ;;
      translate (FtTL TlWork) (FtTL TlTitle) ft_scalar Inl) ?u [] ?v"
    using ft_decode_field[where i="FtTL TlTitle" and j="FtTL TlWork" and s="?u" and xs="?w" and n=n] rawt dect
    by (simp only: ft_lane.inject tl_lane.distinct ft_at_tl tl_at_lanes list.map tt eq2[unfolded tt] rawt dect simp_thms)
  have c: "derives n (clear_stack (FtTL TlFlag)) ?v []
      (ft_fields r ar (rev (decode_markup d)) (rev (decode_markup ?w)) [])"
    using clear_stack_derives[of n "FtTL TlFlag" ?v] by (simp only: eq3)
  show ?thesis using derives_seq0[OF a derives_seq0[OF b c]]
    by (simp only: ft_direct_fields_def text_eq)
qed

end
