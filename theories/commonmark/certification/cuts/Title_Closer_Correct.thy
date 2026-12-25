theory Title_Closer_Correct
  imports CommonMark_Grammar.Title_Closer Delimited_Text_Correct Whitespace_Correct
begin

section \<open>A failed title does not consume a following line\<close>

definition cl_term :: "bool \<Rightarrow> source \<Rightarrow> source option" where
  "cl_term dm xs = (if dm then rd_eol xs else case rd_gap_a xs of [] \<Rightarrow> None
     | c#cs \<Rightarrow> if point c = 41 then Some cs else None)"

definition cl_no_title :: "bool \<Rightarrow> source \<Rightarrow> (source option \<times> source) option" where
  "cl_no_title dm xs = map_option (Pair None) (cl_term dm xs)"

definition cl_spec :: "bool \<Rightarrow> source \<Rightarrow> (source option \<times> source) option" where
  "cl_spec dm xs = (case (if rd_sep xs then rd_title (rd_gap_a xs) else None) of
       Some (t,r) \<Rightarrow> (case cl_term dm r of Some z \<Rightarrow> Some (Some t,z) | None \<Rightarrow> cl_no_title dm xs)
     | None \<Rightarrow> cl_no_title dm xs)"

fun cl_result :: "(source option \<times> source) option \<Rightarrow> source \<Rightarrow> cl_bank" where
  "cl_result None xs = cl_init xs"
| "cl_result (Some (t,r)) xs = cl_store r (rev (case t of None \<Rightarrow> [] | Some body \<Rightarrow> body)) [scalar_of 1]"

lemma cl_def: "rd_def_rest lab d xs = map_option (\<lambda>(t,r). (lab,d,t,r)) (cl_spec True xs)"
  by (simp add: rd_def_rest_def cl_spec_def cl_no_title_def cl_term_def split: option.splits prod.splits)

lemma cl_not_title: "point c = 41 \<Longrightarrow> rd_title (c#cs) = None"
  by (simp add: rd_title_def)

lemma cl_inline: "rd_inline_close d xs = map_option (\<lambda>(t,r). (d,t,r)) (cl_spec False xs)"
proof (cases "rd_gap_a xs")
  case Nil then show ?thesis by (simp add: rd_inline_close_def cl_spec_def cl_no_title_def cl_term_def rd_title_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "point c = 41")
    case True then show ?thesis by (simp add: Cons rd_inline_close_def cl_spec_def cl_no_title_def cl_term_def cl_not_title)
  next
    case False then show ?thesis by (simp add: Cons rd_inline_close_def cl_spec_def cl_no_title_def cl_term_def
        split: if_splits option.splits list.splits prod.splits)
  qed
qed
lemma cl_rows [simp]:
  "cl_at xs t g a f w ClSrc = xs"
  "cl_at xs t g a f w ClTitle = t"
  "cl_at xs t g a f w ClGap = g"
  "cl_at xs t g a f w ClSpare = a"
  "cl_at xs t g a f w ClFlag = f"
  "cl_at xs t g a f w ClWork = w"
  by (simp_all add: cl_at_def)

lemma cl_updates:
  "(cl_at xs t g a f w)(ClSrc := y) = cl_at y t g a f w"
  "(cl_at xs t g a f w)(ClTitle := y) = cl_at xs y g a f w"
  "(cl_at xs t g a f w)(ClGap := y) = cl_at xs t y a f w"
  "(cl_at xs t g a f w)(ClSpare := y) = cl_at xs t g y f w"
  "(cl_at xs t g a f w)(ClFlag := y) = cl_at xs t g a y w"
  "(cl_at xs t g a f w)(ClWork := y) = cl_at xs t g a f y"
  by (rule ext; case_tac x; simp)+

lemma cl_finish:
  assumes "0 < n"
  shows "derives n (clear_stack ClSpare ;; Store ClWork (scalar_of 1)) (cl_at xs t g a f []) []
    (cl_at xs t g [] f [scalar_of 1])"
proof -
  have p: "derives n (Store ClWork (scalar_of 1)) (cl_at xs t g [] f []) [] (cl_at xs t g [] f [scalar_of 1])"
    using scalar_put[where s="cl_at xs t g [] f []" and n=n and i=ClWork and a="scalar_of 1"] assms
    by (simp add: cl_updates)
  show ?thesis by (rule derives_seq0[OF clear_stack_derives]) (simp only: cl_updates p)
qed

lemma cl_gap:
  assumes "length xs \<le> n"
  shows "derives n (shift_gap ClSrc ClSpare id) (cl_at xs t g [] f []) []
       (cl_at (rd_gap_a xs) t g (rev (ws_gap_pre xs)) f [])"
    "derives n (shift_gap ClSrc ClGap id) (cl_init xs) []
       (cl_at (rd_gap_a xs) [] (rev (ws_gap_pre xs)) [] [] [])"
  using shift_gap_rd[where s="cl_at xs t g [] f []" and i=ClSrc and j=ClSpare and n=n and dec=id and enc=id and xs=xs]
    shift_gap_rd[where s="cl_init xs" and i=ClSrc and j=ClGap and n=n and dec=id and enc=id and xs=xs] assms
  by (simp_all add: cl_updates)

lemma cl_unshift:
  assumes cap: "length xs \<le> n"
  shows "derives n (drain ClSpare ClSrc) (cl_at (rd_gap_a xs) t g (rev (ws_gap_pre xs)) f []) [] (cl_at xs t g [] f [])"
    "derives n (drain ClGap ClSrc) (cl_at (rd_gap_a xs) [] (rev (ws_gap_pre xs)) [] [] []) [] (cl_init xs)"
  using drain_derives[where src=ClSpare and dst=ClSrc and s="cl_at (rd_gap_a xs) t g (rev (ws_gap_pre xs)) f []" and n=n]
    drain_derives[where src=ClGap and dst=ClSrc and s="cl_at (rd_gap_a xs) [] (rev (ws_gap_pre xs)) [] [] []" and n=n] cap
  by (simp_all add: cl_updates rd_gap_a_total rd_gap_a_split)

fun cl_ended :: "source option \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> cl_bank" where
  "cl_ended None xs t g f = cl_at xs t g [] f []"
| "cl_ended (Some r) xs t g f = cl_at r t g [] f [scalar_of 1]"

lemma cl_paren_derives:
  assumes pos: "0 < n" and cap: "length xs \<le> n"
  shows "derives n cl_paren (cl_at xs t g [] f []) [] (cl_ended (cl_term False xs) xs t g f)"
proof -
  let ?s = "cl_at (rd_gap_a xs) t g (rev (ws_gap_pre xs)) f []"
  note undo = cl_unshift(1)[OF cap, where t=t and g=g and f=f]
  show ?thesis unfolding cl_paren_def
    apply (rule derives_seq0[OF cl_gap(1)[OF cap]], rule derives.inspect)
    subgoal
  proof (cases "rd_gap_a xs")
    case Nil then show ?thesis using undo by (simp add: peek_def cl_term_def)
  next
    case (Cons c cs)
    have toss: "derives n (Discard ClSrc) ?s [] (cl_at cs t g (rev (ws_gap_pre xs)) f [])"
      using scalar_toss[where s="?s" and i=ClSrc and a=c and xs=cs and n=n] Cons by (simp add: cl_updates)
    show ?thesis using undo derives_seq0[OF toss cl_finish[OF pos]]
      by (cases "point c=41"; simp add: Cons peek_def cl_term_def)
  qed
  done
qed

lemma cl_end_derives:
  assumes pos: "0 < n" and cap: "length xs \<le> n"
  shows "derives n (cl_end dm) (cl_at xs t g [] f []) [] (cl_ended (cl_term dm xs) xs t g f)"
proof (cases dm)
  case False then show ?thesis by (simp add: cl_end_def cl_paren_derives[OF pos cap])
next
  case True
  let ?s = "cl_at xs t g [] f []"
  have obs: "observes n (eol_probe ClSrc ClSpare id) ?s (rd_eol xs \<noteq> None)"
    by (rule eol_probe_rd[where enc=id]) (use cap in simp_all)
  show ?thesis
    apply (simp only: True cl_end_def if_True)
    apply (rule observes_derives[OF obs])
    subgoal
  proof (cases "rd_eol xs")
    case None then show ?thesis by (simp add: cl_term_def derives.skip)
  next
    case (Some r)
    have mv: "derives n (eol_move ClSrc ClSpare id) ?s [] (cl_at r t g (rev (ws_eol_pre xs)) f [])"
      using eol_move_rd[where s="?s" and i=ClSrc and j=ClSpare and dec=id and enc=id and n=n, OF _ _ _ _ Some] cap
      by (simp add: cl_updates)
    show ?thesis using derives_seq0[OF mv cl_finish[OF pos]] by (simp add: cl_term_def Some)
  qed
  done
qed
lemma cl_plain_derives:
  assumes pos: "0 < n" and cap: "length xs \<le> n"
  shows "derives n (cl_plain dm) (cl_init xs) [] (cl_result (cl_no_title dm xs) xs)"
proof -
  let ?s = "cl_ended (cl_term dm xs) xs [] [] []"
  have d: "derives n (drain ClWork ClFlag) ?s [] (cl_result (cl_no_title dm xs) xs)"
    using drain_derives[where s="?s" and src=ClWork and dst=ClFlag and n=n] pos
    by (cases "cl_term dm xs"; simp add: cl_updates cl_no_title_def)
  show ?thesis unfolding cl_plain_def by (rule derives_seq0[OF cl_end_derives[OF pos cap] d])
qed

lemma cl_retry_derives:
  assumes pos: "0 < n" and cap: "length xs \<le> n"
  shows "derives n (cl_retry dm) (cl_at (rd_gap_a xs) [] (rev (ws_gap_pre xs)) [] [] []) []
     (cl_result (cl_no_title dm xs) xs)"
  unfolding cl_retry_def by (rule derives_seq0[OF cl_unshift(2)[OF cap] cl_plain_derives[OF pos cap]])

definition cl_wrap :: "source \<Rightarrow> qd_store \<Rightarrow> cl_bank" where
  "cl_wrap g s = cl_at (s QdSrc) (s QdBody) g (s QdSpare) (s QdFlag) []"

lemma cl_wrap_bank: "bank cl_title_lane id (cl_wrap g)"
  unfolding bank_def cl_wrap_def
  by (intro conjI allI; case_tac i; simp add: cl_updates)

lemma cl_wrap_derives:
  "derives n p s [] t \<Longrightarrow> derives n (cl_title_code p) (cl_wrap g s) [] (cl_wrap g t)"
  by (rule relocate_derives[OF cl_wrap_bank]) simp_all

lemma cl_title_success:
  assumes "0 < n" "length ys \<le> n" "rd_title ys = Some (t,r)"
  shows "derives n (cl_title_code qd_title_phrase) (cl_at ys [] g [] [] []) [] (cl_at r (rev t) g [] [scalar_of 1] [])"
  using cl_wrap_derives[OF qd_title_input_success[OF assms], where g=g]
  by (simp add: cl_wrap_def qd_input_def qd_blank_def)

lemma cl_title_failure:
  assumes "0 < n" "length ys \<le> n" "rd_title ys = None"
  shows "derives n (cl_title_code qd_title_phrase) (cl_at ys [] g [] [] []) [] (cl_at ys [] g [] [] [])"
  using cl_wrap_derives[OF qd_title_input_failure[OF assms], where g=g]
  by (simp add: cl_wrap_def qd_input_def qd_blank_def)

lemma cl_title_split:
  assumes "rd_title (u#ys) = Some (t,r)"
  shows "ys = t @ scalar_of (qd_title_close u) # r"
proof -
  have a: "qd_body (qd_title_close u) (qd_title_bad u) ys = Some (t,r)"
    using assms by (auto simp: qd_title_rd[symmetric] qd_title_def split: if_splits option.splits prod.splits)
  obtain c where "point c = qd_title_close u" "ys=t@c#r" using qd_body_split[OF a] by blast
  then show ?thesis by (simp only: scalar_of_point flip: \<open>point c = qd_title_close u\<close>)
qed

lemma cl_title_restore:
  assumes cap: "length (u#ys) \<le> n" and title: "rd_title (u#ys) = Some (t,r)"
  shows "derives n (cl_title_code (qd_clean_undo u)) (cl_at r (rev t) g [] [] []) [] (cl_at (u#ys) [] g [] [] [])"
proof -
  let ?s = "qd_blank(QdSrc := r, QdBody := rev t)"
  have b: "length (?s QdSrc) + length (?s QdSpare) + length (?s QdBody) + 1 < n"
    using cap by (simp add: cl_title_split[OF title] qd_blank_def add.commute)
  show ?thesis using cl_wrap_derives[OF qd_clean_undo_derives[OF b, where u=u], where g=g]
    by (simp add: cl_title_split[OF title] cl_wrap_def qd_blank_def)
qed
lemma cl_accept_derives:
  assumes pos: "0 < n" and cap: "length xs \<le> n" and sep: "rd_sep xs"
    and gap: "rd_gap_a xs = u#ys" and title: "rd_title (u#ys) = Some (t,r)"
  shows "derives n (cl_accept dm u) (cl_at r (rev t) (rev (ws_gap_pre xs)) [] [scalar_of 1] []) []
     (cl_result (cl_spec dm xs) xs)"
proof -
  let ?g = "rev (ws_gap_pre xs)"
  let ?f = "[scalar_of 1]"
  have len: "length (u#ys) \<le> n" using rd_gap_a_length[of xs] gap cap by simp
  have room: "length r \<le> n" using len rd_title_lt[OF title] by simp
  show ?thesis unfolding cl_accept_def
    apply (rule derives_seq0[OF cl_end_derives[OF pos room]], rule derives.inspect)
    subgoal
  proof (cases "cl_term dm r")
    case None
    have a: "derives n (Discard ClFlag) (cl_at r (rev t) ?g [] ?f []) [] (cl_at r (rev t) ?g [] [] [])"
      using scalar_toss[where s="cl_at r (rev t) ?g [] ?f []" and a="scalar_of 1" and i=ClFlag and xs="[]" and n=n]
      by (simp add: cl_updates)
    have retry: "derives n (cl_retry dm) (cl_at (u#ys) [] ?g [] [] []) [] (cl_result (cl_no_title dm xs) xs)"
      using cl_retry_derives[OF pos cap, where dm=dm] by (simp only: gap)
    show ?thesis using derives_seq0[OF a derives_seq0[OF cl_title_restore[OF len title] retry]]
      by (simp only: cl_spec_def sep if_True gap title option.case prod.case None cl_ended.simps peek_def cl_rows list.case HOL.refl)
  next
    case (Some z)
    have a: "derives n (Discard ClWork) (cl_at z (rev t) ?g [] ?f ?f) [] (cl_at z (rev t) ?g [] ?f [])"
      using scalar_toss[where s="cl_at z (rev t) ?g [] ?f ?f" and a="scalar_of 1" and i=ClWork and xs="[]" and n=n]
      by (simp add: cl_updates)
    show ?thesis using derives_seq0[OF a clear_stack_derives[where i=ClGap]]
      by (simp add: Some peek_def cl_spec_def sep gap title cl_updates)
  qed
  done
qed

lemma cl_after_gap_derives:
  assumes pos: "0 < n" and cap: "length xs \<le> n" and sep: "rd_sep xs"
  shows "derives n (cl_after_gap dm) (cl_at (rd_gap_a xs) [] (rev (ws_gap_pre xs)) [] [] []) []
     (cl_result (cl_spec dm xs) xs)"
proof -
  let ?g = "rev (ws_gap_pre xs)"
  note retry = cl_retry_derives[OF pos cap, where dm=dm]
  show ?thesis unfolding cl_after_gap_def
    apply (rule derives.inspect)
    subgoal
  proof (cases "rd_gap_a xs")
    case Nil then show ?thesis using retry by (simp add: peek_def cl_spec_def sep rd_title_def)
  next
    case (Cons u ys)
    have len: "length (u#ys) \<le> n" using rd_gap_a_length[of xs] Cons cap by simp
    show ?thesis
    proof (cases "rd_title (u#ys)")
      case None
      show ?thesis
        apply (simp only: Cons peek_def cl_rows list.case option.case cl_try_def)
        apply (rule derives_seq0[OF cl_title_failure[OF pos len None]], rule derives.inspect)
        using retry by (simp add: peek_def cl_spec_def sep Cons None)
    next
      case (Some p)
      obtain t r where title: "rd_title (u#ys) = Some (t,r)" using Some by (cases p) simp
      show ?thesis
        apply (simp only: Cons peek_def cl_rows list.case option.case cl_try_def)
        apply (rule derives_seq0[OF cl_title_success[OF pos len title]], rule derives.inspect)
        using cl_accept_derives[OF pos cap sep Cons title, where dm=dm] by (simp add: peek_def)
    qed
  qed
  done
qed

theorem closer_derives:
  assumes pos: "0 < n" and cap: "length xs \<le> n"
  shows "derives n (closer dm) (cl_init xs) [] (cl_result (cl_spec dm xs) xs)"
proof -
  have sep: "(case peek (cl_init xs) ClSrc of None \<Rightarrow> False | Some c \<Rightarrow> horizontal c \<or> point c = 10) = rd_sep xs"
    by (cases xs; simp add: peek_def rd_sep_def)
  show ?thesis unfolding closer_def
    apply (rule derives.inspect, simp only: sep)
    apply (cases "rd_sep xs")
     apply (simp only: if_True, rule derives_seq0[OF cl_gap(2)[OF cap] cl_after_gap_derives[OF pos cap]], assumption)
    by (simp add: cl_spec_def cl_plain_derives[OF pos cap])
qed

end
