theory Link_Tail_Correct
  imports CommonMark_Grammar.Link_Tail CommonMark_Cuts.Destination_Correct CommonMark_Cuts.Title_Closer_Correct CommonMark_Lookahead.Link_Label_Correct
begin

section \<open>Agreement of the tail bank with inline link tails and definitions\<close>

text \<open>Inline tail and definition share the part after the optional gap that
  follows the opening parenthesis or the colon: the destination, then the
  closer. A successful run leaves the remainder on the source track, the
  reversed destination and title on their tracks, the key on the key track
  and one marker on the flag track. A failed run leaves the initial store.\<close>

definition tl_tt :: "source option \<Rightarrow> source" where
  "tl_tt t = rev (case t of None \<Rightarrow> [] | Some body \<Rightarrow> body)"

definition tl_gap_spec :: "bool \<Rightarrow> source \<Rightarrow> (source \<times> source option \<times> source) option" where
  "tl_gap_spec dm ys = (case dd_spec dm (rd_gap_a ys) of
      None \<Rightarrow> None
    | Some (d, r2) \<Rightarrow> map_option (\<lambda>(t, r). (d, t, r)) (cl_spec dm r2))"

definition tl_gap_target :: "(source \<times> source option \<times> source) option \<Rightarrow> source \<Rightarrow>
    (tl_lane, scalar) store \<Rightarrow> (tl_lane, scalar) store" where
  "tl_gap_target R key F = (case R of
      Some (d, t, r) \<Rightarrow> tl_at r (rev d) (tl_tt t) key [scalar_of 1] [] [] [] [] []
    | None \<Rightarrow> F)"

lemma tl_gap_agreement:
  assumes pos: "0 < n" and len: "length ys \<le> n"
    and res: "derives n restore (tl_at ys [] [] key [] [] [] [] [] []) [] F"
  shows "derives n (tl_after_gap dm restore) (tl_at ys [] [] key [] [] [] [] [] []) []
    (tl_gap_target (tl_gap_spec dm ys) key F)"
proof -
  define x where "x = rd_gap_a ys"
  have xe: "x = ws_gap_rest ys" by (simp add: x_def rd_gap_a_eq)
  have lx: "length x \<le> n" using len rd_gap_a_length[of ys] by (simp add: x_def)
  show ?thesis
  proof (cases "dd_spec dm x")
    case None
    have "derives n (tl_after_gap dm restore) (tl_at ys [] [] key [] [] [] [] [] []) [] F"
      by (rule tl_after_gap_dd_fail[OF len xe dd_dest_failure[OF pos lx None] res])
    then show ?thesis using None by (simp add: tl_gap_spec_def tl_gap_target_def x_def)
  next
    case (Some pr)
    obtain d r2 where ds: "dd_spec dm x = Some (d, r2)" using Some by (cases pr) simp
    have lr: "length r2 \<le> n"
    proof -
      have "x = (if dd_angled x then [scalar_of 60] @ d @ [scalar_of 62] else d) @ r2"
        by (rule dd_spec_split[OF ds])
      then have "length r2 \<le> length x" by (metis length_append le_add2)
      then show ?thesis using lx by simp
    qed
    have dd: "derives n (dd_dest dm) (dd_init x) [] (dd_store r2 (rev d) [scalar_of 1] [])"
      by (rule dd_dest_success[OF pos lx ds])
    have undo: "derives n (dd_undo (dd_angled x)) (dd_store r2 (rev d) [scalar_of 1] []) [] (dd_init x)"
      by (rule dd_restore[OF pos lx ds])
    note cl = closer_derives[OF pos lr, of dm]
    show ?thesis
    proof (cases "cl_spec dm r2")
      case None
      have cl': "derives n (closer dm) (cl_init r2) [] (cl_init r2)" using cl None by simp
      have "derives n (tl_after_gap dm restore) (tl_at ys [] [] key [] [] [] [] [] []) [] F"
        by (rule tl_after_gap_cl_fail[OF len xe dd cl' undo res])
      then show ?thesis using ds None by (simp add: tl_gap_spec_def tl_gap_target_def x_def)
    next
      case (Some tr)
      obtain t r' where tr: "tr = (t, r')" by (cases tr)
      have cl': "derives n (closer dm) (cl_init r2) [] (cl_store r' (tl_tt t) [scalar_of 1])"
        using cl Some tr by (simp add: tl_tt_def)
      have "derives n (tl_after_gap dm restore) (tl_at ys [] [] key [] [] [] [] [] []) []
          (tl_at r' (rev d) (tl_tt t) key [scalar_of 1] [] [] [] [] [])"
        by (rule tl_after_gap_ok[OF len xe dd cl'])
      then show ?thesis using ds Some tr by (simp add: tl_gap_spec_def tl_gap_target_def x_def)
    qed
  qed
qed

subsection \<open>Inline tail\<close>

lemma tl_inline_spec:
  assumes "point u = 40"
  shows "rd_inline_tail (u # ys) = tl_gap_spec False ys"
proof (cases "rd_dest (rd_gap_a ys)")
  case None
  then show ?thesis using assms by (simp add: rd_inline_tail_def tl_gap_spec_def dd_spec_def)
next
  case (Some a)
  obtain d r2 where "a = (d, r2)" by (cases a)
  then show ?thesis using assms Some
    by (simp add: rd_inline_tail_def tl_gap_spec_def dd_spec_def cl_inline)
qed

theorem tl_inline_agreement:
  assumes "0 < n" "length xs \<le> n"
  shows "derives n tl_inline (tl_init xs) []
    (case rd_inline_tail xs of
       Some (d, t, r) \<Rightarrow> tl_at r (rev d) (tl_tt t) [] [scalar_of 1] [] [] [] [] []
     | None \<Rightarrow> tl_init xs)"
proof (cases xs)
  case Nil
  then show ?thesis using tl_inline_skip[of xs n] by (simp add: rd_inline_tail_def)
next
  case (Cons u ys)
  show ?thesis
  proof (cases "point u = 40")
    case False
    then show ?thesis using tl_inline_skip[of xs n] Cons by (simp add: rd_inline_tail_def)
  next
    case True
    have ly: "length ys \<le> n" using assms(2) Cons by simp
    have gap: "derives n (tl_after_gap False (Store TlSrc (scalar_of 40))) (tl_at ys [] [] [] [] [] [] [] [] []) []
        (tl_gap_target (tl_gap_spec False ys) [] (tl_init xs))"
      by (rule tl_gap_agreement[OF assms(1) ly tl_restore_inline[OF Cons True assms(2)]])
    have "derives n tl_inline (tl_init xs) [] (tl_gap_target (tl_gap_spec False ys) [] (tl_init xs))"
      by (rule tl_inline_post[OF Cons True gap])
    then have run: "derives n tl_inline (tl_init xs) []
        (tl_gap_target (tl_gap_spec False ys) [] (tl_init xs))" .
    have rw: "rd_inline_tail xs = tl_gap_spec False ys"
      using Cons tl_inline_spec[OF True, of ys] by simp
    show ?thesis using run unfolding rw tl_gap_target_def .
  qed
qed

subsection \<open>Definition tail\<close>

lemma rd_label_suffix: "rd_label acc s = Some (l, r) \<Longrightarrow> \<exists>p. s = p @ r"
proof (induction acc s rule: rd_label.induct)
  case (1 acc)
  then show ?case by simp
next
  case (2 acc c cs)
  from "2.prems" show ?case
    unfolding rd_label.simps(2)[of acc c cs]
    using "2.IH"
    by (auto simp del: rd_label.simps(2) split: if_splits list.splits; fastforce)
qed

lemma rd_label_scan_suffix:
  assumes "rd_label_scan xs = Some (lab, rest)"
  shows "\<exists>p. xs = p @ rest"
proof (cases xs)
  case Nil
  then show ?thesis using assms by (simp add: rd_label_scan_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "point c = 91")
    case False
    then show ?thesis using assms Cons by (simp add: rd_label_scan_def)
  next
    case True
    show ?thesis
    proof (cases "rd_label [] cs")
      case None
      then show ?thesis using assms Cons True by (simp add: rd_label_scan_def)
    next
      case (Some pr)
      obtain l r where pr: "pr = (l, r)" by (cases pr)
      have "rest = r" using assms Cons True Some pr by (simp add: rd_label_scan_def split: if_splits)
      moreover obtain p where "cs = p @ r" using rd_label_suffix[of "[]" cs l r] Some pr by auto
      ultimately show ?thesis using Cons by (auto intro: exI[of _ "c # p"])
    qed
  qed
qed

lemma tl_def_spec:
  assumes "rd_label_scan xs = Some (lab, e # ys)" "point e = 58"
  shows "rd_def xs = map_option (\<lambda>(d, t, r). (lab, d, t, r)) (tl_gap_spec True ys)"
proof (cases "rd_def_dest (rd_gap_a ys)")
  case None
  then show ?thesis using assms by (simp add: rd_def_def tl_gap_spec_def dd_spec_def)
next
  case (Some a)
  obtain d r2 where "a = (d, r2)" by (cases a)
  then show ?thesis using assms Some
    by (cases "cl_spec True r2") (simp_all add: rd_def_def tl_gap_spec_def dd_spec_def cl_def)
qed

theorem tl_def_agreement:
  assumes "2997 \<le> n" "length xs \<le> n"
  shows "derives n tl_def (tl_init xs) []
    (case rd_def xs of
       Some (lab, d, t, r) \<Rightarrow> tl_at r (rev d) (tl_tt t) (label_key lab) [scalar_of 1] [] [] [] [] []
     | None \<Rightarrow> tl_init xs)"
proof -
  have dec: "label_decision (take 1001 xs) =
      map_option (\<lambda>(l, r). (label_key l, length xs - length r)) (rd_label_scan xs)"
    by (rule label_decision_window)
  show ?thesis
  proof (cases "rd_label_scan xs")
    case None
    have "label_decision (take 1001 xs) = None" using dec None by simp
    then show ?thesis using tl_def_none[OF assms(2)] None by (simp add: rd_def_def)
  next
    case (Some pr)
    obtain lab rest where pr: "pr = (lab, rest)" by (cases pr)
    have sc: "rd_label_scan xs = Some (lab, rest)" using Some pr by simp
    obtain p where xp: "xs = p @ rest" using rd_label_scan_suffix[OF sc] by blast
    have lt: "length rest < length xs" using rd_label_scan_lt[OF sc] .
    define c where "c = length xs - length rest"
    have cp: "c = length p" using xp by (simp add: c_def)
    have key: "label_decision (take 1001 xs) = Some (label_key lab, c)"
      using dec sc by (simp add: c_def)
    have take_c: "take c xs = p" and drop_c: "drop c xs = rest" using xp cp by simp_all
    show ?thesis
    proof (cases rest)
      case Nil
      have "\<not> (length (take (Suc c) xs) = Suc c \<and> point (last (take (Suc c) xs)) = 58)"
        using Nil xp cp by simp
      then show ?thesis using tl_def_nocolon[OF assms(2) key] sc Nil by (simp add: rd_def_def)
    next
      case (Cons e ys)
      have tk: "take (Suc c) xs = p @ [e]" using xp cp Cons by simp
      have dr: "drop (Suc c) xs = ys" using xp cp Cons by simp
      show ?thesis
      proof (cases "point e = 58")
        case False
        have "\<not> (length (take (Suc c) xs) = Suc c \<and> point (last (take (Suc c) xs)) = 58)"
          using tk False by simp
        then show ?thesis using tl_def_nocolon[OF assms(2) key] sc Cons False
          by (simp add: rd_def_def)
      next
        case True
        have ly: "length ys \<le> n" using assms(2) xp Cons by simp
        have pos: "0 < n" using assms(1) by simp
        have w1: "length (take (Suc c) xs) = Suc c" using tk cp by simp
        have w2: "point (last (take (Suc c) xs)) = 58" using tk True by simp
        have kb: "length (label_key lab) \<le> n"
          using label_decision_key_bound[of "take 1001 xs" "label_key lab" c] key assms(1) by simp
        have xw: "xs = take (Suc c) xs @ ys" using tk xp Cons by simp
        have restore: "derives n (clear_stack TlKey ;; pushes TlSrc (rev (take (Suc c) xs)))
            (tl_at ys [] [] (label_key lab) [] [] [] [] [] []) [] (tl_init xs)"
          by (rule tl_restore_def[OF xw assms(2)])
        have gap: "derives n (tl_after_gap True (clear_stack TlKey ;; pushes TlSrc (rev (take (Suc c) xs))))
            (tl_at ys [] [] (label_key lab) [] [] [] [] [] []) []
            (tl_gap_target (tl_gap_spec True ys) (label_key lab) (tl_init xs))"
          by (rule tl_gap_agreement[OF pos ly restore])
        have "derives n tl_def (tl_init xs) [] (tl_gap_target (tl_gap_spec True ys) (label_key lab) (tl_init xs))"
          by (rule tl_def_post[OF assms(2) key w1 w2 kb]) (simp only: dr, rule gap)
        then show ?thesis using tl_def_spec[OF sc[unfolded Cons] True]
          by (cases "tl_gap_spec True ys") (simp_all add: tl_gap_target_def)
      qed
    qed
  qed
qed

end
