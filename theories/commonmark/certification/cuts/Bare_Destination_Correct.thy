theory Bare_Destination_Correct
  imports CommonMark_Grammar.Bare_Destination CommonMark_Attributes.Reference_Attributes
begin

section \<open>Bare destination scanner agreement\<close>

definition bare_target :: "nat \<Rightarrow> source \<Rightarrow> source \<Rightarrow> (bare_lane, scalar) store" where
  "bare_target m acc cs = (case rd_bare m acc cs of
      Some (d, r) \<Rightarrow> bare_store r (rev d) 0 [bare_yes]
    | None \<Rightarrow> bare_store (rev acc @ cs) [] 0 [bare_no])"

lemma bare_target_eq:
  assumes "rd_bare m acc cs = rd_bare m' acc' cs'" "rev acc' @ cs' = rev acc @ cs"
  shows "bare_target m acc cs = bare_target m' acc' cs'"
  unfolding bare_target_def assms(1) using assms(2)[symmetric] by (simp split: option.splits prod.splits)


lemma bare_loop_agreement:
  assumes "0 < n"
  shows "length acc + length cs \<le> n \<Longrightarrow> m \<le> length acc \<Longrightarrow>
    derives n bare_loop (bare_store cs acc m []) [] (bare_target m acc cs)"
proof (induction cs arbitrary: acc m rule: length_induct)
  case (1 cs)
  note IH = "1.IH" and cap = "1.prems"(1) and depth = "1.prems"(2)
  show ?case
  proof (cases cs)
    case Nil
    show ?thesis
    proof (cases m)
      case 0
      have step: "derives n bare_step (bare_store [] acc 0 []) [] (bare_store [] acc 0 [bare_yes])"
        by (rule bare_step_eof_ok[OF assms])
      have "derives n bare_loop (bare_store [] acc 0 []) [] (bare_store [] acc 0 [bare_yes])"
        by (rule bare_loop_more[OF _ step bare_loop_stop]) simp_all
      then show ?thesis using Nil 0 by (simp add: bare_target_def)
    next
      case (Suc m')
      have step: "derives n bare_step (bare_store [] acc (Suc m') []) []
          (bare_store (rev acc) [] 0 [bare_no])"
        by (rule bare_step_eof_bad[OF assms]) (use cap Nil in simp)
      have "derives n bare_loop (bare_store [] acc (Suc m') []) [] (bare_store (rev acc) [] 0 [bare_no])"
        by (rule bare_loop_more[OF _ step bare_loop_stop]) simp_all
      then show ?thesis using Nil Suc by (simp add: bare_target_def)
    qed
  next
    case (Cons c cs')
    have room: "length acc < n" using cap Cons by simp
    show ?thesis
    proof (cases "point c = 92")
      case esc: True
      show ?thesis
      proof (cases cs')
        case Nil
        have step: "derives n bare_step (bare_store [c] acc m []) [] (bare_store [] (c # acc) m [])"
          by (rule bare_step_escape_end[OF esc]) (use cap Cons Nil in simp)
        have ih: "derives n bare_loop (bare_store [] (c # acc) m []) [] (bare_target m (c # acc) [])"
          by (rule IH[rule_format]) (use cap Cons Nil depth in simp_all)
        have eq: "bare_target m (c # acc) [] = bare_target m acc [c]"
          by (rule bare_target_eq) (use esc in simp_all)
        show ?thesis using bare_loop_more[OF _ step ih] eq Cons Nil by simp
      next
        case (Cons d ds)
        show ?thesis
        proof (cases "ascii_punct d")
          case True
          have step: "derives n bare_step (bare_store (c # d # ds) acc m []) []
              (bare_store ds (d # c # acc) m [])"
            by (rule bare_step_escape_punct[OF esc True]) (use cap Cons \<open>cs = c # cs'\<close> in simp)
          have ih: "derives n bare_loop (bare_store ds (d # c # acc) m []) []
              (bare_target m (d # c # acc) ds)"
            by (rule IH[rule_format]) (use cap Cons \<open>cs = c # cs'\<close> depth in simp_all)
          have eq: "bare_target m (d # c # acc) ds = bare_target m acc (c # d # ds)"
            by (rule bare_target_eq) (use esc True in simp_all)
          show ?thesis using bare_loop_more[OF _ step ih] eq Cons \<open>cs = c # cs'\<close> by simp
        next
          case False
          have step: "derives n bare_step (bare_store (c # d # ds) acc m []) []
              (bare_store (d # ds) (c # acc) m [])"
            by (rule bare_step_escape_other[OF esc False]) (use room in simp)
          have ih: "derives n bare_loop (bare_store (d # ds) (c # acc) m []) []
              (bare_target m (c # acc) (d # ds))"
            by (rule IH[rule_format]) (use cap Cons \<open>cs = c # cs'\<close> depth in simp_all)
          have eq: "bare_target m (c # acc) (d # ds) = bare_target m acc (c # d # ds)"
            by (rule bare_target_eq) (use esc False in simp_all)
          show ?thesis using bare_loop_more[OF _ step ih] eq Cons \<open>cs = c # cs'\<close> by simp
        qed
      qed
    next
      case n92: False
      show ?thesis
      proof (cases "point c = 40")
        case open_: True
        have step: "derives n bare_step (bare_store (c # cs') acc m []) []
            (bare_store cs' (c # acc) (Suc m) [])"
          by (rule bare_step_open[OF open_]) (use cap Cons depth in simp_all)
        have ih: "derives n bare_loop (bare_store cs' (c # acc) (Suc m) []) []
            (bare_target (Suc m) (c # acc) cs')"
          by (rule IH[rule_format]) (use cap Cons depth in simp_all)
        have eq: "bare_target (Suc m) (c # acc) cs' = bare_target m acc (c # cs')"
          by (rule bare_target_eq) (use open_ in simp_all)
        show ?thesis using bare_loop_more[OF _ step ih] eq Cons by simp
      next
        case n40: False
        show ?thesis
        proof (cases "point c = 41")
          case close: True
          show ?thesis
          proof (cases m)
            case 0
            have step: "derives n bare_step (bare_store (c # cs') acc 0 []) []
                (bare_store (c # cs') acc 0 [bare_yes])"
              by (rule bare_step_stop_ok) (use close assms in simp_all)
            have "derives n bare_loop (bare_store (c # cs') acc 0 []) [] (bare_store (c # cs') acc 0 [bare_yes])"
              by (rule bare_loop_more[OF _ step bare_loop_stop]) simp_all
            then show ?thesis using Cons 0 close by (simp add: bare_target_def)
          next
            case (Suc m')
            have step: "derives n bare_step (bare_store (c # cs') acc (Suc m') []) []
                (bare_store cs' (c # acc) m' [])"
              by (rule bare_step_close_in[OF close room])
            have ih: "derives n bare_loop (bare_store cs' (c # acc) m' []) []
                (bare_target m' (c # acc) cs')"
              by (rule IH[rule_format]) (use cap Cons depth Suc in simp_all)
            have eq: "bare_target m' (c # acc) cs' = bare_target (Suc m') acc (c # cs')"
              by (rule bare_target_eq) (use close in simp_all)
            show ?thesis using bare_loop_more[OF _ step ih] eq Cons Suc by simp
          qed
        next
          case n41: False
          show ?thesis
          proof (cases "point c = 32 \<or> ascii_control c")
            case stop: True
            show ?thesis
            proof (cases m)
              case 0
              have step: "derives n bare_step (bare_store (c # cs') acc 0 []) []
                  (bare_store (c # cs') acc 0 [bare_yes])"
                by (rule bare_step_stop_ok) (use stop assms in simp_all)
              have "derives n bare_loop (bare_store (c # cs') acc 0 []) [] (bare_store (c # cs') acc 0 [bare_yes])"
                by (rule bare_loop_more[OF _ step bare_loop_stop]) simp_all
              then show ?thesis using Cons 0 stop n92 n40 n41 by (simp add: bare_target_def)
            next
              case (Suc m')
              have step: "derives n bare_step (bare_store (c # cs') acc (Suc m') []) []
                  (bare_store (rev acc @ c # cs') [] 0 [bare_no])"
                by (rule bare_step_stop_bad[OF stop assms]) (use cap Cons in simp)
              have "derives n bare_loop (bare_store (c # cs') acc (Suc m') []) []
                  (bare_store (rev acc @ c # cs') [] 0 [bare_no])"
                by (rule bare_loop_more[OF _ step bare_loop_stop]) simp_all
              then show ?thesis using Cons Suc stop n92 n40 n41 by (simp add: bare_target_def)
            qed
          next
            case plain: False
            have step: "derives n bare_step (bare_store (c # cs') acc m []) []
                (bare_store cs' (c # acc) m [])"
              by (rule bare_step_plain) (use n92 n40 n41 plain room in simp_all)
            have ih: "derives n bare_loop (bare_store cs' (c # acc) m []) []
                (bare_target m (c # acc) cs')"
              by (rule IH[rule_format]) (use cap Cons depth in simp_all)
            have eq: "bare_target m (c # acc) cs' = bare_target m acc (c # cs')"
              by (rule bare_target_eq) (use n92 n40 n41 plain in simp_all)
            show ?thesis using bare_loop_more[OF _ step ih] eq Cons by simp
          qed
        qed
      qed
    qed
  qed
qed


lemma bare_store_explicit:
  "bare_store cs acc 0 fl = (\<lambda>_. [])(BareSrc := cs, BareOut := acc, BareFlag := fl)"
  by (rule ext) (simp add: bare_store_def split: bare_lane.splits)

lemma bare_init_explicit: "bare_init xs = (\<lambda>_. [])(BareSrc := xs)"
  by (rule ext) (simp add: bare_init_def bare_store_def split: bare_lane.splits)

theorem bare_scan_success:
  assumes "0 < n" "length xs \<le> n" "rd_bare 0 [] xs = Some (d, r)"
  shows "derives n bare_scan (bare_init xs) [] (bare_store r (rev d) 0 [scalar_of 1])"
proof -
  have "derives n bare_loop (bare_store xs [] 0 []) [] (bare_target 0 [] xs)"
    by (rule bare_loop_agreement[OF assms(1)]) (use assms(2) in simp_all)
  then have "derives n bare_loop (bare_init xs) [] (bare_store r (rev d) 0 [bare_yes])"
    using assms(3) by (simp add: bare_target_def bare_init_def)
  then show ?thesis by (rule bare_scan_yes)
qed

theorem bare_scan_failure:
  assumes "0 < n" "length xs \<le> n" "rd_bare 0 [] xs = None"
  shows "derives n bare_scan (bare_init xs) [] (bare_init xs)"
proof -
  have "derives n bare_loop (bare_store xs [] 0 []) [] (bare_target 0 [] xs)"
    by (rule bare_loop_agreement[OF assms(1)]) (use assms(2) in simp_all)
  then have "derives n bare_loop (bare_init xs) [] (bare_store xs [] 0 [bare_no])"
    using assms(3) by (simp add: bare_target_def bare_init_def)
  then show ?thesis using bare_scan_no[of n "bare_init xs" xs "[]" 0] by (simp add: bare_init_def)
qed

theorem bare_scan_agreement:
  assumes "0 < n" "length xs \<le> n"
  shows "derives n bare_scan (bare_init xs) []
    (case rd_bare 0 [] xs of
       Some (d, r) \<Rightarrow> (\<lambda>_. [])(BareSrc := r, BareOut := rev d, BareFlag := [scalar_of 1])
     | None \<Rightarrow> (\<lambda>_. [])(BareSrc := xs))"
proof (cases "rd_bare 0 [] xs")
  case None
  show ?thesis using bare_scan_failure[OF assms None] by (simp add: bare_init_explicit None)
next
  case (Some pair)
  obtain d r where pair: "pair = (d, r)" by (cases pair)
  show ?thesis using bare_scan_success[OF assms] Some pair
    by (simp add: bare_store_explicit)
qed

end
