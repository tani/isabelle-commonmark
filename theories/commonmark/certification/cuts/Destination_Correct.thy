theory Destination_Correct
  imports CommonMark_Grammar.Destination Bare_Destination_Correct
begin

section \<open>Agreement of the destination bank with the destination readers\<close>

text \<open>The bank run from the initial store @{text "dd_init xs"} reaches exactly the
  store prescribed by @{text rd_dest}, or @{text rd_def_dest} in definition mode.
  Success leaves the remainder on the source track, the reversed destination on
  the output track and the marker @{text "[scalar_of 1]"} on the flag track.
  Failure leaves the initial store. The inverse phrase rebuilds the initial
  store from a success store, using that the original text is the destination,
  between angle brackets when pointy, followed by the remainder.\<close>

subsection \<open>Pointy reader versus the shared walk\<close>

lemma scalar_of_01s: "scalar_of 0 \<noteq> scalar_of (Suc 0)"
  using scalar_of_01 by simp

lemma rd_angle_walk_cases:
  "rd_angle acc xs = (case qd_walk 62 qd_angle_bad acc xs of (fl, a, r) \<Rightarrow>
     if fl = [scalar_of 1] then Some (rev a, r) else None)"
proof (induction acc xs rule: rd_angle.induct)
  case (1 acc)
  show ?case by simp
next
  case (2 acc c cs)
  show ?case
  proof (cases "point c = 62")
    case True
    then show ?thesis by simp
  next
    case n62: False
    show ?thesis
    proof (cases "point c = 60 \<or> point c = 10")
      case True
      then show ?thesis using n62 by (simp add: qd_angle_bad_def scalar_of_01s)
    next
      case bad: False
      have nb: "\<not> qd_angle_bad c" using bad by (simp add: qd_angle_bad_def)
      show ?thesis
      proof (cases "point c = 92")
        case esc: True
        show ?thesis
        proof (cases cs)
          case Nil
          then show ?thesis using n62 bad esc nb by (simp add: scalar_of_01s)
        next
          case (Cons d ds)
          show ?thesis
          proof (cases "ascii_punct d")
            case True
            then show ?thesis using n62 bad esc nb Cons 2(1) by simp
          next
            case False
            then show ?thesis using n62 bad esc nb Cons 2(2) by simp
          qed
        qed
      next
        case n92: False
        then show ?thesis using n62 bad nb 2(3) by simp
      qed
    qed
  qed
qed

lemma qd_angle_rd_cases:
  "qd_angle xs = (case xs of c # cs \<Rightarrow> if point c = 60 then rd_angle [] cs else None | [] \<Rightarrow> None)"
  by (cases xs) (simp_all add: qd_angle_def qd_body_def rd_angle_walk_cases split: prod.splits)

lemma rd_angle_split:
  assumes "rd_angle [] cs = Some (d, r)"
  shows "cs = d @ scalar_of 62 # r"
proof -
  obtain fl a r' where w: "qd_walk 62 qd_angle_bad [] cs = (fl, a, r')"
    by (cases "qd_walk 62 qd_angle_bad [] cs") auto
  have ok: "fl = [scalar_of 1]" "d = rev a" "r = r'"
    using assms w by (simp add: rd_angle_walk_cases split: if_splits)+
  obtain c where c: "point c = 62" "rev a @ c # r' = cs"
    using qd_walk_split[OF w] ok(1) by auto
  have "c = scalar_of 62" using c(1) by (metis scalar_of_point)
  then show ?thesis using ok c(2) by simp
qed

subsection \<open>Bare reader\<close>

lemma rd_bare_split:
  "rd_bare m acc cs = Some (d, r) \<Longrightarrow> rev acc @ cs = d @ r"
proof (induction m acc cs rule: rd_bare.induct)
  case (1 n acc)
  then show ?case by (simp split: if_splits)
next
  case (2 n acc c cs)
  then show ?case
    by (auto simp del: rd_bare.simps(2) simp: rd_bare.simps(2)[of n acc c cs]
        split: if_splits list.splits nat.splits)
qed

subsection \<open>The merged reader\<close>

definition dd_spec :: "bool \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "dd_spec defmode xs = (if defmode then rd_def_dest xs else rd_dest xs)"

definition dd_target :: "bool \<Rightarrow> source \<Rightarrow> (dd_lane, scalar) store" where
  "dd_target defmode xs = (case dd_spec defmode xs of
      Some (d, r) \<Rightarrow> dd_store r (rev d) [scalar_of 1] []
    | None \<Rightarrow> dd_init xs)"

lemma dd_spec_angled:
  assumes "xs = u # cs" "point u = 60"
  shows "dd_spec dm xs = rd_angle [] cs"
  using assms by (simp add: dd_spec_def rd_dest_def rd_def_dest_def)

lemma dd_spec_bare_plain:
  assumes "\<not> dd_angled xs"
  shows "dd_spec False xs = rd_bare 0 [] xs"
  using assms by (cases xs) (simp_all add: dd_spec_def rd_dest_def dd_angled_def)

lemma dd_spec_bare_def:
  assumes "\<not> dd_angled xs"
  shows "dd_spec True xs = (case rd_bare 0 [] xs of Some ([], _) \<Rightarrow> None | x \<Rightarrow> x)"
  using assms by (cases xs) (simp_all add: dd_spec_def rd_def_dest_def dd_angled_def)

lemma dd_spec_split:
  assumes "dd_spec dm xs = Some (d, r)"
  shows "xs = (if dd_angled xs then [scalar_of 60] @ d @ [scalar_of 62] else d) @ r"
proof (cases "dd_angled xs")
  case True
  then obtain u cs where xs: "xs = u # cs" "point u = 60" by (cases xs) (simp_all add: dd_angled_def)
  have "cs = d @ scalar_of 62 # r"
    by (rule rd_angle_split) (use assms dd_spec_angled[OF xs] in simp)
  moreover have "u = scalar_of 60" using xs(2) by (metis scalar_of_point)
  ultimately show ?thesis using xs True by simp
next
  case False
  note nang = False
  have "rd_bare 0 [] xs = Some (d, r)"
  proof (cases dm)
    case True
    then show ?thesis using assms dd_spec_bare_def[OF nang]
      by (auto split: option.splits list.splits)
  next
    case False
    then show ?thesis using assms dd_spec_bare_plain[OF nang] by simp
  qed
  then have "xs = d @ r" using rd_bare_split[of 0 "[]" xs d r] by simp
  then show ?thesis using False by simp
qed

subsection \<open>Bare run on the bank\<close>

lemma dd_bare_target:
  assumes "0 < n" "length xs \<le> n"
  shows "derives n dd_bare (dd_init xs) []
    (case rd_bare 0 [] xs of Some (d, r) \<Rightarrow> dd_store r (rev d) [scalar_of 1] [] | None \<Rightarrow> dd_init xs)"
proof -
  note run = dd_bare_derives[OF bare_scan_agreement[OF assms]]
  show ?thesis
  proof (cases "rd_bare 0 [] xs")
    case None
    have "(\<lambda>j. ((\<lambda>_. [])(BareSrc := xs)) (dd_to_bare j)) = dd_init xs"
      by (rule ext) (case_tac j, simp_all add: dd_init_def)
    then show ?thesis using run None by simp
  next
    case (Some pr)
    obtain d r where pr: "pr = (d, r)" by (cases pr)
    have "(\<lambda>j. ((\<lambda>_. [])(BareSrc := r, BareOut := rev d, BareFlag := [scalar_of 1])) (dd_to_bare j)) =
        dd_store r (rev d) [scalar_of 1] []"
      by (rule ext) (case_tac j, simp_all add: dd_store_def)
    then show ?thesis using run Some pr by simp
  qed
qed

lemma dd_bare_part_target:
  assumes "0 < n" "length xs \<le> n" "\<not> dd_angled xs"
  shows "derives n (dd_bare_part dm) (dd_init xs) [] (dd_target dm xs)"
proof (cases dm)
  case False
  have "derives n (dd_bare_part False) (dd_init xs) [] (dd_target False xs)"
    by (rule dd_bare_part_plain) (use dd_bare_target[OF assms(1,2)] dd_spec_bare_plain[OF assms(3)]
      in \<open>simp add: dd_target_def\<close>)
  then show ?thesis using False by simp
next
  case True
  note bt = dd_bare_target[OF assms(1,2)]
  show ?thesis
  proof (cases "rd_bare 0 [] xs")
    case None
    have "derives n (dd_bare_part True) (dd_init xs) [] (dd_init xs)"
      by (rule dd_bare_part_keep) (use bt None in \<open>simp_all add: dd_init_def\<close>)
    then show ?thesis using None True dd_spec_bare_def[OF assms(3)]
      by (simp add: dd_target_def)
  next
    case (Some pr)
    obtain d r where pr: "pr = (d, r)" by (cases pr)
    have rd: "rd_bare 0 [] xs = Some (d, r)" using Some pr by simp
    have bt': "derives n dd_bare (dd_init xs) [] (dd_store r (rev d) [scalar_of 1] [])"
      using bt rd by simp
    show ?thesis
    proof (cases d)
      case Nil
      have rxs: "r = xs" using rd_bare_split[OF rd] Nil by simp
      have "derives n (dd_bare_part True) (dd_init xs) []
          ((dd_store r (rev d) [scalar_of 1] [])(DdFlag := []))"
        by (rule dd_bare_part_drop[OF bt']) (simp_all add: Nil)
      moreover have "(dd_store r (rev d) [scalar_of 1] [])(DdFlag := []) = dd_init xs"
        using Nil rxs by (simp add: dd_store_flag dd_init_def)
      ultimately show ?thesis using True dd_spec_bare_def[OF assms(3)] rd Nil
        by (simp add: dd_target_def)
    next
      case (Cons e es)
      have "derives n (dd_bare_part True) (dd_init xs) [] (dd_store r (rev d) [scalar_of 1] [])"
        by (rule dd_bare_part_keep[OF bt']) (use Cons in simp)
      then show ?thesis using True dd_spec_bare_def[OF assms(3)] rd Cons
        by (simp add: dd_target_def)
    qed
  qed
qed

subsection \<open>Pointy run on the bank\<close>

lemma dd_angle_target:
  assumes "0 < n" "length xs \<le> n" "xs = u # cs" "point u = 60"
  shows "derives n dd_angle (dd_init xs) [] (dd_target dm xs)"
proof -
  have run: "derives n qd_angle_phrase (qd_input xs) [] (qd_result (qd_input xs) (qd_angle xs))"
    using qd_angle_derives[of n "qd_input xs"] assms by (simp add: qd_input_def qd_blank_def)
  have ang: "qd_angle xs = rd_angle [] cs" using assms by (simp add: qd_angle_rd_cases)
  note spec = dd_spec_angled[OF assms(3,4), of dm]
  show ?thesis
  proof (cases "rd_angle [] cs")
    case None
    have "(\<lambda>j. qd_result (qd_input xs) None (dd_to_qd j)) = dd_init xs"
      by (rule ext) (case_tac j, simp_all add: dd_init_def qd_input_def qd_blank_def)
    then show ?thesis using dd_angle_derives[OF run] ang None spec by (simp add: dd_target_def)
  next
    case (Some pr)
    obtain d r where pr: "pr = (d, r)" by (cases pr)
    have "(\<lambda>j. qd_result (qd_input xs) (Some (d, r)) (dd_to_qd j)) =
        dd_store r (rev d) [scalar_of 1] []"
      by (rule ext) (case_tac j, simp_all add: dd_store_def qd_input_def qd_blank_def)
    then show ?thesis using dd_angle_derives[OF run] ang Some pr spec by (simp add: dd_target_def)
  qed
qed

subsection \<open>Agreement theorems\<close>

theorem dd_dest_agreement:
  assumes "0 < n" "length xs \<le> n"
  shows "derives n (dd_dest dm) (dd_init xs) [] (dd_target dm xs)"
proof (cases xs)
  case Nil
  have "\<not> dd_angled xs" using Nil by (simp add: dd_angled_def)
  then show ?thesis using Nil dd_dest_nil[OF _ dd_bare_part_target[OF assms]] by (simp add: dd_init_def)
next
  case (Cons u cs)
  show ?thesis
  proof (cases "point u = 60")
    case True
    show ?thesis
      by (rule dd_dest_angle[OF _ True dd_angle_target[OF assms Cons True]]) (use Cons in \<open>simp add: dd_init_def\<close>)
  next
    case False
    then have "\<not> dd_angled xs" using Cons by (simp add: dd_angled_def)
    show ?thesis
      by (rule dd_dest_bare[OF _ False dd_bare_part_target[OF assms \<open>\<not> dd_angled xs\<close>]])
        (use Cons in \<open>simp add: dd_init_def\<close>)
  qed
qed

corollary dd_dest_success:
  assumes "0 < n" "length xs \<le> n" "dd_spec dm xs = Some (d, r)"
  shows "derives n (dd_dest dm) (dd_init xs) [] (dd_store r (rev d) [scalar_of 1] [])"
  using dd_dest_agreement[OF assms(1,2), of dm] assms(3) by (simp add: dd_target_def)

corollary dd_dest_failure:
  assumes "0 < n" "length xs \<le> n" "dd_spec dm xs = None"
  shows "derives n (dd_dest dm) (dd_init xs) [] (dd_init xs)"
  using dd_dest_agreement[OF assms(1,2), of dm] assms(3) by (simp add: dd_target_def)

theorem dd_restore:
  assumes "0 < n" "length xs \<le> n" "dd_spec dm xs = Some (d, r)"
  shows "derives n (dd_undo (dd_angled xs)) (dd_store r (rev d) [scalar_of 1] []) [] (dd_init xs)"
  by (rule dd_undo_derives[OF assms(1,2) dd_spec_split[OF assms(3)]])

theorem dd_dest_roundtrip:
  assumes "0 < n" "length xs \<le> n" "dd_spec dm xs = Some (d, r)"
  shows "derives n (dd_dest dm ;; dd_undo (dd_angled xs)) (dd_init xs) [] (dd_init xs)"
  by (rule derives_seq0[OF dd_dest_success[OF assms] dd_restore[OF assms]])

end
