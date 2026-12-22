theory Match_Reference
  imports Match_Decode CommonMark_Convert.Convert_Reference CommonMark_Spec.Spec_Reference
begin

section \<open>Correspondence of the reference stage with the specification\<close>

text \<open>Every converter scanner computes exactly the corresponding lexical
  predicate of the specification (equal as functions); the relational statements
  about definitions and link tails then follow stage by stage.\<close>

subsection \<open>Whitespace\<close>

lemma mr_gap_b: "rd_gap_b s = dropWhile horizontal s"
  by (induction s) auto

lemma mr_gap_a: "rd_gap_a s = ref_ws s"
proof (induction s)
  case Nil
  then show ?case by (simp add: ref_ws_def)
next
  case (Cons c cs)
  show ?case
  proof (cases "horizontal c")
    case True
    then show ?thesis using Cons by (simp add: ref_ws_def)
  next
    case False
    then have "point c \<noteq> 10 \<Longrightarrow> ?thesis" by (simp add: ref_ws_def ref_lf_def)
    moreover have "point c = 10 \<Longrightarrow> ?thesis"
      using False by (simp add: ref_ws_def ref_lf_def mr_gap_b)
    ultimately show ?thesis by blast
  qed
qed

lemma mr_eol: "rd_eol s = ref_eol s"
proof (induction s)
  case Nil
  then show ?case by (simp add: ref_eol_def)
next
  case (Cons c cs)
  show ?case
  proof (cases "horizontal c")
    case True
    then show ?thesis using Cons by (simp add: ref_eol_def)
  next
    case False
    then show ?thesis by (simp add: ref_eol_def ref_lf_def)
  qed
qed

lemma mr_sep: "rd_sep s \<longleftrightarrow> ref_ws s \<noteq> s"
proof (cases s)
  case Nil
  then show ?thesis by (simp add: rd_sep_def ref_ws_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "horizontal c")
    case True
    then have "ref_ws (c # cs) = ref_ws cs" by (simp add: ref_ws_def)
    then have "length (ref_ws s) < length s"
      using Cons ref_ws_length[of cs] by simp
    with True Cons show ?thesis by (auto simp: rd_sep_def)
  next
    case False
    show ?thesis
    proof (cases "point c = 10")
      case True
      then have "length (ref_ws s) < length s"
        using Cons False length_dropWhile_le[of horizontal cs]
        by (simp add: ref_ws_def ref_lf_def)
      with True Cons show ?thesis by (auto simp: rd_sep_def)
    next
      case False
      then show ?thesis using \<open>\<not> horizontal c\<close> Cons by (simp add: rd_sep_def ref_ws_def ref_lf_def)
    qed
  qed
qed

subsection \<open>Labels\<close>

lemma mr_pt_93 [simp]: "point (scalar_of 93) = 93"
  by (simp add: md_point_of scalar_valid_def)
lemma mr_pt_41 [simp]: "point (scalar_of 41) = 41"
  by (simp add: md_point_of scalar_valid_def)

definition mr_app :: "source \<Rightarrow> (source \<times> source) option \<Rightarrow> (source \<times> source) option" where
  "mr_app p x = map_option (apfst (\<lambda>l. p @ l)) x"

lemma mr_app_None [simp]: "mr_app p None = None"
  by (simp add: mr_app_def)

lemma mr_app_Some [simp]: "mr_app p (Some (l, r)) = Some (p @ l, r)"
  by (simp add: mr_app_def)

lemma mr_app_nil [simp]: "mr_app [] x = x"
  by (cases x) (auto simp: mr_app_def)

lemma mr_app_app [simp]: "mr_app p (mr_app q x) = mr_app (p @ q) x"
  by (cases x) (auto simp: mr_app_def)

lemma mr_pre_app [simp]: "ref_pre p x = mr_app p x"
  by (simp add: ref_pre_def mr_app_def)

lemma mr_label: "rd_label acc s = mr_app (rev acc) (ref_label_body s)"
proof (induction acc s rule: rd_label.induct)
  case 1
  then show ?case by simp
next
  case (2 acc c cs)
  show ?case
    unfolding rd_label.simps(2)[of acc c cs] ref_label_body.simps(2)[of c cs]
    using "2.IH"
    by (auto simp del: rd_label.simps(2) ref_label_body.simps(2) split: if_splits list.splits)
qed

lemma mr_label_ok: "rd_label_ok l = ref_label_ok l"
  by (simp add: rd_label_ok_def ref_label_ok_def list_ex_iff ref_lf_def)

lemma mr_label_scan: "rd_label_scan s = ref_label_scan s"
  by (auto simp: rd_label_scan_def ref_label_scan_def mr_label mr_label_ok
      split: list.splits option.splits prod.splits)

lemma mr_raw_ok: "rd_raw_ok raw = ref_raw_label_ok raw"
  by (simp add: rd_raw_ok_def ref_raw_label_ok_def mr_label mr_label_ok)

subsection \<open>Destinations and titles\<close>

lemma mr_angle: "rd_angle acc s = mr_app (rev acc) (ref_angle s)"
proof (induction acc s rule: rd_angle.induct)
  case 1
  then show ?case by simp
next
  case (2 acc c cs)
  show ?case
    unfolding rd_angle.simps(2)[of acc c cs] ref_angle.simps(2)[of c cs]
    using "2.IH"
    by (auto simp: ref_lf_def simp del: rd_angle.simps(2) ref_angle.simps(2) split: if_splits list.splits)
qed

lemma mr_bare: "rd_bare n acc s = mr_app (rev acc) (ref_bare n s)"
proof (induction n acc s rule: rd_bare.induct)
  case 1
  then show ?case by simp
next
  case (2 n acc c cs)
  show ?case
    unfolding rd_bare.simps(2)[of n acc c cs] ref_bare.simps(2)[of n c cs]
    using "2.IH"
    by (auto simp del: rd_bare.simps(2) ref_bare.simps(2) split: if_splits list.splits nat.splits)
qed

lemma mr_dest: "rd_dest s = ref_dest s"
  by (cases s) (simp_all add: rd_dest_def ref_dest_def mr_angle mr_bare)

lemma mr_title_body:
  "q' = point q \<Longrightarrow> rd_title_body p q' acc s = mr_app (rev acc) (ref_title_body p q s)"
proof (induction p q' acc s arbitrary: q rule: rd_title_body.induct)
  case 1
  then show ?case by simp
next
  case (2 p q' acc c cs)
  show ?case
    unfolding rd_title_body.simps(2)[of p q' acc c cs] ref_title_body.simps(2)[of p q c cs]
    using "2.IH" "2.prems"
    by (auto simp del: rd_title_body.simps(2) ref_title_body.simps(2) split: if_splits list.splits)
qed

lemma mr_horizontal_lf: "horizontal c \<Longrightarrow> \<not> ref_lf c"
  unfolding horizontal_def ref_lf_def by arith

lemma mr_blankfree_skip: "ref_blankfree (dropWhile horizontal cs) = ref_blankfree cs"
  by (induction cs) (auto simp: mr_horizontal_lf)

lemma mr_bf_case: "(case xs of [] \<Rightarrow> True | d # r \<Rightarrow> ref_blankfree (d # r)) = ref_blankfree xs"
  by (cases xs) simp_all

lemma mr_clean_both:
  "rd_clean False cs = ref_blankfree cs \<and>
   rd_clean True cs = (case dropWhile horizontal cs of
                         [] \<Rightarrow> True | d # r \<Rightarrow> \<not> ref_lf d \<and> ref_blankfree (d # r))"
proof (induction cs)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  note IH = Cons.IH
  have key: "(case dropWhile horizontal cs of [] \<Rightarrow> True | d # r \<Rightarrow> ref_blankfree (d # r))
      = ref_blankfree cs"
    by (simp only: mr_bf_case mr_blankfree_skip)
  show ?case
  proof (cases "ref_lf c")
    case True
    then have nh: "\<not> horizontal c" and lf: "point c = 10" by (auto simp: horizontal_def ref_lf_def)
    show ?thesis
    proof (cases "dropWhile horizontal cs")
      case Nil
      with key have "ref_blankfree cs" by simp
      with True nh lf IH show ?thesis by (simp add: Nil)
    next
      case (Cons d r)
      with key have "ref_blankfree (d # r) = ref_blankfree cs" by simp
      with True nh lf IH show ?thesis by (simp add: Cons)
    qed
  next
    case False
    then show ?thesis using IH
      by (cases "horizontal c") (auto simp: horizontal_def ref_lf_def)
  qed
qed

lemma mr_clean: "rd_clean False t = ref_blankfree t"
  using mr_clean_both by blast

lemma mr_title_body_41: "rd_title_body p 41 [] s = ref_title_body p (scalar_of 41) s"
  using mr_title_body[of 41 "scalar_of 41" p "[]" s] by simp

lemma mr_title_body_pt: "rd_title_body p (point q) [] s = ref_title_body p q s"
  using mr_title_body[of "point q" q p "[]" s] by simp

lemma mr_title: "rd_title s = ref_title s"
  by (auto simp: rd_title_def ref_title_def mr_clean mr_title_body_41 mr_title_body_pt
      split: list.splits option.splits if_splits)

subsection \<open>Tails and definitions\<close>

lemma mr_angle0 [simp]: "rd_angle [] s = ref_angle s"
  by (simp add: mr_angle)

lemma mr_bare0 [simp]: "rd_bare n [] s = ref_bare n s"
  by (simp add: mr_bare)

lemma mr_inline_tail: "rd_inline_tail s = ref_inline_tail s"
  by (auto simp: rd_inline_tail_def ref_inline_tail_def rd_inline_close_def Let_def
      mr_gap_a mr_sep mr_dest mr_title
      split: list.splits option.splits if_splits)

lemma mr_def_rest:
  "rd_def_rest lab d r4 =
    (let r5 = ref_ws r4 in
     case (if r5 \<noteq> r4 then ref_title r5 else None) of
       Some (t, r6) \<Rightarrow>
         (case ref_eol r6 of
            Some r7 \<Rightarrow> Some (lab, d, Some t, r7)
          | None \<Rightarrow>
              (case ref_eol r4 of Some r7 \<Rightarrow> Some (lab, d, None, r7) | None \<Rightarrow> None))
     | None \<Rightarrow> (case ref_eol r4 of Some r7 \<Rightarrow> Some (lab, d, None, r7) | None \<Rightarrow> None))"
  unfolding rd_def_rest_def Let_def
  by (simp only: mr_gap_a mr_sep mr_title mr_eol)

lemma mr_def_rest_fun:
  "rd_def_rest = (\<lambda>lab d r4.
    (let r5 = ref_ws r4 in
     case (if r5 \<noteq> r4 then ref_title r5 else None) of
       Some (t, r6) \<Rightarrow>
         (case ref_eol r6 of
            Some r7 \<Rightarrow> Some (lab, d, Some t, r7)
          | None \<Rightarrow>
              (case ref_eol r4 of Some r7 \<Rightarrow> Some (lab, d, None, r7) | None \<Rightarrow> None))
     | None \<Rightarrow> (case ref_eol r4 of Some r7 \<Rightarrow> Some (lab, d, None, r7) | None \<Rightarrow> None)))"
  by (intro ext) (rule mr_def_rest)

lemma mr_def_dest:
  "rd_def_dest r3 =
    (case r3 of
       e # r3' \<Rightarrow> if point e = 60 then ref_angle r3'
                  else (case ref_bare 0 r3 of Some ([], _) \<Rightarrow> None | x \<Rightarrow> x)
     | [] \<Rightarrow> None)"
  unfolding rd_def_dest_def
  by (cases r3) (simp_all del: rd_bare.simps ref_bare.simps rd_angle.simps ref_angle.simps)

lemma mr_def: "rd_def s = ref_def_scan s"
proof (cases "ref_label_scan s")
  case None
  then show ?thesis by (simp add: rd_def_def ref_def_scan_def mr_label_scan)
next
  case (Some x)
  obtain lab r1 where x: "x = (lab, r1)" by (cases x) auto
  show ?thesis
  proof (cases r1)
    case Nil
    with Some x show ?thesis by (simp add: rd_def_def ref_def_scan_def mr_label_scan)
  next
    case (Cons c r2)
    with Some x have a: "ref_label_scan s = Some (lab, c # r2)" by simp
    show ?thesis
      unfolding rd_def_def ref_def_scan_def mr_label_scan a
      by (cases "point c = 58")
         (simp_all only: option.case prod.case list.case if_True if_False
            mr_def_dest mr_def_rest_fun mr_gap_a Let_def simp_thms)
  qed
qed

subsection \<open>Definitions\<close>

lemma mr_decode_opt: "ref_decode_opt t u \<longleftrightarrow> u = map_option decode_markup t"
  by (cases t) (auto simp: ref_decode_opt_def decode_markup_iff)

lemma mr_entry_iff:
  "spec_label lab key \<and> spec_decode d dd \<and> ref_decode_opt t tt \<longleftrightarrow>
   (key, Target dd tt) = rd_entry lab d t"
  by (auto simp: rd_entry_def label_key_iff decode_markup_iff mr_decode_opt)

lemma mr_defs_sound:
  "spec_definitions s refs rest \<Longrightarrow> rd_defs acc s = (rev acc @ refs, rest)"
proof (induction arbitrary: acc rule: spec_definitions.induct)
  case (def_stop x)
  then show ?case by (simp add: mr_def)
next
  case (def_step x lab d t rest' key dd tt refs r)
  have "(key, Target dd tt) = rd_entry lab d t"
    using def_step.hyps(2-4) mr_entry_iff by blast
  with def_step show ?case by (simp add: mr_def)
qed

lemma mr_defs_complete:
  "rd_defs acc s = (R, rest) \<Longrightarrow> \<exists>refs. R = rev acc @ refs \<and> spec_definitions s refs rest"
proof (induction acc s arbitrary: R rest rule: rd_defs.induct)
  case (1 acc s)
  show ?case
  proof (cases "rd_def s")
    case None
    with 1(2) have "R = rev acc" "rest = s" by simp_all
    moreover from None have "ref_def_scan s = None" by (simp add: mr_def)
    ultimately show ?thesis by (auto intro: spec_definitions.def_stop)
  next
    case (Some x)
    obtain lab d t r where x: "x = (lab, d, t, r)" by (cases x) auto
    with Some have sc: "ref_def_scan s = Some (lab, d, t, r)" by (simp add: mr_def)
    from Some x 1(2) have "rd_defs (rd_entry lab d t # acc) r = (R, rest)"
      by simp
    from 1(1)[OF Some x[symmetric] refl refl this]
    obtain refs where refs: "R = rev (rd_entry lab d t # acc) @ refs"
      "spec_definitions r refs rest" by auto
    obtain key tgt where e: "rd_entry lab d t = (key, tgt)" by (cases "rd_entry lab d t")
    then obtain dd tt where tg: "tgt = Target dd tt" by (cases tgt)
    from e tg have "(key, Target dd tt) = rd_entry lab d t" by simp
    then have "spec_label lab key" "spec_decode d dd" "ref_decode_opt t tt"
      using mr_entry_iff by blast+
    with sc refs(2) have "spec_definitions s ((key, tgt) # refs) rest"
      using tg by (auto intro: spec_definitions.def_step)
    with refs(1) e show ?thesis by auto
  qed
qed

theorem read_defs_iff:
  "spec_definitions s refs rest \<longleftrightarrow> read_defs s = (refs, rest)"
proof
  assume h: "spec_definitions s refs rest"
  show "read_defs s = (refs, rest)"
    unfolding read_defs_def using mr_defs_sound[OF h, of "[]"]
    by (simp only: rev.simps append_Nil)
next
  assume h: "read_defs s = (refs, rest)"
  then have "rd_defs [] s = (refs, rest)" by (simp only: read_defs_def)
  from mr_defs_complete[OF this] show "spec_definitions s refs rest"
    by (auto simp only: rev.simps append_Nil)
qed

subsection \<open>Link tails\<close>

lemma mr_pt_91 [simp]: "point (scalar_of 91) = 91"
  by (simp add: md_point_of scalar_valid_def)

lemma mr_label_scan_nonempty: "ref_label_scan s = Some (l, r) \<Longrightarrow> l \<noteq> []"
  by (auto simp: ref_label_scan_def ref_label_ok_def split: list.splits if_splits option.splits prod.splits)

lemma mr_follow_brk:
  assumes "point c = 91" "point d = 93"
  shows "ref_follow (c # d # r) = Some ([], r)" "ref_label_scan (c # d # r) = None"
proof -
  show "ref_follow (c # d # r) = Some ([], r)" using assms by (simp add: ref_follow_def)
  show "ref_label_scan (c # d # r) = None"
    using assms by (simp add: ref_label_scan_def ref_label_ok_def)
qed

lemma mr_follow_nobrk:
  assumes "\<not> (\<exists>c d r. s = c # d # r \<and> point c = 91 \<and> point d = 93)"
  shows "ref_follow s = ref_label_scan s"
proof (cases s)
  case Nil
  then show ?thesis by (simp add: ref_follow_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases cs)
    case Nil
    with Cons show ?thesis by (simp add: ref_follow_def)
  next
    case (Cons d r)
    with \<open>s = c # cs\<close> assms show ?thesis by (auto simp: ref_follow_def)
  qed
qed

lemma mr_reference_eq:
  "rd_reference refs raw after =
    (case ref_follow after of
       Some (l, r) \<Rightarrow>
         if l = [] then (if ref_raw_label_ok raw then rd_lookup refs raw r else None)
         else rd_lookup refs l r
     | None \<Rightarrow> if ref_raw_label_ok raw then rd_lookup refs raw after else None)"
proof (cases "\<exists>c d r. after = c # d # r \<and> point c = 91 \<and> point d = 93")
  case True
  then obtain c d r where a: "after = c # d # r" "point c = 91" "point d = 93" by blast
  show ?thesis using a mr_follow_brk[of c d r]
    by (simp add: rd_reference_def mr_raw_ok)
next
  case False
  then have f: "ref_follow after = ref_label_scan after" by (rule mr_follow_nobrk)
  show ?thesis
  proof (cases after)
    case Nil
    then show ?thesis using f
      by (simp add: rd_reference_def mr_label_scan mr_raw_ok ref_label_scan_def)
  next
    case (Cons c r1)
    show ?thesis
    proof (cases r1)
      case Nil
      with Cons f show ?thesis
        by (auto simp: rd_reference_def mr_label_scan mr_raw_ok dest: mr_label_scan_nonempty
            split: option.splits prod.splits)
    next
      case (Cons d r)
      with \<open>after = c # r1\<close> False f show ?thesis
        by (auto simp: rd_reference_def mr_label_scan mr_raw_ok dest: mr_label_scan_nonempty
            split: option.splits prod.splits)
    qed
  qed
qed

lemma mr_lookup_iff:
  "rd_lookup refs lab r = Some (t, rest) \<longleftrightarrow>
   r = rest \<and> spec_first refs (label_key lab) t"
  by (auto simp: rd_lookup_def find_target_iff)

lemma mr_tail_sound:
  "spec_link_tail refs raw after t rest \<Longrightarrow> read_tail refs raw after = Some (t, rest)"
proof (induction rule: spec_link_tail.induct)
  case (tail_inline after d t rest dd tt refs raw)
  then show ?case
    by (simp add: read_tail_def mr_inline_tail decode_markup_iff mr_decode_opt)
next
  case (tail_full after lab rest key refs tgt raw)
  have nb: "ref_follow after = ref_label_scan after"
    by (rule mr_follow_nobrk) (use tail_full(2) in \<open>auto simp: mr_follow_brk(2)\<close>)
  show ?case
    using tail_full nb mr_label_scan_nonempty[of after]
    by (auto simp: read_tail_def mr_inline_tail mr_reference_eq mr_lookup_iff label_key_iff)
next
  case (tail_collapsed after rest raw key refs tgt)
  then show ?case
    by (auto simp: read_tail_def mr_inline_tail mr_reference_eq mr_lookup_iff label_key_iff)
next
  case (tail_shortcut after raw key refs tgt)
  then show ?case
    by (auto simp: read_tail_def mr_inline_tail mr_reference_eq mr_lookup_iff label_key_iff)
qed

lemma mr_tail_complete:
  assumes "read_tail refs raw after = Some (t, rest)"
  shows "spec_link_tail refs raw after t rest"
proof (cases "ref_inline_tail after")
  case (Some x)
  obtain d tt r where x: "x = (d, tt, r)" by (cases x) auto
  from assms Some x have t: "t = Target (decode_markup d) (map_option decode_markup tt)" "rest = r"
    by (simp_all add: read_tail_def mr_inline_tail)
  show ?thesis
    using Some x t
    by (auto intro!: tail_inline simp: decode_markup_iff mr_decode_opt)
next
  case noinline: None
  with assms have ref: "rd_reference refs raw after = Some (t, rest)"
    by (simp add: read_tail_def mr_inline_tail)
  show ?thesis
  proof (cases "ref_follow after")
    case nofollow: None
    with ref have ok: "ref_raw_label_ok raw" and lk: "rd_lookup refs raw after = Some (t, rest)"
      by (auto simp: mr_reference_eq split: if_splits)
    from lk have "rest = after" "spec_first refs (label_key raw) t" by (simp_all add: mr_lookup_iff)
    with noinline nofollow ok show ?thesis
      by (auto intro!: tail_shortcut simp: label_key_iff)
  next
    case (Some y)
    obtain l r where y: "y = (l, r)" by (cases y) auto
    show ?thesis
    proof (cases "l = []")
      case True
      with ref Some y have ok: "ref_raw_label_ok raw" and lk: "rd_lookup refs raw r = Some (t, rest)"
        by (auto simp: mr_reference_eq split: if_splits)
      from lk have "r = rest" "spec_first refs (label_key raw) t" by (simp_all add: mr_lookup_iff)
      with noinline Some y True ok show ?thesis
        by (auto intro!: tail_collapsed simp: label_key_iff)
    next
      case False
      with ref Some y have lk: "rd_lookup refs l r = Some (t, rest)"
        by (auto simp: mr_reference_eq)
      from lk have "r = rest" "spec_first refs (label_key l) t" by (simp_all add: mr_lookup_iff)
      have nb: "\<not> (\<exists>c d r'. after = c # d # r' \<and> point c = 91 \<and> point d = 93)"
        using Some y False by (auto simp: mr_follow_brk(1))
      then have "ref_follow after = ref_label_scan after" by (rule mr_follow_nobrk)
      with Some y have "ref_label_scan after = Some (l, rest)" using \<open>r = rest\<close> by simp
      with noinline \<open>spec_first refs (label_key l) t\<close> show ?thesis
        by (auto intro!: tail_full simp: label_key_iff)
    qed
  qed
qed

theorem read_tail_iff:
  "spec_link_tail refs raw after t rest \<longleftrightarrow> read_tail refs raw after = Some (t, rest)"
  using mr_tail_sound mr_tail_complete by blast

end
