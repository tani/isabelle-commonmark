theory Label_Agreement
  imports CommonMark_Tape.Tape_Label Match_Reference
begin

section \<open>Correspondence of bounded label lookahead\<close>

lemma pre_one: "map_option (\<lambda>(l,r). (c # l,r)) x = ref_pre [c] x"
  by (cases x) (auto simp: ref_pre_def split: prod.splits)
lemma pre_two: "map_option (\<lambda>(l,r). (c # d # l,r)) x = ref_pre [c,d] x"
  by (cases x) (auto simp: ref_pre_def split: prod.splits)

lemma label_body_ref: "label_body xs = ref_label_body xs"
proof (induction xs rule: label_body.induct)
  case 1 then show ?case by simp
next
  case (2 c cs)
  show ?case
    unfolding label_body.simps(2)[of c cs] ref_label_body.simps(2)[of c cs]
    using "2.IH"
    by (auto simp del: label_body.simps(2) ref_label_body.simps(2)
        simp: pre_one pre_two split: if_splits list.splits option.splits prod.splits)
qed

lemma label_blank_lk: "label_blank c = lk_blank c"
  by (simp add: lk_blank_def point_inject[symmetric])

lemma collapse_pending:
  "collapse_key True True xs =
    (if collapse_key False False xs = [] then []
     else scalar_of 32 # collapse_key False False xs)"
  by (induction xs) (auto split: if_splits)

lemma collapse_blanks:
  assumes "list_all label_blank p"
  shows "collapse_key seen pending (p @ xs) =
    collapse_key seen (pending \<or> (seen \<and> p \<noteq> [])) xs"
  using assms by (cases seen; induction p arbitrary: pending) auto

lemma collapse_word_tail:
  "list_all (\<lambda>c. \<not> label_blank c) w \<Longrightarrow>
   collapse_key True False (w @ xs) = w @ collapse_key True False xs"
  by (induction w) auto

lemma collapse_word:
  assumes "w \<noteq> []" "list_all (\<lambda>c. \<not> label_blank c) w"
  shows "collapse_key seen pending (w @ xs) =
    (if pending then [scalar_of 32] else []) @ w @ collapse_key True False xs"
  using assms by (cases w) (auto simp: collapse_word_tail)

lemma split_join_nonempty:
  "spec_label_split xs ws \<Longrightarrow> ws \<noteq> [] \<Longrightarrow> spec_label_join ws \<noteq> []"
proof (induction rule: spec_label_split.induct)
  case (spec_label_split_word p w r ws)
  then show ?case by (cases ws) auto
qed simp

lemma collapse_after_boundary:
  assumes "xs = [] \<or> (\<exists>c cs. xs = c # cs \<and> label_blank c)"
  shows "collapse_key True False xs =
    (if collapse_key False False xs = [] then []
     else scalar_of 32 # collapse_key False False xs)"
  using assms collapse_pending by (cases xs) auto

lemma collapse_split:
  "spec_label_split xs ws \<Longrightarrow> collapse_key False False xs = spec_label_join ws"
proof (induction rule: spec_label_split.induct)
  case (spec_label_split_blank xs)
  then have "list_all label_blank xs" by (auto simp only: list_all_iff label_blank_lk md_blank_iff)
  from collapse_blanks[OF this, of False False "[]"]
  show ?case by simp
next
  case (spec_label_split_word p w r ws)
  have pb: "list_all label_blank p"
    using spec_label_split_word.hyps(1) by (auto simp only: list_all_iff label_blank_lk md_blank_iff)
  have wb: "list_all (\<lambda>c. \<not> label_blank c) w"
    using spec_label_split_word.hyps(3) by (auto simp only: list_all_iff label_blank_lk md_blank_iff)
  have boundary: "r = [] \<or> (\<exists>c cs. r = c # cs \<and> label_blank c)"
    using spec_label_split_word.hyps(4) by (auto simp only: list_all_iff label_blank_lk md_blank_iff)
  have n: "ws \<noteq> [] \<Longrightarrow> spec_label_join ws \<noteq> []"
    using spec_label_split_word.hyps(5) by (rule split_join_nonempty)
  show ?case
    using collapse_blanks[OF pb, of False False "w @ r"]
      collapse_word[OF spec_label_split_word.hyps(2) wb, of False False r]
      collapse_after_boundary[OF boundary] spec_label_split_word.IH n
    by (cases ws) auto
qed

theorem fold_key_agrees: "fold_key xs = label_key xs"
  unfolding fold_key_def label_key_def
  using collapse_split[OF md_label_split_words, of "concat (map full_fold xs)"]
  by (simp add: md_join_eq)

lemma label_body_append:
  "label_body xs = Some (l,r) \<Longrightarrow> label_body (xs @ suffix) = Some (l, r @ suffix)"
proof (induction xs arbitrary: l r rule: label_body.induct)
  case 1 then show ?case by simp
next
  case (2 c cs)
  show ?case using "2.prems" "2.IH"
    by (simp only: append_Cons label_body.simps(2)[of c cs]
        label_body.simps(2)[of c "cs @ suffix"];
        auto simp del: label_body.simps(2) split: if_splits list.splits option.splits prod.splits)
qed

lemma label_body_extent:
  "label_body xs = Some (l,r) \<Longrightarrow> xs = l @ scalar_of 93 # r"
  by (simp add: label_body_ref ref_label_extent)

lemma label_decision_full:
  "label_decision xs = map_option (\<lambda>(l,r). (label_key l, length xs - length r)) (rd_label_scan xs)"
  by (auto simp: label_decision_def mr_label_scan ref_label_scan_def ref_label_ok_def
      label_body_ref fold_key_agrees ref_lf_def
      split: list.splits option.splits prod.splits if_splits)

lemma label_backslash_closed:
  assumes "point c = 92" "\<not> ascii_punct d" "label_body (d # ds) = Some (a,r)"
      "label_body (a @ [scalar_of 93]) = Some (a,[])"
  shows "label_body (c # a @ [scalar_of 93]) = Some (c # a,[])"
proof -
  from label_body_extent[OF assms(3)] have ext: "d # ds = a @ scalar_of 93 # r" .
  have punct: "ascii_punct (scalar_of 93)"
    by (simp add: ascii_punct_def point_scalar_of scalar_valid_def)
  from ext assms(2) punct obtain rest where "a = d # rest"
    by (cases a) auto
  with assms show ?thesis by simp
qed

lemma label_body_closed:
  "label_body xs = Some (l,r) \<Longrightarrow> label_body (l @ [scalar_of 93]) = Some (l,[])"
proof (induction xs arbitrary: l r rule: label_body.induct)
  case 1 then show ?case by simp
next
  case (2 c cs)
  show ?case
  proof (cases "point c = 93")
    case True with "2.prems" show ?thesis
      by (simp add: point_scalar_of scalar_valid_def)
  next
    case close: False
    show ?thesis
    proof (cases "point c = 91")
      case True with close "2.prems" show ?thesis by simp
    next
      case notopen: False
      show ?thesis
      proof (cases "point c = 92")
        case slash: True
        show ?thesis
        proof (cases cs)
          case Nil with "2.prems" close notopen slash show ?thesis by simp
        next
          case (Cons d ds)
          show ?thesis
          proof (cases "ascii_punct d")
            case punct: True
            from "2.prems" close notopen slash Cons punct obtain a where
              body: "label_body ds = Some (a,r)" and l: "l = c # d # a"
              by (auto simp del: label_body.simps(2) simp: label_body.simps(2)[of c "d # ds"]
                split: option.splits prod.splits)
            have ih: "label_body (a @ [scalar_of 93]) = Some (a,[])"
              by (rule "2.IH"(1)[OF close notopen slash Cons punct body])
            show ?thesis using l close notopen slash punct ih by simp
          next
            case punct: False
            from "2.prems" close notopen slash Cons punct obtain a where
              body: "label_body cs = Some (a,r)" and l: "l = c # a"
              by (auto simp del: label_body.simps(2) simp: label_body.simps(2)[of c "d # ds"]
                split: option.splits prod.splits)
            have ih: "label_body (a @ [scalar_of 93]) = Some (a,[])"
              by (rule "2.IH"(2)[OF close notopen slash Cons punct body])
            show ?thesis using l label_backslash_closed[OF slash punct, of ds a r] body ih Cons by simp
          qed
        qed
      next
        case slash: False
        from "2.prems" close notopen slash obtain a where
          body: "label_body cs = Some (a,r)" and l: "l = c # a"
          by (auto simp del: label_body.simps(2) simp: label_body.simps(2)[of c cs]
              split: option.splits prod.splits)
        have ih: "label_body (a @ [scalar_of 93]) = Some (a,[])"
          by (rule "2.IH"(3)[OF close notopen slash body])
        show ?thesis using l close notopen slash ih by simp
      qed
    qed
  qed
qed

lemma label_decision_append:
  assumes "label_decision xs = Some (key,n)"
  shows "label_decision (xs @ suffix) = Some (key,n)"
proof -
  from assms obtain c cs l r where
    xs: "xs = c # cs" and bracket: "point c = 91" and scan: "label_body cs = Some (l,r)"
    and ok: "length l \<le> 999" "\<exists>d\<in>set l. \<not> horizontal d \<and> point d \<noteq> 10"
    and result: "key = fold_key l" "n = length xs - length r"
    by (auto simp: label_decision_def split: list.splits option.splits prod.splits if_splits)
  have extent: "cs = l @ scalar_of 93 # r" by (rule label_body_extent[OF scan])
  have scan': "label_body (cs @ suffix) = Some (l, r @ suffix)"
    by (rule label_body_append[OF scan])
  show ?thesis using xs bracket ok result extent scan'
    by (simp add: label_decision_def)
qed

lemma label_decision_bounded:
  assumes "label_decision xs = Some (key,n)"
  shows "label_decision (take 1001 xs) = Some (key,n)"
proof -
  from assms obtain c cs l r where
    xs: "xs = c # cs" and bracket: "point c = 91" and scan: "label_body cs = Some (l,r)"
    and ok: "length l \<le> 999" "\<exists>d\<in>set l. \<not> horizontal d \<and> point d \<noteq> 10"
    and result: "key = fold_key l" "n = length xs - length r"
    by (auto simp: label_decision_def split: list.splits option.splits prod.splits if_splits)
  have extent: "cs = l @ scalar_of 93 # r" by (rule label_body_extent[OF scan])
  have closed: "label_body (l @ [scalar_of 93]) = Some (l,[])"
    by (rule label_body_closed[OF scan])
  let ?p = "c # l @ [scalar_of 93]"
  have plen: "length ?p \<le> 1001" using ok by simp
  have pscan: "label_decision ?p = Some (key,n)"
    using bracket ok result xs extent closed by (simp add: label_decision_def)
  have prefix: "take (length ?p) (take 1001 xs) = ?p"
    using xs extent plen by (simp add: min_absorb1)
  have decomp: "take 1001 xs = ?p @ drop (length ?p) (take 1001 xs)"
    using prefix by (metis append_take_drop_id)
  show ?thesis
    by (subst decomp, rule label_decision_append[OF pscan])
qed

theorem label_decision_window:
  "label_decision (take 1001 xs) =
    map_option (\<lambda>(l,r). (label_key l, length xs - length r)) (rd_label_scan xs)"
proof -
  have eq: "label_decision (take 1001 xs) = label_decision xs"
  proof (cases "label_decision xs")
    case None
    show ?thesis
    proof (cases "label_decision (take 1001 xs)")
      case None then show ?thesis using \<open>label_decision xs = None\<close> by simp
    next
      case (Some pair)
      obtain key n where pair: "pair = (key,n)" by (cases pair)
      have "label_decision xs = Some (key,n)"
        using label_decision_append[of "take 1001 xs" key n "drop 1001 xs"] Some pair by simp
      with \<open>label_decision xs = None\<close> show ?thesis by simp
    qed
  next
    case (Some pair)
    obtain key n where pair: "pair = (key,n)" by (cases pair)
    from label_decision_bounded[of xs key n] Some pair show ?thesis by simp
  qed
  show ?thesis using eq label_decision_full by simp
qed

theorem label_probe_agrees_runs:
  assumes "length (s i) \<le> n" "s i = map enc xs" "\<And>c. dec (enc c) = c"
    "runs n (k (map_option (\<lambda>(l,r). (label_key l, length xs - length r))
      (rd_label_scan xs))) s out t"
  shows "runs n (label_probe i dec k) s out t"
  by (rule label_probe_runs[where s=s and i=i and n=n and enc=enc and xs=xs and dec=dec, OF assms(1-3)]) (simp add: label_decision_window assms(4))

end
