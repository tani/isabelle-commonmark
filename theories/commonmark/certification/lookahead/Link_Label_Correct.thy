theory Link_Label_Correct
  imports CommonMark_Grammar.Link_Label CommonMark_Attributes.Reference_Attributes
begin

section \<open>Bounded label lookahead agrees with the label scanner\<close>

lemma label_blank_lk: "label_blank c = lk_blank c"
  by (simp add: lk_blank_def point_inject[symmetric])

subsection \<open>Normalized keys\<close>

lemma collapse_tail:
  "collapse_key True False ys =
    takeWhile (\<lambda>c. \<not> lk_blank c) ys @ collapse_key True True (dropWhile (\<lambda>c. \<not> lk_blank c) ys)"
  by (induction ys) (auto simp del: label_blank.simps simp: label_blank_lk)

lemma collapse_pending_words:
  "collapse_key True True ys = concat (map (Cons (scalar_of 32)) (lk_words ys))"
proof (induction ys rule: length_induct)
  case (1 ys)
  show ?case
  proof (cases ys)
    case Nil then show ?thesis by simp
  next
    case (Cons c cs)
    show ?thesis
    proof (cases "lk_blank c")
      case True
      have lt: "length cs < length ys" using Cons by simp
      show ?thesis using Cons True 1[rule_format, OF lt]
        by (simp del: label_blank.simps add: label_blank_lk)
    next
      case False
      let ?d = "dropWhile (\<lambda>x. \<not> lk_blank x) cs"
      have lt: "length ?d < length ys" using Cons by (simp add: length_dropWhile_le less_Suc_eq_le)
      show ?thesis using False Cons 1[rule_format, OF lt] collapse_tail[of cs]
        by (simp del: label_blank.simps add: label_blank_lk)
    qed
  qed
qed

lemma collapse_words: "collapse_key False False ys = lk_join (lk_words ys)"
proof (induction ys)
  case Nil then show ?case by (simp add: lk_join_def)
next
  case (Cons c cs)
  show ?case
  proof (cases "lk_blank c")
    case True with Cons show ?thesis by (simp del: label_blank.simps add: label_blank_lk)
  next
    case False
    show ?thesis using False collapse_tail[of cs] collapse_pending_words[of "dropWhile (\<lambda>x. \<not> lk_blank x) cs"]
      by (simp del: label_blank.simps add: label_blank_lk lk_join_def)
  qed
qed

theorem fold_key_agrees: "fold_key xs = label_key xs"
  unfolding fold_key_def label_key_def by (rule collapse_words)

subsection \<open>Scanning\<close>

lemma map_option_cons1:
  "map_option (apfst ((@) p)) (map_option (\<lambda>(l,y). (c # l, y)) x) = map_option (apfst (\<lambda>l. p @ c # l)) x"
  by (cases x) auto

lemma map_option_cons2:
  "map_option (apfst ((@) p)) (map_option (\<lambda>(l,y). (c # d # l, y)) x) = map_option (apfst (\<lambda>l. p @ c # d # l)) x"
  by (cases x) auto

lemma rd_label_body: "rd_label acc xs = map_option (apfst (\<lambda>l. rev acc @ l)) (label_body xs)"
proof (induction acc xs rule: rd_label.induct)
  case 1 then show ?case by simp
next
  case (2 acc c cs)
  show ?case
    unfolding rd_label.simps(2)[of acc c cs] label_body.simps(2)[of c cs]
    using "2.IH"
    by (auto simp del: rd_label.simps(2) label_body.simps(2) simp: map_option_cons1 map_option_cons2 split: if_splits list.splits option.splits prod.splits)
qed

lemma label_body_extent:
  "label_body xs = Some (l,r) \<Longrightarrow> xs = l @ scalar_of 93 # r"
proof (induction xs arbitrary: l r rule: label_body.induct)
  case 1 then show ?case by simp
next
  case (2 c cs)
  show ?case
  proof (cases "point c = 93")
    case True with "2.prems" show ?thesis by (auto simp: point_inject[symmetric])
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
            show ?thesis using "2.IH"(1)[OF close notopen slash Cons punct body] l Cons by simp
          next
            case punct: False
            from "2.prems" close notopen slash Cons punct obtain a where
              body: "label_body cs = Some (a,r)" and l: "l = c # a"
              by (auto simp del: label_body.simps(2) simp: label_body.simps(2)[of c "d # ds"]
                split: option.splits prod.splits)
            show ?thesis using "2.IH"(2)[OF close notopen slash Cons punct body] l by simp
          qed
        qed
      next
        case slash: False
        from "2.prems" close notopen slash obtain a where
          body: "label_body cs = Some (a,r)" and l: "l = c # a"
          by (auto simp del: label_body.simps(2) simp: label_body.simps(2)[of c cs]
              split: option.splits prod.splits)
        show ?thesis using "2.IH"(3)[OF close notopen slash body] l by simp
      qed
    qed
  qed
qed

lemma label_decision_full:
  "label_decision xs = map_option (\<lambda>(l,r). (label_key l, length xs - length r)) (rd_label_scan xs)"
  by (auto simp: label_decision_def rd_label_scan_def rd_label_ok_def rd_label_body
      fold_key_agrees list_ex_iff split: list.splits option.splits prod.splits if_splits)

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

theorem label_probe_agrees_derives:
  assumes "length (s i) \<le> n" "s i = map enc xs" "\<And>c. dec (enc c) = c"
    "derives n (k (map_option (\<lambda>(l,r). (label_key l, length xs - length r))
      (rd_label_scan xs))) s out t"
  shows "derives n (label_probe i dec k) s out t"
  by (rule label_probe_derives[where s=s and i=i and n=n and enc=enc and xs=xs and dec=dec, OF assms(1-3)]) (simp add: label_decision_window assms(4))

end
