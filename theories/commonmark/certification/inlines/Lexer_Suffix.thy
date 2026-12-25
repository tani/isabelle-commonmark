theory Lexer_Suffix
  imports CommonMark_Lexical.Lexeme_Weight_Bound
begin

lemma cvi_close_run_suffix:
  "cvi_close_run n acc xs = Some (body, r) \<Longrightarrow> \<exists>u. xs = u @ r"
proof (induction n acc xs rule: cvi_close_run.induct)
  case (1 n acc)
  then show ?case by simp
next
  case (2 n acc c cs)
  show ?case
  proof (cases "c = cvi_tick")
    case True
    let ?k = "length (takeWhile (\<lambda>x. x = cvi_tick) (c # cs))"
    let ?w = "dropWhile (\<lambda>x. x = cvi_tick) (c # cs)"
    have cut: "\<exists>u. c # cs = u @ ?w" by (rule sfx_dropWhile)
    show ?thesis
    proof (cases "?k = n")
      case True
      then have "r = ?w" using "2.prems" \<open>c = cvi_tick\<close> by (simp add: Let_def)
      with cut show ?thesis by simp
    next
      case False
      have rec: "cvi_close_run n (replicate ?k cvi_tick @ acc) ?w = Some (body,r)"
        using "2.prems" True False by (simp add: Let_def)
      show ?thesis by (rule sfx_trans[OF cut "2.IH"(1)[OF True refl refl False rec]])
    qed
  next
    case False
    then have rec: "cvi_close_run n (c # acc) cs = Some (body,r)" using "2.prems" by simp
    show ?thesis by (rule sfx_cons[OF "2.IH"(2)[OF False rec]])
  qed
qed

lemma cvi_autolink_suffix:
  assumes "cvi_autolink s = Some (dest, body, r)"
  shows "\<exists>u. s = u @ r"
proof -
  obtain c cs d where "s = c # cs" "dropWhile (\<lambda>x. x \<noteq> cvi_gt) cs = d # r"
    using assms by (auto simp: cvi_autolink_def Let_def split: list.splits if_splits)
  then show ?thesis using takeWhile_dropWhile_id[of "\<lambda>x. x \<noteq> cvi_gt" cs]
    by (metis append_Cons append_Nil append_assoc)
qed

lemma cvi_html_suffix:
  "html_token s = Some (body,r) \<Longrightarrow> \<exists>u. s = u @ r"
  using html_token_consumes(1) by blast

lemma sfx_dropWhile_cons:
  "dropWhile P s = c # r \<Longrightarrow> \<exists>u. s = u @ dropWhile P r"
proof -
  assume d: "dropWhile P s = c # r"
  have "s = takeWhile P s @ c # r" using takeWhile_dropWhile_id[of P s] d by simp
  also have "\<dots> = (takeWhile P s @ [c] @ takeWhile P r) @ dropWhile P r"
    using takeWhile_dropWhile_id[of P r] by simp
  finally show "\<exists>u. s = u @ dropWhile P r" by blast
qed

lemma cvi_lex_suffix:
  assumes lex: "cvi_lex q s = (ps, q1, r1)"
  shows "\<exists>u. s = u @ r1"
proof (cases s)
  case Nil
  with lex show ?thesis by (simp add: cvi_lex_def)
next
  case (Cons c r)
  show ?thesis
  proof (cases "c = cvi_tick")
    case True
    let ?n = "length (takeWhile (\<lambda>x. x = cvi_tick) s)"
    let ?d = "dropWhile (\<lambda>x. x = cvi_tick) s"
    have scan: "cvi_lex q s = (case cvi_close_run ?n [] ?d of
        None \<Rightarrow> ([cvi_text (replicate ?n cvi_tick)], Some cvi_tick, ?d)
      | Some (body, rest) \<Rightarrow> ([Node (CodeSpan (cvi_code_text body))], Some cvi_tick, rest))"
      unfolding Cons True by (auto simp: cvi_lex_def Let_def split: option.splits prod.splits)
    show ?thesis
    proof (cases "cvi_close_run ?n [] ?d")
      case None
      with scan lex show ?thesis using sfx_dropWhile[of s "\<lambda>x. x = cvi_tick"] by simp
    next
      case (Some x)
      obtain body rest where x: "x = (body, rest)" by (cases x) auto
      have result: "cvi_close_run ?n [] ?d = Some (body, rest)" using Some x by simp
      have rest: "\<exists>u. ?d = u @ rest" by (rule cvi_close_run_suffix[OF result])
      have "\<exists>u. s = u @ rest" by (rule sfx_trans[OF sfx_dropWhile rest])
      with scan lex Some x show ?thesis by simp
    qed
  next
    case tick: False
    show ?thesis
    proof (cases "c = cvi_bslash")
      case True
      show ?thesis using lex Cons True tick
        by (auto simp: cvi_lex_def Let_def split: list.splits if_splits
            intro: sfx_cons sfx_dropWhile)
    next
      case bs: False
      show ?thesis
      proof (cases "c = cvi_amp")
        case True
        show ?thesis using lex Cons True tick bs
          by (auto simp: cvi_lex_def Let_def simp del: entity_at.simps
              split: option.splits prod.splits dest: entity_at_extent
              intro: sfx_cons)
      next
        case amp: False
        show ?thesis
        proof (cases "c = cvi_lt")
          case True
          show ?thesis using lex Cons True tick bs amp
            by (auto simp: cvi_lex_def Let_def simp del: entity_at.simps
                split: option.splits prod.splits dest: cvi_autolink_suffix cvi_html_suffix
                intro: sfx_cons)
        next
          case lt: False
          have shape: "r1 = [] \<or> r1 = r \<or> r1 = dropWhile (\<lambda>x. x = c) s \<or>
              (\<exists>d t. dropWhile horizontal s = d # t \<and> r1 = dropWhile horizontal t)"
            using lex Cons tick bs amp lt
            by (auto simp: cvi_lex_def Let_def simp del: entity_at.simps dropWhile.simps takeWhile.simps
                split: list.splits if_splits)
          show ?thesis using shape Cons
            by (blast intro: sfx_dropWhile sfx_dropWhile_cons sfx_cons)
        qed
      qed
    qed
  qed
qed


end
