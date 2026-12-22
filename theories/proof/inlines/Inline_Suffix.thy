theory Inline_Suffix
  imports Correspondence.Extent Correspondence.Reference Correspondence.CodeSpan Correspondence.Autolinks Correspondence.HTML
begin

lemma read_tail_suffix:
  "read_tail refs raw after = Some (t, rest) \<Longrightarrow> \<exists>u. after = u @ rest"
  by (rule word_tail_link) (rule mr_tail_complete)

lemma cvi_close_run_suffix:
  assumes "0 < n" "cvi_close_run n acc xs = Some (body, r)"
  shows "\<exists>u. xs = u @ r"
  using assms close_run_iff[of n acc xs body r]
  unfolding tick_first_def tick_candidate_def by (auto; metis append_assoc append_Cons append_Nil)

lemma cvi_autolink_suffix:
  "cvi_autolink s = Some (dest, body, r) \<Longrightarrow> \<exists>u. s = u @ r"
proof -
  assume h: "cvi_autolink s = Some (dest, body, r)"
  from h have "inl_autolink s dest body r" by (simp only: autolink_iff)
  then show "\<exists>u. s = u @ r"
    unfolding inl_autolink_def by (auto; metis append_assoc append_Cons append_Nil)
qed

lemma cvi_html_suffix:
  "html_token s = Some (body, r) \<Longrightarrow> \<exists>u. s = u @ r"
  using html_token_iff by blast

lemma cvi_entity_suffix:
  "entity_at s = Some (body, r) \<Longrightarrow> \<exists>u. s = u @ r"
  using entity_at_sound by blast


lemma word_tail_drop_cons:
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
    have pos: "0 < ?n" using Cons True by simp
    have scan: "cvi_lex q s = (case cvi_close_run ?n [] ?d of
        None \<Rightarrow> ([cvi_text (replicate ?n cvi_tick)], Some cvi_tick, ?d)
      | Some (body, rest) \<Rightarrow> ([Node (CodeSpan (cvi_code_text body))], Some cvi_tick, rest))"
      unfolding Cons True by (auto simp: cvi_lex_def Let_def split: option.splits prod.splits)
    show ?thesis
    proof (cases "cvi_close_run ?n [] ?d")
      case None
      with scan lex show ?thesis using word_tail_drop[of s "\<lambda>x. x = cvi_tick"] by simp
    next
      case (Some x)
      obtain body rest where x: "x = (body, rest)" by (cases x) auto
      have result: "cvi_close_run ?n [] ?d = Some (body, rest)" using Some x by simp
      have rest: "\<exists>u. ?d = u @ rest" by (rule cvi_close_run_suffix[OF pos result])
      have "\<exists>u. s = u @ rest" by (rule word_tail_trans[OF word_tail_drop rest])
      with scan lex Some x show ?thesis by simp
    qed
  next
    case tick: False
    show ?thesis
    proof (cases "c = cvi_bslash")
      case True
      show ?thesis using lex Cons True tick
        by (auto simp: cvi_lex_def Let_def split: list.splits if_splits
            intro: word_tail_cons word_tail_drop)
    next
      case bs: False
      show ?thesis
      proof (cases "c = cvi_amp")
        case True
        show ?thesis using lex Cons True tick bs
          by (auto simp: cvi_lex_def Let_def simp del: entity_at.simps
              split: option.splits prod.splits dest: cvi_entity_suffix
              intro: word_tail_cons)
      next
        case amp: False
        show ?thesis
        proof (cases "c = cvi_lt")
          case True
          show ?thesis using lex Cons True tick bs amp
            by (auto simp: cvi_lex_def Let_def simp del: entity_at.simps
                split: option.splits prod.splits dest: cvi_autolink_suffix cvi_html_suffix
                intro: word_tail_cons)
        next
          case lt: False
          have shape: "r1 = [] \<or> r1 = r \<or> r1 = dropWhile (\<lambda>x. x = c) s \<or>
              (\<exists>d t. dropWhile horizontal s = d # t \<and> r1 = dropWhile horizontal t)"
            using lex Cons tick bs amp lt
            by (auto simp: cvi_lex_def Let_def simp del: entity_at.simps dropWhile.simps takeWhile.simps
                split: list.splits if_splits)
          show ?thesis using shape Cons
            by (blast intro: word_tail_drop word_tail_drop_cons word_tail_cons)
        qed
      qed
    qed
  qed
qed


lemma cvi_close_suffix:
  "cvi_close refs after b acc st = (q1, r1, acc1, st1) \<Longrightarrow> \<exists>u. after = u @ r1"
  by (cases b) (auto simp: cvi_close_def Let_def split: option.splits prod.splits if_splits
      dest: read_tail_suffix)

lemma cvi_step_suffix:
  assumes h: "cvi_step refs q s acc st = (q1, r1, acc1, st1)"
  shows "\<exists>u. s = u @ r1"
proof (cases s)
  case Nil
  with h show ?thesis by (simp add: cvi_step_def)
next
  case (Cons c r)
  show ?thesis
  proof (cases "c = cvi_lbr")
    case True
    with h Cons show ?thesis by (auto simp: cvi_step_def)
  next
    case nl: False
    show ?thesis
    proof (cases "c = cvi_bang \<and> cvi_head r = Some cvi_lbr")
      case True
      then obtain t where "r = cvi_lbr # t" by (cases r) (auto simp: cvi_head_def)
      with h Cons True nl show ?thesis by (auto simp: cvi_step_def)
    next
      case nb: False
      show ?thesis
      proof (cases "c = cvi_rbr \<and> st \<noteq> []")
        case True
        with h Cons nl nb have "cvi_close refs r (hd st) acc (tl st) = (q1, r1, acc1, st1)"
          by (simp add: cvi_step_def cvi_defs)
        then show ?thesis using Cons by (blast dest: cvi_close_suffix intro: word_tail_cons)
      next
        case nr: False
        obtain ps q2 rs where lx: "cvi_lex q s = (ps, q2, rs)"
          by (cases "cvi_lex q s") (auto split: prod.splits)
        with h Cons nl nb nr have "rs = r1" by (simp add: cvi_step_def)
        with cvi_lex_suffix[OF lx] show ?thesis by simp
      qed
    qed
  qed
qed

end
