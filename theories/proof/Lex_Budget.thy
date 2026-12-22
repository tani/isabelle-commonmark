theory Lex_Budget
  imports Inline_Weight Correspondence.CodeSpan
begin

lemma cvi_code_text_length: "length (cvi_code_text s) \<le> length s"
  unfolding cvi_code_text_def Let_def
  by (cases s) (auto split: if_splits)

lemma cvi_close_run_space:
  assumes "0 < n" "cvi_close_run n [] xs = Some (body, r)"
  shows "length body + length r \<le> length xs"
  using assms(2) unfolding close_run_iff[OF assms(1)] tick_first_def tick_candidate_def
  by auto

lemma cvi_autolink_space:
  assumes "cvi_autolink s = Some (dest, body, r)"
  shows "1 + length dest + length body + 16 * length r \<le> 16 * length s"
proof -
  have split: "length (takeWhile P xs) + length (dropWhile P xs) = length xs" for P :: "scalar \<Rightarrow> bool" and xs
    by (metis length_append takeWhile_dropWhile_id)
  show ?thesis
  proof (cases s)
    case Nil with assms show ?thesis by (simp add: cvi_autolink_def)
  next
    case (Cons c xs)
    have h: "length (takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs) + length (dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs) = length xs" by (rule split)
    show ?thesis using assms h unfolding Cons cvi_autolink_def Let_def
      by (auto split: list.splits if_splits simp: ascii_def; linarith)
  qed
qed

lemma make_delims_weight [simp]: "pw rs (make_delims q c n a) = n"
  by (simp add: make_delims_def Let_def split: if_splits)

lemma cvi_lex_tick_bound:
  assumes "s = cvi_tick # xs" "cvi_lex q s = (ps, q', r)"
  shows "pw_list rs ps + 16 * length r \<le> 16 * length s"
proof -
  let ?P = "\<lambda>x. x = cvi_tick"
  let ?n = "length (takeWhile ?P s)"
  let ?rest = "dropWhile ?P s"
  have pos: "0 < ?n" using assms(1) by simp
  have part: "?n + length ?rest = length s"
    by (metis length_append takeWhile_dropWhile_id)
  have eq: "cvi_lex q s = (case cvi_close_run ?n [] ?rest of
       Some (body, r) \<Rightarrow> ([Node (CodeSpan (cvi_code_text body))], Some cvi_tick, r)
     | None \<Rightarrow> ([cvi_text (replicate ?n cvi_tick)], Some cvi_tick, ?rest))"
    unfolding assms(1) by (simp add: cvi_lex_def Let_def split: option.splits prod.splits)
  show ?thesis
  proof (cases "cvi_close_run ?n [] ?rest")
    case None
    with assms eq part show ?thesis by (simp add: cvi_text_def; linarith)
  next
    case (Some v)
    obtain b t where v: "v = (b,t)" by (cases v)
    have bound: "length b + length t \<le> length ?rest"
      by (rule cvi_close_run_space[OF pos]) (simp add: Some v)
    have len_code: "length (cvi_code_text b) \<le> length b" by (rule cvi_code_text_length)
    from assms eq Some v bound len_code part pos show ?thesis by (simp; linarith)
  qed
qed

theorem cvi_lex_bound:
  assumes lex: "cvi_lex q s = (ps,q',r)"
  shows "pw_list rs ps + 16 * length r \<le> 16 * length s"
proof (cases s)
  case Nil with lex show ?thesis by (simp add: cvi_lex_def)
next
  case (Cons c xs)
  show ?thesis
  proof (cases "c = cvi_tick")
    case True with Cons lex show ?thesis by (intro cvi_lex_tick_bound) auto
  next
    case nt: False
    have dw: "length (dropWhile P z) \<le> length z" for P :: "scalar \<Rightarrow> bool" and z
      by (rule length_dropWhile_le)
    have part: "length (takeWhile P z) + length (dropWhile P z) = length z" for P :: "scalar \<Rightarrow> bool" and z
      by (metis length_append takeWhile_dropWhile_id)
    show ?thesis
    proof (cases "c = cvi_bslash")
      case bs: True
      have eq: "cvi_lex q s = (case xs of
           d # r' \<Rightarrow> if ascii_punct d then ([cvi_text [d]], Some d, r')
             else if d = cvi_lf then ([Node HardBreak], Some cvi_lf, dropWhile horizontal r')
             else ([cvi_text [c]], Some c, xs)
         | [] \<Rightarrow> ([cvi_text [c]], Some c, []))"
        unfolding Cons bs using nt[unfolded bs] by (simp add: cvi_lex_def split: list.splits)
      have dw31: "16 * length (dropWhile horizontal z) \<le> 31 + 16 * length z" for z
        using dw[of horizontal z] by linarith
      show ?thesis using lex eq Cons
        by (auto simp: cvi_text_def dw31 split: list.splits if_splits)
    next
      case bs: False
      show ?thesis
      proof (cases "c = cvi_amp")
        case am: True
        have ent: "entity_at s = Some (a,b) \<Longrightarrow> length a \<le> 2 \<and> length b < length s" for a b
          using entity_at_bound entity_at_len by blast
        show ?thesis using lex Cons nt bs am ent
          by (auto simp: cvi_lex_def cvi_text_def Let_def simp del: entity_at.simps
              split: option.splits prod.splits; linarith)
      next
        case am: False
        show ?thesis
        proof (cases "c = cvi_lt")
          case lt: True
          have eq: "cvi_lex q s = (case cvi_autolink s of
              Some (dest,body,t) \<Rightarrow> ([Node (Link (Target dest None) [Text body])], Some cvi_gt, t)
            | None \<Rightarrow> (case html_token s of
                Some (l,t) \<Rightarrow> ([Node (RawInline l)], Some (last l), t)
              | None \<Rightarrow> ([cvi_text [c]], Some c, xs)))"
            unfolding Cons lt using nt[unfolded lt] bs[unfolded lt] am[unfolded lt] by (simp add: cvi_lex_def Let_def del: entity_at.simps split: option.splits prod.splits)
          show ?thesis
          proof (cases "cvi_autolink s")
            case (Some a)
            obtain d b t where a: "a = (d,b,t)" by (cases a) auto
            have al: "1 + length d + length b + 16 * length t \<le> 16 * length s"
              by (rule cvi_autolink_space) (simp add: Some a)
            have cost: "target_cost rs (Target d None) \<le> length d"
              using target_cost_le[of rs "Target d None"] by (simp add: local_cost_def title_cost_def)
            have result: "ps = [Node (Link (Target d None) [Text b])]" "r = t"
              using lex eq Some a by auto
            show ?thesis using al cost unfolding result by (simp; linarith)
          next
            case None
            show ?thesis
            proof (cases "html_token s")
              case (Some a)
              obtain l t where a: "a = (l,t)" by (cases a) auto
              have span: "s = l @ t" and ne: "l \<noteq> []"
                using html_token_consumes[of s l t] Some a by auto
              from lex eq None Some a span ne show ?thesis by (cases l; simp add: cvi_text_def; linarith)
            next
              case None2: None
              from lex eq None None2 Cons show ?thesis by (simp add: cvi_text_def)
            qed
          qed
        next
          case lt: False
          show ?thesis
          proof (cases "c = cvi_star \<or> c = cvi_under")
            case st: True
            show ?thesis using lex Cons nt bs am lt st part[of "\<lambda>x. x = c" s]
              by (auto simp: cvi_lex_def cvi_text_def Let_def simp del: entity_at.simps; linarith)
          next
            case st: False
            show ?thesis
            proof (cases "horizontal c \<or> c = cvi_lf")
              case hz: True
              have eq: "cvi_lex q s = (case dropWhile horizontal s of
                  [] \<Rightarrow> ([], Some c, [])
                | d # t \<Rightarrow> if d = cvi_lf
                    then ([Node (if cvi_hard (takeWhile horizontal s) then HardBreak else SoftBreak)],
                          Some cvi_lf, dropWhile horizontal t)
                    else ([cvi_text [c]], Some c, xs))"
                using Cons hz nt bs am lt st by (simp add: cvi_lex_def Let_def del: entity_at.simps)
              show ?thesis
              proof (cases "dropWhile horizontal s")
                case Nil
                with eq lex show ?thesis by simp
              next
                case (Cons d t)
                have less: "length t < length s" using Cons by (rule cvi_dropWhile_cons_length)
                have down: "length (dropWhile horizontal t) \<le> length t" by (rule dw)
                have bound: "1 + 16 * length (dropWhile horizontal t) \<le> 16 * length s"
                  using less down by linarith
                show ?thesis using eq lex Cons bound \<open>s = c # xs\<close>
                  by (auto simp: cvi_text_def split: if_splits)
              qed
            next
              case hz: False
              show ?thesis using lex Cons nt bs am lt st hz
                by (auto simp: cvi_lex_def cvi_text_def Let_def simp del: entity_at.simps)
            qed
          qed
        qed
      qed
    qed
  qed
qed

end
