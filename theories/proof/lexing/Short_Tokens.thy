theory Short_Tokens
  imports Markdown.Short_Lex Entities Convert.Inline_Parser
begin

section \<open>Short lexeme representation\<close>

fun short_piece :: "piece \<Rightarrow> piece_cell list" where
  "short_piece (Node (Text xs)) = short_text xs"
| "short_piece (Node HardBreak) = short_break"
| "short_piece _ = []"

definition short_supported :: "scalar \<Rightarrow> bool" where
  "short_supported c \<longleftrightarrow> (c = cvi_bslash \<or> c = cvi_amp \<or>
    (c \<noteq> cvi_tick \<and> c \<noteq> cvi_lt \<and> c \<noteq> cvi_star \<and> c \<noteq> cvi_under \<and> \<not> horizontal c \<and> c \<noteq> cvi_lf))"

lemma short_entity_bound:
  assumes "spec_entity p d"
  shows "length d \<le> 2"
  using assms by cases (auto dest: entity_name_bound)

lemma short_fragment_bound:
  assumes "fragment (take 33 xs) = Some (k,d)"
  shows "length d \<le> 2" "k \<le> length xs"
proof -
  from fragment_success[OF assms] obtain p r where h: "xs = p @ r" "k = length p" "spec_entity p d" .
  show "length d \<le> 2" by (rule short_entity_bound[OF h(3)])
  show "k \<le> length xs" using h by simp
qed

lemma short_fallback_lex:
  assumes "c \<noteq> cvi_tick" "c \<noteq> cvi_bslash" "c \<noteq> cvi_amp" "c \<noteq> cvi_lt"
    "c \<noteq> cvi_star" "c \<noteq> cvi_under" "\<not> horizontal c" "c \<noteq> cvi_lf"
  shows "cvi_lex q (c # r) = ([cvi_text [c]], Some c, r)"
  using assms by (simp add: cvi_lex_def del: entity_at.simps)

lemma short_backslash_lex:
  "cvi_lex q (cvi_bslash # r) = (case r of [] \<Rightarrow> ([cvi_text [cvi_bslash]], Some cvi_bslash, [])
    | d # r' \<Rightarrow> if ascii_punct d then ([cvi_text [d]], Some d, r')
      else if d = cvi_lf then ([Node HardBreak], Some cvi_lf, dropWhile horizontal r')
      else ([cvi_text [cvi_bslash]], Some cvi_bslash, r))"
  by (simp add: cvi_lex_def cvi_defs del: entity_at.simps split: list.splits option.splits prod.splits)

lemma short_amp_lex:
  "cvi_lex q (cvi_amp # r) = (case entity_at (cvi_amp # r) of
    None \<Rightarrow> ([cvi_text [cvi_amp]], Some cvi_amp, r)
    | Some (d,r') \<Rightarrow> ([cvi_text d], Some cvi_semi, r'))"
  by (simp add: cvi_lex_def cvi_defs del: entity_at.simps split: list.splits option.splits prod.splits)

definition short_cells :: "piece list \<Rightarrow> piece_cell list" where
  "short_cells ps = concat (map short_piece ps)"

lemma short_fallback_agreement:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (c # xs)"
    and prev: "s prev = []" and cap: "length (c # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and ordinary: "c \<noteq> cvi_tick" "c \<noteq> cvi_bslash" "c \<noteq> cvi_amp" "c \<noteq> cvi_lt"
      "c \<noteq> cvi_star" "c \<noteq> cvi_under" "\<not> horizontal c" "c \<noteq> cvi_lf"
    and lex: "cvi_lex q (c # xs) = (ps, Some p, rest)"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc rest, dst := rev (map put (short_cells ps)) @ s dst, prev := [enc p]))"
proof -
  have eq: "ps = [cvi_text [c]]" "p = c" "rest = xs"
    using lex short_fallback_lex[OF ordinary, of q xs] by auto
  have run: "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [c])) @ s dst, prev := [enc c]))"
    by (rule short_literal_derives[OF dis inv top prev cap room]) (use ordinary in \<open>simp_all add: cvi_defs\<close>)
  show ?thesis using run by (simp only: eq short_cells_def cvi_text_def short_piece.simps list.simps concat.simps append.right_neutral)
qed

lemma short_backslash_agreement:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (cvi_bslash # xs)"
    and prev: "s prev = []" and cap: "length (cvi_bslash # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and lex: "cvi_lex q (cvi_bslash # xs) = (ps, Some p, rest)"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc rest, dst := rev (map put (short_cells ps)) @ s dst, prev := [enc p]))"
proof (cases xs)
  case Nil
  have eq: "ps = [cvi_text [cvi_bslash]]" "p = cvi_bslash" "rest = []"
    using lex Nil by (auto simp: short_backslash_lex)
  have run: "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc [], dst := rev (map put (short_text [cvi_bslash])) @ s dst, prev := [enc cvi_bslash]))"
    by (rule short_slash_literal_derives[where enc=enc and xs="[]", folded cvi_bslash_def])
       (use dis inv top prev cap room Nil in simp_all)
  show ?thesis using run by (simp only: eq short_cells_def cvi_text_def short_piece.simps list.simps concat.simps append.right_neutral)
next
  case (Cons d ys)
  show ?thesis
  proof (cases "ascii_punct d")
    case punct: True
    have eq: "ps = [cvi_text [d]]" "p = d" "rest = ys"
      using lex Cons punct by (auto simp: short_backslash_lex)
    have run: "derives n (short_lex src dst prev dec enc put) s []
      (s(src := map enc ys, dst := rev (map put (short_text [d])) @ s dst, prev := [enc d]))"
      by (rule short_escape_derives[where enc=enc]) (use dis inv top prev cap room Cons punct in \<open>simp_all add: cvi_bslash_def\<close>)
    show ?thesis using run by (simp only: eq short_cells_def cvi_text_def short_piece.simps list.simps concat.simps append.right_neutral)
  next
    case punct: False
    show ?thesis
    proof (cases "d = cvi_lf")
      case lf: True
      have eq: "ps = [Node HardBreak]" "p = cvi_lf" "rest = dropWhile horizontal ys"
        using lex Cons punct lf by (auto simp: short_backslash_lex)
      have run: "derives n (short_lex src dst prev dec enc put) s []
        (s(src := map enc (dropWhile horizontal ys), dst := rev (map put short_break) @ s dst, prev := [enc cvi_lf]))"
        by (rule short_linebreak_derives[where enc=enc, folded cvi_lf_def]) (use dis inv top prev cap room Cons lf in \<open>simp_all add: cvi_bslash_def\<close>)
      show ?thesis using run by (simp only: eq short_cells_def short_piece.simps list.simps concat.simps append.right_neutral)
    next
      case lf: False
      have eq: "ps = [cvi_text [cvi_bslash]]" "p = cvi_bslash" "rest = xs"
        using lex Cons punct lf by (auto simp: short_backslash_lex)
      have run: "derives n (short_lex src dst prev dec enc put) s []
        (s(src := map enc xs, dst := rev (map put (short_text [cvi_bslash])) @ s dst, prev := [enc cvi_bslash]))"
        by (rule short_slash_literal_derives[where enc=enc, folded cvi_bslash_def]) (use dis inv top prev cap room Cons punct lf in \<open>simp_all add: cvi_lf_def\<close>)
      show ?thesis using run by (simp only: eq short_cells_def cvi_text_def short_piece.simps list.simps concat.simps append.right_neutral)
    qed
  qed
qed

lemma short_amp_agreement:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (cvi_amp # xs)"
    and prev: "s prev = []" and cap: "length (cvi_amp # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and lex: "cvi_lex q (cvi_amp # xs) = (ps, Some p, rest)"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc rest, dst := rev (map put (short_cells ps)) @ s dst, prev := [enc p]))"
proof (cases "entity_at (cvi_amp # xs)")
  case None
  have eq: "ps = [cvi_text [cvi_amp]]" "p = cvi_amp" "rest = xs"
    using lex None by (auto simp: short_amp_lex)
  have frag: "fragment (take 33 (cvi_amp # xs)) = None"
    using None by (cases "fragment (take 33 (cvi_amp # xs))") (auto simp only: fragment_iff option.distinct split: prod.splits)
  have run: "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [cvi_amp])) @ s dst, prev := [enc cvi_amp]))"
    by (rule short_entity_miss_derives[where enc=enc, folded cvi_amp_def]) (use dis inv top prev cap room frag in simp_all)
  show ?thesis using run by (simp only: eq short_cells_def cvi_text_def short_piece.simps list.simps concat.simps append.right_neutral)
next
  case (Some v)
  obtain d ys where v: "v = (d,ys)" by (cases v)
  have ent: "entity_at (cvi_amp # xs) = Some (d,ys)" using Some v by simp
  let ?k = "length (cvi_amp # xs) - length ys"
  have frag: "fragment (take 33 (cvi_amp # xs)) = Some (?k,d)"
    by (rule fragment_iff[THEN iffD2]) (use ent in blast)
  have len: "length d \<le> 2" "?k \<le> length (cvi_amp # xs)"
    by (rule short_fragment_bound[OF frag])+
  obtain z where z: "cvi_amp # xs = z @ ys" "spec_entity z d"
    using entity_at_sound[OF ent] by blast
  have drop: "drop ?k (cvi_amp # xs) = ys" using z by simp
  have eq: "ps = [cvi_text d]" "p = cvi_semi" "rest = ys"
    using lex ent by (auto simp: short_amp_lex)
  have run: "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc ys, dst := rev (map put (short_text d)) @ s dst, prev := [enc cvi_semi]))"
  proof -
    have r: "derives n (short_lex src dst prev dec enc put) s []
      (s(src := map enc (drop ?k (cvi_amp # xs)), dst := rev (map put (short_text d)) @ s dst, prev := [enc cvi_semi]))"
      by (rule short_entity_derives[where enc=enc, folded cvi_amp_def cvi_semi_def])
        (use dis inv top prev cap room frag len in simp_all)
    show ?thesis using r by (simp only: drop)
  qed
  show ?thesis using run by (simp only: eq short_cells_def cvi_text_def short_piece.simps list.simps concat.simps append.right_neutral)
qed

theorem short_lex_agreement:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (c # xs)"
    and prev: "s prev = []" and cap: "length (c # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n" and supported: "short_supported c"
    and lex: "cvi_lex q (c # xs) = (ps, Some p, rest)"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc rest, dst := rev (map put (short_cells ps)) @ s dst, prev := [enc p]))"
proof (cases "c = cvi_bslash")
  case True
  show ?thesis by (rule short_backslash_agreement[where enc=enc and xs=xs])
    (use dis inv top prev cap room lex True in simp_all)
next
  case bs: False
  show ?thesis
  proof (cases "c = cvi_amp")
    case True
    show ?thesis by (rule short_amp_agreement[where enc=enc and xs=xs])
      (use dis inv top prev cap room lex True in simp_all)
  next
    case am: False
    have ordinary: "c \<noteq> cvi_tick" "c \<noteq> cvi_bslash" "c \<noteq> cvi_amp" "c \<noteq> cvi_lt"
      "c \<noteq> cvi_star" "c \<noteq> cvi_under" "\<not> horizontal c" "c \<noteq> cvi_lf"
      using supported bs am by (auto simp: short_supported_def)
    show ?thesis by (rule short_fallback_agreement[where enc=enc and xs=xs])
      (use dis inv top prev cap room ordinary lex in simp_all)
  qed
qed

lemma short_lex_previous_exists:
  assumes "short_supported c"
  obtains ps p rest where "cvi_lex q (c # xs) = (ps,Some p,rest)"
proof (cases "c = cvi_bslash")
  case slash: True
  show ?thesis
  proof (cases xs)
    case Nil
    show ?thesis by (rule that[of "[cvi_text [cvi_bslash]]" cvi_bslash "[]"])
      (simp add: slash Nil short_backslash_lex)
  next
    case (Cons d ys)
    show ?thesis
    proof (cases "ascii_punct d")
      case True
      show ?thesis by (rule that[of "[cvi_text [d]]" d ys])
        (simp add: slash Cons True short_backslash_lex)
    next
      case punct: False
      show ?thesis
      proof (cases "d = cvi_lf")
        case True
        have np: "\<not> ascii_punct cvi_lf" using punct True by simp
        show ?thesis by (rule that[of "[Node HardBreak]" cvi_lf "dropWhile horizontal ys"])
          (simp add: slash Cons np True short_backslash_lex)
      next
        case False
        show ?thesis by (rule that[of "[cvi_text [cvi_bslash]]" cvi_bslash xs])
          (simp add: slash Cons punct False short_backslash_lex)
      qed
    qed
  qed
next
  case bs: False
  show ?thesis
  proof (cases "c = cvi_amp")
    case True
    then show ?thesis using that by (cases "entity_at (cvi_amp # xs)")
      (auto simp: short_amp_lex split: prod.splits)
  next
    case am: False
    have ord: "c \<noteq> cvi_tick" "c \<noteq> cvi_bslash" "c \<noteq> cvi_amp" "c \<noteq> cvi_lt"
      "c \<noteq> cvi_star" "c \<noteq> cvi_under" "\<not> horizontal c" "c \<noteq> cvi_lf"
      using assms bs am by (auto simp: short_supported_def)
    show ?thesis by (rule that[OF short_fallback_lex[OF ord]])
  qed
qed

lemma short_cells_text [simp]: "short_cells [cvi_text xs] = finished (map literal xs)"
  by (simp add: short_cells_def cvi_text_def short_text_def)

lemma short_cells_hard_break [simp]:
  "short_cells [Node HardBreak] = [DoneCell (Dual (Mark BreakTag) (Verbatim (scalar_of 32))),
    DoneCell (Normal (Verbatim (scalar_of 10)))]"
  by (simp add: short_cells_def short_break_def)

theorem short_lex_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (c # xs)"
    and dst: "s dst = acc" and prev: "s prev = []" and cap: "32 * length (c # xs) \<le> n"
    and room: "length acc + 2 \<le> n" and supported: "short_supported c"
  obtains ps p rest where
    "cvi_lex q (c # xs) = (ps, Some p, rest)"
    "derives n (short_lex src dst prev dec enc put) s []
      (s(src := map enc rest, dst := rev (map put (short_cells ps)) @ acc, prev := map enc [p]))"
proof -
  obtain ps p rest where lex: "cvi_lex q (c # xs) = (ps, Some p, rest)"
    by (rule short_lex_previous_exists[OF supported])
  have cap0: "length (c # xs) \<le> n" using cap by linarith
  have run0: "derives n (short_lex src dst prev dec enc put) s []
      (s(src := map enc rest, dst := rev (map put (short_cells ps)) @ s dst, prev := [enc p]))"
    by (rule short_lex_agreement[where enc=enc and xs=xs])
       (use dis inv top prev cap0 room dst supported lex in simp_all)
  have run: "derives n (short_lex src dst prev dec enc put) s []
      (s(src := map enc rest, dst := rev (map put (short_cells ps)) @ acc, prev := map enc [p]))"
    using run0 dst by simp
  show thesis by (rule that[OF lex run])
qed

end
