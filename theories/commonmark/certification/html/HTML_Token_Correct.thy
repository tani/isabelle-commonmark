theory HTML_Token_Correct
  imports CommonMark_Grammar.HTML_Token HTML_Tag_Correct HTML_Special_Correct CommonMark_Attributes.Inline_Attributes
begin

section \<open>The token dispatch agrees with the local raw HTML lexer\<close>

lemma lexeme_suffix:
  assumes "hx_lexeme_end xs = Some z"
  shows "xs = take (length xs - length z) xs @ z"
proof (cases "special_tag xs")
  case False
  then have "leftover special_step (special_initial (take 9 xs)) xs = Some z"
    using assms special_leftover[of xs] by simp
  then show ?thesis by (rule leftover_suffix[THEN conjunct1])
next
  case True
  then obtain c d r where xs: "xs = c # d # r" and c: "c = hx_lt" and d: "ascii_alpha d \<or> d = hx_slash"
    by (cases xs; cases "tl xs") (auto simp: special_tag_def)
  have "leftover tag_edge (TagStart (d = hx_slash)) xs = Some z"
  proof (cases "d = hx_slash")
    case True
    have "\<not> ascii_alpha d" using True alpha_punct[of d] by (auto simp: hx_point)
    then show ?thesis using assms xs c True by (simp add: tag_close_agrees lex_unfold)
  next
    case False
    then have al: "ascii_alpha d" using d by simp
    then have "d \<noteq> hx_slash" using alpha_punct[of d] by (auto simp: hx_point)
    then show ?thesis using assms xs c al by (simp add: tag_open_agrees lex_unfold)
  qed
  then show ?thesis by (rule leftover_suffix[THEN conjunct1])
qed

lemma token_result:
  "(case hx_lexeme_end xs of None \<Rightarrow> s
     | Some z \<Rightarrow> s(i := map enc z, j := rev (map enc (take (length xs - length z) xs)))) =
   (case html_token xs of None \<Rightarrow> s | Some (l,z) \<Rightarrow> s(i := map enc z, j := rev (map enc l)))"
proof (cases "hx_lexeme_end xs")
  case None then show ?thesis by (simp add: html_token_def)
next
  case (Some z)
  have eq: "xs = take (length xs - length z) xs @ z" by (rule lexeme_suffix[OF Some])
  have "drop (length xs - length z) xs = z" by (subst (2) eq) simp
  then show ?thesis using Some by (simp add: html_token_def)
qed

theorem html_token_phrase_agreement:
  assumes dis: "distinct [i,j,u]" and pt: "\<And>q. gt (pt q) = q" and ps: "\<And>q. gs (ps q) = q"
    and pos: "0 < n" and reg: "s u = []" "s j = []" and cap: "length xs \<le> n"
    and raw: "s i = map enc xs" and dec: "\<And>c. dec (enc c) = c"
  shows "derives n (html_token_phrase i j u pt gt ps gs dec) s []
    (case html_token xs of None \<Rightarrow> s | Some (l,z) \<Rightarrow> s(i := map enc z, j := rev (map enc l)))"
proof -
  have room: "length (s i) \<le> n" using raw cap by simp
  have win: "map dec (take 2 (s i)) = take 2 xs" by (simp add: raw take_map dec map_idI)
  have spec: "\<not> special_tag xs \<Longrightarrow> derives n (special_phrase i j u ps gs dec) s []
      (case html_token xs of None \<Rightarrow> s | Some (l,z) \<Rightarrow> s(i := map enc z, j := rev (map enc l)))"
    using special_phrase_agreement[OF dis ps pos reg cap raw dec] token_result[where xs=xs and s=s and i=i and j=j and enc=enc]
    by simp
  have tag: "\<And>close. hx_lexeme_end xs = (if close then hx_close xs else hx_open xs) \<Longrightarrow>
      derives n (tag_scan i j u pt gt dec close) s []
      (case html_token xs of None \<Rightarrow> s | Some (l,z) \<Rightarrow> s(i := map enc z, j := rev (map enc l)))"
  proof -
    fix close assume hle: "hx_lexeme_end xs = (if close then hx_close xs else hx_open xs)"
    show "derives n (tag_scan i j u pt gt dec close) s []
      (case html_token xs of None \<Rightarrow> s | Some (l,z) \<Rightarrow> s(i := map enc z, j := rev (map enc l)))"
      using tag_scan_derives[OF dis pt pos reg cap raw dec, of close]
      by (simp only: hle[symmetric] token_result)
  qed
  have pick: "derives n (html_token_pick i j u pt gt ps gs dec (take 2 xs)) s []
      (case html_token xs of None \<Rightarrow> s | Some (l,z) \<Rightarrow> s(i := map enc z, j := rev (map enc l)))"
  proof (cases xs)
    case Nil
    then show ?thesis using spec by (simp add: special_tag_def)
  next
    case (Cons c r)
    show ?thesis
    proof (cases r)
      case Nil
      then show ?thesis using spec Cons by (simp add: special_tag_def)
    next
      case (Cons d r')
      have xs: "xs = c # d # r'" using Cons \<open>xs = c # r\<close> by simp
      show ?thesis
      proof (cases "c = scalar_of 60 \<and> d = scalar_of 47")
        case True
        then have na: "\<not> ascii_alpha d" and ds: "d = hx_slash" and ct: "c = hx_lt"
          using alpha_punct[of d] by (auto simp: hx_point tag_chars)
        show ?thesis using tag[of True] xs True na ct ds by (simp add: lex_unfold)
      next
        case False
        show ?thesis
        proof (cases "c = scalar_of 60 \<and> ascii_alpha d")
          case True
          have "c = hx_lt" using True by (simp add: tag_chars)
          then show ?thesis using tag[of False] xs True False by (simp add: lex_unfold)
        next
          case no_alpha: False
          have "\<not> special_tag xs" using False no_alpha xs
            by (auto simp: special_tag_def tag_chars hx_point)
          then have "derives n (special_phrase i j u ps gs dec) s []
              (case html_token xs of None \<Rightarrow> s | Some (l,z) \<Rightarrow> s(i := map enc z, j := rev (map enc l)))"
            by (rule spec)
          moreover have "take 2 xs = [c, d]" by (simp add: xs)
          ultimately show ?thesis
            by (simp only: html_token_pick.simps False no_alpha if_False)
        qed
      qed
    qed
  qed
  show ?thesis unfolding html_token_phrase_def
    by (rule window_derives[where s=s and i=i and m=2, OF room]) (simp only: win pick)
qed

subsection \<open>The less-than branch of the inline lexer\<close>

text \<open>When no autolink starts at @{text "<"}, the local lexeme is the raw
  HTML token of the dispatch above, or else the literal character.\<close>

theorem cvi_lex_html_branch:
  assumes "cvi_autolink (cvi_lt # r) = None"
  shows "cvi_lex q (cvi_lt # r) =
    (case html_token (cvi_lt # r) of
       Some (l, r') \<Rightarrow> ([Node (RawInline l)], Some (last l), r')
     | None \<Rightarrow> ([cvi_text [cvi_lt]], Some cvi_lt, r))"
  using assms by (cases "html_token (cvi_lt # r)")
    (simp_all add: cvi_lex_def cvi_defs del: entity_at.simps)

end
