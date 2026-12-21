theory CM_Match_Inline
  imports CM_Match_Inline_Base CM_Match_Decode CM_Match_HTML CM_Match_Reference
    CM_Match_Autolink CM_Match_CodeSpan
begin

subsection \<open>Equations for the scanner on each lexeme\<close>

lemma mi_lex_tick:
  assumes run: "inl_tick_run s n s1"
  shows "cvi_lex q s = (case cvi_close_run n [] s1 of
      Some (body, s2) \<Rightarrow> ([Node (CodeSpan (cvi_code_text body))], Some cvi_tick, s2)
    | None \<Rightarrow> ([cvi_text (replicate n cvi_tick)], Some cvi_tick, s1))"
proof -
  from run have n: "0 < n" and s: "s = replicate n inl_tick @ s1"
    by (simp_all add: inl_tick_run_def)
  then obtain r where sc: "s = cvi_tick # r" by (cases n) auto
  from tick_run_iff[OF refl sc] run
  have a: "n = length (takeWhile (\<lambda>x. x = cvi_tick) s)" "s1 = dropWhile (\<lambda>x. x = cvi_tick) s" by simp_all
  have aa: "n = length (takeWhile (\<lambda>x. x = cvi_tick) (cvi_tick # r))"
    "s1 = dropWhile (\<lambda>x. x = cvi_tick) (cvi_tick # r)" using a sc by simp_all
  show ?thesis unfolding sc cvi_lex_def
    by (simp only: if_P Let_def aa[symmetric] list.case)

qed

lemma mi_lex_plain:
  "inl_plain c \<Longrightarrow> cvi_lex q (c # r) = ([Node (Text [c])], Some c, r)"
  by (auto simp: inl_plain_def cvi_lex_def cvi_text_def mi_delim
      cvi_defs Let_def
      simp del: entity_at.simps)

lemma mi_lex_escape:
  "ascii_punct c \<Longrightarrow> cvi_lex q (inl_bslash # c # r) = ([Node (Text [c])], Some c, r)"
  by (simp add: cvi_lex_def cvi_text_def cvi_defs)

lemma mi_lex_rbr:
  "cvi_lex q (inl_rbr # r) = ([Node (Text [inl_rbr])], Some inl_rbr, r)"
  by (simp add: cvi_lex_def cvi_text_def cvi_defs horizontal_def point_scalar_of scalar_valid_def)

lemma mi_lex_bang:
  "cvi_lex q (inl_bang # r) = ([Node (Text [inl_bang])], Some inl_bang, r)"
  by (simp add: cvi_lex_def cvi_text_def cvi_defs horizontal_def point_scalar_of scalar_valid_def)

lemma mi_lex_bs_break:
  "cvi_lex q (inl_bslash # inl_lf # r) = ([Node HardBreak], Some inl_lf, dropWhile horizontal r)"
  by (simp add: cvi_lex_def cvi_defs ascii_punct_def point_scalar_of scalar_valid_def)

lemma mi_lex_amp:
  "entity_at (inl_amp # r) = None \<Longrightarrow>
   cvi_lex q (inl_amp # r) = ([Node (Text [inl_amp])], Some inl_amp, r)"
  by (simp add: cvi_lex_def cvi_defs cvi_text_def del: entity_at.simps)

lemma mi_run_prefix:
  assumes "r = [] \<or> hd r \<noteq> c"
  shows "takeWhile (\<lambda>x. x = c) (replicate n c @ r) = replicate n c"
    "dropWhile (\<lambda>x. x = c) (replicate n c @ r) = r"
  using assms by (cases r; simp_all add: takeWhile_append dropWhile_append)+

lemma mi_lex_run:
  assumes d: "emph_delim c" and n: "0 < n" and s: "s = replicate n c @ r"
    and r: "r = [] \<or> hd r \<noteq> c" and pe: "mi_pe q prev"
    and flank: "spec_flank prev c (inl_next r) co cc"
  shows "cvi_lex q s = ([Delims c n co cc], Some c, r)"
proof -
  have run: "takeWhile (\<lambda>x. x = c) s = replicate n c"
    "dropWhile (\<lambda>x. x = c) s = r" using s mi_run_prefix[OF r, of n] by simp_all
  have cons: "\<exists>rs. s = c # rs" using s n by (cases n) auto
  from d have ds: "c = cvi_star \<or> c = cvi_under" by (simp add: mi_delim)
  have f: "spec_flank q c (cvi_head r) co cc"
    using mi_flank_pe[OF pe, of c "cvi_head r" co cc] flank
    by (simp add: inl_next_def cvi_head_def)
  have m: "make_delims q c n (cvi_head r) = Delims c n co cc"
    using make_delims_spec_flank[OF d, of q n "cvi_head r" co cc] f by simp
  obtain rs where sc: "s = c # rs" using cons by blast
  show ?thesis using ds run m sc
    by (cases "c = cvi_star")
       (auto simp: cvi_lex_def cvi_defs Let_def)
qed

lemma mi_lex_bs_literal:
  assumes "r = [] \<or> (\<not> ascii_punct (hd r) \<and> hd r \<noteq> inl_lf)"
  shows "cvi_lex q (inl_bslash # r) = ([Node (Text [inl_bslash])], Some inl_bslash, r)"
  using assms
  by (cases r) (auto simp: cvi_lex_def cvi_text_def cvi_defs)

lemma mi_lex_entity:
  "entity_at (inl_amp # r) = Some (d, rest) \<Longrightarrow>
   cvi_lex q (inl_amp # r) = ([Node (Text d)], Some cvi_semi, rest)"
  by (simp add: cvi_lex_def cvi_defs cvi_text_def del: entity_at.simps)

lemma mi_entity_at:
  "inl_entity s lxm dec rest \<Longrightarrow> entity_at s = Some (dec,rest)"
  using entity_at_complete by (auto simp: inl_entity_def)

lemma mi_amp_none:
  assumes none: "\<nexists>lxm dec rest. inl_entity s lxm dec rest"
  shows "entity_at s = None"
proof (rule ccontr)
  assume "entity_at s \<noteq> None"
  then obtain d r where e: "entity_at s = Some (d,r)" by (cases "entity_at s") auto
  from entity_at_sound[OF e] obtain p where p: "s = p @ r" "spec_entity p d" by blast
  have sh: "inl_shortest (\<lambda>x. \<exists>d. spec_entity x d) p"
  proof (unfold inl_shortest_def, intro conjI allI impI)
    show "\<exists>d. spec_entity p d" using p by blast
    fix a b
    assume "p = a @ b \<and> b \<noteq> []"
    then have ab: "p = a @ b" and b: "b \<noteq> []" by auto
    show "\<not> (\<exists>d. spec_entity a d)"
    proof
      assume "\<exists>d. spec_entity a d"
      then obtain d' where "spec_entity a d'" by blast
      from entity_at_complete[OF this, of "b @ r"] p ab e
      have "b @ r = r" by simp
      with b show False by simp
    qed
  qed
  have "inl_entity s p d r" using p sh by (simp add: inl_entity_def)
  then show False using none by blast
qed

lemma mi_lf_not_punct: "\<not> ascii_punct cvi_lf \<and> \<not> unicode_punct cvi_lf"
  by (simp add: cvi_lf_def ascii_punct_def unicode_punct_def row_lookup_def row_table_def
      rows_1_def rows_1_chunk_0_def point_scalar_of scalar_valid_def)

lemma mi_blank_class:
  assumes "horizontal c \<or> c = cvi_lf"
  shows "mi_pe (Some c) (Some cvi_lf)"
  using assms
  by (auto simp: mi_pe_def horizontal_def emph_space_def emph_punct_def unicode_space_def
      unicode_punct_def ascii_punct_def cvi_lf_def row_lookup_def row_table_def
      rows_0_def rows_1_def rows_0_chunk_0_def rows_1_chunk_0_def point_scalar_of scalar_valid_def)

lemma mi_pe_sym: "mi_pe a b \<Longrightarrow> mi_pe b a"
  by (simp add: mi_pe_def)

lemma mi_pe_trans: "mi_pe a b \<Longrightarrow> mi_pe b c \<Longrightarrow> mi_pe a c"
  by (simp add: mi_pe_def)

lemma mi_blank_pt: "horizontal c \<or> c = cvi_lf \<Longrightarrow> point c = 32 \<or> point c = 9 \<or> point c = 10"
  by (auto simp: horizontal_def cvi_lf_def point_scalar_of scalar_valid_def)

lemma mi_lex_blank:
  assumes "horizontal c \<or> c = cvi_lf"
  shows "cvi_lex q (c # r) = (case dropWhile horizontal (c # r) of
      [] \<Rightarrow> ([], Some c, [])
    | d # r' \<Rightarrow> if d = cvi_lf
        then ([Node (if cvi_hard (takeWhile horizontal (c # r)) then HardBreak else SoftBreak)],
              Some cvi_lf, dropWhile horizontal r')
        else ([cvi_text [c]], Some c, r))"
proof -
  from mi_blank_pt[OF assms] have p: "point c = 32 \<or> point c = 9 \<or> point c = 10" .
  have ne: "c \<noteq> cvi_tick" "c \<noteq> cvi_bslash" "c \<noteq> cvi_amp" "c \<noteq> cvi_lt" "c \<noteq> cvi_star" "c \<noteq> cvi_under"
    using p by (auto simp: cvi_defs point_scalar_of scalar_valid_def)
  show ?thesis using ne assms by (simp add: cvi_lex_def del: entity_at.simps)
qed

lemma mi_lex_lt:
  "cvi_lex q (cvi_lt # r) = (case cvi_autolink (cvi_lt # r) of
      Some (dest, body, r') \<Rightarrow> ([Node (Link (Target dest None) [Text body])], Some cvi_gt, r')
    | None \<Rightarrow> (case html_token (cvi_lt # r) of
        Some (l, r') \<Rightarrow> ([Node (RawInline l)], Some (last l), r')
      | None \<Rightarrow> ([cvi_text [cvi_lt]], Some cvi_lt, r)))"
proof -
  have ne: "cvi_lt \<noteq> cvi_tick" "cvi_lt \<noteq> cvi_bslash" "cvi_lt \<noteq> cvi_amp"
    by (simp_all add: cvi_defs)
  show ?thesis by (simp add: cvi_lex_def ne del: entity_at.simps)
qed

lemma mi_html_lt: "spec_html_inline l \<Longrightarrow> \<exists>t. l = cvi_lt # t"
  by (auto simp: spec_html_inline_def html_open_tag_def html_open_named_def html_closing_tag_def
      html_comment_def html_pi_def html_declaration_def html_cdata_def ascii_def cvi_lt_def)

lemma mi_entity_last: "spec_entity lxm d \<Longrightarrow> last lxm = cvi_semi"
  by (cases rule: spec_entity.cases) (auto simp: ascii_def cvi_semi_def)

lemma mi_amp_head: "inl_entity s lxm dec rest \<Longrightarrow> \<exists>r0. s = inl_amp # r0"
proof -
  assume "inl_entity s lxm dec rest"
  from mi_entity_at[OF this] entity_at_head obtain r0 where "s = dc_amp # r0" by blast
  then show ?thesis by (auto simp: dc_amp_def inl_amp_def cvi_amp_def)
qed

lemma mi_horizontal_ne:
  "horizontal c \<Longrightarrow> c \<noteq> cvi_lbr \<and> c \<noteq> cvi_bang \<and> c \<noteq> cvi_lf"
  by (auto simp: horizontal_def cvi_defs point_scalar_of scalar_valid_def)

lemma mi_last_rep: "0 < n \<Longrightarrow> last (u @ replicate n c) = c"
  by (cases n) simp_all

lemma mi_blank_last:
  assumes "\<forall>x \<in> set u. horizontal x \<or> x = cvi_lf" "u \<noteq> []"
  shows "mi_pe (Some (last u)) (Some cvi_lf)"
  using assms by (intro mi_blank_class) auto

lemma mi_lex_complete:
  assumes it: "inl_item refs prev s p l s1" and pe: "mi_pe q prev"
    and nl: "\<forall>r. s \<noteq> inl_lbr # r" and nb: "\<forall>r. s \<noteq> inl_bang # inl_lbr # r"
  shows "\<not> l \<and> (\<exists>q'. cvi_lex q s = (map mi_conv p, q', s1) \<and> mi_pe q' (inl_prev prev s s1))"
  using it
proof (cases rule: inl_item.cases)
  case (item_code n body)
  note c = item_code
  from c obtain s1' where run: "inl_tick_run s n s1'" and cs: "s1' = body @ replicate n cvi_tick @ s1"
    by (auto simp: inl_code_span_def)
  from run have n0: "0 < n" and sd: "s = replicate n cvi_tick @ s1'" by (simp_all add: inl_tick_run_def)
  have cl: "cvi_close_run n [] s1' = Some (body, s1)" using code_span_iff[OF run] c by simp
  have lx: "cvi_lex q s = ([Node (CodeSpan (cvi_code_text body))], Some cvi_tick, s1)"
    by (simp add: mi_lex_tick[OF run] cl)
  have "s = (replicate n cvi_tick @ body @ replicate n cvi_tick) @ s1" using sd cs by simp
  from mi_prev_last[OF this, of prev] n0 have "inl_prev prev s s1 = Some cvi_tick"
    by (simp add: mi_last_rep)
  then show ?thesis using c lx code_text_eq by simp
next
  case (item_ticks n)
  note c = item_ticks
  from c have run: "inl_tick_run s n s1" and none: "\<not> (\<exists>body. \<exists>s2. inl_code_span s n body s2)"
    by auto
  have cl: "cvi_close_run n [] s1 = None" using code_span_none[OF run] none by simp
  have n0: "0 < n" and sd: "s = replicate n cvi_tick @ s1" using run by (simp_all add: inl_tick_run_def)
  have lx: "cvi_lex q s = ([cvi_text (replicate n cvi_tick)], Some cvi_tick, s1)"
    using mi_lex_tick[OF run] cl by simp
  from mi_prev_last[OF sd, of prev] n0 have "inl_prev prev s s1 = Some cvi_tick"
    by (simp add: mi_last_rep)
  then show ?thesis using c lx by (simp add: cvi_text_def)
next
  case (item_escape pp)
  note c = item_escape
  have "s = [cvi_bslash, pp] @ s1" using c by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some pp" by simp
  then show ?thesis using c mi_lex_escape by simp
next
  case (item_bs_break s1')
  note c = item_bs_break
  have sd: "s = (cvi_bslash # cvi_lf # takeWhile horizontal s1') @ s1"
    using c by simp
  have lastp: "mi_pe (Some (last (cvi_bslash # cvi_lf # takeWhile horizontal s1'))) (Some cvi_lf)"
  proof (cases "takeWhile horizontal s1'")
    case Nil
    then show ?thesis by simp
  next
    case (Cons a t)
    then have "horizontal (last (a # t))" using set_takeWhileD[of _ horizontal s1'] by auto
    then show ?thesis using Cons mi_blank_class by simp
  qed
  have "inl_prev prev s s1 = Some (last (cvi_bslash # cvi_lf # takeWhile horizontal s1'))"
    using mi_prev_last[OF sd] by simp
  then show ?thesis using c lastp mi_lex_bs_break by (auto simp: mi_pe_sym)
next
  case item_bs_literal
  note c = item_bs_literal
  have "s = [cvi_bslash] @ s1" using c by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some cvi_bslash" by simp
  then show ?thesis using c mi_lex_bs_literal by simp
next
  case (item_entity lxm dec)
  note c = item_entity
  from c have ie: "inl_entity s lxm dec s1" by simp
  from mi_amp_head[OF ie] obtain r0 where s0: "s = cvi_amp # r0" by auto
  have ea: "entity_at (cvi_amp # r0) = Some (dec, s1)" using mi_entity_at[OF ie] s0 by simp
  have lx: "cvi_lex q s = ([Node (Text dec)], Some cvi_semi, s1)"
    using mi_lex_entity[of r0 dec s1 q] ea s0 by simp
  have sd: "s = lxm @ s1" and ne: "lxm \<noteq> []" using ie
    by (auto simp: inl_entity_def entity_at_head dest: inl_entity_nonempty)
  from ie have se: "spec_entity lxm dec" by (simp add: inl_entity_def)
  from mi_prev_last[OF sd ne, of prev] mi_entity_last[OF se]
  have "inl_prev prev s s1 = Some cvi_semi" by simp
  then show ?thesis using c lx by (simp add: cvi_text_def)
next
  case item_amp
  note c = item_amp
  have sd0: "s = inl_amp # s1" using c by simp
  have none: "entity_at s = None"
    apply (rule mi_amp_none)
    using c sd0 by auto
  have "s = [cvi_amp] @ s1" using c by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some cvi_amp" by simp
  then show ?thesis using c mi_lex_amp none by (simp add: cvi_text_def)
next
  case (item_autolink dest body)
  note c = item_autolink
  from c have ia: "inl_autolink s dest body s1" by simp
  then have sd0: "s = cvi_lt # body @ cvi_gt # s1" by (simp add: inl_autolink_def)
  have al: "cvi_autolink s = Some (dest, body, s1)" using autolink_iff ia by simp
  have lx: "cvi_lex q s = ([Node (Link (Target dest None) [Text body])], Some cvi_gt, s1)"
    using mi_lex_lt[of q "body @ cvi_gt # s1"] al sd0 by simp
  have "s = (cvi_lt # body @ [cvi_gt]) @ s1" using sd0 by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some cvi_gt" by simp
  then show ?thesis using c lx by simp
next
  case (item_html lxm)
  note c = item_html
  from c have ih: "inl_html s lxm s1" by simp
  note ih' = ih[unfolded inl_html_def]
  have sd: "s = lxm @ s1" using ih' by blast
  have sh: "inl_shortest spec_html_inline lxm" using ih' by blast
  have noa: "\<not> (\<exists>d b r. inl_autolink s d b r)" using ih' by blast
  from sh have sp: "spec_html_inline lxm" and mn: "\<forall>p q. lxm = p @ q \<and> q \<noteq> [] \<longrightarrow> \<not> spec_html_inline p"
    by (simp_all add: inl_shortest_def)
  have ht: "html_token s = Some (lxm, s1)" using html_token_iff sd sp mn by blast
  have al: "cvi_autolink s = None"
  proof (cases "cvi_autolink s")
    case None then show ?thesis .
  next
    case (Some x)
    then obtain d b r where "cvi_autolink s = Some (d, b, r)" by (cases x) auto
    with autolink_iff have "inl_autolink s d b r" by simp
    with noa show ?thesis by blast
  qed
  from mi_html_lt[OF sp] obtain t0 where lx0: "lxm = cvi_lt # t0" by blast
  have sc: "s = cvi_lt # (t0 @ s1)" using sd lx0 by simp
  have lx: "cvi_lex q s = ([Node (RawInline lxm)], Some (last lxm), s1)"
    using mi_lex_lt[of q "t0 @ s1"] al ht sc by simp
  have ne: "lxm \<noteq> []" using lx0 by simp
  from mi_prev_last[OF sd ne, of prev] have "inl_prev prev s s1 = Some (last lxm)" .
  then show ?thesis using c lx by simp
next
  case item_lt
  note c = item_lt
  have sc: "s = inl_lt # s1" using c by simp
  have noa: "\<not> (\<exists>d b r. inl_autolink s d b r)" using c sc by auto
  have al: "cvi_autolink s = None"
  proof (cases "cvi_autolink s")
    case None then show ?thesis .
  next
    case (Some x)
    then obtain d b r where "cvi_autolink s = Some (d, b, r)" by (cases x) auto
    with autolink_iff have "inl_autolink s d b r" by simp
    with noa show ?thesis by blast
  qed
  have ht: "html_token s = None"
  proof (cases "html_token s")
    case None then show ?thesis .
  next
    case (Some x)
    then obtain l' r' where e: "html_token s = Some (l', r')" by (cases x) auto
    from e have "s = l' @ r'" "inl_shortest spec_html_inline l'"
      using html_token_iff by (auto simp: inl_shortest_def)
    then have "inl_html s l' r'" using noa by (simp add: inl_html_def)
    with c sc show ?thesis by auto
  qed
  have lx: "cvi_lex q s = ([cvi_text [cvi_lt]], Some cvi_lt, s1)"
    using mi_lex_lt[of q s1] al ht sc by simp
  have "s = [cvi_lt] @ s1" using sc by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some cvi_lt" by simp
  then show ?thesis using c lx by (simp add: cvi_text_def)
next
  case (item_run cc nn co cdel)
  note c = item_run
  have lx: "cvi_lex q s = ([Delims cc nn co cdel], Some cc, s1)"
    by (rule mi_lex_run) (use c pe in auto)
  have "s = replicate nn cc @ s1" using c by simp
  from mi_prev_last[OF this, of prev] c have "inl_prev prev s s1 = Some cc"
    using mi_last_rep[of nn "[]" cc] by simp
  then show ?thesis using c lx by simp
next
  case (item_plain cc)
  note c = item_plain
  have "s = [cc] @ s1" using c by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some cc" by simp
  then show ?thesis using c mi_lex_plain by simp
next
  case item_bang
  note c = item_bang
  have "s = [cvi_bang] @ s1" using c by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some cvi_bang" by simp
  then show ?thesis using c mi_lex_bang by simp
next
  case item_rbr
  note c = item_rbr
  have "s = [cvi_rbr] @ s1" using c by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some cvi_rbr" by simp
  then show ?thesis using c mi_lex_rbr by simp
next
  case (item_eol h s1')
  note c = item_eol
  have sne: "s \<noteq> []" using c by auto
  then obtain cc r where sc: "s = cc # r" by (cases s) auto
  have hz: "horizontal cc \<or> cc = cvi_lf"
  proof (cases "horizontal cc")
    case True then show ?thesis by simp
  next
    case False
    then have "dropWhile horizontal s = s" using sc by simp
    with c sc show ?thesis by simp
  qed
  have dw: "dropWhile horizontal (cc # r) = cvi_lf # s1'" using c sc by simp
  have tw: "takeWhile horizontal (cc # r) = h" using c sc by simp
  have lx: "cvi_lex q s = ([Node (if inl_hard h then HardBreak else SoftBreak)], Some cvi_lf,
      dropWhile horizontal s1')"
  proof -
    note e = mi_lex_blank[OF hz, of q r]
    show ?thesis by (simp only: sc e dw tw list.case simp_thms if_True hard_eq)
  qed
  have s1d: "s1 = dropWhile horizontal s1'" using c by simp
  have sd: "s = (h @ cvi_lf # takeWhile horizontal s1') @ s1"
  proof -
    have "s = takeWhile horizontal s @ dropWhile horizontal s" by simp
    also have "\<dots> = h @ cvi_lf # s1'" using c by simp
    also have "s1' = takeWhile horizontal s1' @ dropWhile horizontal s1'" by simp
    finally show ?thesis using s1d by simp
  qed
  have ok: "\<forall>x \<in> set (h @ cvi_lf # takeWhile horizontal s1'). horizontal x \<or> x = cvi_lf"
    using c by (auto dest: set_takeWhileD)
  have "inl_prev prev s s1 = Some (last (h @ cvi_lf # takeWhile horizontal s1'))"
    using mi_prev_last[OF sd] by simp
  moreover have "mi_pe (Some (last (h @ cvi_lf # takeWhile horizontal s1'))) (Some cvi_lf)"
    by (rule mi_blank_last) (use ok in auto)
  ultimately show ?thesis using c lx s1d by (auto simp: mi_pe_sym)
next
  case (item_hspace cc)
  note c = item_hspace
  from c have sc: "s = cc # s1" and hz: "horizontal cc" by simp_all
  from c obtain d r' where dw: "dropWhile horizontal (cc # s1) = d # r'" and dn: "d \<noteq> cvi_lf"
    by (cases "dropWhile horizontal (cc # s1)") auto
  have lx: "cvi_lex q s = ([cvi_text [cc]], Some cc, s1)"
    using mi_lex_blank[of cc q s1] hz dw dn sc by simp
  have "s = [cc] @ s1" using sc by simp
  from mi_prev_last[OF this, of prev] have "inl_prev prev s s1 = Some cc" by simp
  then show ?thesis using c lx by (simp add: cvi_text_def)
next
  case item_htail
  note c = item_htail
  from c obtain cc r where sc: "s = cc # r" by (cases s) auto
  have al: "\<forall>x \<in> set s. horizontal x" using c by simp
  then have hz: "horizontal cc" using sc by simp
  have dw: "dropWhile horizontal (cc # r) = []" using c sc by simp
  have lx: "cvi_lex q s = ([], Some cc, [])"
  proof -
    note e = mi_lex_blank[OF disjI1[OF hz], of q r]
    show ?thesis by (simp only: sc e dw list.case)
  qed
  have "s = s @ []" by simp
  from mi_prev_last[OF this, of prev] c have pv: "inl_prev prev s s1 = Some (last s)" by simp
  have "mi_pe (Some cc) (Some cvi_lf)" using hz mi_blank_class by simp
  moreover have "mi_pe (Some (last s)) (Some cvi_lf)"
    using al c by (intro mi_blank_class) auto
  ultimately show ?thesis using c lx pv by (auto dest: mi_pe_sym intro: mi_pe_trans)
next
  case (item_link s1' pin lk after raw t content)
  with nl show ?thesis by simp
next
  case (item_image s1' pin after raw t content)
  with nb show ?thesis by simp
next
  case (item_link_fail s1' pin raw)
  with nl show ?thesis by simp
next
  case (item_image_fail s1' pin raw)
  with nb show ?thesis by simp
next
  case (item_link_open s1' pin)
  with nl show ?thesis by simp
next
  case (item_image_open s1' pin)
  with nb show ?thesis by simp
qed


end
