theory CM_Match_Inline_Total
  imports CM_Match_Extent CM_Match_Inline_Base
begin

section \<open>Every leaf text has an inline derivation\<close>

subsection \<open>Valid pieces and emphasis resolution\<close>

context
begin

declare mi_consts [simp del]

lemma mit_emphasis: "list_all mi_valid ps \<Longrightarrow> \<exists>out. spec_emphasis ps out"
proof -
  assume "list_all mi_valid ps"
  then have "list_all ec_positive (map mi_conv ps)" by (simp only: mi_positive)
  from resolve_runs_sound[OF this] show ?thesis
    by (simp only: mi_map_spec_conv) (rule exI)
qed

subsection \<open>Lexical items always exist\<close>

lemma mit_run:
  "\<exists>n s1. 0 < n \<and> a # r = replicate n a @ s1 \<and> (s1 = [] \<or> hd s1 \<noteq> a)"
proof (induction r)
  case Nil
  show ?case by (rule exI[of _ 1]) simp
next
  case (Cons x r)
  show ?case
  proof (cases "x = a")
    case True
    from Cons obtain n s1 where "0 < n" "a # r = replicate n a @ s1" "s1 = [] \<or> hd s1 \<noteq> a"
      by blast
    with True show ?thesis
      by (intro exI[of _ "Suc n"] exI[of _ s1]) (auto simp: replicate_append_same)
  next
    case False
    then show ?thesis by (intro exI[of _ 1] exI[of _ "x # r"]) auto
  qed
qed

lemma mit_not_horizontal_lf: "\<not> horizontal inl_lf"
  by (simp add: horizontal_def inl_lf_def point_scalar_of scalar_valid_def)

lemma mit_lex:
  assumes s: "s = c # r" and nb: "c \<noteq> inl_lbr" and bang: "c = inl_bang \<longrightarrow> r = [] \<or> hd r \<noteq> inl_lbr"
  shows "\<exists>ps lk s1. inl_item refs prev s ps lk s1"
proof -
  consider (tick) "c = inl_tick" | (bs) "c = inl_bslash" | (amp) "c = inl_amp" | (lt) "c = inl_lt"
    | (delim) "c = emph_star \<or> c = emph_under" | (bg) "c = inl_bang" | (rbr) "c = inl_rbr"
    | (hs) "horizontal c" | (lf) "c = inl_lf" | (plain) "inl_plain c"
    using nb by (auto simp: inl_plain_def emph_star_def emph_under_def)
  then show ?thesis
  proof cases
    case tick
    from mit_run[of c r] tick obtain n s1 where run: "inl_tick_run s n s1"
      using s by (auto simp: inl_tick_run_def)
    show ?thesis
    proof (cases "\<exists>body s2. inl_code_span s n body s2")
      case True
      then obtain body s2 where "inl_code_span s n body s2" by blast
      from item_code[OF this] show ?thesis by blast
    next
      case False
      from item_ticks[OF run False] show ?thesis by blast
    qed
  next
    case bs
    show ?thesis
    proof (cases r)
      case Nil
      from item_bs_literal[of "[]" refs prev] s bs Nil show ?thesis by blast
    next
      case (Cons p t)
      show ?thesis
      proof (cases "ascii_punct p")
        case True
        from item_escape[OF True, of refs prev t] s bs Cons show ?thesis by blast
      next
        case False
        show ?thesis
        proof (cases "p = inl_lf")
          case True
          from item_bs_break[of refs prev t] s bs Cons True show ?thesis by blast
        next
          case nl: False
          from item_bs_literal[of r refs prev] s bs Cons False nl show ?thesis by auto
        qed
      qed
    qed
  next
    case amp
    show ?thesis
    proof (cases "\<exists>lxm dec rr. inl_entity (inl_amp # r) lxm dec rr")
      case True
      then obtain lxm dec rr where "inl_entity s lxm dec rr" using s amp by blast
      from item_entity[OF this] show ?thesis by blast
    next
      case False
      from item_amp[OF False, of refs prev] s amp show ?thesis by blast
    qed
  next
    case lt
    show ?thesis
    proof (cases "\<exists>d b rr. inl_autolink (inl_lt # r) d b rr")
      case True
      then obtain d b rr where "inl_autolink s d b rr" using s lt by blast
      from item_autolink[OF this] show ?thesis by blast
    next
      case nal: False
      show ?thesis
      proof (cases "\<exists>lxm rr. inl_html (inl_lt # r) lxm rr")
        case True
        then obtain lxm rr where "inl_html s lxm rr" using s lt by blast
        from item_html[OF this] show ?thesis by blast
      next
        case False
        from item_lt[OF nal False, of refs prev] s lt show ?thesis by blast
      qed
    qed
  next
    case delim
    then have d: "emph_delim c" by (auto simp: emph_delim_def)
    from mit_run[of c r] obtain n s1 where run: "0 < n" "c # r = replicate n c @ s1"
      "s1 = [] \<or> hd s1 \<noteq> c" by blast
    from make_delims_exists[OF d, of prev n "inl_next s1"] obtain co cc
      where "spec_flank prev c (inl_next s1) co cc" by blast
    from item_run[OF d run(1) _ run(3) this] run(2) s show ?thesis by blast
  next
    case bg
    from item_bang[of r refs prev] bang bg s show ?thesis by blast
  next
    case rbr
    from item_rbr[of refs prev r] s rbr show ?thesis by blast
  next
    case hs
    show ?thesis
    proof (cases "dropWhile horizontal s = []")
      case True
      from item_htail[OF _ this, of refs prev] s show ?thesis by blast
    next
      case ne: False
      show ?thesis
      proof (cases "hd (dropWhile horizontal s) = inl_lf")
        case True
        with ne obtain s1 where "dropWhile horizontal s = inl_lf # s1"
          by (cases "dropWhile horizontal s") auto
        from item_eol[OF refl this, of refs prev] show ?thesis by blast
      next
        case False
        from item_hspace[OF hs _ _, of r refs prev] ne False s show ?thesis by blast
      qed
    qed
  next
    case lf
    from mit_not_horizontal_lf s lf have "takeWhile horizontal s = []" "dropWhile horizontal s = inl_lf # r"
      by simp_all
    from item_eol[OF this, of refs prev] show ?thesis by blast
  next
    case plain
    from item_plain[OF plain, of refs prev r] s show ?thesis by blast
  qed
qed

subsection \<open>Bracket items and the length induction\<close>

lemma mit_item:
  assumes ih: "\<forall>t. length t < length s \<longrightarrow>
      (\<forall>nested prev. \<exists>ps lk rest. inl_items refs nested prev t ps lk rest)"
    and ne: "s \<noteq> []"
  shows "\<exists>ps lk s1. inl_item refs prev s ps lk s1"
proof -
  obtain c r where s: "s = c # r" using ne by (cases s) auto
  show ?thesis
  proof (cases "c = inl_lbr")
    case True
    then have s': "s = inl_lbr # r" using s by simp
    have "\<exists>pin lk rest. inl_items refs True (Some inl_lbr) r pin lk rest"
      using ih s by simp
    then obtain pin lk rest where its: "inl_items refs True (Some inl_lbr) r pin lk rest" by blast
    from inl_items_stop[OF its] have stop: "rest = [] \<or> hd rest = inl_rbr" by simp
    show ?thesis
    proof (cases rest)
      case Nil
      from item_link_open[of refs r pin lk prev] its Nil show ?thesis unfolding s' by blast
    next
      case (Cons x after)
      with stop have rest: "rest = inl_rbr # after" by simp
      from inl_items_suffix[OF its] obtain raw where raw: "r = raw @ inl_rbr # after"
        using rest by blast
      from its rest have its': "inl_items refs True (Some inl_lbr) r pin lk (inl_rbr # after)" by simp
      show ?thesis
      proof (cases "\<not> lk \<and> (\<exists>t s'. spec_link_tail refs raw after t s')")
        case True
        then obtain t s'' where lk: "\<not> lk" and tail: "spec_link_tail refs raw after t s''" by blast
        from mi_item_valid(1)[OF its] obtain content where emph: "spec_emphasis pin content"
          using mit_emphasis by blast
        from item_link[OF its' raw lk tail emph, of prev] show ?thesis unfolding s' by blast
      next
        case False
        then have "lk \<or> \<not> (\<exists>t s'. spec_link_tail refs raw after t s')" by blast
        from item_link_fail[OF its' raw this, of prev] show ?thesis unfolding s' by blast
      qed
    qed
  next
    case nl: False
    show ?thesis
    proof (cases "c = inl_bang \<and> r \<noteq> [] \<and> hd r = inl_lbr")
      case False
      then show ?thesis using mit_lex[OF s nl] by auto
    next
      case True
      then obtain r' where r: "r = inl_lbr # r'" by (cases r) auto
      with True s have s': "s = inl_bang # inl_lbr # r'" by simp
      have "\<exists>pin lk rest. inl_items refs True (Some inl_lbr) r' pin lk rest"
        using ih s r by simp
      then obtain pin lk rest where its: "inl_items refs True (Some inl_lbr) r' pin lk rest"
        by blast
      from inl_items_stop[OF its] have stop: "rest = [] \<or> hd rest = inl_rbr" by simp
      show ?thesis
      proof (cases rest)
        case Nil
        from item_image_open[of refs r' pin lk prev] its Nil show ?thesis unfolding s' by blast
      next
        case (Cons x after)
        with stop have rest: "rest = inl_rbr # after" by simp
        from inl_items_suffix[OF its] obtain raw where raw: "r' = raw @ inl_rbr # after"
          using rest by blast
        from its rest have its': "inl_items refs True (Some inl_lbr) r' pin lk (inl_rbr # after)"
          by simp
        show ?thesis
        proof (cases "\<exists>t s'. spec_link_tail refs raw after t s'")
          case True
          then obtain t s'' where tail: "spec_link_tail refs raw after t s''" by blast
          from mi_item_valid(1)[OF its] obtain content where emph: "spec_emphasis pin content"
            using mit_emphasis by blast
          from item_image[OF its' raw tail emph, of prev] show ?thesis unfolding s' by blast
        next
          case False
          from item_image_fail[OF its' raw False, of prev] show ?thesis unfolding s' by blast
        qed
      qed
    qed
  qed
qed

lemma mit_items_total_aux:
  "\<exists>ps lk rest. inl_items refs nested prev s ps lk rest"
proof (induction "length s" arbitrary: s nested prev rule: less_induct)
  case less
  have ih: "\<forall>t. length t < length s \<longrightarrow>
      (\<forall>nested prev. \<exists>ps lk rest. inl_items refs nested prev t ps lk rest)"
    using less by blast
  show ?case
  proof (cases s)
    case Nil
    from items_end[of refs nested prev] Nil show ?thesis by blast
  next
    case (Cons c r)
    show ?thesis
    proof (cases "nested \<and> c = inl_rbr")
      case True
      from True Cons have n: "nested = True" and s': "s = inl_rbr # r" by simp_all
      from items_stop[of refs prev r] show ?thesis unfolding s' n by blast
    next
      case False
      from mit_item[OF ih, of prev] Cons obtain p1 l1 s1 where it: "inl_item refs prev s p1 l1 s1"
        by blast
      from inl_item_bounds(2)[OF it] have "length s1 < length s" by simp
      with ih obtain p2 l2 rest
        where its2: "inl_items refs nested (inl_prev prev s s1) s1 p2 l2 rest"
        by blast
      have ne: "s \<noteq> []" using Cons by simp
      have nr: "\<not> (nested \<and> hd s = inl_rbr)" using False Cons by simp
      from items_step[OF ne nr it its2] show ?thesis by blast
    qed
  qed
qed

theorem mit_items_total:
  "\<exists>ps lk rest. inl_items refs nested prev s ps lk rest \<and> list_all mi_valid ps"
  using mit_items_total_aux mi_item_valid(1) by blast

theorem spec_inlines_total: "\<exists>out. spec_inlines refs s out"
proof -
  from mit_items_total_aux[of refs False None s] obtain ps lk rest
    where its: "inl_items refs False None s ps lk rest" by blast
  from inl_items_stop[OF its] have rest: "rest = []" by simp
  from mit_emphasis[OF mi_item_valid(1)[OF its]] obtain out0 where "spec_emphasis ps out0" by blast
  with its rest show ?thesis unfolding spec_inlines_def by blast
qed

end

end
