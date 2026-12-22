theory Short_Lex
  imports RTG.RTG_Syntax EStack Entity
begin

section \<open>Short inline lexemes\<close>

rtg_fragment short_blanks :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a,scalar) phrase" where
  "short_blanks src dec" ::=
    while "\<lambda>v. case v src of None \<Rightarrow> False | Some a \<Rightarrow> horizontal (dec a)" decreases "src"
      (pop "src")
rtg_end

rtg_fragment short_finish :: "'i \<Rightarrow> 'i \<Rightarrow> (piece_cell \<Rightarrow> 'a) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> piece_cell list \<Rightarrow> scalar \<Rightarrow> ('i,'a,scalar) phrase" where
  "short_finish dst prev put enc cells c" ::=
    \<open>pushes dst (map put cells)\<close>
    push "prev" "enc c"
rtg_end

rtg_render short_text :: "source \<Rightarrow> piece_cell list" where
  "short_text xs" ::= "finished (map literal xs)"
rtg_end

rtg_render short_break :: "piece_cell list" where
  "short_break" ::=
    "[DoneCell (Dual (Mark BreakTag) (Verbatim (scalar_of 32))),
      DoneCell (Normal (Verbatim (scalar_of 10)))]"
rtg_end

rtg_fragment short_lex :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> (piece_cell \<Rightarrow> 'a) \<Rightarrow> ('i,'a,scalar) phrase" where
  "short_lex src dst prev dec enc put" ::=
    bind_top "window src 2" "w"
      (case_top "map dec w"
         on "[]" (empty)
         on "c # r"
           (when_top "c = scalar_of 92"
              (case_top "r"
                 on "[]"
                   (\<open>discard src 1\<close>
                    \<open>short_finish dst prev put enc (short_text [c]) c\<close>)
                 on "d # _"
                   (when_top "ascii_punct d"
                      (\<open>discard src 2\<close>
                       \<open>short_finish dst prev put enc (short_text [d]) d\<close>)
                    otherwise_top
                      (when_top "d = scalar_of 10"
                         (\<open>discard src 2\<close>
                          \<open>short_blanks src dec\<close>
                          \<open>short_finish dst prev put enc short_break d\<close>)
                       otherwise_top
                         (\<open>discard src 1\<close>
                          \<open>short_finish dst prev put enc (short_text [c]) c\<close>))))
            otherwise_top
              (when_top "c = scalar_of (ASCII ''&'')"
                 (bind_top "entity_probe src dec" "v"
                    (case_top "v"
                       on "None"
                         (\<open>discard src 1\<close>
                          \<open>short_finish dst prev put enc (short_text [c]) c\<close>)
                       on "Some (k, text)"
                         (\<open>discard src k\<close>
                          \<open>short_finish dst prev put enc (short_text text) (scalar_of (ASCII '';''))\<close>)))
               otherwise_top
                 (\<open>discard src 1\<close>
                  \<open>short_finish dst prev put enc (short_text [c]) c\<close>))))
rtg_end

lemma short_blanks_derives:
  assumes inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc xs"
  shows "derives n (short_blanks src dec) s [] (s(src := map enc (dropWhile horizontal xs)))"
  using top
proof (induction xs arbitrary: s)
  case Nil
  have eq: "s(src := []) = s" using Nil by (auto simp: fun_eq_iff)
  have stop: "derives n (short_blanks src dec) s [] s"
    unfolding short_blanks_def by (rule derives.stop) (use Nil in \<open>simp add: peek_def\<close>)
  show ?case using stop eq by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "horizontal x")
    case False
    have eq: "s(src := map enc (dropWhile horizontal (x # xs))) = s"
      using Cons.prems False by (auto simp: fun_eq_iff)
    show ?thesis unfolding short_blanks_def eq using Cons.prems False inv
      by (intro derives.stop) (simp add: peek_def)
  next
    case True
    have pop: "derives n (Discard src) s [] (s(src := map enc xs))"
      by (rule scalar_toss[where a="enc x"]) (use Cons.prems in simp)
    have tail: "derives n (short_blanks src dec) (s(src := map enc xs)) []
        (s(src := map enc (dropWhile horizontal xs)))"
      using Cons.IH[of "s(src := map enc xs)"] by (simp only: fun_upd_same fun_upd_upd)
    have guard: "(\<lambda>v. case v src of None \<Rightarrow> False | Some a \<Rightarrow> horizontal (dec a)) (peek s)"
      using Cons.prems True inv by (simp add: peek_def)
    have run: "derives n (short_blanks src dec) s [] (s(src := map enc (dropWhile horizontal xs)))"
      unfolding short_blanks_def by (rule derives_more0[OF guard pop tail[unfolded short_blanks_def]])
        (use Cons.prems in simp)
    show ?thesis by (simp only: dropWhile.simps if_P[OF True] run)
  qed
qed

lemma short_finish_derives:
  assumes dis: "dst \<noteq> prev" and prev: "s prev = []"
    and room: "length (s dst) + length cells \<le> n" and positive: "0 < n"
  shows "derives n (short_finish dst prev put enc cells c) s []
    (s(dst := rev (map put cells) @ s dst, prev := [enc c]))"
proof -
  let ?u = "s(dst := rev (map put cells) @ s dst)"
  have push: "derives n (pushes dst (map put cells)) s [] ?u"
    by (rule pushes_derives) (use room in simp)
  have cap: "length (?u prev) < n" using dis prev positive by simp
  have last0: "derives n (Store prev (enc c)) ?u [] (?u(prev := enc c # ?u prev))"
    by (rule derives.put) (rule cap)
  have last: "derives n (Store prev (enc c)) ?u [] (?u(prev := [enc c]))"
    using last0 dis prev by simp
  show ?thesis unfolding short_finish_def by (rule derives_seq0[OF push last])
qed

lemma short_consume_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and top: "s src = map enc xs" and prev: "s prev = []"
    and k: "k \<le> length xs" and room: "length (s dst) + length cells \<le> n" and positive: "0 < n"
  shows "derives n (discard src k ;; short_finish dst prev put enc cells c) s []
    (s(src := map enc (drop k xs), dst := rev (map put cells) @ s dst, prev := [enc c]))"
proof -
  let ?u = "s(src := map enc (drop k xs))"
  have a: "derives n (discard src k) s [] ?u"
    using discard_take[of k s src n] k top by (simp only: length_map drop_map)
  have b0: "derives n (short_finish dst prev put enc cells c) ?u []
      (?u(dst := rev (map put cells) @ ?u dst, prev := [enc c]))"
    by (rule short_finish_derives[OF dis(3)]) (use dis prev room positive in simp_all)
  have b: "derives n (short_finish dst prev put enc cells c) ?u []
      (?u(dst := rev (map put cells) @ s dst, prev := [enc c]))"
    using b0 dis by simp
  show ?thesis by (rule derives_seq0[OF a b])
qed

lemma short_literal_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (c # xs)"
    and prev: "s prev = []" and cap: "length (c # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and ordinary: "c \<noteq> scalar_of 92" "c \<noteq> scalar_of 38"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [c])) @ s dst, prev := [enc c]))"
proof -
  have core: "derives n (discard src 1 ;; short_finish dst prev put enc (short_text [c]) c) s []
    (s(src := map enc xs, dst := rev (map put (short_text [c])) @ s dst, prev := [enc c]))"
    using short_consume_derives[OF dis top prev, where k=1 and cells="short_text [c]" and c=c and put=put] room
    by (simp add: short_text_def)
  have w: "map dec (take 2 (s src)) = c # take 1 xs"
    using top inv by (simp add: take_map comp_def)
  show ?thesis unfolding short_lex_def
    by (rule window_derives) (use cap top core w ordinary in \<open>simp_all\<close>)
qed

lemma short_break_consume_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (a # b # xs)"
    and prev: "s prev = []" and room: "length (s dst) + 2 \<le> n"
  shows "derives n (discard src 2 ;; short_blanks src dec ;; short_finish dst prev put enc short_break b) s []
    (s(src := map enc (dropWhile horizontal xs), dst := rev (map put short_break) @ s dst, prev := [enc b]))"
proof -
  let ?u = "s(src := map enc xs)"
  let ?v = "s(src := map enc (dropWhile horizontal xs))"
  have top': "s src = [enc a, enc b] @ map enc xs" using top by simp
  have a0: "derives n (discard src (length [enc a, enc b])) s [] ?u"
    by (rule discard_derives[where xs="[enc a,enc b]"]) (rule top')
  have a: "derives n (discard src 2) s [] ?u" using a0 by (simp only: list.size add_0_left add_Suc_right add_0_right numeral_2_eq_2)
  have b: "derives n (short_blanks src dec) ?u [] ?v"
    using short_blanks_derives[where dec=dec and enc=enc and xs=xs and s="s(src := map enc xs)" and src=src and n=n, OF inv] by simp
  have c0: "derives n (short_finish dst prev put enc short_break b) ?v []
    (?v(dst := rev (map put short_break) @ ?v dst, prev := [enc b]))"
    by (rule short_finish_derives[OF dis(3)]) (use dis prev room in \<open>simp_all add: short_break_def\<close>)
  have c: "derives n (short_finish dst prev put enc short_break b) ?v []
    (?v(dst := rev (map put short_break) @ s dst, prev := [enc b]))"
    using c0 dis by simp
  show ?thesis by (rule derives_seq0[OF a derives_seq0[OF b c]])
qed

lemma short_escape_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 92 # d # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 92 # d # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n" and punct: "ascii_punct d"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [d])) @ s dst, prev := [enc d]))"
proof -
  have core: "derives n (discard src 2 ;; short_finish dst prev put enc (short_text [d]) d) s []
    (s(src := map enc xs, dst := rev (map put (short_text [d])) @ s dst, prev := [enc d]))"
    using short_consume_derives[OF dis top prev, where k=2 and cells="short_text [d]" and c=d and put=put] room
    by (simp add: short_text_def)
  have w: "map dec (take 2 (s src)) = [scalar_of 92,d]"
    using top inv by (simp add: take_map comp_def)
  show ?thesis unfolding short_lex_def
    by (rule window_derives) (use cap top core w punct in \<open>simp_all\<close>)
qed

lemma short_linebreak_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 92 # scalar_of 10 # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 92 # scalar_of 10 # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc (dropWhile horizontal xs), dst := rev (map put short_break) @ s dst, prev := [enc (scalar_of 10)]))"
proof -
  have core: "derives n (discard src 2 ;; short_blanks src dec ;; short_finish dst prev put enc short_break (scalar_of 10)) s []
    (s(src := map enc (dropWhile horizontal xs), dst := rev (map put short_break) @ s dst, prev := [enc (scalar_of 10)]))"
    by (rule short_break_consume_derives[OF dis inv top prev room])
  have w: "map dec (take 2 (s src)) = [scalar_of 92,scalar_of 10]"
    using top inv by (simp add: take_map comp_def)
  have notpunct: "\<not> ascii_punct (scalar_of 10)"
    by (simp add: ascii_punct_def point_scalar_of scalar_valid_def)
  show ?thesis unfolding short_lex_def
    by (rule window_derives) (use cap top core w notpunct in \<open>simp_all\<close>)
qed

lemma short_slash_literal_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 92 # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 92 # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and plain: "case xs of [] \<Rightarrow> True | d # _ \<Rightarrow> \<not> ascii_punct d \<and> d \<noteq> scalar_of 10"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 92])) @ s dst, prev := [enc (scalar_of 92)]))"
proof -
  have core: "derives n (discard src 1 ;; short_finish dst prev put enc (short_text [scalar_of 92]) (scalar_of 92)) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 92])) @ s dst, prev := [enc (scalar_of 92)]))"
    using short_consume_derives[OF dis top prev, where k=1 and cells="short_text [scalar_of 92]" and c="scalar_of 92" and put=put] room
    by (simp add: short_text_def)
  have w: "map dec (take 2 (s src)) = scalar_of 92 # take 1 xs"
    using top inv by (simp add: take_map comp_def)
  show ?thesis unfolding short_lex_def
  proof (rule window_derives)
    show "length (s src) \<le> n" using cap top by simp
    show "derives n ((\<lambda>w. case map dec w of [] \<Rightarrow> Silent | c # r \<Rightarrow>
      if c = scalar_of 92 then
        (case r of [] \<Rightarrow> discard src 1 ;; short_finish dst prev put enc (short_text [c]) c
         | d # _ \<Rightarrow> if ascii_punct d then discard src 2 ;; short_finish dst prev put enc (short_text [d]) d
           else if d = scalar_of 10 then discard src 2 ;; short_blanks src dec ;;
             short_finish dst prev put enc short_break d
           else discard src 1 ;; short_finish dst prev put enc (short_text [c]) c)
      else if c = scalar_of 38 then entity_probe src dec (\<lambda>v. case v of
          None \<Rightarrow> discard src 1 ;; short_finish dst prev put enc (short_text [c]) c
        | Some (k, text) \<Rightarrow> discard src k ;; short_finish dst prev put enc (short_text text) (scalar_of 59))
      else discard src 1 ;; short_finish dst prev put enc (short_text [c]) c) (take 2 (s src))) s []
       (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 92])) @ s dst, prev := [enc (scalar_of 92)]))"
      using plain core by (cases xs) (simp_all only: w take.simps list.case nat.case if_True if_False simp_thms One_nat_def)
  qed
qed

lemma short_entity_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 38 # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 38 # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and frag: "fragment (take 33 (scalar_of 38 # xs)) = Some (k,d)"
    and k: "k \<le> length (scalar_of 38 # xs)" and d: "length d \<le> 2"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc (drop k (scalar_of 38 # xs)), dst := rev (map put (short_text d)) @ s dst, prev := [enc (scalar_of 59)]))"
proof -
  have core: "derives n (discard src k ;; short_finish dst prev put enc (short_text d) (scalar_of 59)) s []
    (s(src := map enc (drop k (scalar_of 38 # xs)), dst := rev (map put (short_text d)) @ s dst, prev := [enc (scalar_of 59)]))"
    using short_consume_derives[OF dis top prev k, where cells="short_text d" and c="scalar_of 59" and put=put] room d
    by (simp add: short_text_def)
  have probe: "derives n (entity_probe src dec (\<lambda>v. case v of
          None \<Rightarrow> discard src 1 ;; short_finish dst prev put enc (short_text [scalar_of 38]) (scalar_of 38)
        | Some (k, text) \<Rightarrow> discard src k ;; short_finish dst prev put enc (short_text text) (scalar_of 59))) s []
    (s(src := map enc (drop k (scalar_of 38 # xs)), dst := rev (map put (short_text d)) @ s dst, prev := [enc (scalar_of 59)]))"
    by (rule entity_probe_derives[where enc=enc and xs="scalar_of 38 # xs"])
       (use inv top cap frag core in \<open>simp_all only: option.case prod.case\<close>)
  have w: "map dec (take 2 (s src)) = scalar_of 38 # take 1 xs"
    using top inv by (simp add: take_map comp_def)
  have ne: "scalar_of 38 \<noteq> scalar_of 92"
    by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)
  show ?thesis unfolding short_lex_def
    apply (rule window_derives)
     using cap top apply simp
    using probe by (simp only: w list.case if_not_P[OF ne] simp_thms if_True)
qed

lemma short_entity_miss_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 38 # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 38 # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and frag: "fragment (take 33 (scalar_of 38 # xs)) = None"
  shows "derives n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 38])) @ s dst, prev := [enc (scalar_of 38)]))"
proof -
  have core: "derives n (discard src 1 ;; short_finish dst prev put enc (short_text [scalar_of 38]) (scalar_of 38)) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 38])) @ s dst, prev := [enc (scalar_of 38)]))"
    using short_consume_derives[OF dis top prev, where k=1 and cells="short_text [scalar_of 38]" and c="scalar_of 38" and put=put] room
    by (simp add: short_text_def)
  have probe: "derives n (entity_probe src dec (\<lambda>v. case v of
          None \<Rightarrow> discard src 1 ;; short_finish dst prev put enc (short_text [scalar_of 38]) (scalar_of 38)
        | Some (k, text) \<Rightarrow> discard src k ;; short_finish dst prev put enc (short_text text) (scalar_of 59))) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 38])) @ s dst, prev := [enc (scalar_of 38)]))"
    by (rule entity_probe_derives[where enc=enc and xs="scalar_of 38 # xs"])
       (use inv top cap frag core in \<open>simp_all only: option.case prod.case\<close>)
  have w: "map dec (take 2 (s src)) = scalar_of 38 # take 1 xs"
    using top inv by (simp add: take_map comp_def)
  have ne: "scalar_of 38 \<noteq> scalar_of 92"
    by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)
  show ?thesis unfolding short_lex_def
    apply (rule window_derives)
     using cap top apply simp
    using probe by (simp only: w list.case if_not_P[OF ne] simp_thms if_True)
qed

end
