theory Tape_Short_Lex
  imports Tape_EStack Tape_Entity
begin

section \<open>Short inline lexemes\<close>

definition short_blanks :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a) script" where
  "short_blanks src dec = Loop (Consume src) (\<lambda>v. case v src of None \<Rightarrow> False | Some a \<Rightarrow> horizontal (dec a)) (Toss src)"

definition short_finish :: "'i \<Rightarrow> 'i \<Rightarrow> (piece_cell \<Rightarrow> 'a) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> piece_cell list \<Rightarrow> scalar \<Rightarrow> ('i,'a) script" where
  "short_finish dst prev put enc cells c = pushes dst (map put cells) ;; Put prev (enc c)"

definition short_text :: "source \<Rightarrow> piece_cell list" where
  "short_text xs = finished (map literal xs)"

definition short_break :: "piece_cell list" where
  "short_break = [DoneCell (Dual (Mark BreakTag) (Verbatim (scalar_of 32))),
    DoneCell (Normal (Verbatim (scalar_of 10)))]"

definition short_lex :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> (piece_cell \<Rightarrow> 'a) \<Rightarrow> ('i,'a) script" where
  "short_lex src dst prev dec enc put = window src 2 (\<lambda>w.
    case map dec w of [] \<Rightarrow> Skip | c # r \<Rightarrow>
      if c = scalar_of 92 then
        (case r of [] \<Rightarrow> discard src 1 ;; short_finish dst prev put enc (short_text [c]) c
         | d # _ \<Rightarrow> if ascii_punct d then discard src 2 ;; short_finish dst prev put enc (short_text [d]) d
           else if d = scalar_of 10 then discard src 2 ;; short_blanks src dec ;;
             short_finish dst prev put enc short_break d
           else discard src 1 ;; short_finish dst prev put enc (short_text [c]) c)
      else if c = scalar_of 38 then entity_probe src dec (\<lambda>v. case v of
          None \<Rightarrow> discard src 1 ;; short_finish dst prev put enc (short_text [c]) c
        | Some (k, text) \<Rightarrow> discard src k ;; short_finish dst prev put enc (short_text text) (scalar_of 59))
      else discard src 1 ;; short_finish dst prev put enc (short_text [c]) c)"

lemma short_blanks_runs:
  assumes inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc xs"
  shows "runs n (short_blanks src dec) s [] (s(src := map enc (dropWhile horizontal xs)))"
  using top
proof (induction xs arbitrary: s)
  case Nil
  have eq: "s(src := []) = s" using Nil by (auto simp: fun_eq_iff)
  have stop: "runs n (short_blanks src dec) s [] s"
    unfolding short_blanks_def by (rule runs.stop) (use Nil in \<open>simp add: peek_def\<close>)
  show ?case using stop eq by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "horizontal x")
    case False
    have eq: "s(src := map enc (dropWhile horizontal (x # xs))) = s"
      using Cons.prems False by (auto simp: fun_eq_iff)
    show ?thesis unfolding short_blanks_def eq using Cons.prems False inv
      by (intro runs.stop) (simp add: peek_def)
  next
    case True
    have pop: "runs n (Toss src) s [] (s(src := map enc xs))"
      by (rule runs.toss[where a="enc x"]) (use Cons.prems in simp)
    have tail: "runs n (short_blanks src dec) (s(src := map enc xs)) []
        (s(src := map enc (dropWhile horizontal xs)))"
      using Cons.IH[of "s(src := map enc xs)"] by (simp only: fun_upd_same fun_upd_upd)
    have guard: "(\<lambda>v. case v src of None \<Rightarrow> False | Some a \<Rightarrow> horizontal (dec a)) (peek s)"
      using Cons.prems True inv by (simp add: peek_def)
    have run: "runs n (short_blanks src dec) s [] (s(src := map enc (dropWhile horizontal xs)))"
      unfolding short_blanks_def by (rule runs_more0[OF guard pop tail[unfolded short_blanks_def]])
        (use Cons.prems in simp)
    show ?thesis by (simp only: dropWhile.simps if_P[OF True] run)
  qed
qed

lemma short_finish_runs:
  assumes dis: "dst \<noteq> prev" and prev: "s prev = []"
    and room: "length (s dst) + length cells \<le> n" and positive: "0 < n"
  shows "runs n (short_finish dst prev put enc cells c) s []
    (s(dst := rev (map put cells) @ s dst, prev := [enc c]))"
proof -
  let ?u = "s(dst := rev (map put cells) @ s dst)"
  have push: "runs n (pushes dst (map put cells)) s [] ?u"
    by (rule pushes_runs) (use room in simp)
  have cap: "length (?u prev) < n" using dis prev positive by simp
  have last0: "runs n (Put prev (enc c)) ?u [] (?u(prev := enc c # ?u prev))"
    by (rule runs.put) (rule cap)
  have last: "runs n (Put prev (enc c)) ?u [] (?u(prev := [enc c]))"
    using last0 dis prev by simp
  show ?thesis unfolding short_finish_def by (rule runs_seq0[OF push last])
qed

lemma short_consume_runs:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and top: "s src = map enc xs" and prev: "s prev = []"
    and k: "k \<le> length xs" and room: "length (s dst) + length cells \<le> n" and positive: "0 < n"
  shows "runs n (discard src k ;; short_finish dst prev put enc cells c) s []
    (s(src := map enc (drop k xs), dst := rev (map put cells) @ s dst, prev := [enc c]))"
proof -
  let ?u = "s(src := map enc (drop k xs))"
  have a: "runs n (discard src k) s [] ?u"
    using discard_take[of k s src n] k top by (simp only: length_map drop_map)
  have b0: "runs n (short_finish dst prev put enc cells c) ?u []
      (?u(dst := rev (map put cells) @ ?u dst, prev := [enc c]))"
    by (rule short_finish_runs[OF dis(3)]) (use dis prev room positive in simp_all)
  have b: "runs n (short_finish dst prev put enc cells c) ?u []
      (?u(dst := rev (map put cells) @ s dst, prev := [enc c]))"
    using b0 dis by simp
  show ?thesis by (rule runs_seq0[OF a b])
qed

lemma short_literal_runs:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (c # xs)"
    and prev: "s prev = []" and cap: "length (c # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and ordinary: "c \<noteq> scalar_of 92" "c \<noteq> scalar_of 38"
  shows "runs n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [c])) @ s dst, prev := [enc c]))"
proof -
  have core: "runs n (discard src 1 ;; short_finish dst prev put enc (short_text [c]) c) s []
    (s(src := map enc xs, dst := rev (map put (short_text [c])) @ s dst, prev := [enc c]))"
    using short_consume_runs[OF dis top prev, where k=1 and cells="short_text [c]" and c=c and put=put] room
    by (simp add: short_text_def)
  have w: "map dec (take 2 (s src)) = c # take 1 xs"
    using top inv by (simp add: take_map comp_def)
  show ?thesis unfolding short_lex_def
    by (rule window_runs) (use cap top core w ordinary in \<open>simp_all\<close>)
qed

lemma short_break_consume_runs:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (a # b # xs)"
    and prev: "s prev = []" and room: "length (s dst) + 2 \<le> n"
  shows "runs n (discard src 2 ;; short_blanks src dec ;; short_finish dst prev put enc short_break b) s []
    (s(src := map enc (dropWhile horizontal xs), dst := rev (map put short_break) @ s dst, prev := [enc b]))"
proof -
  let ?u = "s(src := map enc xs)"
  let ?v = "s(src := map enc (dropWhile horizontal xs))"
  have top': "s src = [enc a, enc b] @ map enc xs" using top by simp
  have a0: "runs n (discard src (length [enc a, enc b])) s [] ?u"
    by (rule discard_runs[where xs="[enc a,enc b]"]) (rule top')
  have a: "runs n (discard src 2) s [] ?u" using a0 by (simp only: list.size add_0_left add_Suc_right add_0_right numeral_2_eq_2)
  have b: "runs n (short_blanks src dec) ?u [] ?v"
    using short_blanks_runs[where dec=dec and enc=enc and xs=xs and s="s(src := map enc xs)" and src=src and n=n, OF inv] by simp
  have c0: "runs n (short_finish dst prev put enc short_break b) ?v []
    (?v(dst := rev (map put short_break) @ ?v dst, prev := [enc b]))"
    by (rule short_finish_runs[OF dis(3)]) (use dis prev room in \<open>simp_all add: short_break_def\<close>)
  have c: "runs n (short_finish dst prev put enc short_break b) ?v []
    (?v(dst := rev (map put short_break) @ s dst, prev := [enc b]))"
    using c0 dis by simp
  show ?thesis by (rule runs_seq0[OF a runs_seq0[OF b c]])
qed

lemma short_escape_runs:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 92 # d # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 92 # d # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n" and punct: "ascii_punct d"
  shows "runs n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [d])) @ s dst, prev := [enc d]))"
proof -
  have core: "runs n (discard src 2 ;; short_finish dst prev put enc (short_text [d]) d) s []
    (s(src := map enc xs, dst := rev (map put (short_text [d])) @ s dst, prev := [enc d]))"
    using short_consume_runs[OF dis top prev, where k=2 and cells="short_text [d]" and c=d and put=put] room
    by (simp add: short_text_def)
  have w: "map dec (take 2 (s src)) = [scalar_of 92,d]"
    using top inv by (simp add: take_map comp_def)
  show ?thesis unfolding short_lex_def
    by (rule window_runs) (use cap top core w punct in \<open>simp_all\<close>)
qed

lemma short_linebreak_runs:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 92 # scalar_of 10 # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 92 # scalar_of 10 # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
  shows "runs n (short_lex src dst prev dec enc put) s []
    (s(src := map enc (dropWhile horizontal xs), dst := rev (map put short_break) @ s dst, prev := [enc (scalar_of 10)]))"
proof -
  have core: "runs n (discard src 2 ;; short_blanks src dec ;; short_finish dst prev put enc short_break (scalar_of 10)) s []
    (s(src := map enc (dropWhile horizontal xs), dst := rev (map put short_break) @ s dst, prev := [enc (scalar_of 10)]))"
    by (rule short_break_consume_runs[OF dis inv top prev room])
  have w: "map dec (take 2 (s src)) = [scalar_of 92,scalar_of 10]"
    using top inv by (simp add: take_map comp_def)
  have notpunct: "\<not> ascii_punct (scalar_of 10)"
    by (simp add: ascii_punct_def point_scalar_of scalar_valid_def)
  show ?thesis unfolding short_lex_def
    by (rule window_runs) (use cap top core w notpunct in \<open>simp_all\<close>)
qed

lemma short_slash_literal_runs:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 92 # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 92 # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and plain: "case xs of [] \<Rightarrow> True | d # _ \<Rightarrow> \<not> ascii_punct d \<and> d \<noteq> scalar_of 10"
  shows "runs n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 92])) @ s dst, prev := [enc (scalar_of 92)]))"
proof -
  have core: "runs n (discard src 1 ;; short_finish dst prev put enc (short_text [scalar_of 92]) (scalar_of 92)) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 92])) @ s dst, prev := [enc (scalar_of 92)]))"
    using short_consume_runs[OF dis top prev, where k=1 and cells="short_text [scalar_of 92]" and c="scalar_of 92" and put=put] room
    by (simp add: short_text_def)
  have w: "map dec (take 2 (s src)) = scalar_of 92 # take 1 xs"
    using top inv by (simp add: take_map comp_def)
  show ?thesis unfolding short_lex_def
  proof (rule window_runs)
    show "length (s src) \<le> n" using cap top by simp
    show "runs n ((\<lambda>w. case map dec w of [] \<Rightarrow> Skip | c # r \<Rightarrow>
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

lemma short_entity_runs:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 38 # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 38 # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and frag: "fragment (take 33 (scalar_of 38 # xs)) = Some (k,d)"
    and k: "k \<le> length (scalar_of 38 # xs)" and d: "length d \<le> 2"
  shows "runs n (short_lex src dst prev dec enc put) s []
    (s(src := map enc (drop k (scalar_of 38 # xs)), dst := rev (map put (short_text d)) @ s dst, prev := [enc (scalar_of 59)]))"
proof -
  have core: "runs n (discard src k ;; short_finish dst prev put enc (short_text d) (scalar_of 59)) s []
    (s(src := map enc (drop k (scalar_of 38 # xs)), dst := rev (map put (short_text d)) @ s dst, prev := [enc (scalar_of 59)]))"
    using short_consume_runs[OF dis top prev k, where cells="short_text d" and c="scalar_of 59" and put=put] room d
    by (simp add: short_text_def)
  have probe: "runs n (entity_probe src dec (\<lambda>v. case v of
          None \<Rightarrow> discard src 1 ;; short_finish dst prev put enc (short_text [scalar_of 38]) (scalar_of 38)
        | Some (k, text) \<Rightarrow> discard src k ;; short_finish dst prev put enc (short_text text) (scalar_of 59))) s []
    (s(src := map enc (drop k (scalar_of 38 # xs)), dst := rev (map put (short_text d)) @ s dst, prev := [enc (scalar_of 59)]))"
    by (rule entity_probe_runs[where enc=enc and xs="scalar_of 38 # xs"])
       (use inv top cap frag core in \<open>simp_all only: option.case prod.case\<close>)
  have w: "map dec (take 2 (s src)) = scalar_of 38 # take 1 xs"
    using top inv by (simp add: take_map comp_def)
  have ne: "scalar_of 38 \<noteq> scalar_of 92"
    by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)
  show ?thesis unfolding short_lex_def
    apply (rule window_runs)
     using cap top apply simp
    using probe by (simp only: w list.case if_not_P[OF ne] simp_thms if_True)
qed

lemma short_entity_miss_runs:
  assumes dis: "src \<noteq> dst" "src \<noteq> prev" "dst \<noteq> prev"
    and inv: "\<And>c. dec (enc c) = c" and top: "s src = map enc (scalar_of 38 # xs)"
    and prev: "s prev = []" and cap: "length (scalar_of 38 # xs) \<le> n"
    and room: "length (s dst) + 2 \<le> n"
    and frag: "fragment (take 33 (scalar_of 38 # xs)) = None"
  shows "runs n (short_lex src dst prev dec enc put) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 38])) @ s dst, prev := [enc (scalar_of 38)]))"
proof -
  have core: "runs n (discard src 1 ;; short_finish dst prev put enc (short_text [scalar_of 38]) (scalar_of 38)) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 38])) @ s dst, prev := [enc (scalar_of 38)]))"
    using short_consume_runs[OF dis top prev, where k=1 and cells="short_text [scalar_of 38]" and c="scalar_of 38" and put=put] room
    by (simp add: short_text_def)
  have probe: "runs n (entity_probe src dec (\<lambda>v. case v of
          None \<Rightarrow> discard src 1 ;; short_finish dst prev put enc (short_text [scalar_of 38]) (scalar_of 38)
        | Some (k, text) \<Rightarrow> discard src k ;; short_finish dst prev put enc (short_text text) (scalar_of 59))) s []
    (s(src := map enc xs, dst := rev (map put (short_text [scalar_of 38])) @ s dst, prev := [enc (scalar_of 38)]))"
    by (rule entity_probe_runs[where enc=enc and xs="scalar_of 38 # xs"])
       (use inv top cap frag core in \<open>simp_all only: option.case prod.case\<close>)
  have w: "map dec (take 2 (s src)) = scalar_of 38 # take 1 xs"
    using top inv by (simp add: take_map comp_def)
  have ne: "scalar_of 38 \<noteq> scalar_of 92"
    by (simp add: point_inject[symmetric] point_scalar_of scalar_valid_def)
  show ?thesis unfolding short_lex_def
    apply (rule window_runs)
     using cap top apply simp
    using probe by (simp only: w list.case if_not_P[OF ne] simp_thms if_True)
qed

end
