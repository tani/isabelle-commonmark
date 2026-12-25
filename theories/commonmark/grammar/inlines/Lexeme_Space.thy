theory Lexeme_Space
  imports RTG.RTG_Syntax Two_Sided_Trimming
begin

section \<open>Whitespace and line-break lexeme on generic lanes\<close>

text \<open>Interface.  Lanes @{text i}, @{text j}, @{text u} are three distinct
  tracks of one tape over an arbitrary symbol type.  Symbols encode scalars by
  @{text enc} and are decoded by @{text dec}, with @{text "dec (enc x) = x"}.
  The pass @{text "lex_space i j u dec code"} reads the lexeme that starts with
  a horizontal blank or a line feed.

  Input: @{text "s i = map enc xs"}, the work lane @{text j} and the result lane
  @{text u} empty.  Output: @{text j} empty again, @{text i} holds the unconsumed
  text @{text "snd (lex_space_of xs)"}, and @{text u} holds the single symbol
  @{text "code r"} for the finite result @{text "r = fst (lex_space_of xs)"}:
  \<^item> @{text Space_End}: only blanks up to the end of the text; all consumed;
  \<^item> @{text Space_Hard} / @{text Space_Soft}: blanks, a line feed, and the
    blanks after it are consumed; hard iff the blanks before the line feed end
    in two spaces;
  \<^item> @{text Space_Literal}: blanks followed by something else; exactly one
    scalar is consumed (the first blank), the rest is restored untouched.

  Work: the leading blanks are moved reversed onto @{text j}; the first two
  reversed scalars are inspected by a constant @{text window}; on a literal
  the blanks are moved back.  No other lane is touched, no list, count or
  offset is ever written to the tape.\<close>

datatype space_result = Space_End | Space_Hard | Space_Soft | Space_Literal

rtg_predicate space_pair :: "scalar list \<Rightarrow> bool" where
  "space_pair l" ::= "case l of [a, b] \<Rightarrow> point a = 32 \<and> point b = 32 | _ \<Rightarrow> False"
rtg_end

text \<open>A hard break needs the two scalars before the line feed to be spaces.\<close>

rtg_predicate space_hard :: "scalar list \<Rightarrow> bool" where
  "space_hard ws" ::= "space_pair (take 2 (rev ws))"
rtg_end

rtg_token lex_space_of :: "scalar list \<Rightarrow> space_result \<times> scalar list" where
  "lex_space_of xs" ::=
    "case dropWhile horizontal xs of
      [] \<Rightarrow> (Space_End, [])
    | d # r \<Rightarrow>
        if point d = 10
        then (if space_hard (takeWhile horizontal xs) then Space_Hard else Space_Soft,
              dropWhile horizontal r)
        else (Space_Literal, tl xs)"
rtg_end

text \<open>The scalar preceding the unconsumed text, given the first scalar @{text c}
  of the lexeme.\<close>

rtg_token lex_space_prev :: "scalar \<Rightarrow> space_result \<Rightarrow> scalar" where
  "lex_space_prev c r" ::=
    "case r of Space_Hard \<Rightarrow> scalar_of 10 | Space_Soft \<Rightarrow> scalar_of 10 | _ \<Rightarrow> c"
rtg_end

rtg_fragment lex_space :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> (space_result \<Rightarrow> 'a) \<Rightarrow>
    ('i,'a,scalar) phrase" where
  "lex_space i j u dec code" ::=
    \<open>scan_while i j (\<lambda>a. horizontal (dec a))\<close>
    inspect "v"
      (case_top "v i"
         on "None"
           (\<open>clear_stack j\<close>
            push "u" "code Space_End")
         on "Some a"
           (when_top "point (dec a) = 10"
              (bind_top "window j 2" "ws"
                 (\<open>clear_stack j\<close>
                  pop "i"
                  \<open>toss_while i (\<lambda>a. horizontal (dec a))\<close>
                  push "u" "code (if space_pair (map dec ws) then Space_Hard else Space_Soft)"))
            otherwise_top
              (\<open>drain j i\<close>
               pop "i"
               push "u" "code Space_Literal")))
rtg_end

lemma lex_space_while_map:
  assumes "\<And>x. dec (enc x) = x"
  shows "takeWhile (\<lambda>a. horizontal (dec a)) (map enc xs) = map enc (takeWhile horizontal xs)"
    and "dropWhile (\<lambda>a. horizontal (dec a)) (map enc xs) = map enc (dropWhile horizontal xs)"
  using assms by (induction xs) simp_all

lemma lex_space_dec_map:
  assumes "\<And>x. dec (enc x) = x"
  shows "map dec (map enc l) = l"
  using assms by (induction l) simp_all

theorem lex_space_derives:
  assumes dis: "i \<noteq> j" "i \<noteq> u" "j \<noteq> u"
    and dec: "\<And>x. dec (enc x) = x"
    and input: "s i = map enc xs" and work: "s j = []" and out: "s u = []"
    and room: "length (s i) \<le> n" and pos: "0 < n"
  shows "derives n (lex_space i j u dec code) s []
    (s(i := map enc (snd (lex_space_of xs)), u := [code (fst (lex_space_of xs))]))"
proof -
  define ws where "ws = takeWhile horizontal xs"
  define rest where "rest = dropWhile horizontal xs"
  define t where "t = s(i := map enc rest, j := rev (map enc ws))"
  have xs: "xs = ws @ rest" by (simp add: ws_def rest_def)
  have scan: "derives n (scan_while i j (\<lambda>a. horizontal (dec a))) s [] t"
  proof -
    have cap: "length (s i) + length (s j) \<le> n" using room work by simp
    show ?thesis using scan_while_derives[OF dis(1) cap, of "\<lambda>a. horizontal (dec a)"]
      by (simp only: input work lex_space_while_map[of dec enc xs, OF dec] ws_def rest_def t_def append_Nil2)
  qed
  have ti: "t i = map enc rest" and tj: "t j = rev (map enc ws)" and tu: "t u = []"
    using dis out by (simp_all add: t_def)
  have cap_u: "length (t u) < n" using tu pos by simp
  have jroom: "length (t j) \<le> n" using room input xs tj by simp
  show ?thesis
  proof (cases rest)
    case Nil
    have lex: "lex_space_of xs = (Space_End, [])"
      using Nil by (simp add: lex_space_of_def rest_def[symmetric])
    have clear: "derives n (clear_stack j) t [] (t(j := []))" by (rule clear_stack_derives)
    have put: "derives n (Store u (code Space_End)) (t(j := [])) [] ((t(j := []))(u := [code Space_End]))"
    proof -
      have room: "length ((t(j := [])) u) < n" using cap_u dis by simp
      show ?thesis using scalar_put[where s="t(j := [])" and i=u and n=n and a="code Space_End", OF room] tu dis by simp
    qed
    have body: "derives n (clear_stack j ;; Store u (code Space_End)) t [] ((t(j := []))(u := [code Space_End]))"
      by (rule derives_seq0[OF clear put])
    have insp: "derives n (Predict (\<lambda>v. case v i of
        None \<Rightarrow> clear_stack j ;; Store u (code Space_End)
      | Some a \<Rightarrow>
          if point (dec a) = 10
          then window j 2 (\<lambda>ws. clear_stack j ;; Discard i ;;
                 toss_while i (\<lambda>a. horizontal (dec a)) ;;
                 Store u (code (if space_pair (map dec ws) then Space_Hard else Space_Soft)))
          else drain j i ;; Discard i ;; Store u (code Space_Literal))) t []
        ((t(j := []))(u := [code Space_End]))"
      by (rule derives.inspect) (use body ti Nil in \<open>simp add: peek_def\<close>)
    have eq: "(t(j := []))(u := [code Space_End]) =
        s(i := map enc (snd (lex_space_of xs)), u := [code (fst (lex_space_of xs))])"
      using dis work Nil lex by (auto simp: t_def fun_eq_iff)
    show ?thesis unfolding lex_space_def eq[symmetric] by (rule derives_seq0[OF scan insp])
  next
    case (Cons d r)
    have ti': "t i = enc d # map enc r" using ti Cons by simp
    have peek: "peek t i = Some (enc d)" by (simp add: peek_def ti')
    show ?thesis
    proof (cases "point d = 10")
      case True
      have lex: "lex_space_of xs =
          (if space_hard ws then Space_Hard else Space_Soft, dropWhile horizontal r)"
        using True Cons by (simp add: lex_space_of_def rest_def[symmetric] ws_def[symmetric])
      have take2: "take 2 (t j) = map enc (take 2 (rev ws))" by (simp add: tj rev_map take_map)
      have hard: "space_pair (map dec (take 2 (t j))) = space_hard ws"
        unfolding space_hard_def take2 using lex_space_dec_map[of dec enc "take 2 (rev ws)"] dec by simp
      define t4 where "t4 = ((t(j := []))(i := map enc (dropWhile horizontal r)))
        (u := [code (if space_hard ws then Space_Hard else Space_Soft)])"
      have c1: "derives n (clear_stack j) t [] (t(j := []))" by (rule clear_stack_derives)
      have c2: "derives n (Discard i) (t(j := [])) [] ((t(j := []))(i := map enc r))"
        by (rule derives.toss) (use dis ti' in simp)
      have c3: "derives n (toss_while i (\<lambda>a. horizontal (dec a))) ((t(j := []))(i := map enc r)) []
          ((t(j := []))(i := map enc (dropWhile horizontal r)))"
        using toss_while_derives[of n i "\<lambda>a. horizontal (dec a)" "(t(j := []))(i := map enc r)"]
        by (simp add: lex_space_while_map[of dec enc r, OF dec])
      have c4: "derives n (Store u (code (if space_hard ws then Space_Hard else Space_Soft)))
          ((t(j := []))(i := map enc (dropWhile horizontal r))) [] t4"
      proof -
        have room: "length (((t(j := []))(i := map enc (dropWhile horizontal r))) u) < n"
          using cap_u dis by simp
        show ?thesis unfolding t4_def
          using scalar_put[where s="(t(j := []))(i := map enc (dropWhile horizontal r))" and i=u and n=n
            and a="code (if space_hard ws then Space_Hard else Space_Soft)", OF room] tu dis by simp
      qed
      have cont: "derives n (clear_stack j ;; Discard i ;; toss_while i (\<lambda>a. horizontal (dec a)) ;;
          Store u (code (if space_pair (map dec (take 2 (t j))) then Space_Hard else Space_Soft))) t [] t4"
        unfolding hard by (rule derives_seq0[OF c1 derives_seq0[OF c2 derives_seq0[OF c3 c4]]])
      have win: "derives n (window j 2 (\<lambda>w. clear_stack j ;; Discard i ;;
          toss_while i (\<lambda>a. horizontal (dec a)) ;;
          Store u (code (if space_pair (map dec w) then Space_Hard else Space_Soft)))) t [] t4"
        by (rule window_derives[where i=j and m=2 and s=t and n=n and k="\<lambda>w. clear_stack j ;; Discard i ;;
          toss_while i (\<lambda>a. horizontal (dec a)) ;;
          Store u (code (if space_pair (map dec w) then Space_Hard else Space_Soft))"])
           (rule jroom, rule cont)
      have insp: "derives n (Predict (\<lambda>v. case v i of
          None \<Rightarrow> clear_stack j ;; Store u (code Space_End)
        | Some a \<Rightarrow>
            if point (dec a) = 10
            then window j 2 (\<lambda>ws. clear_stack j ;; Discard i ;;
                   toss_while i (\<lambda>a. horizontal (dec a)) ;;
                   Store u (code (if space_pair (map dec ws) then Space_Hard else Space_Soft)))
            else drain j i ;; Discard i ;; Store u (code Space_Literal))) t [] t4"
        by (rule derives.inspect) (use win peek True dec in \<open>simp add: peek_def ti'\<close>)
      have eq: "t4 = s(i := map enc (snd (lex_space_of xs)), u := [code (fst (lex_space_of xs))])"
        using dis work lex by (auto simp: t4_def t_def fun_eq_iff)
      show ?thesis unfolding lex_space_def eq[symmetric] by (rule derives_seq0[OF scan insp])
    next
      case False
      obtain c cs where xc: "xs = c # cs" using xs Cons by (cases ws) auto
      have lex: "lex_space_of xs = (Space_Literal, tl xs)"
        using False Cons by (simp add: lex_space_of_def rest_def[symmetric])
      have xs_tl: "tl xs = cs" by (simp add: xc)
      have cap: "length (t j) + length (t i) \<le> n"
        using room input xs tj ti by simp
      have rejoin: "rev (t j) @ t i = s i" by (simp add: tj ti input xs)
      have t1: "t(j := [], i := rev (t j) @ t i) = s"
        using dis work rejoin by (auto simp: t_def fun_eq_iff)
      have c1: "derives n (drain j i) t [] s"
        using drain_derives[of j i t n] dis cap unfolding t1 by simp
      have c2: "derives n (Discard i) s [] (s(i := map enc cs))"
        by (rule derives.toss) (simp add: input xc)
      have c3: "derives n (Store u (code Space_Literal)) (s(i := map enc cs)) []
          (s(i := map enc cs, u := [code Space_Literal]))"
      proof -
        have room: "length ((s(i := map enc cs)) u) < n" using out pos dis by simp
        show ?thesis
          using scalar_put[where s="s(i := map enc cs)" and i=u and n=n and a="code Space_Literal", OF room]
            out dis by simp
      qed
      have cont: "derives n (drain j i ;; Discard i ;; Store u (code Space_Literal)) t []
          (s(i := map enc cs, u := [code Space_Literal]))"
        by (rule derives_seq0[OF c1 derives_seq0[OF c2 c3]])
      have insp: "derives n (Predict (\<lambda>v. case v i of
          None \<Rightarrow> clear_stack j ;; Store u (code Space_End)
        | Some a \<Rightarrow>
            if point (dec a) = 10
            then window j 2 (\<lambda>ws. clear_stack j ;; Discard i ;;
                   toss_while i (\<lambda>a. horizontal (dec a)) ;;
                   Store u (code (if space_pair (map dec ws) then Space_Hard else Space_Soft)))
            else drain j i ;; Discard i ;; Store u (code Space_Literal))) t []
          (s(i := map enc cs, u := [code Space_Literal]))"
        by (rule derives.inspect) (use cont peek False dec in \<open>simp add: peek_def ti'\<close>)
      show ?thesis unfolding lex_space_def lex fst_conv snd_conv xs_tl by (rule derives_seq0[OF scan insp])
    qed
  qed
qed

lemma lex_space_of_shorter:
  assumes "xs \<noteq> []"
  shows "length (snd (lex_space_of xs)) < length xs"
proof (cases xs)
  case Nil then show ?thesis using assms by simp
next
  case (Cons c cs)
  have le: "length (dropWhile horizontal ys) \<le> length ys" for ys by (rule length_dropWhile_le)
  show ?thesis
  proof (cases "dropWhile horizontal xs")
    case Nil
    have "lex_space_of xs = (Space_End, [])" unfolding lex_space_of_def Nil by simp
    then show ?thesis using assms by simp
  next
    case (Cons d r)
    have "length (d # r) \<le> length xs" using le[of xs] Cons by simp
    then have lr: "length r < length xs" by simp
    show ?thesis using Cons lr le[of r] \<open>xs = c # cs\<close>
      by (auto simp: lex_space_of_def simp del: dropWhile.simps)
  qed
qed

end
