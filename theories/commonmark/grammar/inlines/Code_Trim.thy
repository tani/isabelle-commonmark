theory Code_Trim
  imports RTG.RTG_Syntax Thematic_Break
begin

text \<open>The body arrives in reverse order.  Normalization reverses it onto the
  output stack.  A reversible scan checks for a non-space before either end
  is removed; the second reversal exposes the other end.\<close>

rtg_token code_norm :: "scalar \<Rightarrow> scalar" where
  "code_norm c" ::= "if c = scalar_of 10 then scalar_of 32 else c"
rtg_end

rtg_fragment code_trim_ends :: "'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> bool \<Rightarrow> ('i,'a,scalar) phrase" where
  "code_trim_ends i j sp nonspace" ::=
    inspect "v"
      (let_top "first" "v j = Some sp"
         (\<open>drain j i\<close>
          if_top "\<lambda>w. nonspace \<and> first \<and> w i = Some sp"
            (pop "i" \<open>drain i j\<close> pop "j")
          else_top
            (\<open>drain i j\<close>)))
rtg_end

rtg_fragment code_trim :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a,scalar) phrase" where
  "code_trim i j k enc dec" ::=
    \<open>route i j (\<lambda>x. [enc (code_norm (dec x))])\<close>
    bind_top "scan_probe j k (\<lambda>x. dec x = scalar_of 32)" "v"
      (\<open>code_trim_ends i j (enc (scalar_of 32)) (v \<noteq> None)\<close>)
rtg_end

lemma code_trim_ends_keep:
  assumes ij: "i \<noteq> j" and empty: "s i = []" and cap: "length (s j) \<le> n"
    and keep: "\<not> (nonspace \<and> peek s j = Some sp \<and> (case rev (s j) of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some sp)"
  shows "derives n (code_trim_ends i j sp nonspace) s [] s"
proof -
  define u where "u = s(j := [], i := rev (s j))"
  have a: "derives n (drain j i) s [] u"
    using drain_derives[of j i s n] ij empty cap by (simp add: u_def)
  have eq: "s(i := [], j := s j) = s"
    using empty by (auto simp: fun_eq_iff)
  have b: "derives n (drain i j) u [] s"
    using drain_derives[of i j u n] ij empty cap eq
    by (simp add: u_def fun_upd_twist[of j i])
  have p: "peek u i = (case rev (s j) of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
    by (simp add: u_def peek_def)
  have inner: "derives n (Predict (\<lambda>w. if nonspace \<and> peek s j = Some sp \<and> w i = Some sp
      then Discard i ;; drain i j ;; Discard j else drain i j)) u [] s"
    by (rule derives.inspect) (use b keep p in auto)
  show ?thesis unfolding code_trim_ends_def Let_def
    using derives.seq[OF a inner] by (simp add: derives.inspect)
qed

lemma code_trim_ends_remove:
  assumes ij: "i \<noteq> j" and empty: "s i = []"
    and word: "s j = sp # mid @ [sp]" and cap: "length (s j) \<le> n"
  shows "derives n (code_trim_ends i j sp True) s [] (s(j := mid))"
proof -
  define u where "u = s(j := [], i := sp # rev mid @ [sp])"
  define v where "v = u(i := rev mid @ [sp])"
  define w where "w = v(i := [], j := sp # mid)"
  have a: "derives n (drain j i) s [] u"
    using drain_derives[of j i s n] ij empty word cap by (simp add: u_def)
  have b: "derives n (Discard i) u [] v"
    unfolding v_def using ij by (intro derives.toss) (simp add: u_def)
  have c: "derives n (drain i j) v [] w"
    using drain_derives[of i j v n] ij cap word
    by (simp add: u_def v_def w_def)
  have d: "derives n (Discard j) w [] (s(j := mid))"
  proof -
    have eq: "w(j := mid) = s(j := mid)"
      using ij empty by (auto simp: w_def v_def u_def fun_eq_iff)
    have "derives n (Discard j) w [] (w(j := mid))"
      by (rule derives.toss) (simp add: w_def)
    then show ?thesis using eq by simp
  qed
  have inner: "derives n (Predict (\<lambda>v. if True \<and> v i = Some sp
          then Discard i ;; drain i j ;; Discard j else drain i j)) u [] (s(j := mid))"
    by (rule derives.inspect) (use b c d ij in \<open>simp add: u_def peek_def derives_seq0\<close>)
  show ?thesis unfolding code_trim_ends_def Let_def
    using derives.seq[OF a inner] word by (simp add: peek_def derives.inspect)
qed

rtg_render code_trim_result :: "'a \<Rightarrow> bool \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "code_trim_result sp nonspace xs" ::=
    "butlast (tl xs)"
      when "nonspace \<and> (case xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some sp \<and>
        (case rev xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some sp"
    | "xs" otherwise
rtg_end

lemma code_trim_ends_derives:
  assumes ij: "i \<noteq> j" and empty: "s i = []" and cap: "length (s j) \<le> n"
    and singleton: "nonspace \<Longrightarrow> s j \<noteq> [sp]"
  shows "derives n (code_trim_ends i j sp nonspace) s []
    (s(j := code_trim_result sp nonspace (s j)))"
proof (cases "nonspace \<and> peek s j = Some sp \<and>
    (case rev (s j) of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some sp")
  case False
  have r: "derives n (code_trim_ends i j sp nonspace) s [] s"
    by (rule code_trim_ends_keep[OF ij empty cap False])
  have "code_trim_result sp nonspace (s j) = s j"
    using False by (simp only: code_trim_result_def peek_def if_False)
  then show ?thesis using r by simp
next
  case True
  then obtain r where sr: "s j = sp # r"
    by (cases "s j") (auto simp: peek_def)
  have rn: "r \<noteq> []" using singleton True sr by auto
  obtain mid z where rz: "r = mid @ [z]"
    using rn by (cases r rule: rev_cases) auto
  have "z = sp" using True sr rz by simp
  then have word: "s j = sp # mid @ [sp]" using sr rz by simp
  have out: "code_trim_result sp nonspace (s j) = mid"
    using True word by (simp add: code_trim_result_def peek_def)
  show ?thesis using code_trim_ends_remove[OF ij empty word cap] True out by simp
qed

lemma code_trim_derives:
  assumes distinct: "distinct [i,j,k]" and input: "s i = rev (map enc body)"
    and empty: "s j = []" "s k = []" and cap: "length body \<le> n"
    and retract: "\<And>c. dec (enc c) = c"
    and xs_def: "xs = map (\<lambda>c. enc (code_norm c)) body"
    and b_def: "b = (dropWhile (\<lambda>x. dec x = scalar_of 32) xs \<noteq> [])"
  shows "derives n (code_trim i j k enc dec) s []
    (s(i := [], j := code_trim_result (enc (scalar_of 32)) b xs))"
proof -
  define u where "u = s(i := [], j := xs)"
  have ij: "i \<noteq> j" and jk: "j \<noteq> k" and ik: "i \<noteq> k"
    using distinct by auto
  have norm: "rev (map (\<lambda>x. enc (code_norm (dec x))) (rev (map enc body))) = xs"
    using retract by (simp add: xs_def rev_map[symmetric])
  have route: "derives n (route i j (\<lambda>x. [enc (code_norm (dec x))])) s [] u"
    using route_derives[of i j s "\<lambda>x. [enc (code_norm (dec x))]" n]
      ij input empty cap norm
    by (simp add: u_def)
  have uj: "u j = xs" and ui: "u i = []" and uk: "u k = []"
    using ij ik jk empty by (simp_all add: u_def)
  have len: "length xs \<le> n" using cap by (simp add: xs_def)
  have single: "b \<Longrightarrow> u j \<noteq> [enc (scalar_of 32)]"
    using retract[of "scalar_of 32"] by (auto simp: b_def uj)
  have ends0: "derives n (code_trim_ends i j (enc (scalar_of 32)) b) u []
      (u(j := code_trim_result (enc (scalar_of 32)) b (u j)))"
    by (rule code_trim_ends_derives) (use ij ui len uj single in auto)
  have ends: "derives n (code_trim_ends i j (enc (scalar_of 32)) b) u []
      (u(j := code_trim_result (enc (scalar_of 32)) b xs))"
    using ends0 uj by simp
  have flag: "(case dropWhile (\<lambda>x. dec x = scalar_of 32) (u j) of [] \<Rightarrow> False | _ # _ \<Rightarrow> True) = b"
    unfolding b_def uj by (cases "dropWhile (\<lambda>x. dec x = scalar_of 32) xs") (simp_all only: list.case list.distinct HOL.simp_thms)
  have scan: "derives n (scan_probe j k (\<lambda>x. dec x = scalar_of 32)
      (\<lambda>v. code_trim_ends i j (enc (scalar_of 32)) (v \<noteq> None))) u []
      (u(j := code_trim_result (enc (scalar_of 32)) b xs))"
  proof (rule scan_probe_derives)
    show "j \<noteq> k" by (rule jk)
    show "u k = []" by (rule uk)
    show "length (u j) \<le> n" using uj len by simp
    show "derives n (code_trim_ends i j (enc (scalar_of 32))
        ((case dropWhile (\<lambda>x. dec x = scalar_of 32) (u j) of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) \<noteq> None))
        u [] (u(j := code_trim_result (enc (scalar_of 32)) b xs))"
      using ends flag by (cases "dropWhile (\<lambda>x. dec x = scalar_of 32) (u j)") (simp_all only: list.case option.distinct HOL.simp_thms)
  qed
  show ?thesis using derives.seq[OF route scan]
    by (simp add: code_trim_def u_def)
qed

end