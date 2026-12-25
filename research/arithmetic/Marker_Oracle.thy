theory Marker_Oracle imports Marker_Reflection Inversion begin

section \<open>Summaries of powers of the a transition\<close>

definition block_period :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "block_period P b p \<longleftrightarrow> 0 < (p::nat) \<and>
      (\<forall>n\<ge>b. \<forall>u v. P (u @ as0 (n+p) @ v) = P (u @ as0 n @ v))"

lemma repetition:
  fixes f :: "nat \<Rightarrow> 'a"
  assumes "\<not>inj f"
  obtains i j where "i<j" "f i=f j"
  using assms unfolding inj_def by (metis nat_neq_iff)

theorem every_reader_period:
  assumes "reader P"
  shows "\<exists>b p. block_period P b p"
proof -
  obtain r :: "bool list \<Rightarrow> nat \<times> bool" and step F where
    f: "finite (range r)" and st: "\<And>w b. r (w@[b]) = step b (r w)"
    and result: "\<And>w. P w = (r w \<in> F)" using assms unfolding reader_def by blast
  have extend: "r (u@v) = r (w@v)" if "r u = r w" for u w v
    by (induction v rule: rev_induct) (simp_all only: append_Nil2 append_assoc[symmetric] st that)
  let ?g = "\<lambda>n. range (\<lambda>w. (r w, r (w @ as0 n)))"
  have fin: "finite (range ?g)"
    by (rule finite_subset[of _ "Pow (range r \<times> range r)"]) (auto simp: f)
  have "\<not>inj ?g" using finite_imageD[OF fin] by auto
  then obtain i j where ij: "i<j" and eq: "?g i=?g j" by (rule repetition)
  have base: "r (u @ as0 i) = r (u @ as0 j)" for u
  proof -
    have "(r u,r (u@as0 i)) \<in> ?g j" unfolding eq[symmetric] by (rule range_eqI[of _ _ u], simp)
    then obtain w where a: "r u = r w" "r (u@as0 i)=r (w@as0 j)" by auto
    show ?thesis using extend[OF a(1), of "as0 j"] a(2) by simp
  qed
  show ?thesis unfolding block_period_def
  proof (rule exI[of _ i], rule exI[of _ "j-i"], rule conjI, use ij in simp, intro allI impI)
    fix n u v assume n: "i\<le>n"
    have a: "n+(j-i) = j+(n-i)" "i+(n-i)=n" using ij n by arith+
    have h: "r ((u @ as0 i) @ (as0 (n-i) @ v)) = r ((u @ as0 j) @ (as0 (n-i) @ v))"
      by (rule extend[OF base])
    have e: "r (u @ as0 (i+(n-i)) @ v) = r (u @ as0 (j+(n-i)) @ v)"
      using h by (simp only: append_assoc replicate_add)
    show "P (u @ as0 (n+(j-i)) @ v) = P (u @ as0 n @ v)"
      by (simp only: result a(1) e[unfolded a(2),symmetric])
  qed
qed

text \<open>The output test is available for finite evaluation and is accompanied
  by a period of its a transition. The selector returns a unary finite code.\<close>

definition binary_selector where
 "binary_selector f C \<longleftrightarrow> (\<forall>P b p. reader P \<longrightarrow> block_period P b p \<longrightarrow> 
     (\<forall>n. reads (C P b p) n = P (f n)))"

definition binary_compile where
 "binary_compile W e P b p = encode (2*(2*b+wait_all W e p)) (2*p)
    (\<lambda>n. P (marked_word (offset e) n))"

lemma after_wait:
  assumes uniq: "unique_stream e" and hi: "wait_all (occurred e) e p \<le> m" and p: "0<p"
  shows "p dvd offset e m"
proof (cases "e m")
  case None then show ?thesis by (simp add: offset_def)
next
  case (Some i)
  have "i \<ge> p"
  proof (rule ccontr)
    assume "\<not> i \<ge> p"
    then have "i < p" by simp
    then obtain k where k: "k < wait_all (occurred e) e p" "e k = Some i"
      using wait_all_terminates[where p=p and e=e] Some unfolding occurred_def by blast
    have "k=m" using k Some uniq unfolding unique_stream_def by blast
    then show False using k hi by simp
  qed
  then have "p dvd (fact (Suc i)::nat)" by (intro dvd_fact) (use p in auto)
  then show ?thesis unfolding offset_def Some by simp
qed


lemma compile_binary:
  assumes uniq: "unique_stream e" and size: "\<And>n. 2*offset e n \<le> n"
  shows "binary_selector (marked_word (offset e)) (binary_compile (occurred e) e)"
proof (unfold binary_selector_def, intro allI impI)
  fix P b p m assume "reader P" and per: "block_period P b p"
  have pos: "p>0" and step: "\<And>n u v. n\<ge>b \<Longrightarrow> P (u@as0 (n+p)@v) = P (u@as0 n@v)"
    using per unfolding block_period_def by blast+
  let ?B = "2*b+wait_all (occurred e) e p"
  let ?q = "\<lambda>l r. P (as0 l @ True # as0 r)"
  have l: "?q (n+p) r = ?q n r" if "b\<le>n" for n r using step[OF that, of "[]" "True # as0 r"] by simp
  have r: "?q u (n+p) = ?q u n" if "b\<le>n" for u n using step[OF that, of "as0 u @ [True]" "[]"] by simp
  have eq: "?q (n+offset e n) (n-offset e n) = ?q n n" if hi: "?B\<le>n" for n
  proof -
    have high: "wait_all (occurred e) e p \<le> n" using hi by arith
    obtain k where k: "offset e n=p*k" using after_wait[OF uniq high pos] by (auto elim: dvdE)
    have h: "b\<le>n" "b\<le>n-offset e n" "n-offset e n+p*k=n" using size[of n] hi k by arith+
    have a: "?q (n+p*k) (n-offset e n) = ?q n (n-offset e n)"
      by (rule repeat_period[where b=b and P="\<lambda>t. ?q t (n-offset e n)"]) (rule l, assumption, rule h(1))
    have c: "?q n (n-offset e n+p*k) = ?q n (n-offset e n)"
      by (rule repeat_period[where b=b and P="\<lambda>t. ?q n t"]) (rule r, assumption, rule h(2))
    show ?thesis using a c[unfolded h(3)] by (simp only: k)
  qed
  have periodic: "P (marked_word (offset e) (n+2*p)) = P (marked_word (offset e) n)"
    if hi: "2*?B \<le> n" for n
  proof (cases "even n")
    case True
    have h: "b\<le>n" "b\<le>n+p" using hi by arith+
    have sum: "n+2*p=n+p+p" by arith
    have "P (as0 (n+2*p)) = P (as0 n)"
      using step[OF h(1), of "[]" "[]"] step[OF h(2), of "[]" "[]"]
      by (simp only: sum append_Nil append_Nil2)
    then show ?thesis by (simp add: True marked_word_def)
  next
    case False
    let ?i = "n div 2"
    have a: "?B\<le>?i" "?B\<le>?i+p" "b\<le>?i" "(n+2*p) div 2 = ?i+p" using hi by presburger+
    have c: "?q (?i+p) (?i+p) = ?q ?i ?i" by (simp only: l[OF a(3)] r[OF a(3)])
    have "odd (n+2*p)" using False by simp
    then show ?thesis by (simp only: marked_word_def Let_def False if_False a(4) eq[OF a(1)] eq[OF a(2)] c)
  qed
  show "reads (binary_compile (occurred e) e P b p) m = P (marked_word (offset e) m)"
    unfolding binary_compile_def by (rule reads_encode) (simp add: pos, rule periodic, assumption)
qed


lemma lead_join:
  "lead (u@v) = (if True \<in> set u then lead u else length u + lead v)"
  by (induction u) auto

lemma code_period: "block_period (\<lambda>w. reads d (lead w)) (pre d) (cyc d)"
proof -
  have l: "lead (as0 n @ w) = n+lead w" for n w by (induction n) simp_all
  show ?thesis unfolding block_period_def
  proof (intro conjI positive allI impI)
    fix n and u v :: "bool list" assume n: "pre d \<le> n"
    have h: "pre d \<le> length u + (n+lead v)" using n by arith
    have e: "length u + (n+cyc d + lead v) = length u + (n+lead v) + cyc d" by arith
    show "reads d (lead (u @ as0 (n+cyc d) @ v)) = reads d (lead (u @ as0 n @ v))"
      by (cases "True \<in> set u"; simp only: lead_join[of u] l e reads_period[OF h] if_True if_False)
  qed
qed

definition odd_code where
 "odd_code q = encode (pre q) (cyc q) (\<lambda>n. reads q (2*n+1))"

lemma odd_code_correct: "reads (odd_code q) n = reads q (2*n+1)"
  unfolding odd_code_def
proof (rule reads_encode[OF positive])
  fix m assume m: "pre q \<le> m"
  have a: "pre q \<le> 2*m+1" "pre q \<le> 2*m+1+cyc q" using m by arith+
  have eq: "2*(m+cyc q)+1=2*m+1+cyc q+cyc q" by arith
  show "reads q (2*(m+cyc q)+1) = reads q (2*m+1)"
    by (simp only: eq reads_period[OF a(1)] reads_period[OF a(2)])
qed

definition project_selector where
  "project_selector C d = odd_code (C (\<lambda>w. reads d (lead w)) (pre d) (cyc d))"

lemma project_inverse:
  assumes sel: "binary_selector (marked_word (offset e)) C"
  shows "inverse_codes (shifted e) (project_selector C)"
proof (unfold inverse_codes_def, intro allI)
  fix d n
  have rd: "unary_dfa (reads d)" by (unfold finite_code, rule exI[of _ d], rule refl)
  have val: "reader (\<lambda>w. reads d (lead w))" by (rule reader_lead[OF rd])
  have h: "reads (C (\<lambda>w. reads d (lead w)) (pre d) (cyc d)) (2*n+1) =
     reads d (lead (marked_word (offset e) (2*n+1)))"
    by (rule sel[unfolded binary_selector_def, rule_format, OF val code_period])
  show "reads (project_selector C d) n = reads d (shifted e n)"
    by (simp only: project_selector_def odd_code_correct h; simp add: marked_word_def Let_def)
qed

theorem binary_enumeration:
  "binary_selector (marked_word (offset (single E))) (binary_compile (\<lambda>i. \<exists>s. E i s) (single E))"
proof -
  have eq: "occurred (single E) = (\<lambda>i. \<exists>s. E i s)" by (rule ext, rule single_labels)
  have s: "2*offset (single E) n \<le> n" for n unfolding single_def by (rule event_small)
  show ?thesis using compile_binary[OF single_unique s] by (simp only: eq)
qed

theorem recover_from_binary:
  "binary_selector (marked_word (offset (single E))) C \<Longrightarrow>
   recover (project_selector C) (single E) i = (\<exists>s. E i s)"
  by (rule selector_to_enumeration[OF project_inverse])

ML \<open>
  val results = @{thms every_reader_period compile_binary project_inverse binary_enumeration recover_from_binary}
  val _ = if null (Thm_Deps.all_oracles results) andalso forall (null o Thm.hyps_of) results
          then () else error "Unexpected proof dependency"
\<close>
end

