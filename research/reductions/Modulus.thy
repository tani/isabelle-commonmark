theory Modulus imports Spaced_Alarms begin

text \<open>Two extra registers suffice to force sparse sampling. The
lower-bound parameter here is the eventual divisibility of register
values on a designated set of states. No sparseness, normalization,
or growth condition is imposed on the original counter program.\<close>

abbreviation delayed where
 "delayed P q A i \<equiv> amount (padded P) (ActiveC False q) (report A) (Inl i)"
abbreviation delayedG where
 "delayedG P q A i \<equiv> shiftG (padded P) (ActiveC False q) (report A) (Inl i)"
lemma stamp_strict: "strict_mono stamp"
  by (simp add: strict_mono_Suc_iff)
lemma sample: "delayed P q A i (stamp n) = amount P q A i n"
  unfolding amount_def by (simp only: at_stamp report_at snd_conv, simp add: bank_def)
lemma nonzero_stamp:
 "delayed P q A i t \<noteq> 0 \<Longrightarrow> \<exists>n. t=stamp n"
proof -
  assume a: "delayed P q A i t \<noteq> 0"
  have "t \<in> {t. spaced P q A t}" using a by (auto simp: amount_def split: if_splits)
  then show ?thesis unfolding stamp_set by blast
qed

lemma sparse_sample: "sparse_shifts (delayed P q A i)"
proof (unfold sparse_shifts_def, intro allI impI)
  fix k::nat assume k: "0<k"
  show "\<exists>b. \<forall>t\<ge>b. delayed P q A i t \<noteq> 0 \<longrightarrow> delayed P q A i (t+k) = 0"
  proof (rule exI[of _ "stamp k"], intro allI impI)
    fix t assume b: "stamp k \<le> t" and pos: "delayed P q A i t \<noteq> 0"
    obtain n where e: "t=stamp n" using nonzero_stamp[OF pos] by blast
    have nk: "k\<le>n" using b e strict_monoD[OF stamp_strict, of n k] by arith
    have hi: "t+k < stamp (Suc n)" unfolding e stamp.simps(2) using nk by arith
    have lo: "stamp n<t+k" using k e by arith
    show "delayed P q A i (t+k) = 0" unfolding amount_def
      by (simp only: between[OF lo hi] if_False)
  qed
qed

definition eventual :: "(nat \<Rightarrow> nat) \<Rightarrow> bool" where "eventual d = (\<forall>p>0. \<exists>b. \<forall>t\<ge>b. p dvd (d t::nat))"
theorem counter_reflection_iff:
 "reflects_unary (outlen (delayedG P q A i)) \<longleftrightarrow> eventual (amount P q A i)"
proof -
  have eq: "{t. \<not> p dvd delayed P q A i t} = stamp ` {t. \<not>p dvd amount P q A i t}" for p
  proof (rule set_eqI)
    fix t
    show "(t \<in> {t. \<not> p dvd delayed P q A i t}) = (t \<in> stamp ` {t. \<not>p dvd amount P q A i t})"
    proof
      assume a: "t \<in> {t. \<not> p dvd delayed P q A i t}"
      have nz: "delayed P q A i t \<noteq> 0" using a by (metis mem_Collect_eq dvd_0_right)
      obtain n where e: "t=stamp n" using nonzero_stamp[OF nz] by blast
      show "t \<in> stamp ` {t. \<not>p dvd amount P q A i t}" using a by (rule_tac x=n in image_eqI; auto simp: e sample)
    next
      assume "t \<in> stamp ` {t. \<not>p dvd amount P q A i t}"
      then show "t \<in> {t. \<not> p dvd delayed P q A i t}" by (auto simp: sample)
    qed
  qed
  have inj: "inj stamp" using stamp_strict by (rule strict_mono_on_imp_inj_on)
  have im: "finite (stamp ` X) = finite X" for X using inj by (meson finite_imageD finite_imageI inj_on_subset subset_UNIV)
  show ?thesis unfolding shift_grammar_correct(2) sparse_reflection[OF sparse_sample] eq im finite_exceptions eventual_def by simp
qed

definition modulus :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
 "modulus d B = (\<forall>p>0. \<forall>n\<ge>B p. p dvd (d n::nat))"
definition from_bound where
 "from_bound d B a = encode (max (pre a) (B (cyc a))) (cyc a) (\<lambda>n. reads a (n+d n))"

theorem construct_from_bound:
  assumes m: "modulus d B"
  shows "inverse_codes (\<lambda>n. n+d n) (from_bound d B)"
proof -
  have per: "reads a (n+d n) = reads a n" if h: "max (pre a) (B (cyc a))\<le>n" for a n
  proof -
    have "cyc a dvd d n" using m h positive[of a] unfolding modulus_def by auto
    then obtain j where e: "d n=cyc a*j" by (elim dvdE)
    have lo: "pre a\<le>n" using h by simp
    show ?thesis unfolding e by (rule repeat_period[where P="reads a", OF reads_period lo])
  qed
  show ?thesis unfolding inverse_codes_def from_bound_def
  proof (intro allI, rule reads_encode[OF positive])
    fix a n assume b: "max (pre a) (B (cyc a))\<le>n"
    have hi: "max (pre a) (B (cyc a))\<le>n+cyc a" using b by arith
    show "reads a (n+cyc a+d (n+cyc a))=reads a (n+d n)"
      by (simp only: per[OF hi] per[OF b], rule reads_period, use b in simp)
  qed
qed

theorem bounds_from_selector:
  assumes sp: "sparse_shifts d" and inv: "inverse_codes (\<lambda>n. n+d n) C"
  shows "modulus d (cutoff C)"
proof -
  have rr: "reflects_unary (\<lambda>n. n+d n)" unfolding regular_codes
    using inv unfolding inverse_codes_def by metis
  have f: "\<And>p. 0<p \<Longrightarrow> finite {n. \<not>p dvd d n}" using rr sparse_reflection[OF sp] by blast
  show ?thesis unfolding modulus_def by (intro allI impI, rule shift_cutoff[OF inv f], assumption+)
qed
end
