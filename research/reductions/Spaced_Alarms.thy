theory Spaced_Alarms imports Counter_Padding begin

abbreviation spaced where "spaced P q A \<equiv> alarms (padded P) (ActiveC False q) (report A)"
lemma report_at:
 "historyC P q (Suc (stamp n)) =
   (ReportC (odd n) (fst (stateC P q (Suc n))),bank (snd (stateC P q (Suc n))) (odd n) n 0)"
 by (simp only: stateC.simps(2) active_at fst_conv snd_conv padded.simps active_step)

lemma at_stamp: "spaced P q A (stamp n) = alarms P q A n"
 by (simp only: alarms_def report_at fst_conv report.simps)

lemma between:
 assumes lo: "stamp n < t" and hi: "t < stamp (Suc n)"
 shows "\<not> spaced P q A t"
proof -
 let ?r = "snd (stateC P q (Suc n))"
 let ?p = "fst (stateC P q (Suc n))"
 have h: "bank ?r (odd n) n 0 (Inr (odd n))=n" by (simp add: bank_def)
 have w: "historyC P q (stamp n+2)=(WaitC (odd n) ?p,bank ?r (odd n) (Suc n) 0)"
   by (subst add_2_eq_Suc', subst stateC.simps(2), simp only: report_at fst_conv snd_conv padded.simps tickC.simps h bank_update(2))
 show ?thesis
 proof (cases "Suc t=stamp (Suc n)")
   case True then show ?thesis by (simp only: alarms_def True active_at fst_conv report.simps; simp)
 next
   case False
   have b: "t-stamp n-1 \<le> 2*Suc n" using False hi unfolding stamp.simps(2) by arith
   have e: "Suc t=stamp n+2+(t-stamp n-1)" using lo by arith
   show ?thesis unfolding alarms_def e by (rule conjunct2[OF waiting[OF w], rule_format, OF b])
 qed
qed

lemma covers: "\<exists>n. stamp n\<le>t \<and> t<stamp (Suc n)"
proof (induction t)
 case 0 show ?case by (rule exI[of _ 0]) simp
next
 case (Suc t)
 then obtain n where n: "stamp n\<le>t" "t<stamp (Suc n)" by blast
 show ?case
 proof (cases "Suc t<stamp (Suc n)")
   case True then show ?thesis using n by (rule_tac x=n in exI; arith)
 next
   case False then have "Suc t=stamp (Suc n)" using n by arith
   then show ?thesis by (rule_tac x="Suc n" in exI; simp)
 qed
qed

lemma stamp_set:
 "{t. spaced P q A t} = stamp ` {n. alarms P q A n}"
proof (rule set_eqI)
 fix t
 obtain n where n: "stamp n \<le> t" "t<stamp (Suc n)" using covers by blast
 show "(t \<in> {t. spaced P q A t}) = (t \<in> stamp ` {n. alarms P q A n})"
 proof
   assume a: "t \<in> {t. spaced P q A t}"
   have "stamp n=t" using a between[OF _ n(2), where P=P and q=q and A=A] n(1) by (auto; arith)
   then show "t \<in> stamp ` {n. alarms P q A n}" by (rule_tac x=n in image_eqI) (use a at_stamp[of P q A n] in auto)
 next
   assume "t \<in> stamp ` {n. alarms P q A n}"
   then show "t \<in> {t. spaced P q A t}" by (auto simp only: at_stamp)
 qed
qed

theorem spaced_regular:
 "unary_dfa (spaced P q A) \<longleftrightarrow> finite {n. alarms P q A n}"
proof (unfold periodic_dfa[symmetric], rule iffI)
 assume "upred (spaced P q A)"
 then obtain p b where p: "0<p" and per: "\<And>n. b\<le>n \<Longrightarrow> spaced P q A (n+p) = spaced P q A n"
    unfolding upred_def by auto
 have ge: "m\<le>stamp m" for m by (induction m; simp; arith)
 show "finite {n. alarms P q A n}" unfolding finite_exceptions
 proof (rule exI[of _ "max p b"], intro allI impI)
   fix n assume n: "max p b\<le>n"
   have lo: "stamp n < stamp n+p" using p by arith
   have hi: "stamp n+p < stamp (Suc n)" using n by (simp; arith)
   have b: "b \<le> stamp n" using n ge[of n] by arith
   show "\<not>alarms P q A n" using between[OF lo hi, where P=P and q=q and A=A] per[OF b] at_stamp by metis
 qed
next
 assume fin: "finite {n. alarms P q A n}"
 have "finite {t. spaced P q A t}" by (simp only: stamp_set finite_imageI[OF fin])
 then obtain b where b: "\<And>n. b\<le>n \<Longrightarrow> \<not>spaced P q A n" unfolding finite_exceptions by blast
 show "upred (spaced P q A)" unfolding upred_def
   by (rule exI[of _ 1], rule conjI, simp, rule exI[of _ b]) (auto simp: b)
qed

definition binary_gate where "binary_gate P q A = bitC (padded P) (ActiveC False q) (report A)"
theorem binary_gate_regular_iff:
 "certified (binary_gate P q A)" "grammar_nesting (binary_gate P q A)=1"
 "unary_dfa (\<lambda>n. execute (binary_gate P q A) (replicate n ()) = Some [True]) =
    finite {n. alarms P q A n}"
proof -
 show "certified (binary_gate P q A)" "grammar_nesting (binary_gate P q A)=1"
   unfolding binary_gate_def by (rule bit_grammar_correct)+
 have e: "execute (binary_gate P q A) (replicate n ()) = Some [spaced P q A n]" for n
   unfolding binary_gate_def execute_correct[OF bit_grammar_correct(1)]
   using bit_grammar_correct(2)[where P="padded P" and q="ActiveC False q" and A="report A" and xs="replicate n ()"] by simp
 show "unary_dfa (\<lambda>n. execute (binary_gate P q A) (replicate n ()) = Some [True]) =
    finite {n. alarms P q A n}" by (simp add: e spaced_regular)
qed
end
