theory Well_Formedness_Code
  imports Grammar_Execution
begin

section \<open>Deciding well-formedness on enumerable alphabets\<close>

text \<open>The logical scope condition uses a union over all observations.
  For the reference interpreter one can instead test each call against
  the remaining names, quantifying over the finite set of views only at
  an observation. For large alphabets this enumeration is prohibitive;
  a certificate discharges exactly these checks before code generation.\<close>

primrec calls_in :: "'v list \<Rightarrow> ('v,'i,'a,'out) rhs \<Rightarrow> bool" where
  "calls_in vs (Terminal a) = True"
| "calls_in vs (Call v) = (v \<in> set vs)"
| "calls_in vs (Observe f) = (\<forall>t. calls_in vs (f t))"
| "calls_in vs (Cat p q) = (calls_in vs p \<and> calls_in vs q)"
| "calls_in vs (Alternative g p q) = (calls_in vs p \<and> calls_in vs q)"
| "calls_in vs (Many R g p) = calls_in vs p"

lemma calls_in_iff: "calls_in vs p \<longleftrightarrow> mentions p \<subseteq> set vs"
proof (induction p)
  case (Observe f)
  show ?case by (simp add: Observe.IH[OF rangeI] UN_subset_iff)
qed auto

lemma scoped_code [code]:
  "scoped [] = True"
  "scoped (r#rs) = (let vs = map fst rs in
     fst r \<notin> set vs \<and> calls_in vs (snd r) \<and> scoped rs)"
  by (simp_all add: calls_in_iff Let_def)

lemma well_formed_code [code]:
  "well_formed G \<longleftrightarrow> 3 \<le> multiplier G \<and> scoped (productions G) \<and>
     start_symbol G \<in> set (map fst (productions G)) \<and>
     (\<forall>x y. raw_code G x = raw_code G y \<longrightarrow> x = y)"
  by (auto simp: well_formed_def inj_def)

end
