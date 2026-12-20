theory Finite_Transitions
imports CommonMark_LBT.Classical_CommonMark
begin

section \<open>Running on a list of transition rows\<close>

text \<open>A stack program can contain functions on the finite set of stack
tops. We remove even that operation from the transition rule. The only
parameters of the rule below are a finite list of rows, the control
state and the single cell under the head.\<close>

type_synonym ('q,'a,'b) rowsW = "('q \<times> 'a \<times> ('q,'a,'b) instruction option) list"

fun lookupW :: "('q,'a,'b) rowsW \<Rightarrow> ('q,'a,'b) transition" where
 "lookupW [] q a = None"
| "lookupW ((p,b,i)#rs) q a = (if p=q \<and> b=a then i else lookupW rs q a)"

lemma lookup_rowW:
 assumes "set rs \<subseteq> finite_table Q A d" "(q,a,d q a) \<in> set rs"
 shows "lookupW rs q a = d q a"
 using assms
proof (induction rs)
 case Nil then show ?case by simp
next
 case (Cons r rs)
 obtain p b i where r: "r = (p,b,i)" by (cases r) auto
 have i: "i = d p b" using Cons.prems(1) by (auto simp: r finite_table_def)
 show ?case using Cons.prems Cons.IH by (auto simp: r i)
qed

lemma lookup_tableW:
 assumes "set rs = finite_table Q UNIV d" "q \<in> Q"
 shows "lookupW rs q a = d q a"
 by (rule lookup_rowW[where Q=Q and A=UNIV]) (use assms in \<open>auto simp: finite_table_def\<close>)

lemma lookup_controlW:
 assumes tab: "set rs = finite_table Q UNIV d" and ctl: "finite_control Q UNIV B d"
 shows "finite_control Q UNIV B (lookupW rs)"
 using ctl unfolding finite_control_def by (simp add: lookup_tableW[OF tab])

lemma lookup_stepW:
 assumes tab: "set rs = finite_table Q UNIV d" and good: "alphabet_ok Q UNIV UNIV s"
 shows "stepL (lookupW rs) s = stepL d s"
proof (cases s)
 case (Conf q l r out)
 have q: "q \<in> Q" using good Conf by simp
 show ?thesis unfolding Conf by (cases r) (simp_all add: lookup_tableW[OF tab q])
qed

lemma lookup_reachW:
 assumes tab: "set rs = finite_table Q UNIV d" and ctl: "finite_control Q UNIV UNIV d"
     and good: "alphabet_ok Q UNIV UNIV s"
 shows "reachL (lookupW rs) s u \<longleftrightarrow> reachL d s u"
proof
 assume "reachL (lookupW rs) s u"
 then show "reachL d s u" using good
 proof (induction rule: reachL.induct)
  case refl show ?case by (rule reachL.refl)
 next
  case (extend a u v)
  have ok: "alphabet_ok Q UNIV UNIV u" by (rule local_alphabet_invariant[OF extend.IH[OF extend.prems] ctl extend.prems])
  show ?case by (rule reachL.extend[OF extend.IH[OF extend.prems]]) (use extend.hyps(2) lookup_stepW[OF tab ok] in simp)
 qed
next
 assume "reachL d s u"
 then show "reachL (lookupW rs) s u" using good
 proof (induction rule: reachL.induct)
  case refl show ?case by (rule reachL.refl)
 next
  case (extend a u v)
  have ok: "alphabet_ok Q UNIV UNIV u" by (rule local_alphabet_invariant[OF extend.hyps(1) ctl extend.prems])
  show ?case by (rule reachL.extend[OF extend.IH[OF extend.prems]]) (simp only: lookup_stepW[OF tab ok] extend.hyps(2))
 qed
qed
end
