theory Effective_Selection imports Modulus begin

section \<open>Finite programs for both directions of effective selection\<close>
text \<open>We use the same evaluator for selectors and for bounds. A program
consists of a base program and a finite list of postprocessing instructions.
One instruction constructs a unary DFA using one bound. The other computes
a bound by querying finitely many residue tests. The program must wait for
all required answers. It does not test whether the given function is a
correct selector or a valid bound. The increment d is a fixed parameter.\<close>

definition safe_cut where "safe_cut C p = (if p=0 then 0 else cutoff C p)"
definition queries where
 "queries x = residue x ` {..<x}"
definition post_stage :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat option) \<Rightarrow> nat \<Rightarrow> nat option" where
 "post_stage d k v x = (if k=0 then
     (case v (cyc x) of None \<Rightarrow> None | Some b \<Rightarrow> Some (from_bound d (\<lambda>_. b) x))
    else if \<forall>y\<in>queries x. v y \<noteq> None then Some (safe_cut (\<lambda>y. the (v y)) x) else None)"

primrec pipe :: "(nat \<Rightarrow> nat) \<Rightarrow> evaluator \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
 "pipe d U t [] x s = U t x s"
| "pipe d U t (k#ops) x s = post_stage d k (\<lambda>y. pipe d U t ops y s) x"

definition toolsC :: "(nat \<Rightarrow> nat) \<Rightarrow> evaluator \<Rightarrow> evaluator" where
 "toolsC d U n = pipe d U (fst (prod_decode n)) (list_decode (snd (prod_decode n)))"
definition extendC where
 "extendC k n = prod_encode (fst (prod_decode n), list_encode (k # list_decode (snd (prod_decode n))))"
lemma baseC: "toolsC d U (prod_encode (t,0)) x s = U t x s"
  by (simp add: toolsC_def)
lemma extend_step:
 "toolsC d U (extendC k n) x s = post_stage d k (\<lambda>y. toolsC d U n y s) x"
  by (simp add: toolsC_def extendC_def)

definition persistent :: "evaluator \<Rightarrow> bool" where
 "persistent U = (\<forall>t x s y. U t x s = Some y \<longrightarrow> (\<forall>r\<ge>s. U t x r=Some y))"
lemma persistentC: "persistent stagesC"
 unfolding persistent_def by (metis stable_answer le_iff_add)

lemma cut_eq:
 assumes eq: "\<And>y. y\<in>queries x \<Longrightarrow> f y=g y"
 shows "safe_cut f x = safe_cut g x"
proof -
 have h: "(\<lambda>r. pre (f (residue x r))) ` {..<x} = (\<lambda>r. pre (g (residue x r))) ` {..<x}"
   by (rule image_cong, rule HOL.refl, simp add: eq queries_def imageI)
 show ?thesis unfolding safe_cut_def cutoff_def h by simp
qed

lemma post_persistent:
 assumes sub: "\<And>y b. v y=Some b \<Longrightarrow> w y=Some b" and hit: "post_stage d k v x = Some a"
 shows "post_stage d k w x = Some a"
proof (cases "k=0")
 case True then show ?thesis using sub hit by (cases "v (cyc x)"; auto simp: post_stage_def)
next
 case False
 have all: "\<And>y. y\<in>queries x \<Longrightarrow> v y\<noteq>None" using hit False unfolding post_stage_def by (auto split: if_splits)
 have eq: "\<And>y. y\<in>queries x \<Longrightarrow> w y=v y" using sub all by (metis option.exhaust)
 have h: "safe_cut (\<lambda>y. the (w y)) x = safe_cut (\<lambda>y. the (v y)) x" by (rule cut_eq, simp add: eq)
 show ?thesis using hit by (simp add: post_stage_def False eq all h)
qed

lemma tools_persistent:
 assumes "persistent U"
 shows "persistent (toolsC d U)"
proof -
 have h: "pipe d U t ops x s = Some y \<Longrightarrow> s\<le>r \<Longrightarrow> pipe d U t ops x r = Some y" for ops t x s y r
 proof (induction ops arbitrary: x y)
   case Nil show ?case unfolding pipe.simps by (rule assms[unfolded persistent_def, rule_format, OF Nil.prems(1)[unfolded pipe.simps] Nil.prems(2)])
 next
   case (Cons k ops)
   show ?case unfolding pipe.simps by (rule post_persistent[OF _ Cons.prems(1)[unfolded pipe.simps]], rule Cons.IH, assumption, rule Cons.prems(2))
 qed
 show ?thesis unfolding persistent_def toolsC_def using h by blast
qed

lemma common_time:
 assumes p: "persistent V" and t: "total_code V n f" and fin: "finite X"
 shows "\<exists>s. \<forall>x\<in>X. V n x s = Some (f x)"
proof -
 obtain T where h: "\<And>x. V n x (T x) = Some (f x)" using t unfolding total_code_def by (metis choice)
 show ?thesis by (rule exI[of _ "Max (T ` X)"], intro ballI, rule p[unfolded persistent_def, rule_format, OF h],
     rule Max_ge, rule finite_imageI[OF fin], rule imageI, assumption)
qed

lemma total_intro:
 assumes p: "persistent V" and h: "\<And>x. \<exists>s. V n x s = Some (f x)"
 shows "total_code V n f"
proof -
 have u: "a=f x" if a: "V n x s = Some a" for x s a
 proof -
   obtain r where r: "V n x r = Some (f x)" using h by blast
   have e: "V n x (s+r) = Some a" by (rule p[unfolded persistent_def, rule_format, OF a], simp)
   have f: "V n x (s+r) = Some (f x)" by (rule p[unfolded persistent_def, rule_format, OF r], simp)
   show ?thesis using e f by simp
 qed
 show ?thesis unfolding total_code_def using h u by blast
qed

theorem effective_modulus:
  assumes sp: "sparse_shifts d" and p: "persistent U"
  defines "V \<equiv> toolsC d U"
  shows "builds V (\<lambda>n. n+d n) \<longleftrightarrow> (\<exists>t B. total_code V t B \<and> modulus d B)"
proof -
 have v: "persistent V" unfolding V_def by (rule tools_persistent[OF p])
 have step: "V (extendC k n) x s = post_stage d k (\<lambda>y. V n y s) x" for k n x s
   unfolding V_def by (rule extend_step)
 show ?thesis
 proof
   assume "builds V (\<lambda>n. n+d n)"
   then obtain n C where c: "total_code V n C" and inv: "inverse_codes (\<lambda>n. n+d n) C"
      unfolding builds_def total_code_def by blast
   have m: "modulus d (safe_cut C)" using bounds_from_selector[OF sp inv] by (simp add: modulus_def safe_cut_def)
   have t: "total_code V (extendC 1 n) (safe_cut C)"
   proof (rule total_intro[OF v])
     fix x
     have fin: "finite (queries x)" by (simp add: queries_def)
     obtain s where h: "\<And>y. y\<in>queries x \<Longrightarrow> V n y s=Some (C y)" using common_time[OF v c fin] by blast
     have e: "safe_cut (\<lambda>y. the (V n y s)) x = safe_cut C x" by (rule cut_eq, simp add: h)
     show "\<exists>s. V (extendC 1 n) x s = Some (safe_cut C x)"
       by (rule exI[of _ s], simp add: step post_stage_def h e)
   qed
   show "\<exists>t B. total_code V t B \<and> modulus d B" using t m by blast
 next
   assume "\<exists>t B. total_code V t B \<and> modulus d B"
   then obtain n B where t: "total_code V n B" and m: "modulus d B" by blast
   have c: "total_code V (extendC 0 n) (from_bound d B)"
   proof (rule total_intro[OF v])
     fix x
     obtain s where h: "V n (cyc x) s=Some (B (cyc x))" using t unfolding total_code_def by blast
     show "\<exists>s. V (extendC 0 n) x s = Some (from_bound d B x)"
       by (rule exI[of _ s], simp add: step post_stage_def h from_bound_def)
   qed
   show "builds V (\<lambda>n. n+d n)" using c construct_from_bound[OF m] unfolding builds_def total_code_def by blast
 qed
qed
end
