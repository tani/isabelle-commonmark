theory Counter_Program_Codes imports Shift_Grammar begin

section \<open>Numerical indices and many-one maps\<close>
text \<open>A code is a list of instructions. Address zero halts. Nonzero
addresses select list entries starting at one. A register is given by
two bits. The low bit of the instruction selects increment or conditional
decrement, and the remaining fields encode the register and successors.
All jump targets are reduced modulo one plus the length of the table.
The carrier of control addresses is nat. Its reachable part is finite.\<close>

type_synonym reg = "bool \<times> bool"
definition codeC :: "nat \<Rightarrow> (nat,reg) counter" where
 "codeC e pc = (let xs=list_decode e; L=length xs; w=xs!(pc-1);
     i=(odd (w div 2),odd (w div 4)); jump=(\<lambda>q. q mod Suc L);
     z=fst (prod_decode (w div 8)); r=snd (prod_decode (w div 8))
    in if pc=0 \<or> L<pc then GoC 0 else
       if even w then IncC i (jump r) else TestC i (jump z) (jump r))"

primrec run_index :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,reg) cfgC" where
 "run_index e x 0 = (1,\<lambda>i. if i=(False,False) then x else 0)"
| "run_index e x (Suc t) = tickC (codeC e (fst (run_index e x t))) (snd (run_index e x t))"

lemma run_index_control_bound: "fst (run_index e x (Suc t)) \<le> length (list_decode e)"
  by (simp only: run_index.simps codeC_def Let_def; auto split: if_splits intro: less_Suc_eq_le[THEN iffD1])

lemma run_index_blank: "run_index e 0 t = stateC (codeC e) 1 t"
  by (induction t; simp)

definition stagesC :: evaluator where
 "stagesC e x s = (if fst (run_index e x s) = 0 then Some (snd (run_index e x s) (False,False)) else None)"

lemma stopped: "fst (run_index e x t)=0 \<Longrightarrow> run_index e x (t+j) = run_index e x t"
  by (induction j; simp add: codeC_def Let_def; metis prod.collapse)

lemma stable_answer:
 "stagesC e x t = Some a \<Longrightarrow> stagesC e x (t+j) = Some a"
  unfolding stagesC_def by (auto split: if_splits simp: stopped)

theorem nonhalting_to_certification:
 "certified (trapC (codeC e) 1 (\<lambda>q. q=0)) \<longleftrightarrow> (\<forall>s. stagesC e 0 s = None)"
proof -
  have h: "(\<forall>s. stagesC e 0 s = None) = (\<forall>n. stagesC e 0 (Suc n) = None)"
    proof
    assume "\<forall>s. stagesC e 0 s = None" then show "\<forall>n. stagesC e 0 (Suc n) = None" by blast
  next
    assume a: "\<forall>n. stagesC e 0 (Suc n) = None"
    show "\<forall>s. stagesC e 0 s = None" by (rule allI, rename_tac s, case_tac s, simp add: stagesC_def, simp only: a[rule_format])
  qed
  show ?thesis by (subst h, simp only: trap_certified_iff alarms_def stagesC_def run_index_blank; simp)
qed

definition matrixC :: family3 where
 "matrixC j i u t = (case prod_decode j of (e,x) \<Rightarrow>
     stagesC e (prod_encode (x,prod_encode (i,u))) t \<noteq> None)"
definition source3 where
 "source3 e x = (\<exists>i. \<forall>u. \<exists>t. stagesC e (prod_encode (x,prod_encode (i,u))) t \<noteq> None)"
definition source2 where
 "source2 e x = (\<exists>u. \<forall>t. stagesC e (prod_encode (x,prod_encode (0,u))) t = None)"
abbreviation number where "number e x \<equiv> prod_encode (e,x)"
abbreviation reflected where "reflected j \<equiv> shifted (events (\<lambda>i u t. \<not> matrixC j i u t))"
abbreviation selector_machine where "selector_machine \<equiv> machine matrixC stagesC"
abbreviation hard_map where "hard_map j \<equiv> shifted (signal (matrixC j) selector_machine)"

lemma pair3: "third (matrixC (number e x)) = source3 e x"
  by (simp add: matrixC_def third_def source3_def)

theorem paired_reductions:
 "reflects_unary (reflected (number e x)) = (\<not> source3 e x)"
 "builds selector_machine (hard_map (number e x)) = source3 e x"
 "reflects_unary (hard_map (number e x))"
 "recursive_in (masks stagesC) (injury (matrixC (number e x)) (negative (masks stagesC))) = source3 e x"
 "finite {z. \<not>domain_of (injury (matrixC (number e x)) (\<lambda>_ _ _. False)) z} = source3 e x"
proof -
  show "reflects_unary (reflected (number e x)) = (\<not> source3 e x)"
    by (simp only: factorial_reflection[OF sparse_events] row_finite pair3[symmetric] third_def; blast)
  show "builds selector_machine (hard_map (number e x)) = source3 e x" by (simp only: machine_builds_iff pair3)
  show "reflects_unary (hard_map (number e x))" unfolding signal_def by (rule enumeration_rr)
  show "recursive_in (masks stagesC) (injury (matrixC (number e x)) (negative (masks stagesC))) = source3 e x"
    by (simp only: injury_recursive_iff pair3)
  show "finite {z. \<not>domain_of (injury (matrixC (number e x)) (\<lambda>_ _ _. False)) z} = source3 e x"
    by (simp only: cofinite_complete_matrix pair3)
qed

theorem paired_second:
  fixes e x :: nat
  assumes "k<h"
  defines "p \<equiv> \<lambda>n. events (\<lambda>i u t. \<not>matrixC (number e x) i u t) n = Some 0"
  shows "low_depth p h k = source2 e x" "unary_dfa p = source2 e x"
proof -
  show "low_depth p h k = source2 e x" unfolding p_def
    by (subst minimizing_row[OF assms(1)]) (simp add: source2_def matrixC_def)
  show "unary_dfa p = source2 e x" unfolding p_def
    by (subst bit_row) (simp add: source2_def matrixC_def)
qed

theorem selector_normal_form:
 "builds selector_machine (hard_map j) =
    (\<exists>t. \<forall>d n r q. \<exists>s a. selector_machine t d s = Some a \<and>
      reads a n = reads d (hard_map j n) \<and>
      (selector_machine t d r = None \<or> selector_machine t d r = Some a) \<and>
      (selector_machine t d q = None \<or> selector_machine t d q = Some a))"
 by (rule builds_normal_form)
end
