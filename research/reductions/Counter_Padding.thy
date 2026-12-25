theory Counter_Padding imports Counter_Program_Codes begin

section \<open>Spacing the reporting states of an arbitrary counter program\<close>

datatype 'q phaseC = ActiveC bool 'q | ReportC bool 'q | WaitC bool 'q | CarryC bool 'q
fun liftC :: "bool \<Rightarrow> ('q,'i) opC \<Rightarrow> ('q phaseC,'i+bool) opC" where
 "liftC d (GoC q) = GoC (ReportC d q)"
| "liftC d (IncC i q) = IncC (Inl i) (ReportC d q)"
| "liftC d (TestC i p q) = TestC (Inl i) (ReportC d p) (ReportC d q)"
fun padded :: "('q,'i) counter \<Rightarrow> ('q phaseC,'i+bool) counter" where
 "padded P (ActiveC d q) = liftC d (P q)"
| "padded P (ReportC d q) = IncC (Inr d) (WaitC d q)"
| "padded P (WaitC d q) = TestC (Inr d) (ActiveC (\<not>d) q) (CarryC d q)"
| "padded P (CarryC d q) = IncC (Inr (\<not>d)) (WaitC d q)"
fun report where
 "report A (ReportC d q) = A q"
| "report A _ = False"

definition bank where "bank R d m n = case_sum R (\<lambda>b. if b=d then m else n)"
lemma bank_update:
 "(bank R d m n)(Inl i:=k) = bank (R(i:=k)) d m n"
 "(bank R d m n)(Inr d:=k) = bank R d k n"
 "(bank R d m n)(Inr (\<not>d):=k) = bank R d m k"
 "bank R d m n = bank R (\<not>d) n m"
 by (rule ext, case_tac x, auto simp: bank_def)+

lemma active_step:
 "tickC (liftC d u) (bank R d m n) =
   (ReportC d (fst (tickC u R)),bank (snd (tickC u R)) d m n)"
proof -
  have h: "bank R d m n (Inl i) = R i" for i by (simp add: bank_def)
  show ?thesis by (cases u; simp only: liftC.simps tickC.simps h bank_update(1); simp split: if_splits)
qed

abbreviation historyC where "historyC P q \<equiv> stateC (padded P) (ActiveC False q)"
lemma waiting:
 assumes h: "historyC P q s = (WaitC d p,bank R d m n)"
 shows "historyC P q (s+2*m+1) = (ActiveC (\<not>d) p,bank R (\<not>d) (n+m) 0) \<and>
   (\<forall>j\<le>2*m. \<not>report A (fst (historyC P q (s+j))))"
 using h
proof (induction m arbitrary: s n)
 case 0
 have z: "bank R d 0 n (Inr d)=0" by (simp add: bank_def)
 show ?case by (simp add: 0 z, rule bank_update(4))
next
 case (Suc m)
 have z: "bank R d (Suc m) n (Inr d)=Suc m" "bank R d m n (Inr (\<not>d))=n"
   by (simp_all add: bank_def)
 have c: "historyC P q (Suc s)=(CarryC d p,bank R d m n)"
   by (subst stateC.simps(2), simp only: Suc.prems fst_conv snd_conv padded.simps tickC.simps z bank_update(2); simp)
 have w: "historyC P q (Suc (Suc s))=(WaitC d p,bank R d m (Suc n))"
   by (subst stateC.simps(2), simp only: c fst_conv snd_conv padded.simps tickC.simps z bank_update(3))
 note ih = Suc.IH[OF w]
 have e: "s+2*Suc m+1 = Suc (Suc s)+2*m+1" by arith
 show ?case
 proof (intro conjI allI impI)
   show "historyC P q (s+2*Suc m+1)=(ActiveC (\<not>d) p,bank R (\<not>d) (n+Suc m) 0)"
     using conjunct1[OF ih] by (simp only: e add_Suc_right add_Suc)
   fix j assume j: "j\<le>2*Suc m"
   show "\<not> report A (fst (historyC P q (s+j)))"
   proof (cases "j<2")
     case True then have "j=0 \<or> j=1" by arith
     then show ?thesis by (elim disjE; simp only: add_0_right add_0 add_Suc_right One_nat_def Suc.prems c fst_conv report.simps; simp)
   next
     case False
     have e: "s+j=Suc (Suc s)+(j-2)" using False by arith
     show ?thesis unfolding e by (rule conjunct2[OF ih, rule_format], use j in arith)
   qed
 qed
qed

primrec stamp where
 "stamp 0 = (0::nat)"
| "stamp (Suc n) = stamp n + 2 + 2*Suc n + 1"

lemma active_at:
 "historyC P q (stamp n) = (ActiveC (odd n) (fst (stateC P q n)),
         bank (snd (stateC P q n)) (odd n) n 0)"
proof (induction n)
 case 0 show ?case by (auto simp: bank_def fun_eq_iff split: sum.splits)
next
 case (Suc n)
 let ?r = "snd (stateC P q (Suc n))"
 let ?p = "fst (stateC P q (Suc n))"
 have x: "historyC P q (Suc (stamp n)) = (ReportC (odd n) ?p,bank ?r (odd n) n 0)"
   by (simp only: stateC.simps(2) Suc.IH fst_conv snd_conv padded.simps active_step)
 have h: "bank ?r (odd n) n 0 (Inr (odd n))=n" by (simp add: bank_def)
 have w: "historyC P q (stamp n+2)=(WaitC (odd n) ?p,bank ?r (odd n) (Suc n) 0)"
   by (subst add_2_eq_Suc', subst stateC.simps(2), simp only: x fst_conv snd_conv padded.simps tickC.simps h bank_update(2))
 show ?case using conjunct1[OF waiting[OF w, where A="\<lambda>_. False"]]
   by (simp only: stamp.simps even_Suc add_0 not_not)
qed
end
