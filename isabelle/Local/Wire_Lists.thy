theory Wire_Lists
imports Wire_Auto
begin

section \<open>Comparison and folds on represented sequences\<close>

lemma C_butlast [wired]:
 fixes xs :: "'s \<Rightarrow> 'a::coded list"
 assumes "C A xs"
 shows "C A (\<lambda>s. butlast (xs s))"
proof -
 have h: "rev (tl (rev ys))=butlast ys" for ys::"'a list" by (induction ys rule: rev_induct) simp_all
 show ?thesis by (rule builds_change[OF C_rev[OF C_tl[OF C_rev[OF assms]]]]) (simp only: h)
qed

lemma C_eq_pairW:
 assumes cmp: "C wire (\<lambda>(x::'a::coded,y). x=y)"
 shows "C wire (\<lambda>(xs::'a list,ys). xs=ys)"
proof -
 let ?step = "\<lambda>(xs::'a list,ys::'a list).
  if xs=[] then Inl (ys=[]) else if ys=[] then Inl False
  else if hd xs = hd ys then Inr (tl xs,tl ys) else Inl False"
 have eq: "C wire (\<lambda>s::'a list \<times> 'a list. hd (fst s) = hd (snd s))"
   using C_comp[OF C_pair[OF C_hd[OF C_fst[OF C_id]] C_hd[OF C_snd[OF C_id]]] cmp] by simp
 have p: "C wire ?step" by (wire eq)
 show ?thesis
 proof (rule C_tail_decreasing[OF p])
  fix u :: "'a list \<times> 'a list"
  obtain xs ys where u: "u=(xs,ys)" by (cases u) simp
  show "(case ?step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> (\<lambda>(a,b). a=b) z) = (\<lambda>(a,b). a=b) u"
   unfolding u by (cases xs; cases ys) auto
 next
  fix u z :: "'a list \<times> 'a list"
  obtain xs ys where u: "u=(xs,ys)" by (cases u) simp
  show "?step u = Inr z \<Longrightarrow> costL (wire z) < costL (wire u)"
   unfolding u by (cases xs; cases ys) (auto split: if_splits)
 qed
qed

lemma C_eq_list [wired]:
 assumes "C A f" "C A g" "C wire (\<lambda>(x::'a::coded,y). x=y)"
 shows "C A (\<lambda>s. (f s :: 'a list) = g s)"
 using C_comp[OF C_pair[OF assms(1,2)] C_eq_pairW[OF assms(3)]] by simp

lemma C_fold_linear:
 fixes f :: "'x::coded \<Rightarrow> 'y::coded \<Rightarrow> 'y"
 assumes act: "C wire (\<lambda>(x,y). f x y)"
     and cost: "\<And>x y. costL (wire (f x y)) \<le> costL (wire x) + costL (wire y) + c"
     and input: "C A xs" "C A ys"
 shows "C A (\<lambda>s. fold f (xs s) (ys s))"
proof -
 let ?step = "\<lambda>s::'x list \<times> 'y. if fst s = [] then Inl (snd s)
    else Inr (tl (fst s), f (hd (fst s)) (snd s))"
 have one: "C wire (\<lambda>s::'x list \<times> 'y. f (hd (fst s)) (snd s))"
   using C_comp[OF C_pair[OF C_hd[OF C_fst[OF C_id]] C_snd[OF C_id]] act] by simp
 have body: "C wire ?step" by (wire one)
 have all: "C wire (\<lambda>s. fold f (fst s) (snd s))"
 proof (rule C_tail_list[OF body, where D=c])
  fix u :: "'x list \<times> 'y"
  show "(case ?step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> fold f (fst z) (snd z)) = fold f (fst u) (snd u)"
    by (cases "fst u") auto
 next
  fix u z :: "'x list \<times> 'y"
  show "?step u = Inr z \<Longrightarrow> length (fst z) < length (fst u)" by (cases "fst u") auto
 next
  fix u z :: "'x list \<times> 'y"
  obtain a b where u: "u=(a,b)" by (cases u) simp
  show "?step u = Inr z \<Longrightarrow> costL (wire z) \<le> costL (wire u) + c"
   unfolding u by (cases a) (auto, rule order_trans[OF cost], simp)
 qed
 show ?thesis using C_comp[OF C_pair[OF input] all] by simp
qed
end
