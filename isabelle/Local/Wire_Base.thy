theory Wire_Base
imports CommonMark_LBT.Classical_CommonMark
begin

section \<open>Represented values and closure under expressions\<close>

class coded =
 fixes wire :: "'a \<Rightarrow> datumL"

instantiation datumL :: coded
begin
definition wire_datumL where "wire x = (x::datumL)"
instance ..
end

instantiation nat :: coded
begin
definition wire_nat where "wire (n::nat) = widthTree n"
instance ..
end

instantiation unit :: coded
begin
definition wire_unit where "wire (x::unit) = NilL"
instance ..
end

instantiation bool :: coded
begin
definition wire_bool where "wire (b::bool) = (if b then doneL NilL else NilL)"
instance ..
end

instantiation prod :: (coded,coded) coded
begin
definition wire_prod where "wire (p::'a \<times> 'b) = PairL (wire (fst p)) (wire (snd p))"
instance ..
end

instantiation list :: (coded) coded
begin
definition wire_list where "wire (xs::'a list) = listL wire xs"
instance ..
end

instantiation option :: (coded) coded
begin
definition wire_option where "wire (u::'a option) = (case u of None \<Rightarrow> NilL | Some v \<Rightarrow> doneL (wire v))"
instance ..
end

instantiation sum :: (coded,coded) coded
begin
definition wire_sum where "wire (u::'a+'b) =
 (case u of Inl v \<Rightarrow> doneL (wire v) | Inr w \<Rightarrow> moreL (wire w))"
instance ..
end

lemma wire_eqs [simp]:
 "wire (a::datumL) = a"
 "wire () = NilL"
 "wire (x,y) = PairL (wire x) (wire y)"
 "wire [] = NilL"
 "wire (x#xs) = PairL (wire x) (wire xs)"
 "wire None = NilL"
 "wire (Some x) = doneL (wire x)"
 "wire (Inl x) = doneL (wire x)"
 "wire (Inr x) = moreL (wire x)"
 "wire True = doneL NilL"
 "wire False = NilL"
 "wire (0::nat) = NilL"
 "wire (Suc n) = doneL (wire n)"
 by (simp_all add: wire_datumL_def wire_unit_def wire_prod_def wire_list_def wire_option_def
       wire_sum_def wire_bool_def wire_nat_def)

abbreviation C where "C A f \<equiv> builds (\<lambda>_. True) A (\<lambda>s. wire (f s))"

named_theorems wired

lemma C_id: "C wire (\<lambda>s. s)" by (rule builds_id)
lemma C_const: "C A (\<lambda>_. a)" by (rule builds_const)
lemma C_pair [wired]: "C A f \<Longrightarrow> C A g \<Longrightarrow> C A (\<lambda>s. (f s,g s))"
 by (simp only: wire_eqs, rule builds_fork)
lemma C_fst [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. fst (f s))"
 unfolding wire_prod_def by (rule builds_left)
lemma C_snd [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. snd (f s))"
 unfolding wire_prod_def by (rule builds_right)
lemma C_cons [wired]: "C A f \<Longrightarrow> C A g \<Longrightarrow> C A (\<lambda>s. f s # g s)"
 by (simp only: wire_eqs, rule builds_fork)
lemma C_Some [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. Some (f s))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_nil])
lemma C_Suc [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. Suc (f s))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_nil])
lemma C_comp: "C A f \<Longrightarrow> C wire g \<Longrightarrow> C A (\<lambda>s. g (f s))"
 by (rule builds_seq[where B=wire and f=f]) simp_all
lemma C_rev [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. rev (f s))"
 unfolding wire_list_def by (rule builds_rev)
lemma C_append [wired]: "C A f \<Longrightarrow> C A g \<Longrightarrow> C A (\<lambda>s. f s @ g s)"
 unfolding wire_list_def by (rule builds_append)
lemma C_map: "C wire f \<Longrightarrow> C A g \<Longrightarrow> C A (\<lambda>s. map f (g s))"
 unfolding wire_list_def by (rule builds_map[where Q="\<lambda>_. True"]) simp_all


lemma inj_wire_nat: "inj (wire :: nat \<Rightarrow> datumL)"
 by (rule injI, drule arg_cong[where f="\<lambda>x. length (bitsL x)"])
    (simp add: wire_nat_def widthTree_cost)

lemma C_if [wired]:
 "C A b \<Longrightarrow> C A f \<Longrightarrow> C A g \<Longrightarrow> C A (\<lambda>s. if b s then f s else g s)"
proof -
 assume a: "C A b" and f: "C A f" and g: "C A g"
 have h: "builds (\<lambda>_. True) A (\<lambda>s. if b s then wire (f s) else wire (g s))"
  by (rule builds_ifL[OF a _ builds_weaken[OF f] builds_weaken[OF g]]) (simp_all add: wire_bool_def)
 show ?thesis by (rule builds_change[OF h]) simp
qed

lemma C_not [wired]:
 assumes b: "C A b"
 shows "C A (\<lambda>s. \<not> b s)"
 by (rule builds_change[OF C_if[OF b C_const[where a=False] C_const[where a=True]]])
   (simp split: if_splits)
lemma C_and [wired]:
 assumes b: "C A b" and d: "C A d"
 shows "C A (\<lambda>s. b s \<and> d s)"
 by (rule builds_change[OF C_if[OF b d C_const[where a=False]]]) (simp split: if_splits)
lemma C_or [wired]:
 assumes b: "C A b" and d: "C A d"
 shows "C A (\<lambda>s. b s \<or> d s)"
 by (rule builds_change[OF C_if[OF b C_const[where a=True] d]]) (simp split: if_splits)
lemma C_iff [wired]: "C A b \<Longrightarrow> C A d \<Longrightarrow> C A (\<lambda>s. (b s::bool) = d s)"
proof -
 assume b: "C A b" and d: "C A d"
 show ?thesis by (rule builds_change[OF C_if[OF b d C_not[OF d]]]) (simp split: if_splits)
qed

lemma C_isLeaf:
 assumes p: "C A f" and eq: "\<And>s. b s = (wire (f s) = NilL)"
 shows "C A b"
 by (rule builds_test[OF p], rule builds_change[OF builds_const[where a=NilL]],
     simp add: eq, rule builds_change[OF builds_const[where a="doneL NilL"]], simp add: eq)

lemma wire_null [simp]: "(wire xs = NilL) = (xs=[])"
 by (cases xs) simp_all
lemma wire_none [simp]: "(wire u = NilL) = (u=None)"
 by (cases u) simp_all
lemma C_null [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. xs s = [])"
 by (rule C_isLeaf[where f=xs]) simp_all
lemma C_none [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. xs s = None)"
 by (rule C_isLeaf[where f=xs]) simp_all
lemma C_hd [wired]:
 assumes xs: "C A xs"
 shows "C A (\<lambda>s. hd (xs s))"
proof (rule builds_test[OF xs])
 show "builds (\<lambda>s. True \<and> wire (xs s) \<noteq> NilL) A (\<lambda>s. wire (hd (xs s)))"
   by (rule builds_left[where C="\<lambda>s. wire (tl (xs s))"],
       rule builds_change[OF builds_weaken[OF xs]]) (simp, rename_tac s, case_tac "xs s", simp_all)
next
 show "builds (\<lambda>s. True \<and> wire (xs s) = NilL) A (\<lambda>s. wire (hd (xs s)))"
    by (rule builds_change[OF builds_const[where a="wire (hd [])"]]) simp
qed
lemma C_tl [wired]:
 assumes xs: "C A xs"
 shows "C A (\<lambda>s. tl (xs s))"
proof (rule builds_test[OF xs])
 show "builds (\<lambda>s. True \<and> wire (xs s) \<noteq> NilL) A (\<lambda>s. wire (tl (xs s)))"
   by (rule builds_right[where B="\<lambda>s. wire (hd (xs s))"],
       rule builds_change[OF builds_weaken[OF xs]]) (simp, rename_tac s, case_tac "xs s", simp_all)
next
 show "builds (\<lambda>s. True \<and> wire (xs s) = NilL) A (\<lambda>s. wire (tl (xs s)))"
    by (rule builds_change[OF builds_nil]) simp
qed
lemma C_the [wired]:
 assumes xs: "C A xs"
 shows "C A (\<lambda>s. the (xs s))"
proof (rule builds_test[OF xs])
 show "builds (\<lambda>s. True \<and> wire (xs s) \<noteq> NilL) A (\<lambda>s. wire (the (xs s)))"
   by (rule builds_right[where B="\<lambda>s. NilL"],
       rule builds_change[OF builds_weaken[OF xs]]) (simp, rename_tac s, case_tac "xs s", simp_all)
next
 show "builds (\<lambda>s. True \<and> wire (xs s) = NilL) A (\<lambda>s. wire (the (xs s)))"
    by (rule builds_change[OF builds_const[where a="wire (the None)"]]) simp
qed

lemma C_case_list [wired]:
 assumes xs: "C A xs" and z: "C A z" and f: "C A (\<lambda>s. f s (hd (xs s)) (tl (xs s)))"
 shows "C A (\<lambda>s. case xs s of [] \<Rightarrow> z s | x#ys \<Rightarrow> f s x ys)"
 by (rule builds_change[OF C_if[OF C_null[OF xs] z f]], rename_tac s, case_tac "xs s") simp_all
lemma C_case_option [wired]:
 assumes xs: "C A xs" and z: "C A z" and f: "C A (\<lambda>s. f s (the (xs s)))"
 shows "C A (\<lambda>s. case xs s of None \<Rightarrow> z s | Some x \<Rightarrow> f s x)"
 by (rule builds_change[OF C_if[OF C_none[OF xs] z f]], rename_tac s, case_tac "xs s") simp_all
lemma C_case_prod [wired]:
 assumes f: "C A (\<lambda>s. f s (fst (xs s)) (snd (xs s)))"
 shows "C A (\<lambda>s. case xs s of (x,y) \<Rightarrow> f s x y)"
 by (rule builds_change[OF f], rename_tac s, case_tac "xs s") simp_all
lemma C_Let [wired]: "C A (\<lambda>s. f s (g s)) \<Longrightarrow> C A (\<lambda>s. let x=g s in f s x)"
 unfolding Let_def by assumption
lemma C_bind [wired]:
 assumes f: "C A xs" and g: "C A (\<lambda>s. g s (the (xs s)))"
 shows "C A (\<lambda>s. Option.bind (xs s) (g s))"
 by (rule builds_change[OF C_if[OF C_none[OF f] C_const[where a=None] g]],
      rename_tac s, case_tac "xs s") simp_all
lemma C_map_option [wired]:
 assumes f: "C A xs" and g: "C A (\<lambda>s. g s (the (xs s)))"
 shows "C A (\<lambda>s. map_option (g s) (xs s))"
 by (rule builds_change[OF C_if[OF C_none[OF f] C_const[where a=None] C_Some[OF g]]],
      rename_tac s, case_tac "xs s") simp_all

lemma C_Inl [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. Inl (f s))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_nil])
lemma C_Inr [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. Inr (f s))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_const])
end
