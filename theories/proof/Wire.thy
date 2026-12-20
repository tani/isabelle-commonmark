theory Wire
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

abbreviation C where "C A f \<equiv> (\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (f s))"

text \<open>The input encoding on the left admits a linear-space implementation of
  the function on the right, with structurally encoded results.\<close>
notation C (infix "\<turnstile>\<^sub>C" 50)

named_theorems wired

lemma C_id: "wire \<turnstile>\<^sub>C (\<lambda>s. s)" by (rule builds_id)
lemma C_const: "A \<turnstile>\<^sub>C (\<lambda>_. a)" by (rule builds_const)
lemma C_pair [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C g \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. (f s,g s))"
 by (simp only: wire_eqs, rule builds_fork)
lemma C_fst [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. fst (f s))"
 unfolding wire_prod_def by (rule builds_left)
lemma C_snd [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. snd (f s))"
 unfolding wire_prod_def by (rule builds_right)
lemma C_cons [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C g \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. f s # g s)"
 by (simp only: wire_eqs, rule builds_fork)
lemma C_Some [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Some (f s))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_nil])
lemma C_Suc [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Suc (f s))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_nil])
lemma C_comp: "A \<turnstile>\<^sub>C f \<Longrightarrow> wire \<turnstile>\<^sub>C g \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. g (f s))"
 by (rule builds_seq[where B=wire and f=f]) simp_all
lemma C_rev [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. rev (f s))"
 unfolding wire_list_def by (rule builds_rev)
lemma C_append [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C g \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. f s @ g s)"
 unfolding wire_list_def by (rule builds_append)
lemma C_map: "wire \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C g \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. map f (g s))"
 unfolding wire_list_def by (rule builds_map[where Q="\<lambda>_. True"]) simp_all

lemma inj_wire_nat: "inj (wire :: nat \<Rightarrow> datumL)"
 by (rule injI, drule arg_cong[where f="\<lambda>x. length (bitsL x)"])
    (simp add: wire_nat_def widthTree_cost)

lemma C_if [wired]:
 "A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C g \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. if b s then f s else g s)"
proof -
 assume a: "A \<turnstile>\<^sub>C b" and f: "A \<turnstile>\<^sub>C f" and g: "A \<turnstile>\<^sub>C g"
 have h: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if b s then wire (f s) else wire (g s))"
  by (rule builds_ifL[OF a _ builds_weaken[OF f] builds_weaken[OF g]]) (simp_all add: wire_bool_def)
 show ?thesis by (rule builds_change[OF h]) simp
qed

lemma C_not [wired]:
 assumes b: "A \<turnstile>\<^sub>C b"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. \<not> b s)"
 by (rule builds_change[OF C_if[OF b C_const[where a=False] C_const[where a=True]]])
   (simp split: if_splits)
lemma C_and [wired]:
 assumes b: "A \<turnstile>\<^sub>C b" and d: "A \<turnstile>\<^sub>C d"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. b s \<and> d s)"
 by (rule builds_change[OF C_if[OF b d C_const[where a=False]]]) (simp split: if_splits)
lemma C_or [wired]:
 assumes b: "A \<turnstile>\<^sub>C b" and d: "A \<turnstile>\<^sub>C d"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. b s \<or> d s)"
 by (rule builds_change[OF C_if[OF b C_const[where a=True] d]]) (simp split: if_splits)
lemma C_iff [wired]: "A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C d \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. (b s::bool) = d s)"
proof -
 assume b: "A \<turnstile>\<^sub>C b" and d: "A \<turnstile>\<^sub>C d"
 show ?thesis by (rule builds_change[OF C_if[OF b d C_not[OF d]]]) (simp split: if_splits)
qed

lemma C_isLeaf:
 assumes p: "A \<turnstile>\<^sub>C f" and eq: "\<And>s. b s = (wire (f s) = NilL)"
 shows "A \<turnstile>\<^sub>C b" by (rule builds_test[OF p], rule builds_change[OF builds_const[where a=NilL]],
     simp add: eq, rule builds_change[OF builds_const[where a="doneL NilL"]], simp add: eq)

lemma wire_null [simp]: "(wire xs = NilL) = (xs=[])" by (cases xs) simp_all
lemma wire_none [simp]: "(wire u = NilL) = (u=None)" by (cases u) simp_all
lemma C_null [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. xs s = [])" by (rule C_isLeaf[where f=xs]) simp_all
lemma C_none [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. xs s = None)" by (rule C_isLeaf[where f=xs]) simp_all
lemma C_hd [wired]:
 assumes xs: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. hd (xs s))"
proof (rule builds_test[OF xs])
 show "(\<lambda>s. True \<and> wire (xs s) \<noteq> NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (hd (xs s)))"
   by (rule builds_left[where C="\<lambda>s. wire (tl (xs s))"],
       rule builds_change[OF builds_weaken[OF xs]]) (simp, rename_tac s, case_tac "xs s", simp_all)
next
 show "(\<lambda>s. True \<and> wire (xs s) = NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (hd (xs s)))"
    by (rule builds_change[OF builds_const[where a="wire (hd [])"]]) simp
qed
lemma C_tl [wired]:
 assumes xs: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. tl (xs s))"
proof (rule builds_test[OF xs])
 show "(\<lambda>s. True \<and> wire (xs s) \<noteq> NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (tl (xs s)))"
   by (rule builds_right[where B="\<lambda>s. wire (hd (xs s))"],
       rule builds_change[OF builds_weaken[OF xs]]) (simp, rename_tac s, case_tac "xs s", simp_all)
next
 show "(\<lambda>s. True \<and> wire (xs s) = NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (tl (xs s)))"
    by (rule builds_change[OF builds_nil]) simp
qed
lemma C_the [wired]:
 assumes xs: "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. the (xs s))"
proof (rule builds_test[OF xs])
 show "(\<lambda>s. True \<and> wire (xs s) \<noteq> NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (the (xs s)))"
   by (rule builds_right[where B="\<lambda>s. NilL"],
       rule builds_change[OF builds_weaken[OF xs]]) (simp, rename_tac s, case_tac "xs s", simp_all)
next
 show "(\<lambda>s. True \<and> wire (xs s) = NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (the (xs s)))"
    by (rule builds_change[OF builds_const[where a="wire (the None)"]]) simp
qed

lemma C_case_list [wired]:
 assumes xs: "A \<turnstile>\<^sub>C xs" and z: "A \<turnstile>\<^sub>C z" and f: "A \<turnstile>\<^sub>C (\<lambda>s. f s (hd (xs s)) (tl (xs s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case xs s of [] \<Rightarrow> z s | x#ys \<Rightarrow> f s x ys)"
 by (rule builds_change[OF C_if[OF C_null[OF xs] z f]], rename_tac s, case_tac "xs s") simp_all
lemma C_case_option [wired]:
 assumes xs: "A \<turnstile>\<^sub>C xs" and z: "A \<turnstile>\<^sub>C z" and f: "A \<turnstile>\<^sub>C (\<lambda>s. f s (the (xs s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case xs s of None \<Rightarrow> z s | Some x \<Rightarrow> f s x)"
 by (rule builds_change[OF C_if[OF C_none[OF xs] z f]], rename_tac s, case_tac "xs s") simp_all
lemma C_case_prod [wired]:
 assumes f: "A \<turnstile>\<^sub>C (\<lambda>s. f s (fst (xs s)) (snd (xs s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case xs s of (x,y) \<Rightarrow> f s x y)"
 by (rule builds_change[OF f], rename_tac s, case_tac "xs s") simp_all
lemma C_Let [wired]: "A \<turnstile>\<^sub>C (\<lambda>s. f s (g s)) \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. let x=g s in f s x)"
 unfolding Let_def by assumption
lemma C_bind [wired]:
 assumes f: "A \<turnstile>\<^sub>C xs" and g: "A \<turnstile>\<^sub>C (\<lambda>s. g s (the (xs s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. Option.bind (xs s) (g s))"
 by (rule builds_change[OF C_if[OF C_none[OF f] C_const[where a=None] g]],
      rename_tac s, case_tac "xs s") simp_all
lemma C_map_option [wired]:
 assumes f: "A \<turnstile>\<^sub>C xs" and g: "A \<turnstile>\<^sub>C (\<lambda>s. g s (the (xs s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. map_option (g s) (xs s))"
 by (rule builds_change[OF C_if[OF C_none[OF f] C_const[where a=None] C_Some[OF g]]],
      rename_tac s, case_tac "xs s") simp_all

lemma C_Inl [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Inl (f s))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_nil])
lemma C_Inr [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Inr (f s))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_const])

section \<open>Flattening lists and counting cells\<close>

text \<open>The outer loop retains the remaining lists and the reversed
accumulator. The inner loop transfers one list to this accumulator.
A transferred cell is deleted from the remaining input, so the sum of
the two encoded lengths never increases.\<close>

definition flatStepL where
 "flatStepL =
   TestL LeftL
    (ForkL (ForkL UnitL UnitL)
      (ForkL (ThenL LeftL RightL)
        (ThenL (ForkL (ThenL LeftL LeftL) RightL) (LoopL (revmap_step IdL)))))
    (ForkL UnitL RightL)"

lemma eval_flatL:
 assumes budget: "2 * (\<parallel>listL (listL e) xss\<parallel> + \<parallel>listL e ys\<parallel>) + 5 \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL flatStepL) : (PairL (listL (listL e) xss) (listL e ys)) \<Down>
         (listL e (rev (concat xss) @ ys))"
 using budget
proof (induction xss arbitrary: ys)
 case Nil
 have cap: "\<parallel>doneL (listL e ys)\<parallel> \<le> k" using Nil.prems by (simp; arith)
 show ?case
   unfolding flatStepL_def
   apply (simp only: listL.simps concat.simps rev.simps append.simps)
   by (rule evalL.stop[OF evalL.no[OF evalL.left[OF cap]
       evalL.fork[OF evalL.unit[OF cap] evalL.right[OF cap] cap]]])
next
 case (Cons xs xss)
 let ?h = "listL e xs"
 let ?t = "listL (listL e) xss"
 let ?acc = "listL e ys"
 let ?rev = "listL e (rev xs @ ys)"
 let ?in = "PairL (PairL ?h ?t) ?acc"
 have le: "\<parallel>?rev\<parallel> + 1 = \<parallel>?h\<parallel> + \<parallel>?acc\<parallel>"
 proof -
   have eq: "\<parallel>listL e (rev zs)\<parallel> = \<parallel>listL e zs\<parallel>" for zs
   proof (induction zs)
     case Nil then show ?case by simp
   next
     case (Cons z zs)
     show ?case using Cons.IH listL_append_cost[of e "rev zs" "[z]"] by (simp; arith)
   qed
   show ?thesis by (simp only: listL_append_cost eq)
 qed
 have rec: "2 * (\<parallel>?t\<parallel> + \<parallel>?rev\<parallel>) + 5 \<le> k" using le Cons.prems by (simp; arith)
 have cap: "\<parallel>?in\<parallel> \<le> k" using Cons.prems by (simp; arith)
 have read: "k \<turnstile>\<^sub>E LeftL : ?in \<Down> (PairL ?h ?t)" by (rule evalL.left[OF cap])
 have tail: "k \<turnstile>\<^sub>E (ThenL LeftL RightL) : ?in \<Down> ?t"
   by (rule evalL.seq[OF read evalL.right]) (use cap in simp)
 have src: "k \<turnstile>\<^sub>E (ForkL (ThenL LeftL LeftL) RightL) : ?in \<Down> (PairL ?h ?acc)"
   by (rule evalL.fork[OF evalL.seq[OF read evalL.left] evalL.right[OF cap]])
      ((use cap in \<open>simp; arith\<close>)+)
 have transfer: "k \<turnstile>\<^sub>E (LoopL (revmap_step IdL)) : (PairL ?h ?acc) \<Down> ?rev"
   by (rule eval_revmap[where c=1]) (simp add: evalL.id, use Cons.prems in \<open>simp; arith\<close>)
 have step: "k \<turnstile>\<^sub>E flatStepL : ?in \<Down> (moreL (PairL ?t ?rev))"
   unfolding flatStepL_def
   apply (rule evalL.yes[OF read])
   apply (rule evalL.fork[OF evalL.fork[OF evalL.unit[OF cap] evalL.unit[OF cap]]
      evalL.fork[OF tail evalL.seq[OF src transfer]]])
   by ((use rec in \<open>simp; arith\<close>)+)
 show ?case using evalL.again[OF step Cons.IH[OF rec]] by simp
qed

lemma builds_flatL:
 assumes src: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL (listL e) (xss s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (concat (xss s)))"
proof -
 obtain p c where init: "\<And>s. P s \<Longrightarrow> (c * \<parallel>A s\<parallel>) \<turnstile>\<^sub>E p : (A s) \<Down>
      (PairL (listL (listL e) (xss s)) NilL)"
   using builds_fork[OF src builds_nil] by (elim buildsE) blast
 have loop: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (rev (concat (xss s))))"
 proof (rule buildsI[where p="ThenL p (LoopL flatStepL)" and c="7*c"])
   fix s assume ps: "P s"
   have bound: "2 * (\<parallel>listL (listL e) (xss s)\<parallel> + \<parallel>listL e []\<parallel>) + 5 \<le>
                7*c*\<parallel>A s\<parallel>"
     using evalL_cost[OF init[OF ps]] by (simp add: mult.assoc; arith)
   have up: "c * \<parallel>A s\<parallel> \<le> 7*c*\<parallel>A s\<parallel>" by (simp add: mult.assoc)
   show "(7*c*\<parallel>A s\<parallel>) \<turnstile>\<^sub>E (ThenL p (LoopL flatStepL)) : (A s) \<Down>
           (listL e (rev (concat (xss s))))"
     using evalL.seq[OF evalL_mono[OF init[OF ps] up] eval_flatL[OF bound, simplified]] by simp
 qed
 show ?thesis using builds_rev[OF loop] by simp
qed

lemma C_concat [wired]:
 "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. concat (f s))"
 unfolding wire_list_def[abs_def] by (rule builds_flatL)

subsection \<open>Unary arithmetic\<close>

text \<open>Counting replaces each element with a unit. Addition joins two
such lists. Multiplication by a fixed natural is a finite sequence of
additions.\<close>

lemma C_length [wired]:
 assumes xs: "A \<turnstile>\<^sub>C f"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. length (f s))"
 using C_map[OF C_const[where a="()"] xs]
 by (simp add: map_replicate_const wire_list_def wire_unit_def[abs_def] wire_nat_def)

lemma C_add [wired]:
 fixes n m :: "'s \<Rightarrow> nat"
 shows "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C m \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. n s + m s)"
 unfolding wire_nat_def replicate_add by (rule builds_append)

lemma C_mult_const [wired]:
 fixes n :: "'s \<Rightarrow> nat"
 assumes num: "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. k * n s)"
proof (induction k)
 case 0 show ?case using C_const[where A=A and a="0::nat"] by simp
next
 case (Suc k) show ?case using C_add[OF num Suc.IH] by simp
qed

lemma C_mult_const_right [wired]:
 fixes n :: "'s \<Rightarrow> nat"
 shows "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. n s * k)" by (subst mult.commute, rule C_mult_const)

section \<open>Splitting a list at a computed position\<close>

text \<open>The loop stores a unary count, a reversed prefix and the remaining
  suffix. A step moves one existing element and discards a count cell.
  Either an exhausted count or an empty suffix ends the loop.\<close>

abbreviation splitCountL where "splitCountL n \<equiv> listL (\<lambda>_. NilL) (replicate n ())"
abbreviation splitStateL where
 "splitStateL e n ys xs \<equiv> PairL (splitCountL n) (PairL (listL e ys) (listL e xs))"

definition splitStepL where
 "splitStepL =
   (let stop = ForkL UnitL RightL;
        rest = ThenL RightL RightL;
        push = ForkL (ThenL rest LeftL) (ThenL RightL LeftL);
        advance = ForkL (ThenL LeftL RightL) (ForkL push (ThenL rest RightL))
    in TestL LeftL (TestL rest (ForkL (ForkL UnitL UnitL) advance) stop) stop)"

lemma eval_split_stopL:
 assumes cap: "\<parallel>PairL n v\<parallel> + 4 \<le> k"
 shows "k \<turnstile>\<^sub>E (ForkL UnitL RightL) : (PairL n v) \<Down> (doneL v)"
 by (rule evalL.fork[OF evalL.unit evalL.right]) ((use cap in \<open>simp; arith\<close>)+)

lemma eval_split_moreL:
 assumes cap: "\<parallel>splitStateL e (Suc n) ys (x # xs)\<parallel> + 4 \<le> k"
 shows "k \<turnstile>\<^sub>E splitStepL : (splitStateL e (Suc n) ys (x # xs)) \<Down>
                             (moreL (splitStateL e n (x # ys) xs))"
proof -
 let ?s = "PairL (doneL (splitCountL n)) (PairL (listL e ys) (PairL (e x) (listL e xs)))"
 have ready: "\<parallel>?s\<parallel> \<le> k" using cap by simp
 have left: "k \<turnstile>\<^sub>E LeftL : ?s \<Down> (doneL (splitCountL n))" by (rule evalL.left[OF ready])
 have right: "k \<turnstile>\<^sub>E RightL : ?s \<Down> (PairL (listL e ys) (PairL (e x) (listL e xs)))"
   by (rule evalL.right[OF ready])
 have rest: "k \<turnstile>\<^sub>E (ThenL RightL RightL) : ?s \<Down> (PairL (e x) (listL e xs))"
   by (rule evalL.seq[OF right evalL.right]) (use ready in simp)
 have push: "k \<turnstile>\<^sub>E (ForkL (ThenL (ThenL RightL RightL) LeftL) (ThenL RightL LeftL)) :
               ?s \<Down> (PairL (e x) (listL e ys))"
   by (rule evalL.fork[OF evalL.seq[OF rest evalL.left] evalL.seq[OF right evalL.left]])
      ((use ready in \<open>simp; arith\<close>)+)
 show ?thesis
   unfolding splitStepL_def Let_def
   apply (simp only: listL.simps replicate_Suc)
   apply (rule evalL.yes[OF left evalL.yes[OF rest]])
   apply (rule evalL.fork[OF evalL.fork[OF evalL.unit[OF ready] evalL.unit[OF ready]]
              evalL.fork[OF evalL.seq[OF left evalL.right]
              evalL.fork[OF push evalL.seq[OF rest evalL.right]]]])
   by ((use cap in \<open>simp; arith\<close>)+)
qed

lemma eval_split_loopL:
 assumes cap: "\<parallel>splitStateL e n ys xs\<parallel> + 4 \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL splitStepL) : (splitStateL e n ys xs) \<Down>
             (PairL (listL e (rev (take n xs) @ ys)) (listL e (drop n xs)))"
 using cap
proof (induction n arbitrary: ys xs)
 case 0
 have end0: "k \<turnstile>\<^sub>E splitStepL : (splitStateL e 0 ys xs) \<Down>
          (doneL (PairL (listL e ys) (listL e xs)))"
   unfolding splitStepL_def Let_def
   apply (simp only: listL.simps replicate_0)
   by (rule evalL.no[OF evalL.left eval_split_stopL]) (use 0 in simp_all)
 show ?case using evalL.stop[OF end0] by simp
next
 case (Suc n)
 show ?case
 proof (cases xs)
  case Nil
  have end0: "k \<turnstile>\<^sub>E splitStepL : (splitStateL e (Suc n) ys []) \<Down>
           (doneL (PairL (listL e ys) (listL e [])))"
    unfolding splitStepL_def Let_def
    apply (simp only: listL.simps replicate_Suc)
    apply (rule evalL.yes[OF evalL.left evalL.no[OF evalL.seq[OF evalL.right evalL.right]
                    eval_split_stopL]])
    by ((use Suc.prems Nil in \<open>simp; arith\<close>)+)
  show ?thesis using evalL.stop[OF end0] by (simp add: Nil)
 next
  case (Cons x vs)
  have h: "\<parallel>splitStateL e (Suc n) ys (x # vs)\<parallel> + 4 \<le> k"
    using Suc.prems Cons by simp
  have b: "\<parallel>splitStateL e n (x # ys) vs\<parallel> + 4 \<le> k" using h by (simp; arith)
  show ?thesis using evalL.again[OF eval_split_moreL[OF h] Suc.IH[OF b]] by (simp add: Cons)
 qed
qed

lemma builds_splitL:
 assumes h: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. splitCountL (n s))"
     and v: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. listL e (xs s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (listL e (take (n s) (xs s))) (listL e (drop (n s) (xs s))))"
proof -
 let ?init = "\<lambda>s. splitStateL e (n s) [] (xs s)"
 have initial: "P \<turnstile>\<^sub>L A \<longmapsto> ?init" by (rule builds_fork[OF h builds_fork[OF builds_const v]])
 obtain p c where start: "\<And>s. P s \<Longrightarrow> (c * \<parallel>A s\<parallel>) \<turnstile>\<^sub>E p : (A s) \<Down> (?init s)"
    using initial by (elim buildsE) blast
 have raw: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL (listL e (rev (take (n s) (xs s)))) (listL e (drop (n s) (xs s))))"
 proof (rule buildsI[where p="ThenL p (LoopL splitStepL)" and c="c+4"])
  fix s assume ps: "P s"
  let ?k = "(c+4)*\<parallel>A s\<parallel>"
  have cap: "\<parallel>?init s\<parallel> + 4 \<le> ?k"
    using evalL_cost[OF start[OF ps]] bitsL_positive[of "A s"]
    by (simp add: distrib_right; arith)
  have go: "?k \<turnstile>\<^sub>E p : (A s) \<Down> (?init s)"
    by (rule evalL_mono[OF start[OF ps]]) (simp add: distrib_right)
  show "?k \<turnstile>\<^sub>E (ThenL p (LoopL splitStepL)) : (A s) \<Down>
          (PairL (listL e (rev (take (n s) (xs s)))) (listL e (drop (n s) (xs s))))"
    using evalL.seq[OF go eval_split_loopL[OF cap]] by simp
 qed
 show ?thesis using builds_fork[OF builds_rev[OF builds_left[OF raw]] builds_right[OF raw]] by simp
qed

lemma C_splitAt [wired]:
 "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. (take (n s) (xs s), drop (n s) (xs s)))"
 unfolding wire_nat_def wire_prod_def wire_list_def fst_conv snd_conv by (rule builds_splitL)

lemma C_take [wired]: "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. take (n s) (xs s))"
 using C_fst[OF C_splitAt] by simp

lemma C_drop [wired]: "A \<turnstile>\<^sub>C n \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. drop (n s) (xs s))"
 using C_snd[OF C_splitAt] by simp

section \<open>Arithmetic on unary representations\<close>

lemma C_count_repL:
 "A \<turnstile>\<^sub>C (\<lambda>s. replicate (n s) ()) \<longleftrightarrow> A \<turnstile>\<^sub>C n"
proof -
 have u: "(wire :: unit \<Rightarrow> datumL) = (\<lambda>_. NilL)" by (rule ext) (simp add: wire_unit_def)
 show ?thesis by (simp only: wire_nat_def wire_list_def u)
qed

lemma C_replicate_fixed [wired]:
 assumes n: "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. replicate (n s) x)"
 using C_map[OF C_const[where a=x] C_count_repL[THEN iffD2, OF n]] by simp

lemma C_minus [wired]:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes "A \<turnstile>\<^sub>C m" "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. m s - n s)"
 using C_drop[OF assms(2) C_count_repL[THEN iffD2, OF assms(1)]]
 by (simp add: C_count_repL)

lemma C_zero_testL:
 fixes m :: "'s \<Rightarrow> nat"
 assumes h: "A \<turnstile>\<^sub>C m"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. m s = 0)"
proof (rule builds_test[OF h])
 let ?P = "\<lambda>s. True \<and> wire (m s) \<noteq> NilL"
 show "?P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (m s = 0))"
   apply (rule builds_cong[OF builds_const[where P="?P" and A=A and a=NilL], where f=id])
   apply simp
   apply simp
   subgoal for s by (cases "m s") auto
   done
next
 let ?Q = "\<lambda>s. True \<and> wire (m s) = NilL"
 show "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. wire (m s = 0))"
   apply (rule builds_cong[OF builds_const[where P="?Q" and A=A and a="doneL NilL"], where f=id])
   apply simp
   apply simp
   subgoal for s by (cases "m s") auto
   done
qed

lemma C_less_eq [wired]:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes "A \<turnstile>\<^sub>C m" "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. m s \<le> n s)"
 using C_zero_testL[OF C_minus[OF assms]] by simp

lemma C_less [wired]:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes "A \<turnstile>\<^sub>C m" "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. m s < n s)"
 using C_less_eq[OF C_Suc[OF assms(1)] assms(2)] by (simp add: Suc_le_eq)

lemma C_eq_nat [wired]:
 fixes m n :: "'s \<Rightarrow> nat"
 assumes "A \<turnstile>\<^sub>C m" "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. m s = n s)"
proof -
 have sum: "A \<turnstile>\<^sub>C (\<lambda>s. (m s - n s) + (n s - m s))"
   unfolding wire_nat_def replicate_add
   by (rule builds_append[OF C_minus[OF assms, unfolded wire_nat_def]
                  C_minus[OF assms(2,1), unfolded wire_nat_def]])
 have eq: "\<And>a b::nat. (a - b + (b - a) = 0) = (a = b)" by arith
 show ?thesis using C_zero_testL[OF sum] by (simp only: eq)
qed

section \<open>Scanning a list with a fixed environment\<close>

text \<open>The loop carries one copy of the environment, the accepted prefix
in reverse order, and the unexamined suffix. On a failing test it either
returns the suffix intact or continues without the rejected element.\<close>

definition scanKeepL where
 "scanKeepL stop p xs = (if stop then takeWhile p xs else filter p xs)"

definition scanRestL where
 "scanRestL stop p xs = (if stop then dropWhile p xs else [])"

definition scanStateL where
 "scanStateL u e s = PairL (u (fst s))
   (PairL (listL e (fst (snd s))) (listL e (snd (snd s))))"

definition scanStepL where
 "scanStepL stop p u e s =
  (let y = fst s; zs = fst (snd s); xs = snd (snd s);
       halt = doneL (PairL (listL e zs) (listL e xs))
   in if xs=[] then halt
      else if p y (hd xs) then moreL (scanStateL u e (y,hd xs#zs,tl xs))
      else if stop then halt else moreL (scanStateL u e (y,zs,tl xs)))"

lemma eval_scanWhileL:
 assumes step: "\<And>s. (c * \<parallel>scanStateL u e s\<parallel>) \<turnstile>\<^sub>E r : (scanStateL u e s) \<Down>
                                  (scanStepL stop p u e s)"
     and cap: "\<parallel>scanStateL u e (y,zs,xs)\<parallel> \<le> n"
 shows "(c*n) \<turnstile>\<^sub>E (LoopL r) : (scanStateL u e (y,zs,xs)) \<Down>
             (PairL (listL e (rev (scanKeepL stop (p y) xs) @ zs))
                    (listL e (scanRestL stop (p y) xs)))"
 using cap
proof (induction xs arbitrary: zs)
 case Nil
 have last: "(c*n) \<turnstile>\<^sub>E r : (scanStateL u e (y,zs,[])) \<Down>
                  (doneL (PairL (listL e zs) (listL e [])))"
   using evalL_mono[OF step mult_le_mono2[OF Nil.prems]] by (simp add: scanStepL_def)
 show ?case using evalL.stop[OF last] by (simp add: scanKeepL_def scanRestL_def)
next
 case (Cons x xs)
 note go = evalL_mono[OF step mult_le_mono2[OF Cons.prems]]
 show ?case
 proof (cases "p y x")
  case True
  have goStep: "(c*n) \<turnstile>\<^sub>E r : (scanStateL u e (y,zs,x#xs)) \<Down>
                          (moreL (scanStateL u e (y,x#zs,xs)))"
    using go by (simp add: scanStepL_def True)
  have fit: "\<parallel>scanStateL u e (y,x#zs,xs)\<parallel> \<le> n"
    using Cons.prems by (simp add: scanStateL_def; arith)
  show ?thesis using evalL.again[OF goStep Cons.IH[OF fit]]
    by (cases stop) (simp_all add: scanKeepL_def scanRestL_def True)
 next
  case False
  note rejected = False
  show ?thesis
  proof (cases stop)
   case True
   have last: "(c*n) \<turnstile>\<^sub>E r : (scanStateL u e (y,zs,x#xs)) \<Down>
                       (doneL (PairL (listL e zs) (listL e (x#xs))))"
     using go by (simp add: scanStepL_def True rejected)
   show ?thesis using evalL.stop[OF last]
     by (simp add: scanKeepL_def scanRestL_def rejected True)
  next
   case False
   have goStep: "(c*n) \<turnstile>\<^sub>E r : (scanStateL u e (y,zs,x#xs)) \<Down>
                          (moreL (scanStateL u e (y,zs,xs)))"
     using go by (simp add: scanStepL_def False rejected)
   have fit: "\<parallel>scanStateL u e (y,zs,xs)\<parallel> \<le> n"
     using Cons.prems by (simp add: scanStateL_def; arith)
   show ?thesis using evalL.again[OF goStep Cons.IH[OF fit]]
     by (simp add: scanKeepL_def scanRestL_def False rejected)
  qed
 qed
qed

lemma builds_scanStepL:
 assumes pred: "wire \<turnstile>\<^sub>C (\<lambda>(y,x). p y x)"
 shows "(\<lambda>_. True) \<turnstile>\<^sub>L (scanStateL wire wire) \<longmapsto> (scanStepL stop p wire wire)"
proof -
 let ?A = "scanStateL wire wire"
 let ?B = "scanStepL stop p wire wire"
 let ?z = "\<lambda>s. fst (snd s)"
 let ?x = "\<lambda>s. snd (snd s)"
 let ?R = "\<lambda>s. True \<and> listL wire (?x s) \<noteq> NilL"
 have raw: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (wire (fst s))
      (PairL (listL wire (?z s)) (listL wire (?x s))))" for P
   unfolding scanStateL_def by (rule builds_id)
 note env = builds_left[OF raw]
 note rest = builds_right[OF raw]
 note acc = builds_left[OF rest]
 note src = builds_right[OF rest]
 note halt = builds_fork[OF builds_nil rest]
 show ?thesis
 proof (rule builds_test[OF src])
  have cons: "?R \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (wire (hd (?x s))) (listL wire (tl (?x s))))"
    apply (rule builds_change[OF src])
    subgoal for s by (cases "snd (snd s)") auto
    done
  note head = builds_left[OF cons]
  note tail = builds_right[OF cons]
  have args: "?R \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. wire (fst s, hd (?x s)))"
    by (simp only: wire_eqs, rule builds_fork[OF env head])
  have guard: "?R \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. wire (p (fst s) (hd (?x s))))"
    using builds_seq[OF args pred] by simp
  show "?R \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
  proof (rule builds_test[OF guard])
   have keep: "?R \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. moreL (PairL (wire (fst s))
      (PairL (PairL (wire (hd (?x s))) (listL wire (?z s))) (listL wire (tl (?x s))))))"
     by (rule builds_fork[OF builds_const builds_fork[OF env
             builds_fork[OF builds_fork[OF head acc] tail]]])
   show "(\<lambda>s. ?R s \<and> wire (p (fst s) (hd (?x s))) \<noteq> NilL) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
     by (rule builds_change[OF builds_weaken[OF keep]])
        (auto simp: scanStepL_def Let_def wire_bool_def scanStateL_def split: if_splits)
  next
   let ?N = "\<lambda>s. ?R s \<and> wire (p (fst s) (hd (?x s))) = NilL"
   show "?N \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
   proof (cases stop)
    case True
    show ?thesis by (rule builds_change[OF halt])
      (auto simp: scanStepL_def Let_def wire_bool_def True split: if_splits)
   next
    case False
    have drop: "?R \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. moreL (PairL (wire (fst s))
                (PairL (listL wire (?z s)) (listL wire (tl (?x s))))))"
      by (rule builds_fork[OF builds_const builds_fork[OF env builds_fork[OF acc tail]]])
    show ?thesis by (rule builds_change[OF builds_weaken[OF drop]])
      (auto simp: scanStepL_def Let_def wire_bool_def scanStateL_def False split: if_splits)
   qed
  qed
 next
  show "(\<lambda>s. True \<and> listL wire (?x s) = NilL) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
    apply (rule builds_change[OF halt])
    subgoal for s by (cases "snd (snd s)") (simp_all add: scanStepL_def)
    done
 qed
qed

lemma C_scan_pair:
 assumes env: "A \<turnstile>\<^sub>C f" and src: "A \<turnstile>\<^sub>C xs" and pred: "wire \<turnstile>\<^sub>C (\<lambda>(y,x). p y x)"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. (rev (scanKeepL stop (p (f s)) (xs s)), scanRestL stop (p (f s)) (xs s)))"
proof -
 obtain r c where step: "\<And>s. (c * \<parallel>scanStateL wire wire s\<parallel>) \<turnstile>\<^sub>E r :
     (scanStateL wire wire s) \<Down> (scanStepL stop p wire wire s)"
   using builds_scanStepL[OF pred, where stop=stop] by (elim buildsE) blast
 let ?state = "\<lambda>s. scanStateL wire wire (f s,[],xs s)"
 have init: "(\<lambda>_. True) \<turnstile>\<^sub>L A \<longmapsto> ?state"
   by (simp only: scanStateL_def fst_conv snd_conv listL.simps,
       rule builds_fork[OF env builds_fork[OF builds_nil src[unfolded wire_list_def]]])
 have execute: "(\<lambda>_. True) \<turnstile>\<^sub>L ?state \<longmapsto>
     (\<lambda>s. PairL (listL wire (rev (scanKeepL stop (p (f s)) (xs s))))
                 (listL wire (scanRestL stop (p (f s)) (xs s))))"
 proof (rule buildsI[where c=c and p="LoopL r"])
  fix s
  show "(c * \<parallel>?state s\<parallel>) \<turnstile>\<^sub>E (LoopL r) : (?state s) \<Down>
       (PairL (listL wire (rev (scanKeepL stop (p (f s)) (xs s))))
              (listL wire (scanRestL stop (p (f s)) (xs s))))"
   using eval_scanWhileL[OF step order_refl, where y="f s" and xs="xs s" and zs="[]"] by simp
 qed
 show ?thesis unfolding wire_prod_def wire_list_def
   by (simp only: fst_conv snd_conv, rule builds_seq[OF _ execute, where f="\<lambda>s. s"]) (rule init, simp)
qed

section \<open>List operations with a computed environment\<close>

lemma C_takeWhile:
 assumes "A \<turnstile>\<^sub>C f" "A \<turnstile>\<^sub>C xs" "wire \<turnstile>\<^sub>C (\<lambda>(y,x). p y x)"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. takeWhile (p (f s)) (xs s))"
 using C_rev[OF C_fst[OF C_scan_pair[OF assms, where stop=True]]]
 by (simp add: scanKeepL_def)

lemma C_dropWhile:
 assumes "A \<turnstile>\<^sub>C f" "A \<turnstile>\<^sub>C xs" "wire \<turnstile>\<^sub>C (\<lambda>(y,x). p y x)"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. dropWhile (p (f s)) (xs s))"
 using C_snd[OF C_scan_pair[OF assms, where stop=True]]
 by (simp add: scanRestL_def)

lemma C_filter:
 assumes "A \<turnstile>\<^sub>C f" "A \<turnstile>\<^sub>C xs" "wire \<turnstile>\<^sub>C (\<lambda>(y,x). p y x)"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. filter (p (f s)) (xs s))"
 using C_rev[OF C_fst[OF C_scan_pair[OF assms, where stop=False]]]
 by (simp add: scanKeepL_def)

lemma C_list_all:
 assumes "A \<turnstile>\<^sub>C f" "A \<turnstile>\<^sub>C xs" "wire \<turnstile>\<^sub>C (\<lambda>(y,x). p y x)"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. list_all (p (f s)) (xs s))"
 by (rule builds_change[OF C_null[OF C_dropWhile[OF assms]]]) (simp add: list_all_iff)

lemma scan_existsL: "list_ex p xs = (filter p xs \<noteq> [])" by (induction xs) auto

lemma C_list_ex:
 assumes "A \<turnstile>\<^sub>C f" "A \<turnstile>\<^sub>C xs" "wire \<turnstile>\<^sub>C (\<lambda>(y,x). p y x)"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. list_ex (p (f s)) (xs s))"
 by (rule builds_change[OF C_not[OF C_null[OF C_filter[OF assms]]]]) (simp only: scan_existsL)

lemma C_member [wired]:
 fixes f :: "'s \<Rightarrow> 'a::coded"
 assumes "A \<turnstile>\<^sub>C f" "A \<turnstile>\<^sub>C xs" "wire \<turnstile>\<^sub>C (\<lambda>(y::'a,x). y=x)"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. List.member (xs s) (f s))"
proof -
 have mem: "List.member ys y = list_ex (\<lambda>x. y=x) ys" for ys and y :: "'a" by (induction ys) auto
 show ?thesis unfolding mem by (rule C_list_ex[OF assms])
qed

section \<open>Specialization to predicates without a free parameter\<close>

lemma C_ignore_context:
 assumes "wire \<turnstile>\<^sub>C p"
 shows "wire \<turnstile>\<^sub>C (\<lambda>(_::unit,x). p x)"
 unfolding case_prod_beta by (rule C_comp[OF C_snd[OF C_id] assms])

lemma C_takeWhile_const [wired]:
 "wire \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. takeWhile p (xs s))"
 by (rule C_takeWhile[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

lemma C_dropWhile_const [wired]:
 "wire \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. dropWhile p (xs s))"
 by (rule C_dropWhile[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

lemma C_filter_const [wired]:
 "wire \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. filter p (xs s))"
 by (rule C_filter[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

lemma C_list_all_const [wired]:
 "wire \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. list_all p (xs s))"
 by (rule C_list_all[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

lemma C_list_ex_const [wired]:
 "wire \<turnstile>\<^sub>C p \<Longrightarrow> A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. list_ex p (xs s))"
 by (rule C_list_ex[where p="\<lambda>_. p" and f="\<lambda>_. ()", OF C_const _ C_ignore_context])

section \<open>Tail recursion with a linear bound on live data\<close>

text \<open>Inl returns the final answer. Inr supplies the next state.
The decreasing measure witnesses termination. A separate upper bound
on the encoded size need only be nonincreasing at each transition.
Neither quantity has to be computed by the program.\<close>

lemma C_tail:
 fixes step :: "'u::coded \<Rightarrow> 'y::coded + 'u"
 assumes initial: "A \<turnstile>\<^sub>C init"
     and body: "wire \<turnstile>\<^sub>C step"
     and result: "\<And>u. (case step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> f z) = f u"
     and decrease: "\<And>u z. step u = Inr z \<Longrightarrow> m z < (m u::nat)"
     and size: "\<And>u. \<parallel>wire u\<parallel> \<le> V u"
     and space: "\<And>u z. step u = Inr z \<Longrightarrow> V z \<le> V u"
     and bound: "\<And>s. V (init s) \<le> K * \<parallel>A s\<parallel>"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. f (init s))"
proof -
 obtain p c where act: "\<And>u. (c * \<parallel>wire u\<parallel>) \<turnstile>\<^sub>E p : (wire u) \<Down> (wire (step u))"
   using body unfolding builds_def by blast
 have loop: "(c * V u) \<turnstile>\<^sub>E (LoopL p) : (wire u) \<Down> (wire (f u))" for u
 proof (induction u rule: measure_induct_rule[where f=m])
   case (less u)
   have first: "(c * V u) \<turnstile>\<^sub>E p : (wire u) \<Down> (wire (step u))"
     by (rule evalL_mono[OF act mult_le_mono2[OF size]])
   show ?case
   proof (cases "step u")
     case (Inl y)
     show ?thesis using first result[of u] by (simp add: Inl evalL.stop)
   next
     case (Inr z)
     have rec: "(c * V u) \<turnstile>\<^sub>E (LoopL p) : (wire z) \<Down> (wire (f z))"
       by (rule evalL_mono[OF less.IH[OF decrease[OF Inr]] mult_le_mono2[OF space[OF Inr]]])
     show ?thesis using first rec result[of u] by (auto simp: Inr intro: evalL.again)
   qed
 qed
 obtain q d where start: "\<And>s. (d * \<parallel>A s\<parallel>) \<turnstile>\<^sub>E q : (A s) \<Down> (wire (init s))"
   using initial unfolding builds_def by blast
 show ?thesis
 proof (rule buildsI[where p="ThenL q (LoopL p)" and c="d + c*K"])
   fix s
   show "((d + c*K) * \<parallel>A s\<parallel>) \<turnstile>\<^sub>E (ThenL q (LoopL p)) : (A s) \<Down> (wire (f (init s)))"
     apply (rule evalL.seq[OF evalL_mono[OF start] evalL_mono[OF loop]])
     subgoal by (simp add: distrib_right)
     by (rule order_trans[OF mult_le_mono2[OF bound]]) (simp add: distrib_right mult.assoc)
 qed
qed

lemma C_tail_id:
 fixes step :: "'u::coded \<Rightarrow> 'y::coded + 'u"
 assumes "wire \<turnstile>\<^sub>C step"
   "\<And>u. (case step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> f z) = f u"
   "\<And>u z. step u = Inr z \<Longrightarrow> m z < (m u::nat)"
   "\<And>u. \<parallel>wire u\<parallel> \<le> V u"
   "\<And>u z. step u = Inr z \<Longrightarrow> V z \<le> V u"
   "\<And>u. V u \<le> K * \<parallel>wire u\<parallel>"
 shows "wire \<turnstile>\<^sub>C f" by (rule C_tail[OF C_id assms])

lemma C_tail_decreasing:
 fixes step :: "'u::coded \<Rightarrow> 'y::coded + 'u"
 assumes "wire \<turnstile>\<^sub>C step"
   "\<And>u. (case step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> f z) = f u"
   "\<And>u z. step u = Inr z \<Longrightarrow> \<parallel>wire z\<parallel> < \<parallel>wire u\<parallel>"
 shows "wire \<turnstile>\<^sub>C f" by (rule C_tail_id[where V="\<lambda>u. \<parallel>wire u\<parallel>" and K=1, OF assms])
    (simp_all add: less_imp_le[OF assms(3)])

text \<open>A scan that consumes at least one input element per iteration
can reserve a fixed number of extra cells per remaining element.\<close>

lemma C_tail_list:
 fixes step :: "('a::coded list \<times> 'b::coded) \<Rightarrow> 'y::coded + ('a list \<times> 'b)"
 assumes body: "wire \<turnstile>\<^sub>C step"
   and result: "\<And>u. (case step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> f z) = f u"
   and decrease: "\<And>u z. step u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
   and extra: "\<And>u z. step u = Inr z \<Longrightarrow> \<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel> + D"
 shows "wire \<turnstile>\<^sub>C f"
proof (rule C_tail_id[where m="\<lambda>u. length (fst u)"
          and V="\<lambda>u. \<parallel>wire u\<parallel> + D * length (fst u)" and K="1+D",
          OF body result decrease])
 show "\<And>u. \<parallel>wire u\<parallel> \<le> \<parallel>wire u\<parallel> + D * length (fst u)" by simp
next
 fix u z assume h: "step u = Inr z"
 have d: "D * Suc (length (fst z)) \<le> D * length (fst u)"
   by (rule mult_le_mono2) (use decrease[OF h] in simp)
 show "\<parallel>wire z\<parallel> + D * length (fst z) \<le> \<parallel>wire u\<parallel> + D * length (fst u)"
   using d extra[OF h] by (simp; arith)
next
 fix u :: "'a list \<times> 'b"
 have d: "length (fst u) \<le> \<parallel>wire u\<parallel>"
   using listL_length_bound[of "fst u" wire]
   by (simp add: wire_prod_def wire_list_def; arith)
 show "\<parallel>wire u\<parallel> + D * length (fst u) \<le> (1+D) * \<parallel>wire u\<parallel>"
   using mult_le_mono2[OF d, of D] by (simp add: distrib_right)
qed

section \<open>Composing local implementations by the head symbol of an expression\<close>

lemma C_cond_list [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. [] = xs s)"
 by (drule C_null, simp only: eq_commute[of "[]"])
lemma C_nil_opt [wired]: "A \<turnstile>\<^sub>C u \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. None = u s)"
 by (drule C_none, simp only: eq_commute[of None])
lemma C_retry [wired]: "A \<turnstile>\<^sub>C x \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. f s ()) \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. retry (x s) (f s))"
 unfolding retry_def by (rule C_case_option, assumption, assumption, rule C_Some, rule C_the)
lemma C_guard [wired]: "A \<turnstile>\<^sub>C b \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. guardP (b s))"
 unfolding guardP_def by (rule C_if, assumption, rule C_const, rule C_const)

method_setup wire = \<open>
  Attrib.thms >> (fn more => fn ctxt =>
    let val rs = more @ @{thms C_const C_id C_map} @ Named_Theorems.get ctxt @{named_theorems wired}
        val step = FIRST' [assume_tac ctxt, match_tac ctxt rs]
    in SIMPLE_METHOD' (REPEAT_ALL_NEW (DETERM o step)) end)
\<close>

lemma C_last [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. last (xs s))"
proof -
 assume h: "A \<turnstile>\<^sub>C xs"
 show ?thesis by (rule builds_change[OF C_if[OF C_null[OF h] C_const[where a="last []"]
     C_hd[OF C_rev[OF h]]]]) (simp add: hd_rev)
qed

section \<open>Comparison and folds on represented sequences\<close>

lemma C_butlast [wired]:
 fixes xs :: "'s \<Rightarrow> 'a::coded list"
 assumes "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. butlast (xs s))"
proof -
 have h: "rev (tl (rev ys))=butlast ys" for ys::"'a list" by (induction ys rule: rev_induct) simp_all
 show ?thesis by (rule builds_change[OF C_rev[OF C_tl[OF C_rev[OF assms]]]]) (simp only: h)
qed

lemma C_eq_pairW:
 assumes cmp: "wire \<turnstile>\<^sub>C (\<lambda>(x::'a::coded,y). x=y)"
 shows "wire \<turnstile>\<^sub>C (\<lambda>(xs::'a list,ys). xs=ys)"
proof -
 let ?step = "\<lambda>(xs::'a list,ys::'a list).
  if xs=[] then Inl (ys=[]) else if ys=[] then Inl False
  else if hd xs = hd ys then Inr (tl xs,tl ys) else Inl False"
 have eq: "wire \<turnstile>\<^sub>C (\<lambda>s::'a list \<times> 'a list. hd (fst s) = hd (snd s))"
   using C_comp[OF C_pair[OF C_hd[OF C_fst[OF C_id]] C_hd[OF C_snd[OF C_id]]] cmp] by simp
 have p: "wire \<turnstile>\<^sub>C ?step" by (wire eq)
 show ?thesis
 proof (rule C_tail_decreasing[OF p])
  fix u :: "'a list \<times> 'a list"
  obtain xs ys where u: "u=(xs,ys)" by (cases u) simp
  show "(case ?step u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> (\<lambda>(a,b). a=b) z) = (\<lambda>(a,b). a=b) u"
   unfolding u by (cases xs; cases ys) auto
 next
  fix u z :: "'a list \<times> 'a list"
  obtain xs ys where u: "u=(xs,ys)" by (cases u) simp
  show "?step u = Inr z \<Longrightarrow> \<parallel>wire z\<parallel> < \<parallel>wire u\<parallel>"
   unfolding u by (cases xs; cases ys) (auto split: if_splits)
 qed
qed

lemma C_eq_list [wired]:
 assumes "A \<turnstile>\<^sub>C f" "A \<turnstile>\<^sub>C g" "wire \<turnstile>\<^sub>C (\<lambda>(x::'a::coded,y). x=y)"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. (f s :: 'a list) = g s)"
 using C_comp[OF C_pair[OF assms(1,2)] C_eq_pairW[OF assms(3)]] by simp

lemma C_fold_linear:
 fixes f :: "'x::coded \<Rightarrow> 'y::coded \<Rightarrow> 'y"
 assumes act: "wire \<turnstile>\<^sub>C (\<lambda>(x,y). f x y)"
     and cost: "\<And>x y. \<parallel>wire (f x y)\<parallel> \<le> \<parallel>wire x\<parallel> + \<parallel>wire y\<parallel> + c"
     and input: "A \<turnstile>\<^sub>C xs" "A \<turnstile>\<^sub>C ys"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. fold f (xs s) (ys s))"
proof -
 let ?step = "\<lambda>s::'x list \<times> 'y. if fst s = [] then Inl (snd s)
    else Inr (tl (fst s), f (hd (fst s)) (snd s))"
 have one: "wire \<turnstile>\<^sub>C (\<lambda>s::'x list \<times> 'y. f (hd (fst s)) (snd s))"
   using C_comp[OF C_pair[OF C_hd[OF C_fst[OF C_id]] C_snd[OF C_id]] act] by simp
 have body: "wire \<turnstile>\<^sub>C ?step" by (wire one)
 have all: "wire \<turnstile>\<^sub>C (\<lambda>s. fold f (fst s) (snd s))"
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
  show "?step u = Inr z \<Longrightarrow> \<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel> + c"
   unfolding u by (cases a) (auto, rule order_trans[OF cost], simp)
 qed
 show ?thesis using C_comp[OF C_pair[OF input] all] by simp
qed

section \<open>Character tests and fixed dictionaries\<close>

lemma C_lookupD [wired]:
 "A \<turnstile>\<^sub>C k \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. lookupD t (k s))" by (induction t; unfold lookupD.simps; wire)
lemma C_lower [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. lower (c s))" unfolding lower_def by wire
lemma C_digit [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. digit (c s))" unfolding digit_def by wire
lemma C_letter [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. letter (c s))" unfolding letter_def by wire
lemma C_punct [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. punct (c s))" unfolding punct_def by wire
lemma C_hexDigit [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. hexDigit (c s))" unfolding hexDigit_def by wire
lemma C_scalar [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. scalar (c s))" unfolding scalar_def by wire
lemma C_casefold [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. casefold t (c s))" unfolding casefold_def by wire
lemma C_whitespace [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. whitespace t (c s))" unfolding whitespace_def by wire
lemma C_punctuation [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. punctuation t (c s))" unfolding punctuation_def by wire
lemma C_rtrim [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. rtrim (xs s))" unfolding rtrim_def by wire
lemma C_trim [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. trim (xs s))" unfolding trim_def by wire
lemma C_ordinary [wired]: "A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. ordinary (c s))" unfolding ordinary_def by wire
lemma C_gap [wired]: "A \<turnstile>\<^sub>C xs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. gap (xs s))" unfolding gap_def by wire

section \<open>Container frames and source columns\<close>

instantiation line :: coded
begin
definition wire_line where
 "wire (l::line) = wire (column l, content l)"
instance ..
end

instantiation frame :: coded
begin
definition wire_frame where
 "wire (f::frame) = wire (case f of QuoteFrame \<Rightarrow> None | ItemFrame n \<Rightarrow> Some n)"
instance ..
end

lemma wire_columns [simp]:
 "wire (Line c xs) = wire (c,xs)"
 "wire QuoteFrame = wire (None::nat option)"
 "wire (ItemFrame n) = wire (Some n)" by (simp_all add: wire_line_def wire_frame_def)

lemma C_Line [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C g \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. Line (f s) (g s))"
 unfolding wire_columns by (rule C_pair)

lemma C_column [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. column (f s))"
 unfolding wire_line_def wire_eqs by (rule builds_left)

lemma C_content [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. content (f s))"
 unfolding wire_line_def wire_eqs by (rule builds_right)

lemma C_ItemFrame [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. ItemFrame (f s))"
 unfolding wire_columns by (rule C_Some)

lemma C_case_line [wired]:
 assumes "A \<turnstile>\<^sub>C f" "A \<turnstile>\<^sub>C (\<lambda>s. g s (column (f s)) (content (f s)))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case f s of Line i xs \<Rightarrow> g s i xs)"
 by (rule builds_change[OF assms(2)], rename_tac s, case_tac "f s") simp

definition frameOption where
 "frameOption f = (case f of QuoteFrame \<Rightarrow> None | ItemFrame n \<Rightarrow> Some n)"

lemma C_frameOption [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. frameOption (f s))"
 unfolding frameOption_def wire_frame_def by assumption

lemma C_case_frame [wired]:
 assumes input: "A \<turnstile>\<^sub>C f" and quote: "A \<turnstile>\<^sub>C q"
   and item: "A \<turnstile>\<^sub>C (\<lambda>s. g s (the (frameOption (f s))))"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. case f s of QuoteFrame \<Rightarrow> q s | ItemFrame i \<Rightarrow> g s i)"
 by (rule builds_change[OF C_if[OF C_none[OF C_frameOption[OF input]] quote item]],
     rename_tac s, case_tac "f s") (simp_all add: frameOption_def)

lemma C_skipCols [wired]:
 assumes "A \<turnstile>\<^sub>C n" "A \<turnstile>\<^sub>C f"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. skipCols (n s) (f s))"
 unfolding skipCols_def by (rule C_Line[OF C_add[OF C_column[OF assms(2)] assms(1)]
       C_drop[OF assms(1) C_content[OF assms(2)]]])

subsection \<open>Accounting for partial tab stops\<close>

text \<open>A tab may be replaced by the spaces remaining to the next tab
stop. Charging four encoded spaces to a tab covers both this expansion
and the increase in the unary column. Other characters keep their
original unary cost, including characters outside the Unicode range.\<close>

lemma column_nat_size: "\<parallel>wire (n::nat)\<parallel> = 2*n+1" by (induction n) simp_all

primrec glyphPay :: "glyphs \<Rightarrow> nat" where
 "glyphPay [] = 1"
| "glyphPay (c#cs) = (if c=tab then 264 else 2*c+2) + glyphPay cs"

definition linePay where
 "linePay l = 2 + 2*column l + glyphPay (content l)"

lemma glyphPay_bound: "\<parallel>wire xs\<parallel> \<le> glyphPay xs \<and> glyphPay xs \<le> 14 * \<parallel>wire xs\<parallel>"
 by (induction xs; simp add: column_nat_size split: if_splits; arith)

lemma linePay_bound: "\<parallel>wire l\<parallel> \<le> linePay l \<and> linePay l \<le> 14 * \<parallel>wire l\<parallel>"
 using glyphPay_bound[of "content l"]
 by (simp add: linePay_def wire_line_def column_nat_size; arith)

lemma glyphPay_spaces: "glyphPay (replicate n sp @ xs) = 66*n + glyphPay xs"
 by (induction n) simp_all

lemma partial_pay:
 assumes "n < w" and step: "66*w \<le> (k::nat)"
 shows "2 + 2*(i+n) + (66*(w-n)+r) \<le> 2 + 2*i + (k+r)"
proof -
 have n: "2*n \<le> 66*n" by (rule mult_le_mono1) simp
 have k: "2*n + 66*(w-n) \<le> k"
 proof (rule order_trans[OF add_le_mono[OF n order_refl]])
  show "66*n + 66*(w-n) \<le> k" unfolding distrib_left[symmetric]
    using assms by simp
 qed
 show ?thesis unfolding distrib_left add.assoc
   by (rule add_le_mono[OF order_refl], rule add_le_mono[OF order_refl],
       subst add.assoc[symmetric], rule add_le_mono[OF k order_refl])
qed

lemma full_pay:
 assumes step: "66*w \<le> (k::nat)"
 shows "2 + 2*(i+w) + r \<le> 2 + 2*i + (k+r)"
proof -
 have n: "2*w \<le> 66*w" by (rule mult_le_mono1) simp
 show ?thesis unfolding distrib_left add.assoc
   by (rule add_le_mono[OF order_refl], rule add_le_mono[OF order_refl],
       rule add_le_mono[OF order_trans[OF n step] order_refl])
qed

lemma stripPay:
 "linePay (stripCols xs i n) \<le> linePay (Line i xs)"
proof (induction xs arbitrary: i n)
 case Nil then show ?case by simp
next
 case (Cons c cs)
 let ?w = "if c=tab then 4-i mod 4 else 1"
 have pay: "66*?w \<le> (if c=tab then 264 else 2*c+2)" if "horizontal c"
   using that by (auto; arith)
 show ?case
 proof (cases "n=0 \<or> \<not>horizontal c")
  case True then show ?thesis by simp
 next
  case False
  have bound: "66*?w \<le> (if c=tab then 264 else 2*c+2)"
    using False pay by blast
  show ?thesis
  proof (cases "n < ?w")
   case True
   have e: "stripCols (c#cs) i n = Line (i+n) (replicate (?w-n) sp @ cs)"
     by (simp only: stripCols.simps Let_def if_not_P[OF False] if_P[OF True])
   show ?thesis unfolding e linePay_def line.sel glyphPay.simps glyphPay_spaces
     by (rule partial_pay[OF True bound])
  next
   case le: False
   have e: "stripCols (c#cs) i n = stripCols cs (i+?w) (n-?w)"
     by (simp only: stripCols.simps Let_def if_not_P[OF False] if_not_P[OF le])
   show ?thesis unfolding e
    by (rule order_trans[OF Cons.IH], unfold linePay_def line.sel glyphPay.simps, rule full_pay[OF bound])
  qed
 qed
qed

lemma linePay_strip: "linePay (strip n l) \<le> linePay l" by (cases l) (simp add: strip_def stripPay)

lemma linePay_peel:
 assumes "peel f l = Some q"
 shows "linePay q \<le> linePay l"
proof (cases f)
 case QuoteFrame
 let ?p = "strip 3 l"
 have a: "at0 (content ?p) = 62" and b: "q = strip 1 (skipCols 1 ?p)"
   using assms QuoteFrame by (auto simp: Let_def split: if_splits)
 have h: "linePay (skipCols 1 ?p) \<le> linePay ?p"
   using a by (cases "content ?p") (simp_all add: linePay_def skipCols_def split: if_splits)
 show ?thesis unfolding b by (rule order_trans[OF linePay_strip order_trans[OF h linePay_strip]])
next
 case (ItemFrame w)
 have "q = strip w l" using assms ItemFrame by (auto simp: Let_def split: if_splits)
 then show ?thesis by (simp add: linePay_strip)
qed

subsection \<open>Tab arithmetic and consuming a prefix\<close>

lemma C_mod_four [wired]:
 fixes n :: "'s \<Rightarrow> nat"
 assumes h: "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. n s mod 4)"
proof -
 let ?step = "\<lambda>i::nat. if i < 4 then Inl i else Inr (i-4)"
 have mod: "wire \<turnstile>\<^sub>C (\<lambda>i::nat. i mod 4)"
 proof (rule C_tail_decreasing[where step="?step"])
  show "wire \<turnstile>\<^sub>C ?step" by wire
 next
  fix i :: nat
  show "(case ?step i of Inl y \<Rightarrow> y | Inr z \<Rightarrow> z mod 4) = i mod 4"
    by (cases "i < 4") (simp_all add: le_mod_geq)
 next
  fix i j :: nat assume "?step i = Inr j"
  then show "\<parallel>wire j\<parallel> < \<parallel>wire i\<parallel>" by (auto simp: column_nat_size split: if_splits)
 qed
 show ?thesis by (rule C_comp[OF h mod])
qed

definition stripStepW :: "glyphs \<times> nat \<times> nat \<Rightarrow> line + (glyphs \<times> nat \<times> nat)" where
 "stripStepW s = (case s of (xs,i,n) \<Rightarrow> case xs of [] \<Rightarrow> Inl (Line i [])
  | c#cs \<Rightarrow>
    (if n=0 \<or> \<not>horizontal c then Inl (Line i (c#cs)) else
     let w = (if c=tab then 4-i mod 4 else 1) in
     if w>n then Inl (Line (i+n) (replicate (w-n) sp @ cs))
     else Inr (cs,i+w,n-w)))"

lemma stripStep_cost:
 assumes "w \<le> n"
 shows "\<parallel>wire (cs::glyphs,(i::nat)+(w::nat),n-w)\<parallel> < \<parallel>wire (c#cs,i,n)\<parallel>"
 using assms by (simp add: column_nat_size; arith)

lemma C_stripCols [wired]:
 assumes xs: "A \<turnstile>\<^sub>C x" and i: "A \<turnstile>\<^sub>C i" and n: "A \<turnstile>\<^sub>C n"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. stripCols (x s) (i s) (n s))"
proof -
 let ?f = "\<lambda>s::glyphs \<times> nat \<times> nat. stripCols (fst s) (fst (snd s)) (snd (snd s))"
 have run: "wire \<turnstile>\<^sub>C ?f"
 proof (rule C_tail_decreasing[where step=stripStepW])
  show "wire \<turnstile>\<^sub>C stripStepW" unfolding stripStepW_def by wire
 next
  fix u
  show "(case stripStepW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases u, rename_tac xs i n, case_tac xs)
       (simp_all add: stripStepW_def Let_def split: if_splits)
 next
  fix u z assume e: "stripStepW u = Inr z"
  show "\<parallel>wire z\<parallel> < \<parallel>wire u\<parallel>"
    using e by (cases u, rename_tac xs i n, case_tac xs)
       (auto simp only: stripStepW_def case_prod_conv list.case Let_def sum.distinct sum.inject
             split: if_splits intro!: stripStep_cost)
 qed
 show ?thesis using C_comp[OF C_pair[OF xs C_pair[OF i n]] run] by simp
qed

lemma C_strip [wired]:
 assumes "A \<turnstile>\<^sub>C n" "A \<turnstile>\<^sub>C l"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. strip (n s) (l s))"
 unfolding strip_def by (rule C_stripCols[OF C_content[OF assms(2)] C_column[OF assms(2)] assms(1)])

lemma C_peel [wired]:
 assumes f: "A \<turnstile>\<^sub>C f" and l: "A \<turnstile>\<^sub>C l"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. peel (f s) (l s))"
proof -
 have eq: "peel p x = (case p of QuoteFrame \<Rightarrow>
   (let a = strip 3 x in if at0 (content a) = 62 then Some (strip 1 (skipCols 1 a)) else None)
   | ItemFrame w \<Rightarrow>
   (let a = strip w x in if column a = column x+w \<or> blank a then Some a else None))"
   for p x by (cases p) simp_all
 show ?thesis unfolding eq by (wire f l)
qed

subsection \<open>Traversing the container path\<close>

definition viewStepW :: "pathCM \<times> line \<Rightarrow> (line \<times> bool) + (pathCM \<times> line)" where
 "viewStepW s = (case s of (fs,l) \<Rightarrow> case fs of
    [] \<Rightarrow> Inl (l,True)
  | f#rest \<Rightarrow> (case peel f l of None \<Rightarrow> Inl (l,False) | Some q \<Rightarrow> Inr (rest,q)))"

lemma C_view [wired]:
 assumes path: "A \<turnstile>\<^sub>C p" and input: "A \<turnstile>\<^sub>C l"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. view (p s) (l s))"
proof -
 let ?m = "\<lambda>s::pathCM \<times> line. length (fst s)"
 let ?V = "\<lambda>s::pathCM \<times> line. Suc (\<parallel>wire (fst s)\<parallel> + linePay (snd s))"
 let ?f = "\<lambda>s::pathCM \<times> line. view (fst s) (snd s)"
 have run: "wire \<turnstile>\<^sub>C ?f"
 proof (rule C_tail_id[where step=viewStepW and m="?m" and V="?V" and K=14])
  show "wire \<turnstile>\<^sub>C viewStepW" unfolding viewStepW_def by wire
 next
  fix u
  show "(case viewStepW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
    by (cases u, rename_tac fs l, case_tac fs)
       (simp_all add: viewStepW_def split: option.splits)
 next
  fix u z assume "viewStepW u = Inr z"
  then show "?m z < ?m u" by (cases u)
     (auto simp: viewStepW_def split: list.splits option.splits)
 next
  fix u show "\<parallel>wire u\<parallel> \<le> ?V u" by (cases u) (simp add: linePay_bound)
 next
  fix u z assume s: "viewStepW u = Inr z"
  obtain f fs l q where h: "u=(f#fs,l)" "z=(fs,q)" "peel f l=Some q"
   using s by (cases u) (auto simp: viewStepW_def split: list.splits option.splits)
  show "?V z \<le> ?V u" using linePay_peel[OF h(3)] by (simp add: h; arith)
 next
  fix u show "?V u \<le> 14 * \<parallel>wire u\<parallel>"
    using linePay_bound[of "snd u"] by (cases u) (simp; arith)
 qed
 show ?thesis using C_comp[OF C_pair[OF path input] run] by simp
qed

section \<open>Splitting streams with empty fields\<close>

fun groupStepW :: "'a option \<Rightarrow> 'a list list \<Rightarrow> 'a list list" where
 "groupStepW None ys = []#ys"
| "groupStepW (Some a) [] = [[a]]"
| "groupStepW (Some a) (y#ys) = (a#y)#ys"

definition groupsW where "groupsW xs = foldr groupStepW xs [[]]"

lemma groupsW_simps [simp]:
 "groupsW [] = [[]]"
 "groupsW (None#xs) = [] # groupsW xs"
 "groupsW (Some a#xs) = groupStepW (Some a) (groupsW xs)" by (simp_all add: groupsW_def)

lemma groupsW_nonempty: "groupsW xs \<noteq> []"
 by (cases xs, simp, rename_tac a zs, case_tac a; case_tac "groupsW zs") auto

lemma groupsW_prepend:
 "groupsW (map Some ys @ zs) = (ys @ hd (groupsW zs)) # tl (groupsW zs)"
proof (induction ys)
 case Nil show ?case using groupsW_nonempty[of zs] by (cases "groupsW zs") simp_all
next
 case (Cons a ys) then show ?case by simp
qed

lemma groupsW_delimiter [simp]:
 "groupsW (map Some ys @ None # zs) = ys # groupsW zs" by (simp add: groupsW_prepend)

lemma C_groupsW [wired]:
 fixes f :: "'s \<Rightarrow> 'b::coded option list"
 assumes a: "A \<turnstile>\<^sub>C f"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. groupsW (f s))"
proof -
 have act: "wire \<turnstile>\<^sub>C (\<lambda>(x::'b::coded option,ys). groupStepW x ys)"
 proof -
  let ?g = "\<lambda>(x::'b option,ys). case x of None \<Rightarrow> []#ys | Some a \<Rightarrow>
       (case ys of [] \<Rightarrow> [[a]] | z#zs \<Rightarrow> (a#z)#zs)"
  have "wire \<turnstile>\<^sub>C ?g" by wire
  then show ?thesis by (rule builds_change) (auto split: option.splits list.splits prod.splits)
 qed
 show ?thesis unfolding groupsW_def foldr_conv_fold
   by (rule C_fold_linear[where c=2, OF act _ C_rev[OF a] C_const])
      (case_tac x; case_tac y; simp_all)
qed

section \<open>Injective products and finite choices\<close>

lemma inj_pairW:
 assumes "inj (wire :: 'a::coded \<Rightarrow> datumL)" "inj (wire :: 'b::coded \<Rightarrow> datumL)"
 shows "inj (wire :: 'a \<times> 'b \<Rightarrow> datumL)"
 by (auto simp: inj_def wire_prod_def inj_eq[OF assms(1)] inj_eq[OF assms(2)])

lemma inj_optionW:
 assumes "inj (wire :: 'a::coded \<Rightarrow> datumL)"
 shows "inj (wire :: 'a option \<Rightarrow> datumL)" by (rule injI, rename_tac x y, case_tac x; case_tac y)
    (auto simp: inj_eq[OF assms] split: option.splits)

lemma inj_choiceW:
 assumes "inj (wire :: 'a::coded \<Rightarrow> datumL)" "inj (wire :: 'b::coded \<Rightarrow> datumL)"
 shows "inj (wire :: 'a + 'b \<Rightarrow> datumL)" by (rule injI, rename_tac x y, case_tac x; case_tac y)
    (simp_all add: inj_eq[OF assms(1)] inj_eq[OF assms(2)])

lemma inj_boolW: "inj (wire :: bool \<Rightarrow> datumL)"
 by (rule injI, rename_tac x y, case_tac x; case_tac y) simp_all

section \<open>Going between an ordered definition list and its delimited tape\<close>

lemma C_ref_field [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. ref_field (f s))"
 unfolding ref_field_def by wire

lemma C_encode_refs [wired]: "A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. encode_refs (ds s))"
proof -
 let ?f = "\<lambda>(k,u,v). ref_field k @ ref_field u @ ref_field v"
 have h: "encode_refs xs = concat (map ?f xs)" for xs
   by (induction xs) (auto split: prod.splits)
 show "A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. encode_refs (ds s))" unfolding h by wire
qed

lemma C_collect_ref:
 "wire \<turnstile>\<^sub>C (\<lambda>(c,ys). collect_ref c ys)"
proof -
 let ?f = "\<lambda>(c::nat option,ys::glyphs list). case c of None \<Rightarrow> []#ys | Some v \<Rightarrow>
   (case ys of [] \<Rightarrow> [] | x#xs \<Rightarrow> (v#x)#xs)"
 have p: "wire \<turnstile>\<^sub>C ?f" by wire
 show ?thesis by (rule builds_change[OF p]) (auto split: prod.splits option.splits list.splits)
qed

lemma C_ref_fields [wired]:
 assumes "A \<turnstile>\<^sub>C ds"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. foldr collect_ref (ds s) [])"
 unfolding foldr_conv_fold
 by (rule C_fold_linear[where c=2, OF C_collect_ref _ C_rev[OF assms] C_const])
    (case_tac x; case_tac y; simp_all)

definition stepKeysW :: "glyphs list \<times> tape \<Rightarrow> tape + (glyphs list \<times> tape)" where
 "stepKeysW = (\<lambda>(xs,ds). case xs of [] \<Rightarrow> Inl (rev ds) | k#ks \<Rightarrow>
    (case ks of [] \<Rightarrow> Inl (rev ds) | u#us \<Rightarrow>
    (case us of [] \<Rightarrow> Inl (rev ds) | v#vs \<Rightarrow> Inr (vs,(k,u,v)#ds))))"

lemma C_triples [wired]:
 assumes "A \<turnstile>\<^sub>C xs"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. triples (xs s))"
proof -
 have p: "wire \<turnstile>\<^sub>C stepKeysW" unfolding stepKeysW_def by wire
 let ?f = "\<lambda>(xs,ds). rev ds @ triples xs"
 have run: "wire \<turnstile>\<^sub>C ?f"
 proof (rule C_tail_list[OF p,where D=0])
  fix u :: "glyphs list \<times> tape"
  show "(case stepKeysW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
   unfolding stepKeysW_def by (auto split: prod.splits list.splits)
 next
  fix u z
  show "stepKeysW u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
   unfolding stepKeysW_def by (auto split: prod.splits list.splits)
 next
  fix u z
  show "stepKeysW u = Inr z \<Longrightarrow> \<parallel>wire z\<parallel> \<le> \<parallel>wire u\<parallel> + 0"
   unfolding stepKeysW_def by (auto simp: add_ac split: prod.splits list.splits)
 qed
 show ?thesis using C_comp[OF C_pair[OF assms C_const[where a="[]"]] run] by simp
qed

lemma C_unpack_refs [wired]: "A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. unpack_refs (ds s))"
 unfolding unpack_refs_def by wire

end
