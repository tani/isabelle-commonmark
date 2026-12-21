theory Lexical_G
 imports LBATG_Productions.Attribute_Grammar Wire
begin

section \<open>Compilation of CommonMark lexical productions\<close>

fun classG where
 "classG (Except xs) = tokenG True (map wire xs)"
| "classG (Among xs) = tokenG False (map wire xs)"
| "classG HSpace = tokenG False (map wire [sp,tab])"
| "classG Alpha = tokenG False (map wire (filter letter [0..<128]))"
| "classG AlNum = tokenG False (map wire (filter alnum [0..<128]))"

primrec patternG where
 "patternG (Lit xs) = prefixG (map wire xs)"
| "patternG (Test a) = classG a"
| "patternG (ThenP p q) = sequenceG (patternG p) (patternG q)"
| "patternG (EitherP p q) = choiceG (patternG p) (patternG q)"
| "patternG (StarP p) = repeatG (patternG p)"
| "patternG (Through xs) = seekG (prefixG (map wire xs))"

abbreviation lexRoomG :: "nat \<Rightarrow> glyphs \<Rightarrow> bool" where
 "lexRoomG k xs \<equiv> 2 * \<parallel>wire xs\<parallel> + 6 \<le> k"

text \<open>Bound a lexical remainder by the input it follows.\<close>
lemma markup_suffix_cost:
 assumes "iRest xs ys"
 shows "\<parallel>wire ys\<parallel> \<le> \<parallel>wire xs\<parallel>"
proof -
 obtain zs where "xs = zs @ ys" using assms unfolding iRest_def by blast
 then show ?thesis
   using listL_append_cost[of wire zs ys] bitsL_positive[of "listL wire zs"]
   by (simp only: wire_list_def; arith)
qed

lemma tokenG_eval:
 assumes room: "lexRoomG k xs"
 shows "k \<turnstile>\<^sub>E (tokenG neg (map wire (cs::glyphs))) : (wire xs) \<Down>
      (wire (case xs of [] \<Rightarrow> None | a#ys \<Rightarrow> if (a \<in> set cs) = neg then None else Some ys))"
proof (cases xs)
 case Nil
 show ?thesis unfolding tokenG_def Nil
   by (simp only: wire_eqs list.case, rule evalL.no[OF evalL.id evalL.unit])
      (use room Nil in simp_all)
next
 case (Cons a ys)
 let ?x = "PairL (wire a) (wire ys)"
 have cap: "\<parallel>?x\<parallel> + 2 \<le> k" using room Cons by simp
 have test: "k \<turnstile>\<^sub>E (ThenL LeftL (memberG (map wire cs))) : ?x \<Down> (wire (a \<in> set cs))"
 proof -
   have member: "(wire a \<in> set (map wire cs)) = (a \<in> set cs)"
     by (simp add: inj_image_mem_iff[OF inj_wire_nat])
   show ?thesis by (subst member[symmetric], rule evalL.seq[OF evalL.left memberG_eval])
     ((use cap in \<open>simp; arith\<close>)+)
 qed
 have id: "k \<turnstile>\<^sub>E IdL : ?x \<Down> ?x" by (rule evalL.id) (use cap in arith)
 have yes: "k \<turnstile>\<^sub>E consumeG : ?x \<Down> (doneL (wire ys))"
   unfolding consumeG_def by (rule evalL.fork[OF evalL.unit evalL.right])
     ((use cap in \<open>simp; arith\<close>)+)
 have no: "k \<turnstile>\<^sub>E UnitL : ?x \<Down> NilL" by (rule evalL.unit) (use cap in arith)
 show ?thesis unfolding Cons tokenG_def
   apply (simp only: wire_eqs list.case, rule evalL.yes[OF id])
   using test yes no by (cases neg; cases "a \<in> set cs"; simp; blast intro: evalL.yes evalL.no)
qed

lemma sequenceG_eval:
 assumes first: "k \<turnstile>\<^sub>E p : x \<Down> (wire (v::glyphs option))"
 and rest: "\<And>ys. v = Some ys \<Longrightarrow> k \<turnstile>\<^sub>E q : (wire ys) \<Down> (wire (f ys))"
 shows "k \<turnstile>\<^sub>E (sequenceG p q) : x \<Down> (wire (Option.bind v f))"
 unfolding sequenceG_def
proof (rule evalL.seq[OF first])
 have fit: "\<parallel>wire v\<parallel> \<le> k" using evalL_cost[OF first] by simp
 show "k \<turnstile>\<^sub>E (TestL IdL (ThenL RightL q) UnitL) : (wire v) \<Down> (wire (Option.bind v f))"
 proof (cases v)
   case None
   then show ?thesis using fit by (simp; intro evalL.no[OF evalL.id evalL.unit]; simp)
 next
   case (Some ys)
   show ?thesis unfolding Some by (simp only: wire_eqs Option.bind.simps,
     rule evalL.yes[OF evalL.id evalL.seq[OF evalL.right rest[OF Some]]])
     (use fit Some in simp_all)
 qed
qed

lemma prefixG_eval:
 assumes "lexRoomG k xs"
 shows "k \<turnstile>\<^sub>E (prefixG (map wire cs)) : (wire xs) \<Down> (wire (readP (Lit cs) xs))"
 using assms
proof (induction cs arbitrary: xs)
 case Nil
 have cap: "\<parallel>wire xs\<parallel> + 2 \<le> k" using Nil.prems by arith
 show ?case using successG_eval[OF cap] by simp
next
 case (Cons c cs)
 have eq: "readP (Lit (c#cs)) xs = Option.bind
    (case xs of [] \<Rightarrow> None | a#ys \<Rightarrow> if (a \<in> set [c]) = False then None else Some ys)
    (readP (Lit cs))"
   by (cases xs) auto
 show ?case unfolding eq list.map prefixG.simps
   by (rule sequenceG_eval[OF tokenG_eval[OF Cons.prems, where cs="[c]", simplified list.map]], rule Cons.IH)
      (use Cons.prems in \<open>cases xs; auto split: if_splits; arith\<close>)
qed

lemma classG_eval:
 assumes room: "lexRoomG k xs"
 shows "k \<turnstile>\<^sub>E (classG a) : (wire xs) \<Down> (wire (readP (Test a) xs))"
proof -
 have lit: "letter x \<Longrightarrow> x < 128" for x by (auto simp: letter_def lower_def split: if_splits)
 have num: "digit x \<Longrightarrow> x < 128" for x using lit by (auto simp: digit_def)
 have test: "(case xs of [] \<Rightarrow> None | c#ys \<Rightarrow> if (c \<in> set cs) = neg then None else Some ys)
      = readP (Test a) xs" if "\<And>x. accepts a x = ((x \<in> set cs) \<noteq> neg)" for a cs neg
   using that by (cases xs) auto
 have rule: "k \<turnstile>\<^sub>E (tokenG neg (map wire cs)) : (wire xs) \<Down> (wire (readP (Test a) xs))"
   if "\<And>x. accepts a x = ((x \<in> set cs) \<noteq> neg)" for a cs neg
   by (subst test[OF that, symmetric], rule tokenG_eval[OF room])
 have mem: "List.member ys y = (y \<in> set ys)" for ys :: glyphs and y by (induction ys) auto
 show ?thesis by (cases a; simp only: classG.simps; rule rule)
    (auto simp: mem dest: lit num)
qed

lemma seekG_eval:
 assumes room: "lexRoomG k xs"
 shows "k \<turnstile>\<^sub>E (seekG (prefixG (map wire cs))) : (wire xs) \<Down> (wire (through xs cs))"
 using room
proof (induction xs)
 case Nil
 show ?case unfolding seekG_def
   apply (simp only: wire_eqs through.simps)
   apply (rule evalL.stop[OF evalL.no[OF evalL.id evalL.fork[OF evalL.unit evalL.unit]]])
   by ((use Nil.prems in \<open>simp; arith\<close>)+)
next
 case (Cons a xs)
 let ?x = "wire (a#xs)"
 let ?p = "prefixG (map wire cs)"
 have id: "k \<turnstile>\<^sub>E IdL : ?x \<Down> (PairL (wire a) (wire xs))"
   by (simp, rule evalL.id, use Cons.prems in \<open>simp; arith\<close>)
 show ?case
 proof (cases "begins cs (a#xs)")
   case True
   let ?ys = "drop (length cs) (a#xs)"
   have ok: "k \<turnstile>\<^sub>E ?p : ?x \<Down> (doneL (wire ?ys))"
     using prefixG_eval[OF Cons.prems, where cs=cs] True by simp
   have fit: "\<parallel>doneL (doneL (wire ?ys))\<parallel> \<le> k"
     using Cons.prems markup_suffix_cost[OF iRest_drop[of "a#xs" "length cs"]]
     by (simp only: bitsL.simps length_append list.size; arith)
   have eq: "wire (through (a#xs) cs) = doneL (wire ?ys)" by (simp add: True)
   show ?thesis unfolding seekG_def eq
     by (rule evalL.stop[OF evalL.yes[OF id evalL.yes[OF ok
          evalL.fork[OF evalL.unit ok fit]]]]) (use evalL_cost[OF id] in blast)
 next
   case False
   have no: "k \<turnstile>\<^sub>E ?p : ?x \<Down> NilL" using prefixG_eval[OF Cons.prems, where cs=cs] False by simp
   have rest: "lexRoomG k xs" using Cons.prems by (simp; arith)
   have step: "k \<turnstile>\<^sub>E RightL : ?x \<Down> (wire xs)" by (simp, rule evalL.right, use Cons.prems in \<open>simp; arith\<close>)
   show ?thesis unfolding through.simps if_not_P[OF False] seekG_def
     by (rule evalL.again[OF evalL.yes[OF id evalL.no[OF no
             evalL.fork[OF evalL.fork[OF evalL.unit evalL.unit] step]]]
             Cons.IH[OF rest, unfolded seekG_def]])
        ((use Cons.prems in \<open>simp; arith\<close>)+)
 qed
qed

lemma repeatStepG_eval:
 fixes ts :: glyphs and xs :: glyphs
 assumes eval: "\<And>zs. lexRoomG k zs \<Longrightarrow> k \<turnstile>\<^sub>E p : (wire zs) \<Down> (wire (readP pat zs))"
 and room: "\<parallel>wire ts\<parallel> + \<parallel>wire xs\<parallel> + 6 \<le> k" and lim: "lexRoomG k xs"
 shows "k \<turnstile>\<^sub>E (LoopL (repeatStepG p)) : (PairL (wire ts) (wire xs)) \<Down>
    (wire (repeatP (length ts) (readP pat) xs))"
 using room lim
proof (induction ts arbitrary: xs)
 case Nil
 show ?case unfolding repeatStepG_def
   apply (simp only: list.size repeatP.simps wire_eqs)
   apply (rule evalL.stop[OF evalL.no[OF evalL.left
           evalL.fork[OF evalL.unit evalL.right]]])
   by ((use Nil.prems in \<open>simp; arith\<close>)+)
next
 case (Cons a ts)
 let ?x = "PairL (wire (a#ts)) (wire xs)"
 have fit: "\<parallel>?x\<parallel> \<le> k" using Cons.prems by (simp; arith)
 have head: "k \<turnstile>\<^sub>E LeftL : ?x \<Down> (PairL (wire a) (wire ts))"
   using evalL.left[OF fit] by simp
 have read: "k \<turnstile>\<^sub>E (ThenL RightL p) : ?x \<Down> (wire (readP pat xs))"
   by (rule evalL.seq[OF evalL.right[OF fit] eval[OF Cons.prems(2)]])
 show ?case
 proof (cases "readP pat xs")
   case None
   have no: "k \<turnstile>\<^sub>E (ThenL RightL p) : ?x \<Down> NilL" using read None by simp
   show ?thesis unfolding repeatStepG_def
     apply (simp only: length_Cons repeatP.simps None option.case)
     apply (rule evalL.stop[OF evalL.yes[OF head evalL.no[OF no
             evalL.fork[OF evalL.unit[OF fit] evalL.right[OF fit]]]]])
     using Cons.prems by (simp; arith)
 next
   case (Some ys)
   have yes: "k \<turnstile>\<^sub>E (ThenL RightL p) : ?x \<Down> (doneL (wire ys))" using read Some by simp
   have ys: "\<parallel>wire ys\<parallel> \<le> \<parallel>wire xs\<parallel>" by (rule markup_suffix_cost[OF iRest_pattern[OF Some]])
   have bound: "\<parallel>wire ts\<parallel> + \<parallel>wire ys\<parallel> + 6 \<le> k" using Cons.prems ys by (simp; arith)
   have small: "lexRoomG k ys" using Cons.prems ys by arith
   have tail: "k \<turnstile>\<^sub>E (ThenL LeftL RightL) : ?x \<Down> (wire ts)"
     by (rule evalL.seq[OF head evalL.right]) (use Cons.prems in \<open>simp; arith\<close>)
   have rem: "k \<turnstile>\<^sub>E (ThenL (ThenL RightL p) RightL) : ?x \<Down> (wire ys)"
     by (rule evalL.seq[OF yes evalL.right]) (use evalL_cost[OF yes] in blast)
   show ?thesis unfolding repeatStepG_def
     apply (simp only: length_Cons repeatP.simps Some option.case)
     apply (rule evalL.again[OF evalL.yes[OF head evalL.yes[OF yes
         evalL.fork[OF evalL.fork[OF evalL.unit[OF fit] evalL.unit[OF fit]]
            evalL.fork[OF tail rem]]]] Cons.IH[OF bound small, unfolded repeatStepG_def]])
     by ((use bound in \<open>simp; arith\<close>)+)
 qed
qed

theorem patternG_eval:
 assumes "lexRoomG k xs"
 shows "k \<turnstile>\<^sub>E (patternG p) : (wire xs) \<Down> (wire (readP p xs))"
 using assms
proof (induction p arbitrary: xs)
 case (Lit cs) show ?case unfolding patternG.simps by (rule prefixG_eval[OF Lit.prems])
next
 case (Test a) show ?case unfolding patternG.simps by (rule classG_eval[OF Test.prems])
next
 case (ThenP p q)
 show ?case unfolding patternG.simps readP.simps
 proof (rule sequenceG_eval[OF ThenP.IH(1)[OF ThenP.prems]])
   fix ys assume h: "readP p xs = Some ys"
   have "lexRoomG k ys" using markup_suffix_cost[OF iRest_pattern[OF h]] ThenP.prems by arith
   then show "k \<turnstile>\<^sub>E (patternG q) : (wire ys) \<Down> (wire (readP q ys))" by (rule ThenP.IH(2))
 qed
next
 case (EitherP p q)
 show ?case
 proof (cases "readP p xs")
   case None
   have no: "k \<turnstile>\<^sub>E (patternG p) : (wire xs) \<Down> NilL" using EitherP.IH(1)[OF EitherP.prems] None by simp
   show ?thesis using evalL.no[OF no EitherP.IH(2)[OF EitherP.prems]]
     by (simp add: choiceG_def retry_def None)
 next
   case (Some ys)
   have yes: "k \<turnstile>\<^sub>E (patternG p) : (wire xs) \<Down> (doneL (wire ys))"
     using EitherP.IH(1)[OF EitherP.prems] Some by simp
   show ?thesis using evalL.yes[OF yes yes, where q="patternG q"]
     by (simp add: choiceG_def retry_def Some)
 qed
next
 case (StarP p)
 have bound: "\<parallel>wire xs\<parallel> + \<parallel>wire xs\<parallel> + 6 \<le> k" using StarP.prems by arith
 have size: "\<parallel>wire (repeatP (length xs) (readP p) xs)\<parallel> \<le> \<parallel>wire xs\<parallel>"
   by (rule markup_suffix_cost[OF iRest_repeat[OF iRest_pattern]])
 show ?case
   apply (simp only: patternG.simps readP.simps wire_eqs repeatG_def)
   apply (rule evalL.seq[OF evalL.fork[OF evalL.id evalL.id]
      evalL.seq[OF repeatStepG_eval[OF StarP.IH bound StarP.prems] successG_eval]])
   by ((use size bound in \<open>simp; arith\<close>)+)
next
 case (Through cs) show ?case unfolding patternG.simps readP.simps by (rule seekG_eval[OF Through.prems])
qed

theorem patternG_closed:
 "wire \<turnstile>\<^sub>C (readP p)"
proof (rule buildsI[where p="patternG p" and c=8])
 fix xs :: glyphs
 show "(8 * \<parallel>wire xs\<parallel>) \<turnstile>\<^sub>E (patternG p) : (wire xs) \<Down> (wire (readP p xs))"
   by (rule patternG_eval) (use bitsL_positive[of "wire xs"] in arith)
qed

export_code patternG checking SML

end
