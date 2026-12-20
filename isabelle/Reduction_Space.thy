theory Reduction_Space
imports Delimiter_Residues
begin

section \<open>Bounded intermediate configurations of emphasis reduction\<close>

text \<open>Scan consumes one pending piece. Close and Find implement a closing
run and the search for a matching opener. Find retains the entire original
stack for the failure case, charging for both copies. Finish emits the final
sequence in reverse order. The remaining run widths and the fuel counter are
charged in unary. All calls between configurations are tail calls.\<close>

datatype reduction =
    RScan stack stack
  | RClose nat delimiter nat stack stack
  | RFind nat delimiter nat stack stack stack "inline list"
  | RFinish stack "inline list"

abbreviation RDone where "RDone vs \<equiv> RFinish [] vs"

fun reduction_mass :: "reduction \<Rightarrow> nat" where
 "reduction_mass (RScan ps todo) = stack_mass ps + stack_mass todo"
| "reduction_mass (RClose n b k ps todo) = n + Suc k + stack_mass ps + stack_mass todo"
| "reduction_mass (RFind n b k ps todo todoP acc) =
    n + Suc k + stack_mass ps + stack_mass todo + stack_mass todoP + nodes_mass acc"
| "reduction_mass (RFinish ps acc) = stack_mass ps + nodes_mass acc"

definition found_run :: "nat \<Rightarrow> delimiter \<Rightarrow> nat \<Rightarrow> stack \<Rightarrow>
    delimiter \<Rightarrow> nat \<Rightarrow> inline list \<Rightarrow> stack \<Rightarrow> reduction" where
 "found_run n b k todo a j body rest =
   (let strong = (j\<ge>2 \<and> k\<ge>2); w = (if strong then 2 else 1);
        tail = (if j>w then Run a (j-w)#rest else rest);
        reduced = Node (Emphasis strong body)#tail
    in if k>w then RClose n b (k-w) reduced todo else RScan reduced todo)"

fun red_next :: "reduction \<Rightarrow> reduction option" where
 "red_next (RScan ps []) = Some (RFinish ps [])"
| "red_next (RScan ps (Node v#todo)) = Some (RScan (Node v#ps) todo)"
| "red_next (RScan ps (Run b k#todo)) =
      Some (if closes b then RClose k b k ps todo else RScan (Run b k#ps) todo)"
| "red_next (RClose 0 b k ps todo) = Some (RScan ps todo)"
| "red_next (RClose (Suc n) b k ps todo) = Some (RFind n b k ps todo ps [])"
| "red_next (RFind n b k ps todo [] acc) = Some (RScan (Run b k#ps) todo)"
| "red_next (RFind n b k ps todo (Node v#rs) acc) = Some (RFind n b k ps todo rs (v#acc))"
| "red_next (RFind n b k ps todo (Run a j#rs) acc) =
      Some (if a \<sim>\<^sub>d b then found_run n b k todo a j acc rs
            else RFind n b k ps todo rs (literalPiece (Run a j)#acc))"
| "red_next (RFinish [] acc) = None"
| "red_next (RFinish (p#ps) acc) = Some (RFinish ps (literalPiece p#acc))"

inductive red_steps for B where
 stop: "reduction_mass s \<le> B \<Longrightarrow> red_steps B s s"
| advance: "reduction_mass s \<le> B \<Longrightarrow> red_next s = Some t \<Longrightarrow>
     red_steps B t u \<Longrightarrow> red_steps B s u"

lemma red_find:
 assumes fuel: "n \<le> K" and size: "stack_mass ps + Suc k + stack_mass todo \<le> K"
     and sub: "stack_mass rs + nodes_mass acc \<le> stack_mass ps"
     and cont:
       "red_steps (3*K)
          (case nearest rs b acc of
              None \<Rightarrow> RScan (Run b k#ps) todo
            | Some (a,j,body,rest) \<Rightarrow> found_run n b k todo a j body rest) u"
 shows "red_steps (3*K) (RFind n b k ps todo rs acc) u"
 using sub cont
proof (induction rs arbitrary: acc)
 case Nil
 have m: "reduction_mass (RFind n b k ps todo [] acc) \<le> 3*K"
   using fuel size Nil.prems(1) by (simp; arith)
 show ?case by (rule red_steps.advance[OF m red_next.simps(6)]) (use Nil.prems(2) in simp)
next
 case (Cons p rs)
 have m: "reduction_mass (RFind n b k ps todo (p#rs) acc) \<le> 3*K"
   using fuel size Cons.prems(1) by (simp; arith)
 have sub': "stack_mass rs + nodes_mass (literalPiece p#acc) \<le> stack_mass ps"
   using Cons.prems(1) by (simp; arith)
 show ?case
 proof (cases p)
  case (Node v)
  have a: "red_steps (3*K) (RFind n b k ps todo rs (literalPiece p#acc)) u"
    by (rule Cons.IH[OF sub']) (use Cons.prems(2) in \<open>simp add: Node\<close>)
  show ?thesis by (rule red_steps.advance[OF m _ a]) (simp add: Node)
 next
  case (Run a j)
  show ?thesis
  proof (cases "a \<sim>\<^sub>d b")
   case True
   have r: "red_steps (3*K) (found_run n b k todo a j acc rs) u"
     using Cons.prems(2) by (simp add: Run True)
   show ?thesis by (rule red_steps.advance[OF m _ r]) (simp add: Run True)
  next
   case False
   have r: "red_steps (3*K) (RFind n b k ps todo rs (literalPiece p#acc)) u"
     by (rule Cons.IH[OF sub']) (use Cons.prems(2) in \<open>simp add: Run False\<close>)
   show ?thesis by (rule red_steps.advance[OF m _ r]) (simp add: Run False)
  qed
 qed
qed

lemma red_close:
 assumes fuel: "n \<le> K" and size: "stack_mass ps + Suc k + stack_mass todo \<le> K"
     and cont: "red_steps (3*K) (RScan (closeRun n b k ps) todo) u"
 shows "red_steps (3*K) (RClose n b k ps todo) u"
 using assms
proof (induction n arbitrary: k ps)
 case 0
 have m: "reduction_mass (RClose 0 b k ps todo) \<le> 3*K"
   using 0(2) by (simp; arith)
 show ?case by (rule red_steps.advance[OF m red_next.simps(4)]) (use 0(3) in simp)
next
 case (Suc n)
 have m: "reduction_mass (RClose (Suc n) b k ps todo) \<le> 3*K"
   using Suc.prems(1,2) by (simp; arith)
 have fuel': "n \<le> K" using Suc.prems(1) by arith
 show ?case
 proof (rule red_steps.advance[OF m red_next.simps(5)], rule red_find[OF fuel' Suc.prems(2)])
  show "stack_mass ps + nodes_mass [] \<le> stack_mass ps" by simp
 next
  show "red_steps (3*K)
            (case nearest ps b [] of
                None \<Rightarrow> RScan (Run b k#ps) todo
              | Some (a,j,body,rest) \<Rightarrow> found_run n b k todo a j body rest) u"
  proof (cases "nearest ps b []")
   case None
   then show ?thesis using Suc.prems(3) by simp
  next
   case (Some x)
   obtain a j body rest where x: "x = (a,j,body,rest)" by (metis prod.exhaust)
   let ?w = "if j\<ge>2 \<and> k\<ge>2 then 2 else (1::nat)"
   let ?rs = "Node (Emphasis (j\<ge>2 \<and> k\<ge>2) body) #
     (if j>?w then Run a (j-?w)#rest else rest)"
   have mass: "nodes_mass body + stack_mass rest + Suc j = stack_mass ps"
     using nearest_mass[of ps b "[]" a j body rest] Some x by simp
   have shrink: "stack_mass ?rs \<le> stack_mass ps"
     using mass by (simp split: if_splits; arith)
   have sz: "stack_mass ?rs + Suc (k-?w) + stack_mass todo \<le> K"
     using shrink Suc.prems(2) by arith
   have c: "red_steps (3*K) (RScan (if k>?w then closeRun n b (k-?w) ?rs else ?rs) todo) u"
     using Suc.prems(3) by (simp add: Some x Let_def)
   show ?thesis
   proof (cases "k>?w")
    case True
    have cr: "red_steps (3*K) (RScan (closeRun n b (k-?w) ?rs) todo) u"
      using c by (simp only: True if_True)
    from Suc.IH[OF fuel' sz cr] show ?thesis by (simp add: Some x found_run_def Let_def True)
   next
    case False
    with c show ?thesis by (simp add: Some x found_run_def Let_def)
   qed
  qed
 qed
qed

lemma red_finish:
 "stack_mass ps + nodes_mass acc \<le> K \<Longrightarrow>
    red_steps (3*K) (RFinish ps acc) (RDone (rev (map literalPiece ps) @ acc))"
proof (induction ps arbitrary: acc)
 case Nil
 have bound: "reduction_mass (RDone acc) \<le> 3*K" using Nil by (simp; arith)
 show ?case using red_steps.stop[OF bound] by simp
next
 case (Cons p ps)
 have m: "reduction_mass (RFinish (p#ps) acc) \<le> 3*K"
   using Cons.prems by (simp; arith)
 have sub: "stack_mass ps + nodes_mass (literalPiece p#acc) \<le> K"
   using Cons.prems by (simp; arith)
 show ?case by (rule red_steps.advance[OF m red_next.simps(10)]) (use Cons.IH[OF sub] in simp)
qed

lemma red_scan:
 "stack_mass ps + stack_mass todo \<le> K \<Longrightarrow>
    red_steps (3*K) (RScan ps todo) (RDone (rev (map literalPiece (foldl reduce ps todo))))"
proof (induction todo arbitrary: ps)
 case Nil
 have m: "reduction_mass (RScan ps []) \<le> 3*K" using Nil.prems by (simp; arith)
 have sz: "stack_mass ps + nodes_mass [] \<le> K" using Nil.prems by simp
 show ?case by (rule red_steps.advance[OF m red_next.simps(1)]) (use red_finish[OF sz] in simp)
next
 case (Cons p todo)
 have m: "reduction_mass (RScan ps (p#todo)) \<le> 3*K" using Cons.prems by (simp; arith)
 have sz: "stack_mass (reduce ps p) + stack_mass todo \<le> K"
   using reduce_mass[of ps p] Cons.prems by (simp; arith)
 let ?u = "RDone (rev (map literalPiece (foldl reduce ps (p#todo))))"
 have r: "red_steps (3*K) (RScan (reduce ps p) todo) ?u" using Cons.IH[OF sz] by simp
 show ?case
 proof (cases p)
  case (Node v)
  show ?thesis by (rule red_steps.advance[OF m _ r]) (simp add: Node)
 next
  case (Run b k)
  show ?thesis
  proof (cases "closes b")
   case False
   show ?thesis by (rule red_steps.advance[OF m _ r]) (simp add: Run False)
  next
   case True
   have s: "stack_mass ps + Suc k + stack_mass todo \<le> K"
     using Cons.prems by (simp add: Run; arith)
   have fuel: "k \<le> K" using s by arith
   have c: "red_steps (3*K) (RScan (closeRun k b k ps) todo) ?u"
     using r by (simp add: Run True)
   show ?thesis by (rule red_steps.advance[OF m _ red_close[OF fuel s c]]) (simp add: Run True)
  qed
 qed
qed

lemma compact_mass [simp]: "stack_mass (map compact_piece ps) = stack_mass ps"
proof -
 have h: "piece_mass (compact_piece p) = piece_mass p" for p by (cases p) simp_all
 show ?thesis by (induction ps) (simp_all add: h)
qed

theorem reduction_execution:
 "red_steps (3 * stack_mass ps) (RScan [] (rev (map compact_piece ps))) (RDone (resolveRuns ps))"
proof -
 have h: "stack_mass [] + stack_mass (rev (map compact_piece ps)) \<le> stack_mass ps"
   by (simp only: mass_rev compact_mass) simp
 from red_scan[OF h] show ?thesis using compact_resolve[of ps] unfolding resolveRuns_def by simp
qed

section \<open>Metadata and all reachable configurations\<close>

definition small_d :: "delimiter \<Rightarrow> bool" where
 "small_d d \<longleftrightarrow> (mark d = 42 \<or> mark d = 95) \<and> initial d < 3"

fun small_p :: "piece \<Rightarrow> bool" where
 "small_p (Node v) = True"
| "small_p (Run d k) = small_d d"

abbreviation small_ps where "small_ps ps \<equiv> \<forall>p\<in>set ps. small_p p"

fun small_red :: "reduction \<Rightarrow> bool" where
 "small_red (RScan ps todo) = (small_ps ps \<and> small_ps todo)"
| "small_red (RClose n b k ps todo) = (small_d b \<and> small_ps ps \<and> small_ps todo)"
| "small_red (RFind n b k ps todo rs acc) =
    (small_d b \<and> small_ps ps \<and> small_ps todo \<and> small_ps rs)"
| "small_red (RFinish ps acc) = small_ps ps"

lemma small_red_next:
 "small_red s \<Longrightarrow> red_next s = Some t \<Longrightarrow> small_red t"
 by (induction s rule: red_next.induct)
    (auto simp: found_run_def Let_def split: if_splits)

inductive red_reaches where
 start: "red_reaches s s"
| more: "red_next s = Some t \<Longrightarrow> red_reaches t u \<Longrightarrow> red_reaches s u"

lemma red_future:
 "red_steps B s u \<Longrightarrow> red_next u = None \<Longrightarrow> red_reaches s t \<Longrightarrow>
    small_red s \<Longrightarrow> small_red t \<and> reduction_mass t \<le> B"
proof (induction rule: red_steps.induct)
 case (stop x)
 from stop.prems(2) show ?case using stop.prems(1,3) stop.hyps by (cases rule: red_reaches.cases) auto
next
 case (advance x y z)
 have sy: "small_red y" by (rule small_red_next[OF advance.prems(3) advance.hyps(2)])
 from advance.prems(2) show ?case
 proof (cases rule: red_reaches.cases)
  case start then show ?thesis using advance.prems(3) advance.hyps(1) by simp
 next
  case (more v)
  then have "red_reaches y t" using advance.hyps(2) by simp
  then show ?thesis using advance.IH[OF advance.prems(1) _ sy] by blast
 qed
qed

theorem reduction_prefix_bound:
 assumes marks: "\<And>d k. Run d k \<in> set ps \<Longrightarrow> mark d = 42 \<or> mark d = 95"
     and path: "red_reaches (RScan [] (rev (map compact_piece ps))) r"
 shows "small_red r \<and> reduction_mass r \<le> 3 * stack_mass ps"
proof -
 have small: "small_p (compact_piece p)" if "p\<in>set ps" for p
 proof (cases p)
  case (Node v) then show ?thesis by simp
 next
  case (Run d k)
  then have h: "Run d k \<in> set ps" using that by simp
  show ?thesis using marks[OF h] by (simp add: Run small_d_def)
 qed
 show ?thesis
   by (rule red_future[OF reduction_execution _ path]) (auto simp: small)
qed
end
