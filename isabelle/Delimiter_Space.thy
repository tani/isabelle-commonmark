theory Delimiter_Space
imports Emphasis
begin

section \<open>Resource preservation of delimiter reduction\<close>

fun address_mass :: "address \<Rightarrow> nat" where
 "address_mass (Direct (u,t)) = length u + length t"
| "address_mass (Indirect xs) = length xs"

primrec span_mass :: "inline \<Rightarrow> nat" where
 "span_mass (Plain xs) = Suc (length xs)"
| "span_mass (InlineCode xs) = Suc (length xs)"
| "span_mass (InlineHTML xs) = Suc (length xs)"
| "span_mass (Break b) = 1"
| "span_mass (Emphasis b xs) = Suc (sum_list (map span_mass xs))"
| "span_mass (Link b d xs) = Suc (address_mass d + sum_list (map span_mass xs))"

fun piece_mass :: "piece \<Rightarrow> nat" where
 "piece_mass (Node v) = span_mass v"
| "piece_mass (Run d k) = Suc k"

abbreviation nodes_mass where "nodes_mass xs \<equiv> sum_list (map span_mass xs)"
abbreviation stack_mass where "stack_mass ps \<equiv> sum_list (map piece_mass ps)"

lemma literal_piece_mass [simp]: "span_mass (literalPiece p) = piece_mass p"
 by (cases p) simp_all

lemma nearest_mass:
 assumes "nearest ps b acc = Some (a,j,body,rest)"
 shows "nodes_mass body + stack_mass rest + Suc j = stack_mass ps + nodes_mass acc"
 using assms
proof (induction ps arbitrary: acc)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 then show ?case
 proof (cases p)
  case (Node v)
  with Cons.prems have "nearest ps b (v#acc) = Some (a,j,body,rest)" by simp
  from Cons.IH[OF this] show ?thesis by (simp add: Node add_ac)
 next
  case (Run d k)
  then show ?thesis
  proof (cases "d \<sim>\<^sub>d b")
   case True
   with Run Cons.prems show ?thesis by (simp add: add_ac)
  next
   case False
   with Run Cons.prems have "nearest ps b (literalPiece p#acc) = Some (a,j,body,rest)" by simp
   from Cons.IH[OF this] show ?thesis by (simp add: add_ac)
  qed
 qed
qed

lemma closeRun_mass:
 "stack_mass (closeRun n b k ps) \<le> stack_mass ps + Suc k"
proof (induction n arbitrary: k ps)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "nearest ps b []")
  case None
  then show ?thesis by simp
 next
  case (Some x)
  obtain a j body rest where x: "x=(a,j,body,rest)" by (metis prod.exhaust)
  let ?w = "if j\<ge>2 \<and> k\<ge>2 then 2 else (1::nat)"
  let ?rs = "Node (Emphasis (j\<ge>2 \<and> k\<ge>2) body) #
     (if j>?w then Run a (j-?w)#rest else rest)"
  have mass: "nodes_mass body + stack_mass rest + Suc j = stack_mass ps"
    using nearest_mass[of ps b "[]" a j body rest] Some x by simp
  have shrink: "stack_mass ?rs \<le> stack_mass ps"
    using mass by (simp split: if_splits; arith)
  have rec: "stack_mass (closeRun n b (k-?w) ?rs) \<le> stack_mass ?rs + Suc (k-?w)"
    by (rule Suc.IH)
  show ?thesis
    using shrink rec Some x by (simp add: Let_def split: if_splits; arith)
 qed
qed

lemma reduce_mass: "stack_mass (reduce ps p) \<le> stack_mass ps + piece_mass p"
proof (cases p)
 case (Node v)
 then show ?thesis by simp
next
 case (Run d k)
 then show ?thesis using closeRun_mass[of k d k ps] by (cases "closes d") simp_all
qed

lemma fold_mass: "stack_mass (foldl reduce s ps) \<le> stack_mass s + stack_mass ps"
proof (induction ps arbitrary: s)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 have h: "stack_mass (foldl reduce (reduce s p) ps) \<le> stack_mass (reduce s p) + stack_mass ps"
   by (rule Cons.IH)
 show ?case using h reduce_mass[of s p] by (simp; arith)
qed

lemma nodes_literal: "nodes_mass (map literalPiece ps) = stack_mass ps"
 by (induction ps) simp_all

lemma mass_rev: "sum_list (map f (rev xs) :: nat list) = sum_list (map f xs)"
 by (induction xs) (simp_all add: sum_list_append add_ac)

theorem resolve_mass: "nodes_mass (resolveRuns ps) \<le> stack_mass ps"
proof -
 have eq: "nodes_mass (resolveRuns ps) = stack_mass (foldl reduce [] (rev ps))"
   unfolding resolveRuns_def by (subst mass_rev, rule nodes_literal)
 have b: "stack_mass (foldl reduce [] (rev ps)) \<le> stack_mass (rev ps)"
   using fold_mass[of "[]" "rev ps"] by simp
 show ?thesis unfolding eq using b by (simp only: mass_rev)
qed

text \<open>The mass counts tree constructors and scalar payloads. Run widths are
charged in unary; this bounds the space required to replace a run by a literal
or by an emphasis node. Initial widths only contribute via their residues
modulo three. This bound on reduction is not a bound on the complete parser's
work tape or its recursive evaluation stack.\<close>

end
