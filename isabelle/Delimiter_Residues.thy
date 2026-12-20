theory Delimiter_Residues
imports Delimiter_Space
begin
section \<open>Finite delimiter metadata during reductions\<close>

text \<open>Only the residue of the initial width is inspected by the
multiple-of-three test. This quotient commutes with the actual reductions,
including partially consumed runs. Residual widths retain their unary cost
in the stack measure.\<close>

definition compact_delim where
 "compact_delim d = Delim (mark d) (initial d mod 3) (opens d) (closes d)"
fun compact_piece :: "piece \<Rightarrow> piece" where
 "compact_piece (Node v) = Node v"
| "compact_piece (Run d k) = Run (compact_delim d) k"

lemma compact_flags [simp]:
 "mark (compact_delim d) = mark d"
 "closes (compact_delim d) = closes d"
 "initial (compact_delim d) < 3"
 by (simp_all add: compact_delim_def)

lemma compact_matches [simp]:
 "(compact_delim a \<sim>\<^sub>d compact_delim b) = (a \<sim>\<^sub>d b)"
 by (simp add: matches_def compact_delim_def mod_add_eq)

lemma compact_literal [simp]:
 "literalPiece (compact_piece p) = literalPiece p"
 by (cases p) simp_all

lemma compact_nearest:
 "nearest (map compact_piece ps) (compact_delim b) acc =
   map_option (\<lambda>(a,j,body,rs). (compact_delim a,j,body,map compact_piece rs)) (nearest ps b acc)"
proof (induction ps arbitrary: acc)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 then show ?case by (cases p) (simp_all split: if_splits)
qed

lemma compact_close:
 "closeRun n (compact_delim b) k (map compact_piece ps) =
    map compact_piece (closeRun n b k ps)"
proof (induction n arbitrary: k ps)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "nearest ps b []")
  case None
  then show ?thesis by (simp add: compact_nearest)
 next
  case (Some x)
  obtain a j body rest where x: "x=(a,j,body,rest)" by (metis prod.exhaust)
  show ?thesis using Some x
    by (simp add: compact_nearest Let_def Suc.IH[symmetric] split: if_splits)
 qed
qed

lemma compact_reduce:
 "reduce (map compact_piece ps) (compact_piece p) = map compact_piece (reduce ps p)"
 by (cases p) (simp_all add: compact_close split: if_splits)

lemma compact_fold:
 "foldl reduce (map compact_piece s) (map compact_piece ps) =
    map compact_piece (foldl reduce s ps)"
 by (induction ps arbitrary: s) (simp_all add: compact_reduce)

theorem compact_resolve: "resolveRuns (map compact_piece ps) = resolveRuns ps"
proof -
 have f: "foldl reduce [] (rev (map compact_piece ps)) = map compact_piece (foldl reduce [] (rev ps))"
   using compact_fold[of "[]" "rev ps"] by (simp add: rev_map)
 have g: "map literalPiece (map compact_piece xs) = map literalPiece xs" for xs
   by (induction xs) simp_all
 show ?thesis unfolding resolveRuns_def by (simp only: f g)
qed

end
