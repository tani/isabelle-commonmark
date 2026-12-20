theory List_Equations
imports Main
begin

section \<open>Stack-safe list operations for strict code generation\<close>

declare foldr_conv_foldl [code]

lemma map_loop [code]:
 "map f xs = fold (\<lambda>x ys. f x # ys) (rev xs) []"
proof -
  have "fold (\<lambda>x ys. f x # ys) zs acc = rev (map f zs) @ acc" for zs acc
    by (induction zs arbitrary: acc) simp_all
  then show ?thesis by (simp add: rev_map)
qed

lemma maps_loop [code]:
 "List.maps f xs = fold (\<lambda>x ys. f x @ ys) (rev xs) []"
  by (simp add: concat_conv_foldr foldr_map foldr_conv_fold rev_map fold_map comp_def)

lemma filter_loop [code]:
 "filter p xs = fold (\<lambda>x ys. if p x then x#ys else ys) (rev xs) []"
proof -
  have "fold (\<lambda>x ys. if p x then x#ys else ys) zs acc = rev (filter p zs) @ acc" for zs acc
    by (induction zs arbitrary: acc) auto
  then show ?thesis by (simp add: rev_filter)
qed

lemma butlast_loop [code]: "butlast xs = rev (tl (rev xs))"
  by (metis butlast_rev rev_rev_ident)

primrec takeAcc :: "'a list \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a list" where
 "takeAcc [] n acc = rev acc"
| "takeAcc (x#xs) n acc = (case n of 0 \<Rightarrow> rev acc | Suc k \<Rightarrow> takeAcc xs k (x#acc))"
lemma take_loop [code]: "take n xs = takeAcc xs n []"
proof -
  have "takeAcc xs k acc = rev acc @ take k xs" for k acc
    by (induction xs arbitrary: k acc) (auto split: nat.splits)
  then show ?thesis by simp
qed

primrec whileAcc :: "'a list \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
 "whileAcc [] p acc = rev acc"
| "whileAcc (x#xs) p acc = (if p x then whileAcc xs p (x#acc) else rev acc)"
lemma while_loop [code]: "takeWhile p xs = whileAcc xs p []"
proof -
  have "whileAcc xs p acc = rev acc @ takeWhile p xs" for acc
    by (induction xs arbitrary: acc) auto
  then show ?thesis by simp
qed

primrec replicateAcc :: "nat \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
 "replicateAcc 0 x acc = acc"
| "replicateAcc (Suc n) x acc = replicateAcc n x (x#acc)"
lemma replicate_loop [code]: "replicate n x = replicateAcc n x []"
proof -
  have "replicateAcc n x acc = replicate n x @ acc" for acc
    by (induction n arbitrary: acc) (simp_all, metis append.assoc append_Cons append_Nil replicate_append_same)
  then show ?thesis by simp
qed

primrec thoseAcc :: "'a option list \<Rightarrow> 'a list \<Rightarrow> 'a list option" where
 "thoseAcc [] acc = Some (rev acc)"
| "thoseAcc (x#xs) acc = (case x of None \<Rightarrow> None | Some y \<Rightarrow> thoseAcc xs (y#acc))"
lemma those_loop [code]: "those xs = thoseAcc xs []"
proof -
  have "thoseAcc xs acc = map_option (append (rev acc)) (those xs)" for acc
  proof (induction xs arbitrary: acc)
    case Nil then show ?case by simp
  next
    case (Cons x xs) then show ?case by (cases x; cases "those xs") simp_all
  qed
  then show ?thesis by (cases "those xs") simp_all
qed
primrec zipAcc :: "'a list \<Rightarrow> 'b list \<Rightarrow> ('a \<times> 'b) list \<Rightarrow> ('a \<times> 'b) list" where
 "zipAcc [] ys acc = rev acc"
| "zipAcc (x#xs) ys acc = (case ys of [] \<Rightarrow> rev acc | y#zs \<Rightarrow> zipAcc xs zs ((x,y)#acc))"
lemma zip_loop [code]: "zip xs (ys :: 'b list) = zipAcc xs ys []"
proof -
  have "zipAcc xs zs acc = rev acc @ zip xs zs" for zs :: "'b list" and acc
    by (induction xs arbitrary: zs acc) (auto split: list.splits)
  then show ?thesis by simp
qed
end
