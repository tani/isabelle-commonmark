theory List_Equations
imports Main
begin

text \<open>Supply executable equations for list operations used on long inputs. The equations
  let the code generator use accumulators without changing the grammar.\<close>

section \<open>Stack-safe list operations for strict code generation\<close>

text \<open>Use the fold conversion during code generation so a right fold can be evaluated by
  a left fold over reversed input.\<close>
declare foldr_conv_foldl [code]

text \<open>Traverse the reversed input with a fold so prepending mapped elements restores the
  original order in generated code.\<close>
lemma map_loop [code]:
 "map f xs = fold (\<lambda>x ys. f x # ys) (rev xs) []"
proof -
  have "fold (\<lambda>x ys. f x # ys) zs acc = rev (map f zs) @ acc" for zs acc
    by (induction zs arbitrary: acc) simp_all
  then show ?thesis by (simp add: rev_map)
qed

text \<open>Concatenate mapped fragments in a fold over the reversed input so Scala can avoid
  recursive list traversal.\<close>
lemma maps_loop [code]:
 "List.maps f xs = fold (\<lambda>x ys. f x @ ys) (rev xs) []"
  by (simp add: concat_conv_foldr foldr_map foldr_conv_fold rev_map fold_map comp_def)

text \<open>Keep only elements passing the predicate in a reverse traversal. Prepending the
  retained elements preserves their order.\<close>
lemma filter_loop [code]:
 "filter p xs = fold (\<lambda>x ys. if p x then x#ys else ys) (rev xs) []"
proof -
  have "fold (\<lambda>x ys. if p x then x#ys else ys) zs acc = rev (filter p zs) @ acc" for zs acc
    by (induction zs arbitrary: acc) auto
  then show ?thesis by (simp add: rev_filter)
qed

text \<open>Reverse the list, drop its first element and reverse again to implement removal of
  the last element in generated code.\<close>
lemma butlast_loop [code]: "butlast xs = rev (tl (rev xs))"
  by (metis butlast_rev rev_rev_ident)

text \<open>Collect a bounded prefix in reverse so generated take can run as a loop.\<close>
primrec takeAcc :: "'a list \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a list" where
 "takeAcc [] n acc = rev acc"
| "takeAcc (x#xs) n acc = (case n of 0 \<Rightarrow> rev acc | Suc k \<Rightarrow> takeAcc xs k (x#acc))"

text \<open>Start takeAcc with an empty accumulator so a long prefix can be collected by tail
  calls.\<close>
lemma take_loop [code]: "take n xs = takeAcc xs n []"
proof -
  have "takeAcc xs k acc = rev acc @ take k xs" for k acc
    by (induction xs arbitrary: k acc) (auto split: nat.splits)
  then show ?thesis by simp
qed

text \<open>Accumulate the prefix satisfying a predicate for executable takeWhile.\<close>
primrec whileAcc :: "'a list \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
 "whileAcc [] p acc = rev acc"
| "whileAcc (x#xs) p acc = (if p x then whileAcc xs p (x#acc) else rev acc)"

text \<open>Use whileAcc to collect the initial matching run and stop at the first failure in
  generated code.\<close>
lemma while_loop [code]: "takeWhile p xs = whileAcc xs p []"
proof -
  have "whileAcc xs p acc = rev acc @ takeWhile p xs" for acc
    by (induction xs arbitrary: acc) auto
  then show ?thesis by simp
qed

text \<open>Build repeated copies in an accumulator for executable replicate.\<close>
primrec replicateAcc :: "nat \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
 "replicateAcc 0 x acc = acc"
| "replicateAcc (Suc n) x acc = replicateAcc n x (x#acc)"

text \<open>Initialize the repetition accumulator with the empty list so each recursive call
  can run in tail position.\<close>
lemma replicate_loop [code]: "replicate n x = replicateAcc n x []"
proof -
  have "replicateAcc n x acc = replicate n x @ acc" for acc
    by (induction n arbitrary: acc) (simp_all, metis append.assoc append_Cons append_Nil replicate_append_same)
  then show ?thesis by simp
qed

text \<open>Collect successful option values while allowing those to fail early.\<close>
primrec thoseAcc :: "'a option list \<Rightarrow> 'a list \<Rightarrow> 'a list option" where
 "thoseAcc [] acc = Some (rev acc)"
| "thoseAcc (x#xs) acc = (case x of None \<Rightarrow> None | Some y \<Rightarrow> thoseAcc xs (y#acc))"

text \<open>Use thoseAcc to collect successful values in order and stop the generated traversal
  at the first absent value.\<close>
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

text \<open>Accumulate paired elements until either input ends for executable zip.\<close>
primrec zipAcc :: "'a list \<Rightarrow> 'b list \<Rightarrow> ('a \<times> 'b) list \<Rightarrow> ('a \<times> 'b) list" where
 "zipAcc [] ys acc = rev acc"
| "zipAcc (x#xs) ys acc = (case ys of [] \<Rightarrow> rev acc | y#zs \<Rightarrow> zipAcc xs zs ((x,y)#acc))"

text \<open>Use zipAcc to pair successive elements in a tail call until one of the inputs is
  exhausted.\<close>
lemma zip_loop [code]: "zip xs (ys :: 'b list) = zipAcc xs ys []"
proof -
  have "zipAcc xs zs acc = rev acc @ zip xs zs" for zs :: "'b list" and acc
    by (induction xs arbitrary: zs acc) (auto split: list.splits)
  then show ?thesis by simp
qed
end
