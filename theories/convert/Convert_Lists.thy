theory Convert_Lists
  imports CommonMark_Base.Vocabulary
begin

text \<open>Scala does not optimize recursion under a list constructor or an
  append. Use the tail-recursive HOL fold for document-sized traversals.
  These code equations concern traversal order only, not markup rules.\<close>

declare [[code drop: map List.maps foldr]]

lemma foldr_via_foldl [code]: "foldr f xs a = foldl (\<lambda>y x. f x y) a (rev xs)"
  by (rule foldr_conv_foldl)

lemma map_via_fold [code]: "map f xs = foldr (\<lambda>x ys. f x # ys) xs []"
  by (induction xs) simp_all

lemma maps_via_fold [code]: "List.maps f xs = foldr (\<lambda>x ys. f x @ ys) xs []"
  by (induction xs) (simp_all add: List.maps_code)

fun copies_rev :: "nat \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "copies_rev 0 x acc = acc"
| "copies_rev (Suc n) x acc = copies_rev n x (x # acc)"

lemma copies_rev_eq: "copies_rev n x acc = replicate n x @ acc"
  by (induction n arbitrary: acc) (simp_all add: replicate_append_same)

fun prefix_rev :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "prefix_rev n [] acc = acc"
| "prefix_rev 0 (x # xs) acc = acc"
| "prefix_rev (Suc n) (x # xs) acc = prefix_rev n xs (x # acc)"

lemma prefix_rev_eq: "prefix_rev n xs acc = rev (take n xs) @ acc"
  by (induction n xs acc rule: prefix_rev.induct) simp_all

fun scan_rev :: "('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "scan_rev P [] acc = acc"
| "scan_rev P (x # xs) acc = (if P x then scan_rev P xs (x # acc) else acc)"

lemma scan_rev_eq: "scan_rev P xs acc = rev (takeWhile P xs) @ acc"
  by (induction xs arbitrary: acc) simp_all

declare [[code drop: replicate take takeWhile butlast]]

lemma replicate_tail [code]: "replicate n x = copies_rev n x []"
  by (simp add: copies_rev_eq)

lemma take_tail [code]: "take n xs = rev (prefix_rev n xs [])"
  by (simp add: prefix_rev_eq)

lemma takeWhile_tail [code]: "takeWhile P xs = rev (scan_rev P xs [])"
  by (simp add: scan_rev_eq)

lemma butlast_tail [code]: "butlast xs = rev (tl (rev xs))"
  by (cases xs rule: rev_cases) simp_all

end
