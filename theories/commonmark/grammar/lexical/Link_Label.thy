theory Link_Label
  imports Lookahead_Window Row_Budget RTG.RTG_Syntax
begin

section \<open>Bounded label lookahead\<close>

fun label_blank :: "scalar \<Rightarrow> bool" where
  "label_blank c = (point c = 32 \<or> point c = 9 \<or> point c = 10)"

fun collapse_key :: "bool \<Rightarrow> bool \<Rightarrow> source \<Rightarrow> source" where
  "collapse_key seen pending [] = []"
| "collapse_key seen pending (c # cs) =
    (if label_blank c then collapse_key seen (seen \<or> pending) cs
     else (if pending then [scalar_of 32] else []) @ [c] @ collapse_key True False cs)"

rtg_render fold_key :: "source \<Rightarrow> source" where
  "fold_key xs" ::=
    "collapse_key False False (concat (map full_fold xs))"
rtg_end

fun label_body :: "source \<Rightarrow> (source \<times> source) option" where
  "label_body [] = None"
| "label_body (c # cs) =
   (if point c = 93 then Some ([], cs)
    else if point c = 91 then None
    else if point c = 92 then
      (case cs of [] \<Rightarrow> None | d # ds \<Rightarrow>
         if ascii_punct d then map_option (\<lambda>(l,r). (c # d # l,r)) (label_body ds)
         else map_option (\<lambda>(l,r). (c # l,r)) (label_body cs))
    else map_option (\<lambda>(l,r). (c # l,r)) (label_body cs))"

rtg_render label_decision :: "source \<Rightarrow> (source \<times> nat) option" where
  "label_decision xs" ::=
    "(case xs of [] \<Rightarrow> None | c # cs \<Rightarrow>
      if point c \<noteq> (ASCII ''['') then None else
      (case label_body cs of None \<Rightarrow> None | Some (l,r) \<Rightarrow>
      if length l \<le> 999 \<and> (\<exists>d\<in>set l. \<not> horizontal d \<and> point d \<noteq> 10)
      then Some (fold_key l, length xs - length r) else None))"
rtg_end

rtg_fragment label_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    ((source \<times> nat) option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "label_probe i dec k" ::=
    bind_top "window i 1001" "xs" (\<open>k (label_decision (map dec xs))\<close>)
rtg_end

lemma label_probe_derives:
  assumes "length (s i) \<le> n" "s i = map enc xs" "\<And>c. dec (enc c) = c"
      "derives n (k (label_decision (take 1001 xs))) s out t"
  shows "derives n (label_probe i dec k) s out t"
  unfolding label_probe_def
  by (rule window_derives[where s=s and i=i and n=n, OF assms(1)]) (use assms in \<open>simp add: take_map comp_def\<close>)

lemma collapse_key_bound:
  "length (collapse_key seen pending xs) \<le> length xs + (if pending then 1 else 0)"
proof (induction xs arbitrary: seen pending)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  have ih: "length (collapse_key a b xs) \<le> length xs + (if b then 1 else 0)" for a b
    by (rule Cons.IH)
  show ?case using ih[of True True] ih[of False False] ih[of True False] ih[of False True]
    by (cases seen; cases pending; cases "label_blank a") simp_all
qed

lemma fold_key_bound: "length (fold_key xs) \<le> 3 * length xs"
proof -
  have folded: "length (concat (map full_fold xs)) \<le> 3 * length xs"
    by (induction xs) (simp_all add: add_le_mono full_fold_bound)
  have "length (fold_key xs) \<le> length (concat (map full_fold xs))"
    using collapse_key_bound[of False False "concat (map full_fold xs)"]
    by (simp add: fold_key_def)
  with folded show ?thesis by simp
qed

lemma label_decision_key_bound:
  "label_decision xs = Some (key, consumed) \<Longrightarrow> length key \<le> 2997"
proof -
  assume h: "label_decision xs = Some (key, consumed)"
  then obtain l where "key = fold_key l" "length l \<le> 999"
    by (auto simp: label_decision_def split: list.splits option.splits prod.splits if_splits)
  with fold_key_bound[of l] show "length key \<le> 2997" by (simp; presburger)
qed

end
