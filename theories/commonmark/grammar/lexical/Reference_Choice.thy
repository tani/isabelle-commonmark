theory Reference_Choice
  imports Link_Label RTG.RTG_Syntax
begin

section \<open>Bounded reference selection before lookup\<close>

rtg_render raw_choice :: "source \<Rightarrow> source option" where
  "raw_choice raw" ::=
    "(if length raw \<le> 999 \<and>
      (\<exists>d\<in>set raw. \<not> horizontal d \<and> point d \<noteq> 10) \<and>
      label_body (raw @ [scalar_of (ASCII '']'')]) = Some (raw, [])
      then Some (fold_key raw) else None)"
rtg_end

fun choice_collapsed :: "source \<Rightarrow> bool" where
  "choice_collapsed (c # d # rest) = (point c = 91 \<and> point d = 93)"
| "choice_collapsed _ = False"

rtg_render choice_decision :: "source \<Rightarrow> source \<Rightarrow> (source \<times> nat) option" where
  "choice_decision raw after" ::=
    "(if choice_collapsed after then map_option (\<lambda>key. (key, 2)) (raw_choice raw)
      else (case label_decision after of Some x \<Rightarrow> Some x
      | None \<Rightarrow> map_option (\<lambda>key. (key, 0)) (raw_choice raw)))"
rtg_end

rtg_fragment choice_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    ((source \<times> nat) option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "choice_probe raw after dec k" ::=
    bind_top "window raw 1000" "xs" (
      bind_top "window after 1001" "ys" (
        \<open>k (choice_decision (map dec xs) (map dec ys))\<close>))
rtg_end

lemma choice_probe_derives:
  assumes "length (s raw) \<le> n" "length (s after) \<le> n"
    "s raw = map enc xs" "s after = map enc ys" "\<And>c. dec (enc c) = c"
    "derives n (k (choice_decision (take 1000 xs) (take 1001 ys))) s out t"
  shows "derives n (choice_probe raw after dec k) s out t"
  unfolding choice_probe_def
  by (rule window_derives[where s=s and i=raw and n=n, OF assms(1)])
     (rule window_derives[where s=s and i=after and n=n, OF assms(2)],
      use assms in \<open>simp add: take_map comp_def\<close>)

lemma raw_choice_bound:
  "raw_choice raw = Some key \<Longrightarrow> length key \<le> 2997"
  using fold_key_bound[of raw]
  by (auto simp: raw_choice_def split: if_splits; presburger)

lemma choice_decision_key_bound:
  "choice_decision raw after = Some (key, consumed) \<Longrightarrow> length key \<le> 2997"
  unfolding choice_decision_def
  by (auto split: if_splits option.splits prod.splits
      dest: raw_choice_bound label_decision_key_bound)

lemma choice_collapsed_length:
  "choice_collapsed after \<Longrightarrow> 2 \<le> length after"
  by (cases after rule: choice_collapsed.cases) simp_all

lemma choice_decision_consumed_bound:
  "choice_decision raw after = Some (key, consumed) \<Longrightarrow> consumed \<le> length after"
  unfolding choice_decision_def label_decision_def
  by (auto split: if_splits option.splits prod.splits list.splits dest: choice_collapsed_length)

lemma choice_window_bounds:
  assumes "choice_decision (take 1000 raw) (take 1001 after) = Some (key, consumed)"
  shows "length key \<le> 2997" "consumed \<le> 1001" "consumed \<le> length after"
proof -
  show "length key \<le> 2997" by (rule choice_decision_key_bound[OF assms])
  have "consumed \<le> length (take 1001 after)"
    by (rule choice_decision_consumed_bound[OF assms])
  then show "consumed \<le> 1001" "consumed \<le> length after" by simp_all
qed

end
