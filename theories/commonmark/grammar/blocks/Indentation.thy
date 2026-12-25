theory Indentation
  imports RTG.RTG_Syntax Lookahead_Window
begin

section \<open>Bounded indentation operations\<close>

fun capped_lead :: "nat \<Rightarrow> nat \<Rightarrow> scalar list \<Rightarrow> nat" where
  "capped_lead c m [] = 0"
| "capped_lead c m (x # xs) =
    (if m = 0 then 0 else if point x = 32 then Suc (capped_lead (Suc c) (m - 1) xs)
     else if point x = 9 then let w = 4 - c mod 4 in
       min m (w + capped_lead (c + w) (m - w) xs)
     else 0)"

rtg_fragment indent_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "indent_probe i dec col m k" ::=
    bind_top "window i m" "xs" (\<open>k (capped_lead (col mod 4) m (map dec xs))\<close>)
  rtg_end

fun put_spaces :: "'i \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> ('i,'a,scalar) phrase" where
  "put_spaces i sp 0 = Silent"
| "put_spaces i sp (Suc n) = (Store i sp ;; put_spaces i sp n)"

fun skip_indent :: "'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> ('i,'a,scalar) phrase" where
  "skip_indent i enc dec col 0 = Silent"
| "skip_indent i enc dec col (Suc n) = Predict (\<lambda>v. case v i of None \<Rightarrow> Silent
    | Some a \<Rightarrow> if point (dec a) = 32 then
       Discard i ;; skip_indent i enc dec (Suc col) n
      else if point (dec a) = 9 then
       Discard i ;; put_spaces i (enc (scalar_of 32)) (3 - col mod 4) ;;
       skip_indent i enc dec (Suc col) n
      else Silent)"

definition indent_weight :: "scalar list \<Rightarrow> nat" where
  "indent_weight xs = sum_list (map (\<lambda>c. if point c = 9 then 4 else 1) xs)"

lemma indent_weight_length: "length xs \<le> indent_weight xs"
  unfolding indent_weight_def by (induction xs) auto

lemma indent_weight_linear: "indent_weight xs \<le> 4 * length xs"
  unfolding indent_weight_def by (induction xs) (auto split: if_splits)

lemma indent_weight_cons [simp]:
  "indent_weight (x # xs) = (if point x = 9 then 4 else 1) + indent_weight xs"
  by (simp add: indent_weight_def)

lemma indent_weight_spaces [simp]:
  "indent_weight (replicate m (scalar_of 32) @ xs) = m + indent_weight xs"
  by (induction m) (simp_all add: point_scalar_of scalar_valid_def)

lemma capped_lead_cong_mod:
  assumes "c mod 4 = d mod 4"
  shows "capped_lead c m xs = capped_lead d m xs"
  using assms
proof (induction xs arbitrary: c d m)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have h1: "Suc c mod 4 = Suc d mod 4"
    using Cons.prems by (simp add: mod_Suc)
  have h2: "(c + (4 - c mod 4)) mod 4 = (d + (4 - d mod 4)) mod 4"
    using Cons.prems by (metis mod_add_left_eq)
  have A: "\<And>k. capped_lead (Suc c) k xs = capped_lead (Suc d) k xs"
    by (rule Cons.IH) (rule h1)
  have B: "\<And>k. capped_lead (c + (4 - c mod 4)) k xs =
                capped_lead (d + (4 - d mod 4)) k xs"
    by (rule Cons.IH) (rule h2)
  have B': "\<And>k. capped_lead (c + (4 - d mod 4)) k xs =
                 capped_lead (d + (4 - d mod 4)) k xs"
    using B Cons.prems by simp
  show ?case using Cons.prems by (simp only: capped_lead.simps Let_def A B')
qed

lemma capped_lead_mod:
  "capped_lead (c mod 4) m xs = capped_lead c m xs"
  by (rule capped_lead_cong_mod) simp

lemma capped_lead_take_general:
  "m \<le> k \<Longrightarrow> capped_lead c m (take k xs) = capped_lead c m xs"
  apply (induction xs arbitrary: c m k)
   apply simp
  apply (case_tac k; case_tac m)
     apply (simp_all add: Let_def)
  done

lemma capped_lead_take: "capped_lead c m (take m xs) = capped_lead c m xs"
  by (rule capped_lead_take_general) simp

lemma indent_probe_window_derives:
  assumes "length (s i) \<le> n"
      "derives n (k (capped_lead (col mod 4) m (map dec (take m (s i))))) s out t"
  shows "derives n (indent_probe i dec col m k) s out t"
  unfolding indent_probe_def
  by (rule window_derives) (rule assms)+

lemma indent_probe_derives:
  assumes room: "length (s i) \<le> n"
    and decode: "\<And>x. dec (enc x) = x"
    and input: "s i = map enc xs"
    and cont: "derives n (k (capped_lead col m xs)) s out t"
  shows "derives n (indent_probe i dec col m k) s out t"
proof (rule indent_probe_window_derives[where s=s and i=i, OF room])
  have identity: "map dec (map enc (take m xs)) = take m xs"
    by (simp add: decode o_def)
  show "derives n (k (capped_lead (col mod 4) m (map dec (take m (s i))))) s out t"
    using cont by (simp only: input take_map identity capped_lead_take capped_lead_mod)
qed

lemma skip_indent_space_step:
  assumes head: "s i = a # xs" and space: "point (dec a) = 32"
    and rest: "derives n (skip_indent i enc dec (Suc col) m) (s(i := xs)) out t"
  shows "derives n (skip_indent i enc dec col (Suc m)) s out t"
proof -
  have pop: "derives n (Discard i) s [] (s(i := xs))"
    by (rule scalar_toss[where a=a]) (rule head)
  show ?thesis
    apply (simp only: skip_indent.simps)
    apply (rule derives.inspect)
    using derives_seq0[OF pop rest] head space
    by (simp only: peek_def option.simps list.case HOL.refl if_True)
qed

lemma skip_indent_other_step:
  assumes head: "s i = a # xs" and other: "point (dec a) \<noteq> 32" "point (dec a) \<noteq> 9"
  shows "derives n (skip_indent i enc dec col (Suc m)) s [] s"
  apply (simp only: skip_indent.simps)
  apply (rule derives.inspect)
  using head other by (simp only: peek_def option.simps list.case if_False derives.skip)

lemma replicate_cons_commute: "replicate m a @ a # xs = a # replicate m a @ xs"
  by (induction m) simp_all

lemma put_spaces_derives:
  assumes "length (s i) + m \<le> n"
  shows "derives n (put_spaces i a m) s [] (s(i := replicate m a @ s i))"
  using assms
proof (induction m arbitrary: s)
  case 0 then show ?case by (simp add: derives.skip)
next
  case (Suc m)
  have cap: "length (s i) < n" using Suc.prems by simp
  have push: "derives n (Store i a) s [] (s(i := a # s i))" by (rule derives.put) (rule cap)
  have cap2: "length ((s(i := a # s i)) i) + m \<le> n"
    using Suc.prems by simp
  note tail0 = Suc.IH[of "s(i := a # s i)", OF cap2]
  have tail: "derives n (put_spaces i a m) (s(i := a # s i)) []
      (s(i := replicate (Suc m) a @ s i))"
    using tail0 by (simp only: fun_upd_same fun_upd_upd replicate_cons_commute replicate.simps append_Cons)
  show ?case by (simp only: put_spaces.simps derives_seq0[OF push tail])
qed

lemma skip_indent_tab_step:
  assumes head: "s i = a # xs" and tab: "point (dec a) = 9"
    and room: "length xs + (3 - col mod 4) \<le> n"
    and rest: "derives n (skip_indent i enc dec (Suc col) m)
      (s(i := replicate (3 - col mod 4) (enc (scalar_of 32)) @ xs)) out t"
  shows "derives n (skip_indent i enc dec col (Suc m)) s out t"
proof -
  have pop: "derives n (Discard i) s [] (s(i := xs))"
    by (rule scalar_toss[where a=a]) (rule head)
  have push: "derives n (put_spaces i (enc (scalar_of 32)) (3 - col mod 4))
      (s(i := xs)) [] (s(i := replicate (3 - col mod 4) (enc (scalar_of 32)) @ xs))"
    using put_spaces_derives[where s="s(i := xs)" and i=i and m="3 - col mod 4" and n=n and a="enc (scalar_of 32)"] room
    by (simp only: fun_upd_same fun_upd_upd)
  show ?thesis
    apply (simp only: skip_indent.simps)
    apply (rule derives.inspect)
    using derives_seq0[OF pop derives_seq0[OF push rest]] head tab
    by (simp only: peek_def option.simps list.case if_False if_True; simp)
qed

end
