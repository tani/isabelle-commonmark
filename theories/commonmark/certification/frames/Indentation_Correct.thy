theory Indentation_Correct
  imports CommonMark_Grammar.Indentation CommonMark_Attributes.Block_Attributes
begin

lemma min_add_cap:
  "min (m::nat) (w + min (m - w) z) = min m (w + z)"
  apply (simp only: min_def)
  apply (split if_splits)+
  apply auto
  done

lemma capped_lead_agreement:
  "capped_lead c m xs = min m (bc_lead c xs)"
  apply (induction xs arbitrary: c m)
   apply (simp_all only: capped_lead.simps bc_lead.simps Let_def min_add_cap)
  apply (auto simp: min_def split: if_splits)
  done

lemma indent_probe_bc_lead_derives:
  assumes "length (s i) \<le> n" "\<And>x. dec (enc x) = x" "s i = map enc xs"
    "derives n (k (min m (bc_lead col xs))) s out t"
  shows "derives n (indent_probe i dec col m k) s out t"
  by (rule indent_probe_derives[where xs=xs])
     (use assms in \<open>simp_all only: capped_lead_agreement\<close>)

lemma skip_indent_bc_derives:
  assumes dec: "\<And>x. dec (enc x) = x"
    and input: "s i = map enc xs"
    and budget: "indent_weight xs \<le> n"
  shows "derives n (skip_indent i enc dec col amount) s []
    (s(i := map enc (snd (bc_skip amount (col, xs)))))"
  using input budget
proof (induction amount arbitrary: s xs col)
  case 0
  have eq: "s(i := map enc xs) = s" using 0 by (metis fun_upd_triv)
  show ?case by (simp only: skip_indent.simps bc_skip.simps snd_conv eq derives.skip)
next
  case (Suc amount)
  show ?case
  proof (cases xs)
    case Nil
    have si: "s i = []" using Suc.prems(1) Nil by simp
    have eq: "s(i := []) = s" using si by (metis fun_upd_triv)
    show ?thesis
      unfolding Nil
      apply (simp only: bc_skip.simps prod.case list.case snd_conv list.map eq skip_indent.simps)
      apply (rule derives.inspect)
      using si by (simp only: peek_def list.case option.case derives.skip)
  next
    case (Cons x ys)
    have head: "s i = enc x # map enc ys" using Suc.prems(1) Cons by simp
    show ?thesis
    proof (cases "point x = 32")
      case True
      have w: "indent_weight ys \<le> n" using Suc.prems(2) Cons by simp
      have r: "derives n (skip_indent i enc dec (Suc col) amount) (s(i := map enc ys)) []
        (s(i := map enc (snd (bc_skip amount (Suc col, ys)))))"
        using Suc.IH[of "s(i := map enc ys)" ys "Suc col"] w
        by (simp only: fun_upd_same fun_upd_upd)
      note rr = skip_indent_space_step[where s=s and i=i and a="enc x" and xs="map enc ys" and dec=dec and enc=enc and col=col and m=amount, OF head _ r]
      show ?thesis using rr True Cons dec by (simp only: bc_skip.simps prod.case list.case snd_conv HOL.refl if_True)
    next
      case False
      show ?thesis
      proof (cases "point x = 9")
        case False9: False
        have eq: "s(i := map enc xs) = s" using Suc.prems(1) by (metis fun_upd_triv)
        have r: "derives n (skip_indent i enc dec col (Suc amount)) s [] s"
          by (rule skip_indent_other_step[where a="enc x" and xs="map enc ys"]) (use head False False9 dec in simp_all)
        show ?thesis using r False False9 Cons eq by (simp only: bc_skip.simps prod.case list.case snd_conv if_False)
      next
        case True9: True
        let ?w = "3 - col mod 4"
        let ?ys = "replicate ?w (scalar_of 32) @ ys"
        have w: "indent_weight ?ys \<le> n" using Suc.prems(2) Cons True9 by simp
        have room: "length (map enc ys) + ?w \<le> n"
          using Suc.prems(2) Cons True9 indent_weight_length[of ys] by simp
        have r: "derives n (skip_indent i enc dec (Suc col) amount) (s(i := map enc ?ys)) []
          (s(i := map enc (snd (bc_skip amount (Suc col, ?ys)))))"
          using Suc.IH[of "s(i := map enc ?ys)" ?ys "Suc col"] w
          by (simp only: fun_upd_same fun_upd_upd)
        have rr: "derives n (skip_indent i enc dec col (Suc amount)) s []
          (s(i := map enc (snd (bc_skip amount (Suc col, ?ys)))))"
          apply (rule skip_indent_tab_step[where a="enc x" and xs="map enc ys"])
             apply (rule head)
            apply (simp only: dec True9)
           apply (rule room)
          using r by (simp only: map_append map_replicate)
        show ?thesis using rr False True9 Cons by (simp only: bc_skip.simps prod.case list.case snd_conv HOL.refl if_False if_True bc_sp_def)
      qed
    qed
  qed
qed

lemma bc_skip_mod_cong:
  assumes "c mod 4 = d mod 4"
  shows "snd (bc_skip amount (c, xs)) = snd (bc_skip amount (d, xs))"
  using assms
proof (induction amount arbitrary: c d xs)
  case 0 then show ?case by simp
next
  case (Suc amount)
  have hnext: "Suc c mod 4 = Suc d mod 4" using Suc.prems by (simp add: mod_Suc)
  show ?case
  proof (cases xs)
    case Nil then show ?thesis by simp
  next
    case (Cons x ys)
    have A: "snd (bc_skip amount (Suc c, ys)) = snd (bc_skip amount (Suc d, ys))"
      by (rule Suc.IH) (rule hnext)
    have B: "snd (bc_skip amount (Suc c, replicate (3 - d mod 4) bc_sp @ ys)) =
             snd (bc_skip amount (Suc d, replicate (3 - d mod 4) bc_sp @ ys))"
      by (rule Suc.IH) (rule hnext)
    show ?thesis using Cons Suc.prems
      by (auto simp only: bc_skip.simps prod.case list.case snd_conv A B split: if_splits)
  qed
qed

lemma skip_indent_bc_mod_derives:
  assumes "\<And>x. dec (enc x) = x" "s i = map enc xs" "indent_weight xs \<le> n"
  shows "derives n (skip_indent i enc dec (col mod 4) amount) s []
    (s(i := map enc (snd (bc_skip amount (col, xs)))))"
proof -
  have eq: "snd (bc_skip amount (col mod 4, xs)) = snd (bc_skip amount (col, xs))"
    by (rule bc_skip_mod_cong) simp
  show ?thesis using skip_indent_bc_derives[where dec=dec and enc=enc and s=s and i=i
      and xs=xs and n=n and col="col mod 4" and amount=amount] assms
    by (simp only: eq)
qed

lemma skip_indent_bc_derives_linear:
  assumes "\<And>x. dec (enc x) = x" "s i = map enc xs" "4 * length xs \<le> n"
  shows "derives n (skip_indent i enc dec col amount) s []
    (s(i := map enc (snd (bc_skip amount (col, xs)))))"
  apply (rule skip_indent_bc_derives)
    apply (rule assms(1))
   apply (rule assms(2))
  using assms(3) indent_weight_linear[of xs] by simp

end
