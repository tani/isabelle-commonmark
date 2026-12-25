theory Chain_Columns
  imports Leaf_Classification_Correct
begin

section \<open>Columns after container starts, and column-free phrases\<close>

lemma bc_lead_replicate_sp:
  "bc_lead c (replicate k bc_sp @ xs) = k + bc_lead (c + k) xs"
  by (induction k arbitrary: c) (simp_all add: bc_sp_def point_scalar_of scalar_valid_def)

lemma bc_lead_horizontal: "horizontal x \<Longrightarrow> 1 \<le> bc_lead c (x # xs)"
  by (auto simp: horizontal_def)

lemma bc_skip_nil: "snd (bc_skip n (c, [])) = []"
  by (cases n) simp_all

lemma bc_skip_col:
  "n \<le> bc_lead c r \<Longrightarrow> fst (bc_skip n (c, r)) = c + n"
proof (induction n arbitrary: c r)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases r)
    case Nil then show ?thesis using Suc.prems by simp
  next
    case (Cons x xs)
    show ?thesis
    proof (cases "point x = 32")
      case True
      then have "n \<le> bc_lead (Suc c) xs" using Suc.prems Cons by simp
      then show ?thesis using True Cons Suc.IH by simp
    next
      case f: False
      show ?thesis
      proof (cases "point x = 9")
        case True
        have m: "c mod 4 < 4" by simp
        have e: "Suc c + (3 - c mod 4) = c + (4 - c mod 4)" using m by simp
        have h1: "bc_lead c r = (4 - c mod 4) + bc_lead (c + (4 - c mod 4)) xs"
          using Cons True by simp
        have h2: "bc_lead (Suc c) (replicate (3 - c mod 4) bc_sp @ xs) =
            (3 - c mod 4) + bc_lead (c + (4 - c mod 4)) xs"
          using e by (simp add: bc_lead_replicate_sp)
        have "n \<le> bc_lead (Suc c) (replicate (3 - c mod 4) bc_sp @ xs)"
          using Suc.prems h1 h2 m by arith
        then show ?thesis using Cons True f Suc.IH by simp
      next
        case False then show ?thesis using Suc.prems Cons f by simp
      qed
    qed
  qed
qed

lemma quote_col:
  assumes "quote_info col xs = Some (a,sp)" "bc_quote (col,xs) = Some (c,ys)"
  shows "c = col + a + 1 + (if sp then 1 else 0)"
proof -
  obtain d r where r: "dropWhile horizontal xs = d # r" "point d = 62" "bc_ind (col,xs) \<le> 3"
    and l: "bc_quote (col,xs) = Some (if r \<noteq> [] \<and> horizontal (hd r)
        then bc_skip 1 (col + bc_ind (col,xs) + 1, r) else (col + bc_ind (col,xs) + 1, r))"
    using assms(2) unfolding bc_quote_def bc_rest_def
    by (auto split: if_splits list.splits simp: Let_def)
  have q: "quote_info col xs = Some (bc_ind (col,xs), r \<noteq> [] \<and> horizontal (hd r))"
    using quote_info_bc[of col xs] assms(2) r(1) by simp
  then have a: "a = bc_ind (col,xs)" and sp: "sp = (r \<noteq> [] \<and> horizontal (hd r))"
    using assms(1) by simp_all
  show ?thesis
  proof (cases sp)
    case True
    then obtain x rr where rx: "r = x # rr" "horizontal x" using sp by (cases r) auto
    have "fst (bc_skip 1 (col + a + 1, r)) = col + a + 1 + 1"
      using bc_skip_col[of 1 "col + a + 1" r] bc_lead_horizontal[of x "col + a + 1" rr] rx by simp
    then show ?thesis using assms(2) l True sp a by auto
  next
    case False then show ?thesis using assms(2) l sp a by auto
  qed
qed

lemma item_col:
  assumes "item_decision col ip xs = Some (ord,m,v,w,a,b)"
    "bc_item ip (col,xs) = Some (key,st,need,c,ys)" "ys \<noteq> []"
  shows "c = col + (a + (w + b))"
proof -
  let ?r = "drop w (dropWhile horizontal xs)"
  have ag: "bc_item ip (col,xs) = Some (inflate_item col xs (ord,m,v,w,a,b))"
    using item_agrees[of col xs ip] assms(1) by simp
  then have cy: "(c,ys) = bc_skip b (col + a + w, ?r)" using assms(2) by simp
  have ab: "a = bc_lead col xs" and b: "b = (if bc_blank ?r \<or> 5 \<le> bc_lead (col + a + w) ?r then 1 else bc_lead (col + a + w) ?r)"
    using assms(1) unfolding item_decision_def marker_decision_def pad_view_def
    by (auto split: option.splits prod.splits if_splits)
  have "b \<le> bc_lead (col + a + w) ?r"
  proof (cases "bc_blank ?r \<or> 5 \<le> bc_lead (col + a + w) ?r")
    case True
    show ?thesis
    proof (cases ?r)
      case Nil then show ?thesis using cy assms(3) bc_skip_nil by (metis snd_conv)
    next
      case (Cons x zs)
      show ?thesis
      proof (cases "bc_blank ?r")
        case bl: True
        then have "horizontal x" using Cons by (simp add: bc_blank_def)
        then show ?thesis using b True Cons bc_lead_horizontal by auto
      next
        case False then show ?thesis using True b by simp
      qed
    qed
  next
    case False then show ?thesis using b by simp
  qed
  from bc_skip_col[OF this] cy show ?thesis by (metis fst_conv add.assoc)
qed

lemma indent_probe_cong: "col mod 4 = d mod 4 \<Longrightarrow> indent_probe i dec col = indent_probe i dec d"
  by (rule ext)+ (simp add: indent_probe_def)

lemma mod4_plus: "(col::nat) mod 4 = d mod 4 \<Longrightarrow> (col + x) mod 4 = (d + x) mod 4"
  using mod_add_left_eq[of col 4 x] mod_add_left_eq[of d 4 x] by (simp only: )

lemma mod4_add: "((col::nat) mod 4 + x + y) mod 4 = (col + x + y) mod 4"
  by (rule mod4_plus[OF mod4_plus]) simp

lemma quote_info_mod: "quote_info (col mod 4) = quote_info col"
  by (rule ext) (simp only: quote_info_def mod_mod_trivial)

lemma quote_probe_mod: "quote_probe i dec (col mod 4) = quote_probe i dec col"
  by (intro ext) (simp only: quote_probe_def quote_info_mod)

lemma indent_probe_mod [simp]: "indent_probe i dec (col mod 4) = indent_probe i dec col"
  by (rule indent_probe_cong) simp

lemma item_padding_cong: "col mod 4 = d mod 4 \<Longrightarrow> item_padding i j dec col = item_padding i j dec d"
proof -
  assume m: "col mod 4 = d mod 4"
  have h: "indent_probe i dec (col + l + w) = indent_probe i dec (d + l + w)" for l w
    by (rule indent_probe_cong) (rule mod4_plus[OF mod4_plus[OF m]])
  show ?thesis
    apply (intro ext)
    apply (unfold item_padding_def)
    apply (subst h)
    apply simp
    done
qed

lemma item_padding_mod: "item_padding i j dec (col mod 4) = item_padding i j dec col"
  by (rule item_padding_cong) simp

lemma item_marker_mod: "item_marker i j dec (col mod 4) = item_marker i j dec col"
  apply (intro ext)
  apply (unfold item_marker_def)
  apply (subst item_padding_mod)
  apply simp
  done

lemma item_probe_mod: "item_probe i j b dec (col mod 4) ip = item_probe i j b dec col ip"
  apply (intro ext)
  apply (unfold item_probe_def)
  apply (subst item_marker_mod)
  apply simp
  done

lemma enter_quote_mod: "enter_quote i enc dec (col mod 4) a = enter_quote i enc dec col a"
  by (simp only: enter_quote_def mod4_add)

lemma enter_item_mod: "enter_item i enc dec (col mod 4) h = enter_item i enc dec col h"
  by (cases h) (simp only: enter_item_def prod.case mod4_add)

lemma leaf_probe_mod: "leaf_probe i j u b put get dec (col mod 4) ip = leaf_probe i j u b put get dec col ip"
  by (intro ext) (simp add: leaf_probe_def)

end
