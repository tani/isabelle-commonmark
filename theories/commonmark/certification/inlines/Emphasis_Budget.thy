theory Emphasis_Budget
  imports CommonMark_Lexical.Inline_Weight
begin

fun ew :: "references \<Rightarrow> ec_entry \<Rightarrow> nat" where
  "ew rs (EcDone x) = iw rs x"
| "ew rs (EcOpen d lo n cc) = n"

definition ew_list :: "references \<Rightarrow> ec_entry list \<Rightarrow> nat" where
  "ew_list rs es = sum_list (map (ew rs) es)"

lemma ew_list_simps [simp]:
  "ew_list rs [] = 0" "ew_list rs (e # es) = ew rs e + ew_list rs es"
  by (simp_all add: ew_list_def)

lemma ec_inline_weight [simp]: "iw rs (ec_inline e) = ew rs e"
  by (cases e) (simp_all add: ec_inline_def)

lemma ec_collect_weight [simp]:
  "iw_list rs (ec_collect es acc) = ew_list rs es + iw_list rs acc"
  by (induction es arbitrary: acc) (simp_all add: add.assoc add.commute add.left_commute)

lemma ec_seek_weight:
  assumes "ec_seek d orig co es acc = Some (EcHit inner lo n cc below)"
  shows "ew_list rs es + iw_list rs acc = iw_list rs inner + n + ew_list rs below \<and> n > 0"
  using assms
proof (induction es arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons a es)
  show ?case
    using Cons.prems
    by (cases a) (auto dest: Cons.IH simp: ec_fits_def add.assoc add.commute add.left_commute split: if_splits)
qed


fun cw :: "ec_cursor \<Rightarrow> nat" where
  "cw EcIdle = 0"
| "cw (EcPending d orig m co) = m"

lemma ec_loop_weight:
  "iw_list rs (ec_loop stk cur ps) \<le> ew_list rs stk + cw cur + pw_list rs ps"
proof (induction stk cur ps rule: ec_loop.induct)
  case (1 stk)
  then show ?case by simp
next
  case (2 stk a ps)
  then show ?case by (simp only: ec_loop.simps(2) ew_list_simps ew.simps cw.simps pw_list_simps pw.simps; simp add: add.commute add.left_commute add.assoc)
next
  case (3 stk d n co cc ps)
  then show ?case by (simp only: ec_loop.simps(3); auto simp: add.commute add.left_commute add.assoc)
next
  case (4 stk d orig m co ps)
  show ?case
  proof (cases "ec_seek d orig co stk []")
    case None
    with 4 show ?thesis
      by (simp only: ec_loop.simps(4) option.case; simp del: ec_loop.simps split: if_splits)
  next
    case (Some hit)
    obtain inner lo n cc below where H: "hit = EcHit inner lo n cc below"
      by (cases hit) auto
    have W: "ew_list rs stk = iw_list rs inner + n + ew_list rs below" "n > 0"
      using ec_seek_weight[of d orig co stk "[]" inner lo n cc below rs] Some H by simp_all
    show ?thesis
      using 4 Some H W
      by (simp only: ec_loop.simps(4) option.case ec_hit.case; auto simp del: ec_loop.simps split: if_splits; linarith)
  qed
qed

lemma resolve_runs_bound:
  "iw_list rs (resolve_runs ps) \<le> pw_list rs ps"
  using ec_loop_weight[of rs "[]" EcIdle ps]
  by (simp add: resolve_runs_def)

end
