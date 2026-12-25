theory Definition_Cut_Label
  imports RTG.RTG_Syntax Definition_Cut_Bank Link_Label Whitespace
begin

fun cut_move :: "nat \<Rightarrow> cut_phrase" where
  "cut_move 0 = Silent"
| "cut_move (Suc k) = move1 CutSrc CutSaved ;; cut_move k"

rtg_fragment cut_head :: cut_phrase where
  "cut_head" ::=
    bind_top "window CutSrc 1002" "w" (
      case_top "label_decision (take 1001 w)"
        on "None" (empty)
        on "Some (key,k)" (
          when_top "k < length w \<and> point (w ! k) = (ASCII '':'')" (
            \<open>cut_move (Suc k)\<close>
            \<open>shift_gap CutSrc CutSaved id\<close>
            push "CutFlag" "scalar_of 1")
          otherwise_top (empty)))
  rtg_end

lemma cut_move_derives:
  assumes "length p + length r + length ys \<le> n"
  shows "derives n (cut_move (length p)) (cut_at (p @ r) ys False) []
    (cut_at r (rev p @ ys) False)"
  using assms
proof (induction p arbitrary: ys)
  case Nil then show ?case by (simp add: derives.skip)
next
  case (Cons a p)
  have room: "length ys < n" using Cons.prems by simp
  have mv: "derives n (move1 CutSrc CutSaved) (cut_at (a # p @ r) ys False) []
      (cut_at (p @ r) (a # ys) False)"
    using move1_derives[where src=CutSrc and dst=CutSaved and s="cut_at (a # p @ r) ys False" and x=a and xs="p @ r" and n=n] room
    by (simp add: cut_at_def fun_upd_twist)
  have rest: "derives n (cut_move (length p)) (cut_at (p @ r) (a # ys) False) []
      (cut_at r (rev p @ a # ys) False)"
    by (rule Cons.IH) (use Cons.prems in simp)
  show ?case using derives_seq0[OF mv rest] by simp
qed

end
