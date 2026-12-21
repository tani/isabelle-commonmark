theory CM_Tape_Cut_Head
  imports CM_Tape_Cut_Bank CM_Tape_Label CM_Tape_Whitespace
begin

fun cut_move :: "nat \<Rightarrow> cut_script" where
  "cut_move 0 = Skip"
| "cut_move (Suc k) = move1 CutSrc CutSaved ;; cut_move k"

definition cut_head :: cut_script where
  "cut_head = window CutSrc 1002 (\<lambda>w. case label_decision (take 1001 w) of None \<Rightarrow> Skip
    | Some (key,k) \<Rightarrow> if k < length w \<and> point (w ! k) = 58
       then cut_move (Suc k) ;; shift_gap CutSrc CutSaved id ;; Put CutFlag (scalar_of 1)
       else Skip)"

lemma cut_move_runs:
  assumes "length p + length r + length ys \<le> n"
  shows "runs n (cut_move (length p)) (cut_at (p @ r) ys False) []
    (cut_at r (rev p @ ys) False)"
  using assms
proof (induction p arbitrary: ys)
  case Nil then show ?case by (simp add: runs.skip)
next
  case (Cons a p)
  have room: "length ys < n" using Cons.prems by simp
  have mv: "runs n (move1 CutSrc CutSaved) (cut_at (a # p @ r) ys False) []
      (cut_at (p @ r) (a # ys) False)"
    using move1_runs[where src=CutSrc and dst=CutSaved and s="cut_at (a # p @ r) ys False" and x=a and xs="p @ r" and n=n] room
    by (simp add: cut_at_def fun_upd_twist)
  have rest: "runs n (cut_move (length p)) (cut_at (p @ r) (a # ys) False) []
      (cut_at r (rev p @ a # ys) False)"
    by (rule Cons.IH) (use Cons.prems in simp)
  show ?case using runs_seq0[OF mv rest] by simp
qed

end
