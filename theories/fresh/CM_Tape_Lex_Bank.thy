theory CM_Tape_Lex_Bank
  imports CM_Tape_Pieces CM_Tape_Bank CM_Tape_HTML_Token CM_Tape_Lex_Space
begin

section \<open>A reusable token scanner bank\<close>

datatype lx_lane = LSrc | LPrev | LOut | LA | LB | LC | LD | LE | LF | LG

instance lx_lane :: finite
proof
  have "UNIV = set [LSrc,LPrev,LOut,LA,LB,LC,LD,LE,LF,LG]" by (rule UNIV_eq_I; case_tac x; simp)
  then show "finite (UNIV :: lx_lane set)" by (metis finite_set)
qed

instance space_result :: finite
proof
  have "UNIV = set [Space_End,Space_Hard,Space_Soft,Space_Literal]" by (rule UNIV_eq_I; case_tac x; simp)
  then show "finite (UNIV :: space_result set)" by (metis finite_set)
qed

datatype lx_letter = LChar scalar | LPiece piece_cell | LRes residue | LDesc desc | LTag tag_state
  | LSpec special_state | LSpace space_result

instance lx_letter :: finite
proof
  have u: "UNIV = range LChar \<union> range LPiece \<union> range LRes \<union> range LDesc \<union> range LTag \<union> range LSpec \<union> range LSpace"
    by (rule UNIV_eq_I; case_tac x; simp add: image_iff)
  show "finite (UNIV :: lx_letter set)" by (subst u) simp
qed

fun lchar :: "lx_letter \<Rightarrow> scalar" where "lchar (LChar c) = c" | "lchar _ = scalar_of 0"
fun lpiece :: "lx_letter \<Rightarrow> piece_cell" where "lpiece (LPiece c) = c" | "lpiece _ = Bottom"
fun lres :: "lx_letter \<Rightarrow> residue" where "lres (LRes c) = c" | "lres _ = R0"
fun ldesc :: "lx_letter \<Rightarrow> desc" where "ldesc (LDesc c) = c" | "ldesc _ = Desc (scalar_of 0) R0 False False"
fun ltag :: "lx_letter \<Rightarrow> tag_state" where "ltag (LTag c) = c" | "ltag _ = SlashState"
fun lspec :: "lx_letter \<Rightarrow> special_state" where "lspec (LSpec c) = c" | "lspec _ = SDead"
fun lspace :: "lx_letter \<Rightarrow> space_result" where "lspace (LSpace c) = c" | "lspace _ = Space_End"

type_synonym lx_script = "(lx_lane,lx_letter) script"
type_synonym lx_store = "(lx_lane,lx_letter) store"

fun lx_prev :: "scalar option \<Rightarrow> lx_letter list" where "lx_prev None = []" | "lx_prev (Some c) = [LChar c]"

definition lx_at :: "source \<Rightarrow> scalar option \<Rightarrow> piece_cell list \<Rightarrow> lx_store" where
  "lx_at xs q w = (\<lambda>_. [])(LSrc := map LChar xs, LPrev := lx_prev q, LOut := rev (map LPiece w))"

lemma lx_rows [simp]:
  "lx_at xs q w LSrc = map LChar xs" "lx_at xs q w LPrev = lx_prev q" "lx_at xs q w LOut = rev (map LPiece w)"
  "lx_at xs q w LA = []" "lx_at xs q w LB = []" "lx_at xs q w LC = []" "lx_at xs q w LD = []"
  "lx_at xs q w LE = []" "lx_at xs q w LF = []" "lx_at xs q w LG = []"
  by (simp_all add: lx_at_def)

lemma lx_clear: "runs n (clear_stack LPrev) (lx_at xs q w) [] (lx_at xs None w)"
  using clear_stack_runs[where i=LPrev and s="lx_at xs q w" and n=n] by (simp add: lx_at_def fun_upd_twist)

end
