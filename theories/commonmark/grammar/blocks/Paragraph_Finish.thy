theory Paragraph_Finish
  imports RTG.RTG_Syntax Block_Bank
begin

fun bk_def_lane :: "def_lane \<Rightarrow> bk_lane" where
  "bk_def_lane (Inl TlSrc) = BkText"
| "bk_def_lane (Inl TlDest) = BkA"
| "bk_def_lane (Inl TlTitle) = BkB"
| "bk_def_lane (Inl TlKey) = BkC"
| "bk_def_lane (Inl TlFlag) = BkD"
| "bk_def_lane (Inl TlLead) = BkE"
| "bk_def_lane (Inl TlMid) = BkF"
| "bk_def_lane (Inl TlGap) = BkG"
| "bk_def_lane (Inl TlSpare) = BkH"
| "bk_def_lane (Inl TlWork) = BkI"
| "bk_def_lane (Inr ()) = BkDefs"

fun bk_def_enc :: "def_sym \<Rightarrow> bk_cell" where
  "bk_def_enc (Inl x) = BkChar x" | "bk_def_enc (Inr x) = BkRef x"
fun bk_def_dec :: "bk_cell \<Rightarrow> def_sym" where
  "bk_def_dec (BkChar x) = Inl x" | "bk_def_dec (BkRef x) = Inr x"
| "bk_def_dec _ = Inl (scalar_of 0)"

lemma bk_def_lane_inj: "inj bk_def_lane"
proof (rule injI)
  fix x y assume eq: "bk_def_lane x = bk_def_lane y"
  show "x = y"
  proof (cases x)
    case (Inl a)
    show ?thesis
    proof (cases y)
      case (Inl b)
      with eq \<open>x = Inl a\<close> show ?thesis by (cases a; cases b; simp_all)
    next
      case (Inr b)
      with eq \<open>x = Inl a\<close> show ?thesis by (cases a; cases b; simp_all)
    qed
  next
    case (Inr a)
    show ?thesis
    proof (cases y)
      case (Inl b)
      with eq \<open>x = Inr a\<close> show ?thesis by (cases a; cases b; simp_all)
    next
      case (Inr b)
      with eq \<open>x = Inr a\<close> show ?thesis by (cases a; cases b; simp_all)
    qed
  qed
qed
lemma bk_def_inverse [simp]: "bk_def_dec (bk_def_enc x) = x"
  by (cases x; simp)

fun bk_para_start :: "scalar option \<Rightarrow> beam" where
  "bk_para_start None = BParaStart" | "bk_para_start (Some h) = BHeadStart h"
fun bk_para_end :: "scalar option \<Rightarrow> beam" where
  "bk_para_end None = BParaEnd" | "bk_para_end (Some h) = BHeadEnd h"

fun bk_list_frame :: "bk_cell option \<Rightarrow> bool" where
  "bk_list_frame (Some (BkFr (FSList k c st ol nw g))) = True"
| "bk_list_frame _ = False"

rtg_fragment bk_para_finish :: "scalar option \<Rightarrow> bk_phrase" where
  "bk_para_finish h" ::=
    \<open>finish_para BkBody BkText (\<lambda>x. horizontal (bk_char x))\<close>
    \<open>relocate bk_def_lane bk_def_enc bk_def_dec definitions\<close>
    pop "BkKind"
    inspect "v" (
      when_top "v BkText = None" (empty)
      otherwise_top (
        when_top "bk_list_frame (v BkFrames)" (\<open>clear_stack BkText\<close>)
        otherwise_top (
          push "BkTree" "BkBeam (bk_para_start h)"
          \<open>route BkText BkTree (\<lambda>x. [BkBeam (BSource (bk_char x))])\<close>
          push "BkTree" "BkBeam (bk_para_end h)"
          \<open>bk.add_top BkFrames\<close>)))
  rtg_end

end