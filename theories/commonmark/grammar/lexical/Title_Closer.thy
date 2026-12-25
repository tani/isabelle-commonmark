theory Title_Closer
  imports Delimited_Text Whitespace Track_Relocation Two_Sided_Trimming RTG.RTG_Syntax
begin

section \<open>Transactional title and terminator scan\<close>

datatype cl_lane = ClSrc | ClTitle | ClGap | ClSpare | ClFlag | ClWork

instance cl_lane :: finite
proof
  have e: "UNIV = {ClSrc,ClTitle,ClGap,ClSpare,ClFlag,ClWork}" by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: cl_lane set)" by (subst e) simp
qed

type_synonym cl_phrase = "(cl_lane,scalar,scalar) phrase"
type_synonym cl_bank = "(cl_lane,scalar) store"

definition cl_at :: "source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> cl_bank" where
  "cl_at xs t g a f w = (\<lambda>i. case i of ClSrc \<Rightarrow> xs | ClTitle \<Rightarrow> t | ClGap \<Rightarrow> g | ClSpare \<Rightarrow> a |
      ClFlag \<Rightarrow> f | ClWork \<Rightarrow> w)"

abbreviation cl_store where "cl_store xs t f \<equiv> cl_at xs t [] [] f []"
abbreviation cl_init where "cl_init xs \<equiv> cl_store xs [] []"

fun cl_title_lane :: "qd_lane \<Rightarrow> cl_lane" where
  "cl_title_lane QdSrc = ClSrc" | "cl_title_lane QdBody = ClTitle"
| "cl_title_lane QdFlag = ClFlag" | "cl_title_lane QdSpare = ClSpare"

abbreviation cl_title_code where "cl_title_code \<equiv> relocate cl_title_lane id id"

rtg_fragment cl_paren :: "cl_phrase" where
  "cl_paren" ::=
    \<open>shift_gap ClSrc ClSpare id\<close>
    if_top "\<lambda>v. map_option point (v ClSrc) = Some 41" (
      pop "ClSrc" \<open>clear_stack ClSpare\<close> push "ClWork" "scalar_of 1"
    ) else_top (
      \<open>drain ClSpare ClSrc\<close>)
rtg_end

rtg_fragment cl_end :: "bool \<Rightarrow> cl_phrase" where
  "cl_end dm" ::=
    when_top "dm" (
      \<open>eol_probe ClSrc ClSpare id (\<lambda>ok.
         if ok then eol_move ClSrc ClSpare id ;; clear_stack ClSpare ;; Store ClWork (scalar_of 1)
         else Silent)\<close>
    ) otherwise_top (
      cl_paren)
rtg_end

rtg_fragment cl_plain :: "bool \<Rightarrow> cl_phrase" where
  "cl_plain dm" ::=
    \<open>cl_end dm\<close> \<open>drain ClWork ClFlag\<close>
rtg_end

rtg_fragment cl_retry :: "bool \<Rightarrow> cl_phrase" where
  "cl_retry dm" ::=
    \<open>drain ClGap ClSrc\<close> \<open>cl_plain dm\<close>
rtg_end

rtg_fragment cl_accept :: "bool \<Rightarrow> scalar \<Rightarrow> cl_phrase" where
  "cl_accept dm u" ::=
    \<open>cl_end dm\<close>
    if_top "\<lambda>v. v ClWork = None" (
      pop "ClFlag" \<open>cl_title_code (qd_clean_undo u)\<close> \<open>cl_retry dm\<close>
    ) else_top (
      pop "ClWork" \<open>clear_stack ClGap\<close>)
rtg_end

rtg_fragment cl_try :: "bool \<Rightarrow> scalar \<Rightarrow> cl_phrase" where
  "cl_try dm u" ::=
    \<open>cl_title_code qd_title_phrase\<close>
    if_top "\<lambda>v. v ClFlag = None" (\<open>cl_retry dm\<close>) else_top (\<open>cl_accept dm u\<close>)
rtg_end

rtg_fragment cl_after_gap :: "bool \<Rightarrow> cl_phrase" where
  "cl_after_gap dm" ::=
    inspect "v" (
      case_top "v ClSrc"
        on "None" (\<open>cl_retry dm\<close>)
        on "Some u" (\<open>cl_try dm u\<close>))
rtg_end

rtg_fragment closer :: "bool \<Rightarrow> cl_phrase" where
  "closer dm" ::=
    if_top "\<lambda>v. case v ClSrc of None \<Rightarrow> False | Some c \<Rightarrow> horizontal c \<or> point c = 10" (
      \<open>shift_gap ClSrc ClGap id\<close> \<open>cl_after_gap dm\<close>
    ) else_top (
      \<open>cl_plain dm\<close>)
rtg_end

end
