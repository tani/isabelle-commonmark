theory Closer
  imports Quoted Whitespace Bank Trim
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

definition cl_paren :: cl_phrase where
  "cl_paren = (shift_gap ClSrc ClSpare id ;; Predict (\<lambda>v.
      if map_option point (v ClSrc) = Some 41 then
         Discard ClSrc ;; clear_stack ClSpare ;; Store ClWork (scalar_of 1)
      else drain ClSpare ClSrc))"

definition cl_end :: "bool \<Rightarrow> cl_phrase" where
  "cl_end dm = (if dm then eol_probe ClSrc ClSpare id (\<lambda>ok.
     if ok then eol_move ClSrc ClSpare id ;; clear_stack ClSpare ;; Store ClWork (scalar_of 1)
     else Silent) else cl_paren)"

definition cl_plain :: "bool \<Rightarrow> cl_phrase" where
  "cl_plain dm = (cl_end dm ;; drain ClWork ClFlag)"

definition cl_retry :: "bool \<Rightarrow> cl_phrase" where
  "cl_retry dm = (drain ClGap ClSrc ;; cl_plain dm)"

definition cl_accept :: "bool \<Rightarrow> scalar \<Rightarrow> cl_phrase" where
  "cl_accept dm u = (cl_end dm ;; Predict (\<lambda>v. if v ClWork = None then
      Discard ClFlag ;; cl_title_code (qd_clean_undo u) ;; cl_retry dm
    else Discard ClWork ;; clear_stack ClGap))"

definition cl_try :: "bool \<Rightarrow> scalar \<Rightarrow> cl_phrase" where
  "cl_try dm u = (cl_title_code qd_title_phrase ;; Predict (\<lambda>v.
      if v ClFlag = None then cl_retry dm else cl_accept dm u))"

definition cl_after_gap :: "bool \<Rightarrow> cl_phrase" where
  "cl_after_gap dm = Predict (\<lambda>v. case v ClSrc of None \<Rightarrow> cl_retry dm | Some u \<Rightarrow> cl_try dm u)"

definition closer :: "bool \<Rightarrow> cl_phrase" where
  "closer dm = Predict (\<lambda>v. if (case v ClSrc of None \<Rightarrow> False | Some c \<Rightarrow> horizontal c \<or> point c = 10)
     then shift_gap ClSrc ClGap id ;; cl_after_gap dm else cl_plain dm)"

end
