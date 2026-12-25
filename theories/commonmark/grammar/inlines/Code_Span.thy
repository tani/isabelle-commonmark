theory Code_Span
  imports RTG.RTG_Syntax Backtick Code_Trim Two_Sided_Trimming
begin

section \<open>A complete code span on a private bank\<close>

text \<open>Eight private lanes. @{term SpIn} is the input track and starts with a
  backtick; every other lane starts blank. On exit @{term SpIn} holds what remains
  after the lexeme, @{term SpOut} the forward payload (the normalized content on
  success, the opening run on failure), @{term SpFlag} is a singleton exactly on
  success, and all scratch lanes are blank again.\<close>

datatype span_lane = SpIn | SpOut | SpRun | SpSave | SpMark | SpBody | SpFlag | SpSpare

instance span_lane :: finite
proof
  have "UNIV = set [SpIn, SpOut, SpRun, SpSave, SpMark, SpBody, SpFlag, SpSpare]"
    by (auto; case_tac x; auto)
  then show "finite (UNIV :: span_lane set)" by (metis finite_set)
qed

definition span_tick :: scalar where "span_tick = scalar_of 96"

definition span_start :: "scalar list \<Rightarrow> (span_lane, scalar) store" where
  "span_start xs = (\<lambda>_. [])(SpIn := xs)"

definition span_final :: "(span_lane, scalar) store \<Rightarrow> scalar list \<Rightarrow> scalar list \<Rightarrow>
    scalar list \<Rightarrow> (span_lane, scalar) store" where
  "span_final s rest out flag = s(SpIn := rest, SpOut := out, SpFlag := flag)"

rtg_fragment code_span :: "scalar \<Rightarrow> (span_lane, scalar,scalar) phrase" where
  "code_span flag" ::=
    \<open>scan_while SpIn SpRun (\<lambda>x. x = span_tick)\<close>
    \<open>backtick_search SpIn SpSave SpRun SpMark SpBody SpFlag (\<lambda>x. x = span_tick) flag\<close>
    if_top "\<lambda>v. v SpFlag \<noteq> None"
      (\<open>code_trim SpBody SpOut SpSpare id id\<close>
       \<open>clear_stack SpRun\<close>)
    else_top
      (\<open>drain SpBody SpIn\<close>
       \<open>drain SpRun SpOut\<close>)
rtg_end

end
