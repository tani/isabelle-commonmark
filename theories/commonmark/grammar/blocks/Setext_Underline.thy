theory Setext_Underline
  imports Thematic_Break Indentation Offset_Probes
begin

rtg_fragment underline_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> ('i,'a,nat option) probe" where
  "underline_probe i j h dec col" ::=
    bind_top "ask_then (indent_probe i dec col 4)" "d" (
      when_top "d \<le> 3" (\<open>past_run i j (\<lambda>x. tape_horizontal (dec x)) (Thematic_Break.underline_probe i h dec)\<close>)
      otherwise_top (\<open>answer None\<close>))
rtg_end

end
