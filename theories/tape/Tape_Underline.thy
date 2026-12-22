theory Tape_Underline
  imports Tape_Thematic Tape_Spaces Tape_Offset
begin

definition underline_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> ('i,'a,nat option) probe" where
  "underline_probe i j h dec col = ask_then (indent_probe i dec col 4)
    (\<lambda>d. if d \<le> 3 then past_run i j (\<lambda>x. tape_horizontal (dec x))
      (Tape_Thematic.underline_probe i h dec) else answer None)"

end
