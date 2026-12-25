theory HTML_Start
  imports HTML_Tag Fence RTG.RTG_Syntax
begin

section \<open>All seven HTML block starts\<close>

text \<open>A type-7 start requires the full tag and trailing whitespace check.
  Only this case needs the automaton. When the tag is complete the state
  register is empty again and can serve as the whitespace cursor.\<close>

rtg_fragment whole_tag :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> bool \<Rightarrow>
    ('i,'a,bool) probe" where
  "whole_tag i j u put get dec close k" ::=
    \<open>tag_scan i j u put get dec close\<close>
    if_top "\<lambda>v. v j = None" (
      \<open>k False\<close>
    ) else_top (
      bind_top "all_probe i u (\<lambda>a. horizontal (dec a))" "ok" (\<open>drain j i\<close> \<open>k ok\<close>))
rtg_end

rtg_fragment type_seven :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    ('i,'a,bool) probe" where
  "type_seven i j u put get dec" ::=
    bind_top "ask_then (whole_tag i j u put get dec True)" "closed" (
      when_top "closed" (\<open>answer True\<close>) otherwise_top (
        bind_top "ask_then (html_raw_name_probe i dec)" "raw" (
          when_top "raw" (\<open>answer False\<close>) otherwise_top (\<open>whole_tag i j u put get dec False\<close>))))
rtg_end

rtg_fragment html_start_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    ('i,'a,nat option) probe" where
  "html_start_probe i j u put get dec" ::=
    bind_top "ask_then (html_prefix_probe i dec)" "r" (
      case_top "r"
        on "Some ty" (\<open>answer (Some ty)\<close>)
        on "None" (
          bind_top "ask_then (type_seven i j u put get dec)" "b" (
            \<open>answer (if b then Some 7 else None)\<close>)))
rtg_end

end
