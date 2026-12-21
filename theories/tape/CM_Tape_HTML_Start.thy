theory CM_Tape_HTML_Start
  imports CM_Tape_Tag CM_Tape_Fence
begin

section \<open>All seven HTML block starts\<close>

text \<open>A type-7 start requires the full tag and trailing whitespace check.
  Only this case needs the automaton. When the tag is complete the state
  register is empty again and can serve as the whitespace cursor.\<close>

definition whole_tag :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> bool \<Rightarrow>
    ('i,'a,bool) probe" where
  "whole_tag i j u put get dec close k = (tag_scan i j u put get dec close ;;
    Inspect (\<lambda>v. if v j = None then k False else
      all_probe i u (\<lambda>a. horizontal (dec a)) (\<lambda>ok. drain j i ;; k ok)))"

definition type_seven :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    ('i,'a,bool) probe" where
  "type_seven i j u put get dec = ask_then (whole_tag i j u put get dec True) (\<lambda>closed.
      if closed then answer True else ask_then (html_raw_name_probe i dec) (\<lambda>raw.
        if raw then answer False else whole_tag i j u put get dec False))"

definition html_start_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    ('i,'a,nat option) probe" where
  "html_start_probe i j u put get dec = ask_then (html_prefix_probe i dec) (\<lambda>r.
    case r of Some ty \<Rightarrow> answer (Some ty) | None \<Rightarrow>
      ask_then (type_seven i j u put get dec) (\<lambda>b. answer (if b then Some 7 else None)))"

end
