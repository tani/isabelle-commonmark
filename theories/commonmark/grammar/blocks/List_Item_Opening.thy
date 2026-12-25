theory List_Item_Opening
  imports RTG.RTG_Syntax Run_Length_Comparison Offset_Probes Indentation List_Marker Thematic_Break Fence
begin

section \<open>Detecting a list-item opening\<close>

text \<open>The result consists of bounded data: marker kind, punctuation,
  number, marker width, initial indentation, and padding. No pointer to
  the remaining line is needed; padding columns can be consumed in place.
  The displacement to test after the punctuation is at most ten scalars.
  Only the current column modulo four is needed at a tab stop.\<close>

type_synonym item_head = "bool \<times> scalar \<times> nat \<times> nat \<times> nat \<times> nat"

rtg_fragment item_padding :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
     ('i,'a,item_head option) probe" where
  "item_padding i j dec col ip ord mark start width lead" ::=
    bind_top "ask_then (all_probe i j (\<lambda>x. horizontal (dec x)))" "blank" (
      when_top "ip \<and> (blank \<or> (ord \<and> start \<noteq> 1))" (\<open>answer None\<close>)
      otherwise_top (
        bind_top "ask_then (indent_probe i dec (col + lead + width) 5)" "pad" (
          \<open>answer (Some (ord,mark,start,width,lead,if blank \<or> 5 \<le> pad then 1 else pad))\<close>)))
rtg_end

rtg_fragment item_marker :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> ('i,'a,item_head option) probe" where
  "item_marker i j dec col ip lead" ::=
    bind_top "ask_then (marker_probe i dec)" "r" (
      case_top "r"
        on "None" (\<open>answer None\<close>)
        on "Some (ord,mark,start,width,follow)" (
          when_top "follow" (\<open>offset_probe i width (item_padding i j dec col ip ord mark start width lead)\<close>)
          otherwise_top (\<open>answer None\<close>)))
rtg_end

rtg_fragment item_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> ('i,'a,item_head option) probe" where
  "item_probe i j b dec col ip" ::=
    bind_top "ask_then (indent_probe i dec col 4)" "lead" (
      when_top "lead = 4" (\<open>answer None\<close>)
      otherwise_top (\<open>past_run i b (\<lambda>x. horizontal (dec x))
        (ask_then (thematic_probe i j dec) (\<lambda>thematic.
          if thematic then answer None else item_marker i j dec col ip lead))\<close>))
rtg_end

rtg_fragment enter_item :: "'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> item_head \<Rightarrow> ('i,'a,scalar) phrase" where
  "enter_item i enc dec col h" ::=
    case_top "h"
      on "(_,_,_,w,a,b)" (
        \<open>toss_while i (\<lambda>x. horizontal (dec x))\<close>
        \<open>discard i w\<close>
        \<open>skip_indent i enc dec ((col + a + w) mod 4) b\<close>)
  rtg_end

end
