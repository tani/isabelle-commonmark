theory CM_Tape_Item
  imports CM_Tape_Compare CM_Tape_Offset CM_Tape_Spaces CM_Tape_Marker CM_Tape_Thematic CM_Tape_Fence
begin

section \<open>Detecting a list-item opening\<close>

text \<open>The result consists of bounded data: marker kind, punctuation,
  number, marker width, initial indentation, and padding. No pointer to
  the remaining line is needed; padding columns can be consumed in place.
  The displacement to test after the punctuation is at most ten scalars.
  Only the current column modulo four is needed at a tab stop.\<close>

type_synonym item_head = "bool \<times> scalar \<times> nat \<times> nat \<times> nat \<times> nat"

definition item_padding :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
     ('i,'a,item_head option) probe" where
  "item_padding i j dec col ip ord mark start width lead =
    ask_then (all_probe i j (\<lambda>x. horizontal (dec x))) (\<lambda>blank.
      if ip \<and> (blank \<or> (ord \<and> start \<noteq> 1)) then answer None
      else ask_then (indent_probe i dec (col + lead + width) 5) (\<lambda>pad.
        answer (Some (ord,mark,start,width,lead,if blank \<or> 5 \<le> pad then 1 else pad))))"

definition item_marker :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> ('i,'a,item_head option) probe" where
  "item_marker i j dec col ip lead = ask_then (marker_probe i dec) (\<lambda>r. case r of
      None \<Rightarrow> answer None
    | Some (ord,mark,start,width,follow) \<Rightarrow>
        if follow then offset_probe i width (item_padding i j dec col ip ord mark start width lead)
        else answer None)"

definition item_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> ('i,'a,item_head option) probe" where
  "item_probe i j b dec col ip = ask_then (indent_probe i dec col 4) (\<lambda>lead.
     if lead = 4 then answer None
     else past_run i b (\<lambda>x. horizontal (dec x))
       (ask_then (thematic_probe i j dec) (\<lambda>thematic.
         if thematic then answer None else item_marker i j dec col ip lead)))"

definition enter_item :: "'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> item_head \<Rightarrow> ('i,'a) script" where
  "enter_item i enc dec col h = (case h of (_,_,_,w,a,b) \<Rightarrow>
      toss_while i (\<lambda>x. horizontal (dec x)) ;; discard i w ;; skip_indent i enc dec ((col + a + w) mod 4) b)"

end
