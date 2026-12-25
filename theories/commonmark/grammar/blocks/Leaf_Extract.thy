theory Leaf_Extract
  imports RTG.RTG_Syntax Leaf_Classification Two_Sided_Trimming
begin

section \<open>Extracting the leaf payload after classification\<close>

text \<open>The current line is on track @{text i}. Scratch @{text j} is blank, and
  @{text u} is blank for every tag but a fence, whose opening run is then left on
  @{text u} (newest first) with the info string on @{text i}. The tag selects
  one fixed sequence of whole-track sweeps.\<close>

rtg_fragment extract_leaf :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    nat \<Rightarrow> leaf_tag \<Rightarrow> ('i,'a,scalar) phrase" where
  "extract_leaf i j u enc dec col tag" ::=
    case_top "tag"
      on "EmptyLine" (\<open>clear_stack i\<close>)
      on "ThematicLine" (\<open>clear_stack i\<close>)
      on "PlainLine" (\<open>toss_while i (\<lambda>x. horizontal (dec x))\<close>)
      on "AtxLine m" (
        \<open>toss_while i (\<lambda>x. horizontal (dec x))\<close>
        \<open>discard i (point m)\<close>
        \<open>atx_phrase i j (\<lambda>x. horizontal (dec x)) (\<lambda>x. point (dec x) = (ASCII ''#''))\<close>)
      on "FenceLine c a" (
        \<open>toss_while i (\<lambda>x. horizontal (dec x))\<close>
        \<open>scan_while i u (\<lambda>x. dec x = c)\<close>
        \<open>trim_phrase i j (\<lambda>x. horizontal (dec x))\<close>)
      on "HtmlLine t" (empty)
      on "IndentLine" (\<open>skip_indent i enc dec (col mod 4) 4\<close>)
  rtg_end

end
