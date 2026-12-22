theory Leaf_Extract
  imports Terminal Trim
begin

section \<open>Extracting the leaf payload after classification\<close>

text \<open>The current line is on track @{text i}. Scratch @{text j} is blank, and
  @{text u} is blank for every tag but a fence, whose opening run is then left on
  @{text u} (newest first) with the info string on @{text i}. The tag selects
  one fixed sequence of whole-track sweeps.\<close>

definition extract_leaf :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    nat \<Rightarrow> leaf_tag \<Rightarrow> ('i,'a,scalar) phrase" where
  "extract_leaf i j u enc dec col tag = (case tag of
      EmptyLine \<Rightarrow> clear_stack i
    | ThematicLine \<Rightarrow> clear_stack i
    | PlainLine \<Rightarrow> toss_while i (\<lambda>x. horizontal (dec x))
    | AtxLine m \<Rightarrow> toss_while i (\<lambda>x. horizontal (dec x)) ;; discard i (point m) ;;
        atx_phrase i j (\<lambda>x. horizontal (dec x)) (\<lambda>x. point (dec x) = 35)
    | FenceLine c a \<Rightarrow> toss_while i (\<lambda>x. horizontal (dec x)) ;;
        scan_while i u (\<lambda>x. dec x = c) ;; trim_phrase i j (\<lambda>x. horizontal (dec x))
    | HtmlLine t \<Rightarrow> Silent
    | IndentLine \<Rightarrow> skip_indent i enc dec (col mod 4) 4)"

end
