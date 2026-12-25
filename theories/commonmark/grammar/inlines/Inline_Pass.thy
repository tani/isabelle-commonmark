theory Inline_Pass
  imports RTG.RTG_Syntax RTG.RTG_Lexemes Inline_Piece_Moves Inline_Lexical_Step Inline_Tail_Search Inline_Wrap
begin

section \<open>Inline pass over a source field and the definition archive\<close>

rtg_fragment i_ordinary :: in_phrase where
  "i_ordinary" ::=
    i_lex
    \<open>use_b b_join\<close>
rtg_end

rtg_fragment i_begin :: "bool \<Rightarrow> in_phrase" where
  "i_begin img" ::=
    \<open>i_eat (if img then 2 else 1) (scalar_of (ASCII ''[''))\<close>
    push "i_acc" "IStack (BO img True)"
    \<open>use_ck ck_open\<close>
rtg_end

rtg_fragment i_hit :: "bool \<Rightarrow> bool \<Rightarrow> in_phrase" where
  "i_hit img cite" ::=
    \<open>use_b (b_commit img)\<close>
    \<open>use_e e_resolve\<close>
    \<open>i_wrap_join img cite\<close>
rtg_end

rtg_fragment i_close :: "bool \<Rightarrow> bool \<Rightarrow> in_phrase" where
  "i_close img act" ::=
    \<open>use_ck ck_close\<close>
    \<open>i_eat 1 (scalar_of (ASCII '']''))\<close>
    (when_top "img \<or> act"
       (\<open>i_find (use_b (b_fail img)) (i_hit img)\<close>)
     otherwise_top
       (\<open>clear_stack (IC CkOut)\<close>
        \<open>use_b (b_fail img)\<close>))
rtg_end

rtg_fragment i_right :: in_phrase where
  "i_right" ::=
    \<open>use_b b_split\<close>
    inspect "v"
      (case_top "v i_acc"
         on "Some (IStack (BO img act))" (\<open>i_close img act\<close>)
         on "_" (\<open>use_b b_join\<close> i_ordinary))
rtg_end

text \<open>The selection made by the first two source cells is a tag. The tag is the
  only place where the dispatch is decided; the phrase and every description of a
  local scan step are eliminations of it.\<close>

datatype i_tag = TagNone | TagOpen bool | TagClose | TagPlain

rtg_lexemes i_tag_of :: "in_cell list \<Rightarrow> i_tag" where \<open>
  equations head x tail xs
  token LBracket = ISrc(scalar_of(91))
  token Bang = ISrc(scalar_of(33))
  token RBracket = ISrc(scalar_of(93))
  Nothing ::= end => TagNone
  Link    ::= LBracket => TagOpen(False)
  Image   ::= Bang LBracket end => TagOpen(True)
  Close   ::= RBracket => TagClose
  Plain   ::= any => TagPlain
\<close>

rtg_fragment i_alt :: "i_tag \<Rightarrow> in_phrase" where
  "i_alt t" ::=
    case_top "t"
      on "TagNone" (empty)
      on "TagOpen img" (\<open>i_begin img\<close>)
      on "TagClose" (i_right)
      on "TagPlain" (i_ordinary)
rtg_end

definition i_pick :: "in_cell list \<Rightarrow> in_phrase" where
  "i_pick xs = i_alt (i_tag_of xs)"

lemma i_pick_Nil [simp]: "i_pick [] = Silent"
  by (simp add: i_pick_def i_alt_def)

lemma i_pick_Cons [simp]: "i_pick (x#xs) = (if x = ISrc (scalar_of 91) then i_begin False
     else if x = ISrc (scalar_of 33) \<and> xs = [ISrc (scalar_of 91)] then i_begin True
     else if x = ISrc (scalar_of 93) then i_right else i_ordinary)"
  by (simp add: i_pick_def i_alt_def split: if_splits)

lemmas i_pick_simps = i_pick_Nil i_pick_Cons

rtg_fragment i_step :: in_phrase where
  "i_step" ::= \<open>window i_src 2 i_pick\<close>
rtg_end

rtg_fragment i_scan :: in_phrase where
  "i_scan" ::=
    while "\<lambda>v. v i_src \<noteq> None" decreases "i_src" (i_step)
rtg_end

rtg_fragment i_finish :: in_phrase where
  "i_finish" ::=
    i_clean
    \<open>use_b b_finish\<close>
    \<open>use_e e_resolve\<close>
rtg_end

rtg_fragment inline_field :: in_phrase where
  "inline_field" ::=
    \<open>use_ck ck_start\<close>
    i_scan
    i_finish
rtg_end

end
