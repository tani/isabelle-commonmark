theory CM_Tape_Continue
  imports CM_Tape_Fence_Close CM_Tape_HTML_Stop CM_Tape_Offset CM_Tape_Spaces CM_Tape_Fence
begin

datatype continue_leaf = ContinueIndent | ContinueHtml scalar | ContinueFence scalar scalar
datatype continue_decision = General | FenceEnd | Extend bool | ExtendAndClose

instance continue_leaf :: finite
proof
  have e: "UNIV = {ContinueIndent} \<union> range ContinueHtml \<union> range (\<lambda>(a,b). ContinueFence a b)"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: continue_leaf set)" by (subst e) simp
qed

instance continue_decision :: finite
proof
  have e: "UNIV = {General,FenceEnd,Extend False,Extend True,ExtendAndClose}"
    by (rule UNIV_eq_I; case_tac x; auto)
  show "finite (UNIV :: continue_decision set)" by (subst e) simp
qed

text \<open>The line is retained through every test. The saved opening fence is on
  u; b holds the temporarily removed whitespace only during the fence test.\<close>

definition continue_line :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow>
    (scalar \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> nat \<Rightarrow> continue_leaf \<Rightarrow>
    (continue_decision \<Rightarrow> ('i,'a) script) \<Rightarrow> ('i,'a) script" where
  "continue_line i j u v b f mark enc dec col leaf k =
    (case leaf of
       ContinueIndent \<Rightarrow> all_probe i j (\<lambda>x. horizontal (dec x)) (\<lambda>blank.
         indent_probe i dec (col mod 4) 4 (\<lambda>a.
           if a = 4 \<or> blank then skip_indent i enc dec (col mod 4) 4 ;; k (Extend blank)
           else k General))
     | ContinueHtml ty \<Rightarrow> html_end_probe i j f mark dec (point ty) (\<lambda>stop.
         if stop then (if point ty \<le> 5 then k ExtendAndClose else k General)
         else all_probe i j (\<lambda>x. horizontal (dec x)) (\<lambda>blank. k (Extend blank)))
     | ContinueFence c ind \<Rightarrow> indent_probe i dec (col mod 4) 4 (\<lambda>a.
         if a = 4 then skip_indent i enc dec (col mod 4) (point ind) ;; k (Extend False)
         else past_run i b (\<lambda>x. horizontal (dec x)) (closing_probe i j u v dec c) (\<lambda>close.
           if close then k FenceEnd
           else skip_indent i enc dec (col mod 4) (point ind) ;; k (Extend False))))"

end
