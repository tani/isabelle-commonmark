theory Leaf_Classification
  imports HTML_Start List_Item_Opening Block_Quote_Marker
begin

section \<open>Classifying the leaf after container matching\<close>

text \<open>A leaf marker does not include a body or a fence length. The
  heading rank, fence indentation and HTML kind fit in one scalar each.
  Retain the line until paragraph interruption has been decided.\<close>

datatype leaf_tag = EmptyLine | PlainLine | AtxLine scalar | FenceLine scalar scalar
  | HtmlLine scalar | ThematicLine | IndentLine

instance leaf_tag :: finite
proof
  have univ: "UNIV = {EmptyLine,PlainLine,ThematicLine,IndentLine} \<union> range AtxLine \<union>
      range (\<lambda>(a,b). FenceLine a b) \<union> range HtmlLine"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: leaf_tag set)" by (subst univ) simp
qed

rtg_fragment select_first :: "('i,'a,'v option) probe \<Rightarrow> ('v \<Rightarrow> 'w) \<Rightarrow> ('i,'a,'w option) probe \<Rightarrow>
    ('i,'a,'w option) probe" where
  "select_first q h r" ::=
    "ask_then q (\<lambda>x. case x of None \<Rightarrow> r | Some y \<Rightarrow> answer (Some (h y)))"
rtg_end

lemma select_first_observes:
  assumes "observes n q s x" "observes n r s y"
  shows "observes n (select_first q h r) s (case x of None \<Rightarrow> y | Some z \<Rightarrow> Some (h z))"
  unfolding select_first_def by (rule ask_then_observes[OF assms(1)]) (cases x; simp add: assms(2) immediate)

rtg_fragment leaf_tail :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> bool \<Rightarrow>
    ('i,'a,leaf_tag option) probe" where
  "leaf_tail i j u put get dec ip" ::=
    "ask_then (html_start_probe i j u put get dec) (\<lambda>h.
    case h of Some ty \<Rightarrow> answer (if ip \<and> ty = 7 then None else Some (HtmlLine (scalar_of ty)))
    | None \<Rightarrow> ask_then (thematic_probe i j dec) (\<lambda>ok. answer (if ok then Some ThematicLine else None)))"
rtg_end

rtg_fragment leaf_start :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow>
    ('i,'a,leaf_tag option) probe" where
  "leaf_start i j u put get dec ip ind" ::=
    "select_first (atx_probe i dec) (AtxLine \<circ> scalar_of)
    (select_first (fence_probe i j dec) (\<lambda>c. FenceLine c (scalar_of ind)) (leaf_tail i j u put get dec ip))"
rtg_end

rtg_fragment leaf_probe :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    nat \<Rightarrow> bool \<Rightarrow> ('i,'a,leaf_tag) probe" where
  "leaf_probe i j u b put get dec col ip" ::=
    "ask_then (all_probe i j (\<lambda>x. horizontal (dec x))) (\<lambda>blank.
     ask_then (indent_probe i dec col 4) (\<lambda>a.
       if a = 4 then answer (if blank then EmptyLine else if ip then PlainLine else IndentLine)
       else ask_then (past_run i b (\<lambda>x. horizontal (dec x)) (leaf_start i j u put get dec ip a))
         (\<lambda>r. answer (case r of Some tag \<Rightarrow> tag | None \<Rightarrow> if blank then EmptyLine else PlainLine))))"
rtg_end

end
