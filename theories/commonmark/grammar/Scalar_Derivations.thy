theory Scalar_Derivations
  imports RTG.Composition CM_Syntax.Vocabulary
begin

text \<open>The output alphabet of every Markdown phrase is fixed, including
  silent fragments whose output is the empty list. This is just a type
  specialization; proofs use the introduction rules of the RTG judgement.\<close>

hide_const (open) Composition.derives
abbreviation derives :: "nat \<Rightarrow> ('i,'a,scalar) phrase \<Rightarrow> ('i,'a) store \<Rightarrow>
    html \<Rightarrow> ('i,'a) store \<Rightarrow> bool" where
  "derives \<equiv> Composition.derives"

lemmas scalar_put = derives.put[where 'out=scalar]
lemmas scalar_toss = derives.toss[where 'out=scalar]

end
