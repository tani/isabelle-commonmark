theory Ref_Decode
imports Reference_Encoding
begin

section \<open>Reading the ordered definition tape\<close>

fun collect_ref :: "nat option \<Rightarrow> glyphs list \<Rightarrow> glyphs list" where
 "collect_ref None ys = []#ys"
| "collect_ref (Some c) [] = []"
| "collect_ref (Some c) (x#xs) = (c#x)#xs"

fun triples :: "glyphs list \<Rightarrow> tape" where
 "triples (k#u#v#fs) = (k,u,v)#triples fs"
| "triples _ = []"

definition unpack_refs :: "nat option list \<Rightarrow> tape" where
 "unpack_refs w = triples (foldr collect_ref w [])"

lemma collect_ref_field [simp]:
 "foldr collect_ref (ref_field xs) ys = xs#ys"
 unfolding ref_field_def by (induction xs) simp_all

lemma unpack_encode_refs [simp]: "unpack_refs (encode_refs ds) = ds"
 unfolding unpack_refs_def by (induction ds) (auto simp: split_paired_all)

end
