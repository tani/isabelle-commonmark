theory Wire_Keys
imports Wire_Lists Wire_Chars
begin

section \<open>Going between an ordered definition list and its delimited tape\<close>

lemma C_ref_field [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. ref_field (f s))"
 unfolding ref_field_def by wire

lemma C_encode_refs [wired]: "C A ds \<Longrightarrow> C A (\<lambda>s. encode_refs (ds s))"
proof -
 let ?f = "\<lambda>(k,u,v). ref_field k @ ref_field u @ ref_field v"
 have h: "encode_refs xs = concat (map ?f xs)" for xs
   by (induction xs) (auto split: prod.splits)
 show "C A ds \<Longrightarrow> C A (\<lambda>s. encode_refs (ds s))" unfolding h by wire
qed

lemma C_collect_ref:
 "C wire (\<lambda>(c,ys). collect_ref c ys)"
proof -
 let ?f = "\<lambda>(c::nat option,ys::glyphs list). case c of None \<Rightarrow> []#ys | Some v \<Rightarrow>
   (case ys of [] \<Rightarrow> [] | x#xs \<Rightarrow> (v#x)#xs)"
 have p: "C wire ?f" by wire
 show ?thesis by (rule builds_change[OF p]) (auto split: prod.splits option.splits list.splits)
qed

lemma C_ref_fields [wired]:
 assumes "C A ds"
 shows "C A (\<lambda>s. foldr collect_ref (ds s) [])"
 unfolding foldr_conv_fold
 by (rule C_fold_linear[where c=2, OF C_collect_ref _ C_rev[OF assms] C_const])
    (case_tac x; case_tac y; simp_all)

definition stepKeysW :: "glyphs list \<times> tape \<Rightarrow> tape + (glyphs list \<times> tape)" where
 "stepKeysW = (\<lambda>(xs,ds). case xs of [] \<Rightarrow> Inl (rev ds) | k#ks \<Rightarrow>
    (case ks of [] \<Rightarrow> Inl (rev ds) | u#us \<Rightarrow>
    (case us of [] \<Rightarrow> Inl (rev ds) | v#vs \<Rightarrow> Inr (vs,(k,u,v)#ds))))"

lemma C_triples [wired]:
 assumes "C A xs"
 shows "C A (\<lambda>s. triples (xs s))"
proof -
 have p: "C wire stepKeysW" unfolding stepKeysW_def by wire
 let ?f = "\<lambda>(xs,ds). rev ds @ triples xs"
 have run: "C wire ?f"
 proof (rule C_tail_list[OF p,where D=0])
  fix u :: "glyphs list \<times> tape"
  show "(case stepKeysW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ?f z) = ?f u"
   unfolding stepKeysW_def by (auto split: prod.splits list.splits)
 next
  fix u z
  show "stepKeysW u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
   unfolding stepKeysW_def by (auto split: prod.splits list.splits)
 next
  fix u z
  show "stepKeysW u = Inr z \<Longrightarrow> costL (wire z) \<le> costL (wire u) + 0"
   unfolding stepKeysW_def by (auto simp: add_ac split: prod.splits list.splits)
 qed
 show ?thesis using C_comp[OF C_pair[OF assms C_const[where a="[]"]] run] by simp
qed

lemma C_unpack_refs [wired]: "C A ds \<Longrightarrow> C A (\<lambda>s. unpack_refs (ds s))"
 unfolding unpack_refs_def by wire
end
