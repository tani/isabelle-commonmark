theory Tree_Ref_Fields
imports Tree_Arity Tree_Store
begin

section \<open>Definition fields in source order\<close>

definition refEntryL where
 "refEntryL d = ref_field (fst d) @ ref_field (fst (snd d)) @ ref_field (snd (snd d))"

definition refArityL :: "nat option \<Rightarrow> nat" where
 "refArityL x = (if x=None then 0 else 1)"

lemma refEntry_wordL: "encode_refs ds = concat (map refEntryL ds)"
 by (induction ds rule: encode_refs.induct) (simp_all add: refEntryL_def)

lemma field_someL:
 "fieldL refArityL (Suc n) xs \<Longrightarrow> fieldL refArityL (Suc n) (map Some ys @ xs)"
proof (induction ys)
 case Nil then show ?case by simp
next
 case (Cons y ys)
 show ?case
  unfolding list.map append_Cons by (rule fieldL.more) (simp add: refArityL_def[of "Some y"] Cons.IH[OF Cons.prems])
qed

lemma field_noneL:
 "fieldL refArityL n xs \<Longrightarrow> fieldL refArityL (Suc n) (ref_field ys @ xs)"
 unfolding ref_field_def append_assoc
 by (rule field_someL) (simp only: append_Cons append_Nil, rule fieldL.more, simp add: refArityL_def[of None])

lemma showthreeL: "(3::nat) = Suc (Suc (Suc 0))" by simp

lemma refEntry_complete:
 "fieldL refArityL 3 (refEntryL d)"
 unfolding refEntryL_def
 apply (subst showthreeL)
 by (rule field_noneL, rule field_noneL, unfold ref_field_def,
     rule field_someL, rule fieldL.last) (simp add: refArityL_def)


lemma builds_rev_refs_via_fieldsL:
 assumes reverse: "builds (\<lambda>fs. set (concat fs) \<subseteq> ref_alphabet t \<and>
                            (\<forall>f\<in>set fs. fieldL refArityL 3 f))
       (\<lambda>fs. listL (symbolL (ref_alphabet t)) (concat fs))
       (\<lambda>fs. listL (symbolL (ref_alphabet t)) (concat (rev fs)))"
 shows "builds (tape_valid t)
           (\<lambda>ds. listL (symbolL (ref_alphabet t)) (encode_refs ds))
           (\<lambda>ds. listL (symbolL (ref_alphabet t)) (encode_refs (rev ds)))"
 by (rule builds_cong[OF reverse, where f="map refEntryL"])
    (auto simp: refEntry_wordL refEntry_complete rev_map)

lemma ref_reverse_validL:
 "tape_valid t ds \<Longrightarrow> tape_valid t (rev ds)"
 by (simp add: refEntry_wordL rev_map)

theorem builds_rev_refsL:
 "builds (tape_valid t)
      (\<lambda>ds. listL (symbolL (ref_alphabet t)) (encode_refs ds))
      (\<lambda>ds. listL (symbolL (ref_alphabet t)) (encode_refs (rev ds)))"
proof (rule builds_rev_refs_via_fieldsL)
 show "builds (\<lambda>fs. set (concat fs) \<subseteq> ref_alphabet t \<and> (\<forall>f\<in>set fs. fieldL refArityL 3 f))
       (\<lambda>fs. listL (symbolL (ref_alphabet t)) (concat fs))
       (\<lambda>fs. listL (symbolL (ref_alphabet t)) (concat (rev fs)))"
   using builds_reverse_prefixed_fieldsL[where pre="[]" and a=refArityL and n=3,
     OF finite_ref_alphabet[of t] inj_symbolL[OF finite_ref_alphabet[of t]]]
   by (simp add: map_idI)
qed
end
