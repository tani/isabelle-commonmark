theory Shared_Track_Relocation
  imports Track_Relocation
begin

section \<open>Framing a private pass over shared tracks\<close>

lemma relocate_shared:
  assumes lanes: "inj f" and inv: "\<And>x. dec (enc x) = x" and run: "derives n p s ys t"
    and pre: "\<And>i. r (f i) = map enc (s i)" and post: "\<And>i. u (f i) = map enc (t i)"
    and frame: "\<And>j. (\<And>i. j \<noteq> f i) \<Longrightarrow> u j = r j"
  shows "derives n (relocate f enc dec p) r ys u"
proof -
  let ?pick = "\<lambda>j. if j \<in> range f then Some (inv f j) else None"
  have pick: "?pick j = Some i \<longleftrightarrow> j = f i" for i j
    by (auto simp: inv_f_f[OF lanes] f_inv_into_f)
  have eq: "place ?pick enc r t = u"
  proof (rule ext)
    fix j show "place ?pick enc r t j = u j"
    proof (cases "j \<in> range f")
      case True then obtain i where "j=f i" by blast
      then show ?thesis by (simp add: place_def inv_f_f[OF lanes] post)
    next
      case False
      have "u j = r j" by (rule frame) (use False in blast)
      then show ?thesis by (simp add: place_def False)
    qed
  qed
  show ?thesis using relocate_at[OF pick inv pre run] eq by simp
qed

end
