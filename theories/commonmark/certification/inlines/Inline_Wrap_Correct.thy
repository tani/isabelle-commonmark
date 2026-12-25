theory Inline_Wrap_Correct
  imports CommonMark_Grammar.Inline_Wrap Link_Wrap_Correct
begin

lemma i_wrap_direct:
  assumes paint: "paints rs w inner"
    and cap: "length zs + length d + length (title_text t) + length w + 10 \<le> n"
  obtains v where
    "paints rs v [if img then Image (Target d t) inner else Link (Target d t) inner]"
    "length v \<le> length d + length (title_text t) + length w + 10"
    "derives n (i_wrap_join img False)
      (i_full xs q ar ws zs (finished w) (rev d) (rev (title_text t)) []) []
      (i_live xs q ar ws (b_word (finished v) @ zs))"
proof -
  let ?v = "if img then image_inks d t w else link_inks d t w"
  have p: "paints rs ?v [if img then Image (Target d t) inner else Link (Target d t) inner]"
    using paints_image[OF paint, of d t] paints_link[OF paint, of d t] by (cases img) simp_all
  have l: "length ?v \<le> length d + length (title_text t) + length w + 10"
    by (rule wrap_direct_length)
  have r: "derives n (i_wrap_join img False)
      (i_full xs q ar ws zs (finished w) (rev d) (rev (title_text t)) []) []
      (i_live xs q ar ws (b_word (finished ?v) @ zs))"
  proof (rule i_wrap_join_lift)
    show "derives n (wrap img False) (wrap_at (rev d) (rev (title_text t)) [] (finished w) []) []
      (wrap_at [] [] [] [] (finished ?v))"
      by (rule wrap_direct_derives) (use cap in simp)
    show "length zs + length (finished ?v) \<le> n" using cap l by simp
  qed
  show thesis by (rule that[OF p l r])
qed

lemma i_wrap_cite:
  assumes found: "ref_seek key rs = Some (ref_payload (Target d t) @ suffix)"
    and paint: "paints rs w inner"
    and cap: "length zs + length key + length w + 10 \<le> n"
  obtains v where
    "paints rs v [if img then Image (Target d t) inner else Link (Target d t) inner]"
    "length v \<le> length key + length w + 10"
    "derives n (i_wrap_join img True)
      (i_full xs q ar ws zs (finished w) [] [] key) []
      (i_live xs q ar ws (b_word (finished v) @ zs))"
proof -
  let ?v = "if img then cite_image_inks key w else cite_link_inks key w"
  have p: "paints rs ?v [if img then Image (Target d t) inner else Link (Target d t) inner]"
    using paints_cite_image[OF paint found] paints_cite_link[OF paint found] by (cases img) simp_all
  have l: "length ?v \<le> length key + length w + 10" by (rule wrap_cite_length)
  have r: "derives n (i_wrap_join img True)
      (i_full xs q ar ws zs (finished w) [] [] key) []
      (i_live xs q ar ws (b_word (finished ?v) @ zs))"
  proof (rule i_wrap_join_lift)
    show "derives n (wrap img True) (wrap_at [] [] key (finished w) []) []
      (wrap_at [] [] [] [] (finished ?v))"
      by (rule wrap_cite_derives) (use cap in simp)
    show "length zs + length (finished ?v) \<le> n" using cap l by simp
  qed
  show thesis by (rule that[OF p l r])
qed

end
