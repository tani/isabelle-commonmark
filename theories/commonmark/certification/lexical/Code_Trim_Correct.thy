theory Code_Trim_Correct
  imports CommonMark_Grammar.Code_Trim CommonMark_Attributes.Inline_Attributes
begin

lemma code_trim_encode:
  assumes retract: "\<And>c. dec (enc c) = c"
  shows "code_trim_result (enc sp) b (map enc xs) = map enc (code_trim_result sp b xs)"
proof -
  have eq: "(enc x = enc y) = (x = y)" for x y
    by (metis retract)
  have head: "((case map enc ys of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some (enc sp)) =
      ((case ys of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some sp)" for ys
    by (cases ys) (simp_all add: eq)
  show ?thesis
    by (auto simp only: code_trim_result_def rev_map head map_butlast[symmetric] map_tl[symmetric] split: if_splits)
qed

lemma code_trim_content:
  "code_trim_result (scalar_of 32) (\<not> list_all (\<lambda>x. x = scalar_of 32) xs) xs =
    (case xs of [] \<Rightarrow> xs | x # _ \<Rightarrow>
      if x = scalar_of 32 \<and> last xs = scalar_of 32 \<and>
          \<not> list_all (\<lambda>x. x = scalar_of 32) xs
      then butlast (tl xs) else xs)"
proof -
  have rear: "((case rev ys of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) = Some sp) =
      (ys \<noteq> [] \<and> last ys = sp)" for ys and sp :: scalar
    by (cases ys rule: rev_cases) simp_all
  show ?thesis
    by (cases xs) (auto simp only: code_trim_result_def rear list.case list.distinct option.inject option.distinct HOL.simp_thms if_True if_False split: if_splits)
qed

lemma code_trim_exact:
  assumes retract: "\<And>c. dec (enc c) = c"
    and xs_def: "xs = map (\<lambda>c. enc (code_norm c)) body"
  shows "code_trim_result (enc (scalar_of 32))
      (dropWhile (\<lambda>x. dec x = scalar_of 32) xs \<noteq> []) xs =
    map enc (cvi_code_text body)"
proof -
  let ?u = "map code_norm body"
  have xs: "xs = map enc ?u" by (simp add: xs_def)
  have flag: "(dropWhile (\<lambda>x. dec x = scalar_of 32) xs \<noteq> []) =
      (\<not> list_all (\<lambda>x. x = scalar_of 32) ?u)"
    by (simp add: xs retract list_all_iff)
  have encoded: "code_trim_result (enc (scalar_of 32))
      (\<not> list_all (\<lambda>x. x = scalar_of 32) ?u) (map enc ?u) =
      map enc (code_trim_result (scalar_of 32) (\<not> list_all (\<lambda>x. x = scalar_of 32) ?u) ?u)"
    by (rule code_trim_encode) (rule retract)
  have normfun: "code_norm = (\<lambda>c. if c = scalar_of 10 then scalar_of 32 else c)"
    by (rule ext) (simp add: code_norm_def)
  have content: "code_trim_result (scalar_of 32) (\<not> list_all (\<lambda>x. x = scalar_of 32) ?u) ?u = cvi_code_text body"
    using code_trim_content[of ?u]
    by (simp only: cvi_code_text_def normfun cvi_lf_def cvi_sp_def Let_def)
  show ?thesis using encoded content flag xs by (simp only:)
qed

theorem code_trim_agreement_derives:
  assumes "distinct [i,j,k]" "s i = rev (map enc body)"
    "s j = []" "s k = []" "length body \<le> n"
    and retract: "\<And>c. dec (enc c) = c"
  shows "derives n (code_trim i j k enc dec) s []
    (s(i := [], j := map enc (cvi_code_text body)))"
proof -
  let ?xs = "map (\<lambda>c. enc (code_norm c)) body"
  let ?b = "dropWhile (\<lambda>x. dec x = scalar_of 32) ?xs \<noteq> []"
  have run: "derives n (code_trim i j k enc dec) s []
      (s(i := [], j := code_trim_result (enc (scalar_of 32)) ?b ?xs))"
    by (rule code_trim_derives) (use assms in auto)
  have eq: "code_trim_result (enc (scalar_of 32)) ?b ?xs = map enc (cvi_code_text body)"
    by (rule code_trim_exact) (rule retract, rule HOL.refl)
  show ?thesis using run eq by simp
qed

end