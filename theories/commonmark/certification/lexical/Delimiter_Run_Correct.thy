theory Delimiter_Run_Correct
  imports CommonMark_Grammar.Delimiter_Run CommonMark_Attributes.Inline_Attributes
begin

section \<open>Delimiter scanning agreement\<close>

lemma delimiter_flanking:
  "make_delims before d n after =
    Delims d n (run_can_open before d after) (run_can_close before d after)"
  by (cases before; cases after)
    (auto simp: make_delims_def nb_class_def run_can_open_def run_can_close_def
      flank_ahead_def flank_behind_def edge_blank_def edge_mark_def Let_def)

lemma cvi_lex_delimiter:
  fixes xs :: source
  assumes "d = cvi_star \<or> d = cvi_under"
  defines "run \<equiv> takeWhile (\<lambda>x. x = d) (d # xs)"
    and "rest \<equiv> dropWhile (\<lambda>x. x = d) (d # xs)"
  shows "cvi_lex before (d # xs) =
    ([Delims d (length run) (run_can_open before d (cvi_head rest))
      (run_can_close before d (cvi_head rest))], Some d, rest)"
  using assms by (auto simp: cvi_lex_def cvi_defs dc_amp_def Let_def delimiter_flanking)

context delim_codec
begin

lemma encoded_run_take:
  "takeWhile (\<lambda>y. y = enc d) (map enc xs) = map enc (takeWhile (\<lambda>y. y = d) xs)"
  by (induction xs) (auto simp: enc_inject)

lemma encoded_run_drop:
  "dropWhile (\<lambda>y. y = enc d) (map enc xs) = map enc (dropWhile (\<lambda>y. y = d) xs)"
  by (induction xs) (auto simp: enc_inject)

lemma decoded_head:
  "map_option dec (case map enc xs of [] \<Rightarrow> None | c # _ \<Rightarrow> Some c) = cvi_head xs"
  by (cases xs) (simp_all add: cvi_head_def dec_enc)

lemma delimiter_agreement:
  assumes dis: "distinct [src,dst,reg,prev]"
    and inp: "s src = map enc (d # xs)" and dst: "s dst = []" and reg: "s reg = []"
    and before: "map_option dec (peek s prev) = q"
    and cap: "length (s src) \<le> n" and delim: "d = cvi_star \<or> d = cvi_under"
  defines "run \<equiv> takeWhile (\<lambda>y. y = d) (d # xs)"
    and "rest \<equiv> dropWhile (\<lambda>y. y = d) (d # xs)"
  shows "derives n (delim_run src dst reg prev) s []
      (s(src := map enc rest, dst := replicate (length run) (enc d),
         reg := [denc (Desc d (residue_of (length run))
                   (run_can_open q d (cvi_head rest)) (run_can_close q d (cvi_head rest)))]))"
    and "cvi_lex q (d # xs) =
      ([Delims d (length run) (run_can_open q d (cvi_head rest))
        (run_can_close q d (cvi_head rest))], Some d, rest)"
proof -
  have run: "derives n (delim_run src dst reg prev) s []
    (s(src := dropWhile (\<lambda>y. y = enc d) (s src),
       dst := replicate (length (takeWhile (\<lambda>y. y = enc d) (s src))) (enc d),
       reg := [denc (delim_desc (map_option dec (peek s prev)) (dec (enc d))
         (residue_of (length (takeWhile (\<lambda>y. y = enc d) (s src))))
         (map_option dec (case dropWhile (\<lambda>y. y = enc d) (s src) of [] \<Rightarrow> None | z # _ \<Rightarrow> Some z)))]))"
    by (rule delim_run_derives[OF dis, where x="enc d" and xs="map enc xs", OF _ dst reg cap])
      (use inp in simp)
  show "derives n (delim_run src dst reg prev) s []
      (s(src := map enc rest, dst := replicate (length run) (enc d),
         reg := [denc (Desc d (residue_of (length run))
                   (run_can_open q d (cvi_head rest)) (run_can_close q d (cvi_head rest)))]))"
    using run before by (simp add: inp encoded_run_take encoded_run_drop dec_enc decoded_head
      run_def rest_def delim_desc_def)
  show "cvi_lex q (d # xs) =
      ([Delims d (length run) (run_can_open q d (cvi_head rest))
        (run_can_close q d (cvi_head rest))], Some d, rest)"
    using cvi_lex_delimiter[OF delim, where xs=xs and before=q] by (simp add: run_def rest_def)
qed

end
end
