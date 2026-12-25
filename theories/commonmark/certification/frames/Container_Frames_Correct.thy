theory Container_Frames_Correct
  imports CommonMark_Grammar.Container_Frames CommonMark_Attributes.Block_Attributes
begin

section \<open>Frame summaries against the local open containers\<close>

text \<open>Every update of the local frame stack (mark, set pending gap,
  add a completed child, finish the innermost frame) is mirrored exactly by the
  finite algebra of @{text Frames} acting on summaries. The
  correspondences hold for all frames; bounds are needed only to decode the
  stored indentation and start number.\<close>

fun fr_key :: "bc_key \<Rightarrow> bool \<times> scalar" where
  "fr_key (BKBullet c) = (False, c)"
| "fr_key (BKOrdered c) = (True, c)"

fun fr_sum :: "bc_frame \<Rightarrow> fr_sym" where
  "fr_sum (BFDoc ks) = FSDoc"
| "fr_sum (BFQuote ks) = FSQuote"
| "fr_sum (BFItem n ks g) =
     FSItem (scalar_of n) (ks \<noteq> []) (list_ex snd ks)
       (case ks of [] \<Rightarrow> False | (_, t) # _ \<Rightarrow> t) g"
| "fr_sum (BFList k s its g) =
     FSList (fst (fr_key k)) (snd (fr_key k)) (map_option enc_num s)
       (list_all (\<lambda>x. \<not> fst (snd x) \<and> \<not> snd (snd x)) (tl its))
       (case its of [] \<Rightarrow> None | (_, i, t) # _ \<Rightarrow> Some (i, t)) g"

definition fr_sums :: "bc_frame list \<Rightarrow> fr_sym list" where
  "fr_sums fs = map fr_sum fs"

lemma fr_sum_add: "fr_sum (bc_add b f) = fr_add (fr_sum f)"
  by (cases f) simp_all

lemma fr_sum_mark: "fr_sum (bc_mark f) = fr_mark (fr_sum f)"
  by (cases f) (auto split: list.splits prod.splits)

lemma fr_sum_setgap: "fr_sum (bc_setgap b f) = fr_setgap b (fr_sum f)"
  by (cases f) simp_all

lemma fr_sums_flag: "fr_sums (bfs (bc_flag b c)) = map (fr_setgap b) (fr_sums (bfs c))"
  by (simp add: bc_flag_def fr_sums_def fr_sum_setgap comp_def)

lemma fr_older_sum:
  "fr_older (list_all (\<lambda>x. \<not> fst (snd x) \<and> \<not> snd (snd x)) (tl its))
     (case its of [] \<Rightarrow> None | (_, i, t) # _ \<Rightarrow> Some (i, t)) =
   list_all (\<lambda>x. \<not> fst (snd x) \<and> \<not> snd (snd x)) its"
  by (cases its) (auto simp: fr_older_def)

lemma fr_pop_doc [simp]: "fr_pop (FSDoc # xs) = FSDoc # xs"
  by (cases xs) simp_all

lemma fr_sums_pop: "fr_sums (bc_pop fs) = fr_pop (fr_sums fs)"
  by (cases fs rule: bc_pop.cases)
     (auto simp: fr_sums_def fr_sum_add fr_older_sum split: list.splits)

lemma fr_tight_sum: "fr_tight (fr_sum (BFList k s its g)) = bc_tight its"
  by (cases its) (auto simp: bc_tight_def list_all_iff)

subsection \<open>Decoding the stored numbers\<close>

fun bc_frame_ok :: "bc_frame \<Rightarrow> bool" where
  "bc_frame_ok (BFItem n ks g) = scalar_valid n"
| "bc_frame_ok (BFList k (Some s) its g) = (s < 55296 * 32768)"
| "bc_frame_ok f = True"

lemma fr_need_sum: "bc_frame_ok (BFItem n ks g) \<Longrightarrow> fr_need (fr_sum (BFItem n ks g)) = n"
  by (simp add: fr_need_def point_scalar_of)

lemma fr_start_sum: "bc_frame_ok (BFList k s its g) \<Longrightarrow> fr_start (fr_sum (BFList k s its g)) = s"
  by (cases s) (simp_all add: fr_start_def dec_enc_num)

lemma fr_has_child_sum: "fr_has_child (fr_sum (BFItem n ks g)) = (ks \<noteq> [])"
  by (simp add: fr_has_child_def)

fun fr_mat1 :: "fr_sym \<Rightarrow> bool \<Rightarrow> bc_ln \<Rightarrow> bc_ln option" where
  "fr_mat1 FSDoc hc l = Some l"
| "fr_mat1 FSQuote hc l = bc_quote l"
| "fr_mat1 (FSList k d st ol nw g) hc l = Some l"
| "fr_mat1 (FSItem n ne a nw g) hc l =
    (if bc_blank (snd l) then (if hc \<or> ne then Some (bc_skip (bc_ind l) l) else None)
     else if point n \<le> bc_ind l then Some (bc_skip (point n) l) else None)"

lemma fr_mat1_sum:
  assumes "bc_frame_ok f"
  shows "bc_mat1 f hc l = fr_mat1 (fr_sum f) hc l"
  using assms by (cases f) (simp_all add: point_scalar_of)

subsection \<open>Productions on the frame track\<close>

context frame_codec
begin

lemma map_gap_flag:
  assumes "A \<noteq> B" "s A = map enc (fr_sums (bfs c))" "s B = []" "length (bfs c) \<le> n"
  shows "derives n (map_gap A B b) s [] (s(A := map enc (fr_sums (bfs (bc_flag b c)))))"
proof -
  have e: "fr_sums (bfs (bc_flag b c)) = map (fr_setgap b) (fr_sums (bfs c))"
    by (rule fr_sums_flag)
  show ?thesis unfolding e
    by (rule map_gap_derives) (use assms in \<open>simp_all add: fr_sums_def\<close>)
qed

lemma mark_top_bc:
  assumes "s A = map enc (fr_sums (f # fs))" "length fs < n"
  shows "derives n (mark_top A) s [] (s(A := map enc (fr_sums (bc_mark f # fs))))"
  using mark_top_derives[of s A "fr_sum f" "fr_sums fs" n] assms
  by (simp add: fr_sums_def fr_sum_mark)

lemma add_top_bc:
  assumes "s A = map enc (fr_sums (f # fs))" "length fs < n"
  shows "derives n (add_top A) s [] (s(A := map enc (fr_sums (bc_add b f # fs))))"
  using add_top_derives[of s A "fr_sum f" "fr_sums fs" n] assms
  by (simp add: fr_sums_def fr_sum_add)

lemma setgap_top_bc:
  assumes "s A = map enc (fr_sums (f # fs))" "length fs < n"
  shows "derives n (setgap_top b A) s [] (s(A := map enc (fr_sums (bc_setgap b f # fs))))"
  using setgap_top_derives[of s A "fr_sum f" "fr_sums fs" n b] assms
  by (simp add: fr_sums_def fr_sum_setgap)

lemma pop_frame_bc:
  assumes "s A = map enc (fr_sums fs)" "length fs \<le> n"
  shows "derives n (pop_frame A) s [] (s(A := map enc (fr_sums (bc_pop fs))))"
proof -
  have e: "fr_sums (bc_pop fs) = fr_pop (fr_sums fs)" by (rule fr_sums_pop)
  show ?thesis unfolding e
    by (rule pop_frame_derives) (use assms in \<open>simp_all add: fr_sums_def\<close>)
qed

end

end
