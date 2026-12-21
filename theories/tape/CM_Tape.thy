theory CM_Tape
  imports CM_Tape_Run CM_Tape_Block_EOF CM_Tape_Block_Code CM_Tape_Document
begin

section \<open>One endmarked raw-input transducer\<close>

text \<open>Two block tracks are also the inputs of the document walk. No
  transfer pass, source copy or prepared events are needed at startup.
  The remaining tracks in each bank are private.\<close>

type_synonym cm_lane = "page_lane + bk_lane"
type_synonym cm_cell = "page_cell + bk_cell"
type_synonym cm_store = "(cm_lane,cm_cell) store"
type_synonym cm_script = "(cm_lane,cm_cell) script"
type_synonym cm_machine = "(cm_lane,cm_cell) transducer"

fun block_lane :: "bk_lane \<Rightarrow> cm_lane" where
  "block_lane BkTree = Inl PgTree" | "block_lane BkDefs = Inl PgRefs" | "block_lane i = Inr i"
fun block_cell :: "bk_cell \<Rightarrow> cm_cell" where
  "block_cell (BkBeam b) = Inl (PgBeam b)" | "block_cell (BkRef r) = Inl (pg_ref r)"
| "block_cell x = Inr x"
fun get_block_cell :: "cm_cell \<Rightarrow> bk_cell" where
  "get_block_cell (Inl (PgBeam b)) = BkBeam b" | "get_block_cell (Inl (PgInner (IRef r))) = BkRef r"
| "get_block_cell (Inr x) = x" | "get_block_cell _ = bk_tick"
fun get_page_cell :: "cm_cell \<Rightarrow> page_cell" where
  "get_page_cell (Inl x) = x" | "get_page_cell _ = PgFlag False"

lemma block_lane_inj: "inj block_lane"
proof -
  let ?back = "case_sum (\<lambda>i. if i=PgTree then BkTree else BkDefs) id"
  have eq: "?back (block_lane i) = i" for i by (cases i; simp)
  show ?thesis by (rule injI) (metis eq)
qed
lemma block_inverse [simp]: "get_block_cell (block_cell x) = x" by (cases x; simp)

definition cm_pass :: cm_script where
  "cm_pass = (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof) ;;
    relocate Inl Inl get_page_cell write_document)"

definition cm_transducer :: "nat \<Rightarrow> cm_machine" where
  "cm_transducer k = Transducer k (Inr BkLine) (Inr BkStream)
     (\<lambda>c. Inr (BkChar c)) (bk_char \<circ> get_block_cell) (\<lambda>t. Inr (BkToken t)) cm_pass"

definition cm_factor :: nat where "cm_factor = 46000000"
definition cm_lbt :: cm_machine where "cm_lbt = cm_transducer cm_factor"

lemma cm_proper: "proper cm_lbt"
  by (simp add: proper_def cm_lbt_def cm_transducer_def cm_factor_def inj_def)

lemma cm_compose:
  assumes block: "runs n (bk_stream ;; bk_eof) ((\<lambda>_.[])(BkStream:=rev (map BkToken ts))) [] (bk_result tree ar)"
    and walk: "runs n write_document (page_start tree ar) ys u"
  shows "runs n (body cm_lbt) (line_store cm_lbt ts) ys (mount Inl (\<lambda>_.[]) u)"
proof -
  let ?s = "mount Inl (\<lambda>_.[]) (page_start tree ar) :: cm_store"
  have a: "runs n (relocate block_lane block_cell get_block_cell (bk_stream ;; bk_eof)) (line_store cm_lbt ts) [] ?s"
  proof (rule relocate_shared[where enc=block_cell and dec=get_block_cell, OF block_lane_inj block_inverse block])
    show "\<And>i. line_store cm_lbt ts (block_lane i) = map block_cell (((\<lambda>_.[])(BkStream:=rev (map BkToken ts))) i)"
      by (case_tac i; simp add: line_store_def cm_lbt_def cm_transducer_def rev_map comp_def)
    show "\<And>i. ?s (block_lane i) = map block_cell (bk_result tree ar i)"
      by (case_tac i; simp add: mount_def bk_result_def page_start_def comp_def)
    fix j assume h: "\<And>i. j \<noteq> block_lane i"
    have "j \<noteq> Inl PgTree" "j \<noteq> Inl PgRefs" "j \<noteq> Inr BkStream"
      using h[of BkTree] h[of BkDefs] h[of BkStream] by simp_all
    then show "?s j = line_store cm_lbt ts j" by (cases j; simp add: mount_def page_start_def line_store_def cm_lbt_def cm_transducer_def)
  qed
  have b: "runs n (relocate Inl Inl get_page_cell write_document) ?s ys (mount Inl (\<lambda>_.[]) u)"
    by (rule mount_runs[OF _ walk]) simp
  show ?thesis using runs_seq0[OF a b] by (simp only: cm_lbt_def cm_transducer_def transducer.sel cm_pass_def)
qed

end
