theory CM_Tape_Block_EOF
  imports CM_Tape_Block_Stream
begin

definition bk_eof :: bk_script where
  "bk_eof = (drain BkFrames BkOuter ;; move1 BkOuter BkFrames ;; bk_join ;; bk_close ;; Toss BkFrames)"

definition bk_result :: "beam list \<Rightarrow> ref_symbol list \<Rightarrow> bk_store" where
  "bk_result tree ar = (\<lambda>_. [])(BkTree := map BkBeam tree, BkDefs := map BkRef ar)"

end
