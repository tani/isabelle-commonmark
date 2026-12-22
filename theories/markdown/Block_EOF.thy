theory Block_EOF
  imports Block_Stream
begin

definition bk_eof :: bk_phrase where
  "bk_eof = (drain BkFrames BkOuter ;; move1 BkOuter BkFrames ;; bk_join ;; bk_close ;; Discard BkFrames)"

definition bk_result :: "beam list \<Rightarrow> ref_symbol list \<Rightarrow> bk_store" where
  "bk_result tree ar = (\<lambda>_. [])(BkTree := map BkBeam tree, BkDefs := map BkRef ar)"

end
