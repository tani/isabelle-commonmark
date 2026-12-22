theory Block_EOF
  imports RTG.RTG_Syntax Block_Stream
begin

rtg_fragment bk_eof :: bk_phrase where
  "bk_eof" ::=
    \<open>drain BkFrames BkOuter\<close>
    \<open>move1 BkOuter BkFrames\<close>
    bk_join bk_close
    pop "BkFrames"
  rtg_end

definition bk_result :: "beam list \<Rightarrow> ref_symbol list \<Rightarrow> bk_store" where
  "bk_result tree ar = (\<lambda>_. [])(BkTree := map BkBeam tree, BkDefs := map BkRef ar)"

end
