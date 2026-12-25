theory Block_Frame_Operations
  imports RTG.RTG_Syntax Block_Bank
begin

rtg_fragment bk_gap :: "bool \<Rightarrow> bk_phrase" where
  "bk_gap b" ::= \<open>bk.map_gap BkFrames BkA b\<close>
  rtg_end

rtg_fragment bk_pay :: bk_phrase where
  "bk_pay" ::= \<open>bk.pay_frames BkFrames BkTree BkDebt\<close>
  rtg_end

rtg_fragment bk_record :: bk_phrase where
  "bk_record" ::=
    \<open>bk.mark_top BkFrames\<close>
    \<open>bk.record_chain BkOpens BkFrames BkTree\<close>
  rtg_end

end
