theory CM_Tape_Frame_Turns
  imports CM_Tape_Block_Bank
begin

definition bk_gap :: "bool \<Rightarrow> bk_script" where
  "bk_gap b = bk.map_gap BkFrames BkA b"

definition bk_pay :: bk_script where
  "bk_pay = bk.pay_frames BkFrames BkTree BkDebt"

definition bk_record :: bk_script where
  "bk_record = bk.mark_top BkFrames ;; bk.record_chain BkOpens BkFrames BkTree"

end
