theory Frame_Turns
  imports Block_Bank
begin

definition bk_gap :: "bool \<Rightarrow> bk_phrase" where
  "bk_gap b = bk.map_gap BkFrames BkA b"

definition bk_pay :: bk_phrase where
  "bk_pay = bk.pay_frames BkFrames BkTree BkDebt"

definition bk_record :: bk_phrase where
  "bk_record = bk.mark_top BkFrames ;; bk.record_chain BkOpens BkFrames BkTree"

end
