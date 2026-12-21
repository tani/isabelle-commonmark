theory CM_Tape_Block_Code
  imports CM_Tape_Block_Stream
begin

lemmas [code] =
  bk_gap_def[unfolded bk.map_gap_def bk.map_frames_def]
  bk_pay_def[unfolded bk.pay_frames_def bk.close_frame_def bk.pop_frame_def]
  bk_record_def[unfolded bk.mark_top_def bk.top_update_def bk.record_chain_def bk.record_one_def bk.push_open_def bk.push_item_def]
  bk_join_keep_def[unfolded bk.keep_probe_def]
  bk_heading_def[unfolded bk.add_top_def bk.top_update_def]
  bk_thematic_def[unfolded bk.add_top_def bk.top_update_def]
  bk_raw_line_def[unfolded bk.add_top_def bk.top_update_def]
  bk_para_finish_def[unfolded bk.add_top_def bk.top_update_def]
  bk_literal_emit_def[unfolded bk.add_top_def bk.top_update_def]

end
