theory CM_Tape_Block_Stream
  imports CM_Tape_Block_Dispatch CM_Tape_Lines
begin

definition bk_stream :: bk_script where
  "bk_stream = (unwind_lines BkStream BkFeed ;; Put BkFrames (BkFr FSDoc) ;;
    Loop (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line))"

end
