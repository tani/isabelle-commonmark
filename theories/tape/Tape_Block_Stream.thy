theory Tape_Block_Stream
  imports Tape_Block_Dispatch
begin

definition bk_stream :: bk_script where
  "bk_stream = (unwind_lines BkStream BkFeed ;; Put BkFrames (BkFr FSDoc) ;;
    Loop (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line))"

end
