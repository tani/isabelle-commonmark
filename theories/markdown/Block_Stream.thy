theory Block_Stream
  imports Block_Dispatch
begin

definition bk_stream :: bk_phrase where
  "bk_stream = (unwind_lines BkStream BkFeed ;; Store BkFrames (BkFr FSDoc) ;;
    Repeat (Consume BkFeed) (\<lambda>v. v BkFeed \<noteq> None)
      (read_line BkFeed BkA BkLine bk_token BkChar ;; bk_line))"

end
