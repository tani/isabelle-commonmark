theory Block_Stream
  imports RTG.RTG_Syntax Block_Dispatch
begin

rtg_fragment bk_stream :: bk_phrase where
  "bk_stream" ::=
    \<open>unwind_lines BkStream BkFeed\<close>
    push "BkFrames" "BkFr FSDoc"
    while "\<lambda>v. v BkFeed \<noteq> None" decreases "BkFeed" (
      \<open>read_line BkFeed BkA BkLine bk_token BkChar\<close>
      bk_line)
  rtg_end

end
