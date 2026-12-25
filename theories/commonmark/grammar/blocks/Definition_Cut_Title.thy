theory Definition_Cut_Title
  imports RTG.RTG_Syntax Definition_Cut_Bank Delimited_Text Whitespace
begin

fun cut_title_lane :: "qd_lane \<Rightarrow> cut_lane" where
  "cut_title_lane QdSrc = CutSrc" | "cut_title_lane QdBody = CutB"
| "cut_title_lane QdFlag = CutC" | "cut_title_lane QdSpare = CutD"

abbreviation cut_title_code where "cut_title_code \<equiv> relocate cut_title_lane id id"

rtg_fragment cut_eol :: cut_phrase where
  "cut_eol" ::=
    bind_top "eol_probe CutSrc CutD id" "ok" (
      when_top "ok" (
        \<open>eol_move CutSrc CutSaved id\<close>
        push "CutFlag" "scalar_of 1")
      otherwise_top (empty))
  rtg_end

rtg_fragment cut_retry :: cut_phrase where
  "cut_retry" ::= \<open>drain CutA CutSrc\<close> cut_eol
  rtg_end

rtg_fragment cut_accept_title :: "scalar \<Rightarrow> cut_phrase" where
  "cut_accept_title u" ::=
    bind_top "eol_probe CutSrc CutD id" "ok" (
      when_top "ok" (
        (pop "CutC"
         \<open>drain CutA CutD\<close> \<open>drain CutD CutSaved\<close>
         push "CutSaved" "u"
         \<open>drain CutB CutD\<close> \<open>drain CutD CutSaved\<close>
         push "CutSaved" "scalar_of (qd_title_close u)")
        \<open>eol_move CutSrc CutSaved id\<close>
        push "CutFlag" "scalar_of 1")
      otherwise_top (
        pop "CutC"
        \<open>cut_title_code (qd_clean_undo u)\<close>
        cut_retry))
  rtg_end

rtg_fragment cut_after_gap :: cut_phrase where
  "cut_after_gap" ::=
    inspect "v" (
      case_top "v CutSrc"
        on "None" (cut_retry)
        on "Some u" (
          \<open>cut_title_code qd_title_phrase\<close>
          inspect "w" (
            when_top "w CutC = None" (cut_retry)
            otherwise_top (\<open>cut_accept_title u\<close>))))
  rtg_end

rtg_fragment cut_closer :: cut_phrase where
  "cut_closer" ::=
    inspect "v" (
      when_top "case v CutSrc of None \<Rightarrow> False | Some c \<Rightarrow> horizontal c \<or> point c = 10" (
        \<open>shift_gap CutSrc CutA id\<close>
        cut_after_gap)
      otherwise_top (cut_eol))
  rtg_end

end