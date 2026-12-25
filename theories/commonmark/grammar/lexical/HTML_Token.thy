theory HTML_Token
  imports HTML_Tag HTML_Special RTG.RTG_Syntax
begin

section \<open>CommonMark 6.6: the complete raw HTML lexeme by one dispatch\<close>

text \<open>The first two scalars decide which finite-control automaton reads the
  lexeme: @{text "<"} followed by a slash or an ASCII letter selects the tag
  scanner (closing or opening), every other prefix goes to the special-lexeme
  scanner, which rejects at once when no opening literal fits. Both scanners
  fail without a trace, so the dispatch needs no restoration of its own beyond
  the window. The tag scanner and the special scanner use separate encodings
  of their finite state on the shared state lane.\<close>

fun html_token_pick :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow>
    (special_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> special_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> scalar list \<Rightarrow> ('i,'a,scalar) phrase" where
  "html_token_pick i j u pt gt ps gs dec (c # d # _) =
     (if c = scalar_of 60 \<and> d = scalar_of 47 then tag_scan i j u pt gt dec True
      else if c = scalar_of 60 \<and> ascii_alpha d then tag_scan i j u pt gt dec False
      else special_phrase i j u ps gs dec)"
| "html_token_pick i j u pt gt ps gs dec _ = special_phrase i j u ps gs dec"

rtg_fragment html_token_phrase :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> (tag_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> tag_state) \<Rightarrow>
    (special_state \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> special_state) \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a,scalar) phrase" where
  "html_token_phrase i j u pt gt ps gs dec" ::=
    bind_top "window i 2" "w" (\<open>html_token_pick i j u pt gt ps gs dec (map dec w)\<close>)
rtg_end

end
