theory Line_Opening
  imports RTG.RTG_Syntax Opening_Chain Leaf_Extract Line_Extraction
begin

section \<open>Markers, leaf kind and material on a single bank\<close>

rtg_fragment gather_leaf :: chain_phrase where
  "gather_leaf" ::=
    inspect "v" (
      case_top "v ChControl"
        on "Some (CReg (Decided c tag))" (
          \<open>extract_leaf ChLine ChAux ChTag CChar chain_char (point c) tag\<close>)
        on "_" (empty))
  rtg_end

rtg_fragment read_opening :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> chain_phrase" where
  "read_opening col ip it" ::= \<open>scan_chain col ip it\<close> gather_leaf
  rtg_end

section \<open>Joining the line stream to the opening bank\<close>

rtg_fragment pull_opening :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> line_token) \<Rightarrow> (chain_sym \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> chain_sym) \<Rightarrow>
    (chain_lane + 'i,'a,scalar) phrase" where
  "pull_opening inp scr token enc dec" ::=
    \<open>read_line (Inr inp) (Inr scr) (Inl ChLine) token (enc \<circ> CChar)\<close>
    \<open>relocate Inl enc dec (read_opening 0 False False)\<close>
  rtg_end

end
