theory Opening
  imports Chain Leaf_Extract Lines
begin

section \<open>Markers, leaf kind and material on a single bank\<close>

definition gather_leaf :: chain_phrase where
  "gather_leaf = Predict (\<lambda>v. case v ChControl of
     Some (CReg (Decided c tag)) \<Rightarrow> extract_leaf ChLine ChAux ChTag CChar chain_char (point c) tag
    | _ \<Rightarrow> Silent)"

definition read_opening :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> chain_phrase" where
  "read_opening col ip it = (scan_chain col ip it ;; gather_leaf)"

section \<open>Joining the line stream to the opening bank\<close>

definition pull_opening :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> line_token) \<Rightarrow> (chain_sym \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> chain_sym) \<Rightarrow>
    (chain_lane + 'i,'a,scalar) phrase" where
  "pull_opening inp scr token enc dec = (
     read_line (Inr inp) (Inr scr) (Inl ChLine) token (enc \<circ> CChar) ;;
     relocate Inl enc dec (read_opening 0 False False))"

end
