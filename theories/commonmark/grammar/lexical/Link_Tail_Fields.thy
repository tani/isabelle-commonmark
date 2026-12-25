theory Link_Tail_Fields
  imports Link_Tail_Search Entity RTG.RTG_Syntax
begin

abbreviation ft_fields :: "source \<Rightarrow> ref_symbol list \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> ft_store" where
  "ft_fields xs ar d t k \<equiv> ft_at (tl_at xs d t k [] [] [] [] [] []) ar [] [] [] []"

rtg_fragment ft_direct_fields :: "ft_phrase" where
  "ft_direct_fields" ::=
    (\<open>drain (FtTL TlDest) (FtTL TlWork)\<close>
     \<open>translate (FtTL TlWork) (FtTL TlDest) ft_scalar Inl\<close>)
    (\<open>drain (FtTL TlTitle) (FtTL TlWork)\<close>
     \<open>translate (FtTL TlWork) (FtTL TlTitle) ft_scalar Inl\<close>)
    \<open>clear_stack (FtTL TlFlag)\<close>
rtg_end

fun ft_key_scalar :: "ft_cell \<Rightarrow> ft_cell list" where
  "ft_key_scalar (Inr (KeyChar c)) = [Inl c]"
| "ft_key_scalar _ = []"

rtg_fragment ft_cite_fields :: "ft_phrase" where
  "ft_cite_fields" ::=
    \<open>route FtKey (FtTL TlWork) ft_key_scalar\<close>
    \<open>drain (FtTL TlWork) (FtTL TlKey)\<close>
    \<open>clear_stack FtHit\<close>
rtg_end

end
