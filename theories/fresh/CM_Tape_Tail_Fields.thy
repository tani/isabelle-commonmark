theory CM_Tape_Tail_Fields
  imports CM_Tape_Find_Tail CM_Tape_Entity
begin

abbreviation ft_fields :: "source \<Rightarrow> ref_symbol list \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source \<Rightarrow> ft_store" where
  "ft_fields xs ar d t k \<equiv> ft_at (tl_at xs d t k [] [] [] [] [] []) ar [] [] [] []"

definition ft_direct_fields :: ft_script where
  "ft_direct_fields =
    ((drain (FtTL TlDest) (FtTL TlWork) ;;
      translate (FtTL TlWork) (FtTL TlDest) ft_scalar Inl) ;;
     (drain (FtTL TlTitle) (FtTL TlWork) ;;
      translate (FtTL TlWork) (FtTL TlTitle) ft_scalar Inl) ;;
     clear_stack (FtTL TlFlag))"

fun ft_key_scalar :: "ft_cell \<Rightarrow> ft_cell list" where
  "ft_key_scalar (Inr (KeyChar c)) = [Inl c]"
| "ft_key_scalar _ = []"

definition ft_cite_fields :: ft_script where
  "ft_cite_fields =
    (route FtKey (FtTL TlWork) ft_key_scalar ;;
     drain (FtTL TlWork) (FtTL TlKey) ;;
     clear_stack FtHit)"

end
