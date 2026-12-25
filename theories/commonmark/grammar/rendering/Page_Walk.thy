theory Page_Walk
  imports Page_Bank
begin

fun pg_print_lane :: "unit channel \<Rightarrow> page_lane" where
  "pg_print_lane (Inl Defs) = pg_archive"
| "pg_print_lane x = PgPrint x"

rtg_fragment page_walk :: "page_phrase" where
  "page_walk" ::=
    \<open>drain PgOut (PgPrint (Inl Events))\<close>
    \<open>relocate pg_print_lane pg_put pg_get
      (render_packets :: (unit channel, unit symbol,scalar) phrase)\<close>
rtg_end

end
