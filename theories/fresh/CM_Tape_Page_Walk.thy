theory CM_Tape_Page_Walk
  imports CM_Tape_Page
begin

fun pg_print_lane :: "unit channel \<Rightarrow> page_lane" where
  "pg_print_lane (Inl Defs) = pg_archive"
| "pg_print_lane x = PgPrint x"

definition page_walk :: page_script where
  "page_walk = (drain PgOut (PgPrint (Inl Events)) ;;
    relocate pg_print_lane pg_put pg_get (render_packets :: (unit channel, unit symbol) script))"

end
