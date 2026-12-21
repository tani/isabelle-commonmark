theory CM_Tape_Page_Field
  imports CM_Tape_Page
begin

fun pg_is_char where
  "pg_is_char (PgWord (PChar c)) = True" | "pg_is_char _ = False"

fun pg_unchar where
  "pg_unchar (PgWord (PChar c)) = [pg_char c]" | "pg_unchar _ = []"

fun pg_normal where
  "pg_normal (PgInner (IStack (BP (DoneCell a)))) = map pg_put (normal_part a)"
| "pg_normal _ = []"

definition page_field :: page_script where
  "page_field = ((Toss PgPlan ;; scan_while PgPlan PgBack pg_is_char ;; Toss PgPlan ;;
    route PgBack pg_src pg_unchar) ;; relocate PgField PgInner pg_inner inline_field ;;
    route pg_done PgOut pg_normal)"

end
