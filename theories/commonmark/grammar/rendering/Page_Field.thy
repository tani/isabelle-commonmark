theory Page_Field
  imports Page_Bank
begin

fun pg_is_char where
  "pg_is_char (PgWord (PChar c)) = True" | "pg_is_char _ = False"

fun pg_unchar where
  "pg_unchar (PgWord (PChar c)) = [pg_char c]" | "pg_unchar _ = []"

fun pg_normal where
  "pg_normal (PgInner (IStack (BP (DoneCell a)))) = map pg_put (normal_part a)"
| "pg_normal _ = []"

abbreviation field_input :: page_phrase where
  "field_input \<equiv> (Discard PgPlan ;; scan_while PgPlan PgBack pg_is_char ;; Discard PgPlan ;;
    route PgBack pg_src pg_unchar)"

abbreviation field_output :: page_phrase where
  "field_output \<equiv> route pg_done PgOut pg_normal"

rtg_fragment page_field :: "page_phrase" where
  "page_field" ::=
    field_input
    \<open>relocate PgField PgInner pg_inner inline_field\<close>
    field_output
rtg_end

end
