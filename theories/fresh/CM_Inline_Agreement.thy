theory CM_Inline_Agreement
  imports CM_Inline_Close CM_Inline_Dispatch CM_Inline_Iteration
begin

section \<open>The complete field transducer\<close>

theorem inline_field_runs:
  assumes len: "8192 * (length xs + 1) \<le> n" and ar: "length (ref_tape rs) \<le> n"
  obtains w where "paints rs w (parse_inlines rs xs)" "length w \<le> 6200 * length xs"
    "runs n inline_field (i_live xs None (ref_tape rs) [] []) []
       (i_at [] None (ref_tape rs) [] [] (finished w))"
proof -
  interpret inline_room xs rs n by unfold_locales (rule len, rule ar)
  show thesis by (rule field_iteration[OF dispatch_step[OF matched_close] that])
qed

end
