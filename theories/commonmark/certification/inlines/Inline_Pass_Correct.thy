theory Inline_Pass_Correct
  imports Closing_Brackets Inline_Dispatch Inline_Iteration
begin

section \<open>The complete field transducer\<close>

theorem inline_field_derives:
  assumes len: "8192 * (length xs + 1) \<le> n" and ar: "length (ref_tape rs) \<le> n"
  obtains out w where "cvi_field rs xs out" "paints rs w out" "length w \<le> 6200 * length xs"
    "derives n inline_field (i_live xs None (ref_tape rs) [] []) []
       (i_at [] None (ref_tape rs) [] [] (finished w))"
proof -
  interpret inline_room xs rs n by unfold_locales (rule len, rule ar)
  show thesis by (rule field_iteration[OF dispatch_step[OF matched_close] that])
qed

end
