theory Fence_Close_Agreement
  imports CommonMark_Tape.Tape_Fence_Close CommonMark_Convert.Convert_Blocks
begin

lemma closing_probe_agrees:
  assumes dis: "distinct [i,j,u,v]" and empty: "s j = []" "s v = []"
    and cap: "length (s i) \<le> n" "length (s u) \<le> n"
    and inv: "\<And>x. dec (enc x) = x" and src: "s i = map enc xs"
    and cont: "runs n (k (bc_fence_close c (length (s u)) xs)) s out t"
  shows "runs n (closing_probe i j u v dec c k) s out t"
  by (rule closing_probe_runs[OF dis empty cap])
     (use cont in \<open>simp add: bc_fence_close_def Let_def src takeWhile_map dropWhile_map
         comp_def inv list_all_iff dropWhile_eq_drop[symmetric]\<close>)

end
