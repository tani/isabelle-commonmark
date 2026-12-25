theory Lexeme_Dispatch_Correct
  imports CommonMark_Grammar.Lexeme_Dispatch Lexeme_Angles_Correct Lexeme_Backticks_Correct
    Lexeme_Runs_Correct Lexeme_Literals_Correct
begin

lemma lx_pick_correct:
  assumes len: "32 * length (c # xs) \<le> n"
  shows "lx_correct (lx_pick c) n rs q (c#xs)"
proof -
  have room: "32 \<le> n" and small: "length (c#xs) \<le> n" using len by simp_all
  have def: "lx_pick c = (if c = cvi_tick then lx_ticks else if c = cvi_lt then lx_angles
       else if c = cvi_star \<or> c = cvi_under then lx_runs
       else if horizontal c \<or> c = cvi_lf then lx_blanks else lx_literals)"
    by (simp only: lx_pick_def cvi_defs)
  have branch: "(b \<Longrightarrow> lx_correct a n rs q (c#xs)) \<Longrightarrow> (\<not>b \<Longrightarrow> lx_correct z n rs q (c#xs)) \<Longrightarrow>
      lx_correct (if b then a else z) n rs q (c#xs)" for a b z by (cases b; simp)
  show ?thesis unfolding def
    by (rule branch, rule lx_ticks_correct[OF len room], assumption,
        rule branch, rule lx_angles_correct[OF len room], assumption,
        rule branch, rule lx_runs_correct[OF len room], assumption,
        rule branch, rule lx_blanks_correct[OF small room], assumption,
        rule lx_literals_correct[OF small room]) (simp add: short_supported_def)
qed

theorem lex_one_derives:
  assumes len: "32 * length (c#xs) \<le> n" and lex: "cvi_lex q (c#xs) = (ps,p,rest)"
  obtains w where "pieces_on rs ps w" "length w \<le> 32 * (length (c#xs) - length rest)"
    "derives n lex_one (lx_at (c#xs) q []) [] (lx_at rest p w)"
proof -
  obtain w where cells: "pieces_on rs ps w" and size: "length w \<le> 32 * (length (c#xs) - length rest)"
    and r: "derives n (lx_pick c) (lx_at (c#xs) q []) [] (lx_at rest p w)"
    using lx_pick_correct[OF len, where rs=rs and q=q] lex unfolding lx_correct_def by blast
  show thesis by (rule that[OF cells size], unfold lex_one_def, rule derives.inspect)
    (simp add: peek_def r)
qed

end
