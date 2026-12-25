theory Inline_Lexical_Step_Correct
  imports CommonMark_Grammar.Inline_Lexical_Step CommonMark_Lexical.Lexeme_Dispatch_Correct Shortcut_Clock
begin

lemma i_lex_derives:
  assumes len: "32 * length (c#xs) \<le> n" and lex: "cvi_lex q (c#xs) = (ps,p,rest)"
  obtains w where "pieces_on rs ps w" "length w \<le> 32 * (length (c#xs) - length rest)"
    "derives n i_lex (i_live (c#xs) q ar ws zs) [] (i_at rest p ar ws zs w)"
proof -
  obtain w where cells: "pieces_on rs ps w" and size: "length w \<le> 32 * (length (c#xs) - length rest)"
    and run: "derives n lex_one (lx_at (c#xs) q []) [] (lx_at rest p w)"
    using lex_one_derives[OF len lex] by blast
  let ?mid = "(i_live rest p ar ws zs)(i_tmp := rev (map i_piece w))"
  have lift: "derives n (use_lx lex_one) (i_live (c#xs) q ar ws zs) [] ?mid"
  proof (rule relocate_shared[where f=IL and enc=i_lx and dec=i_get_lx, OF i_inj(1) i_decode_l run])
    show "i_live (c#xs) q ar ws zs (IL i) = map i_lx (lx_at (c#xs) q [] i)" for i
      by (cases i; cases q; simp add: i_full_def)
    show "?mid (IL i) = map i_lx (lx_at rest p w i)" for i
      by (cases i; cases p; simp add: i_full_def rev_map)
    show "?mid j = i_live (c#xs) q ar ws zs j" if other: "\<And>i. j \<noteq> IL i" for j
    proof -
      have "j \<noteq> i_src" "j \<noteq> i_prev" "j \<noteq> i_tmp"
        using other[of LSrc] other[of LPrev] other[of LOut] by simp_all
      then show ?thesis by (simp add: i_full_def)
    qed
  qed
  have cap: "length w \<le> n" using size len by arith
  have eq: "?mid(i_tmp := [], i_now := rev (?mid i_tmp) @ ?mid i_now) = i_at rest p ar ws zs w"
    by (rule ext; simp add: i_full_def)
  have drain: "derives n (drain i_tmp i_now) ?mid [] (i_at rest p ar ws zs w)"
    using drain_derives[where src=i_tmp and dst=i_now and s="?mid" and n=n] cap eq by simp
  have combined: "derives n i_lex (i_live (c#xs) q ar ws zs) [] (i_at rest p ar ws zs w)"
    using derives.seq[OF lift drain] by (simp add: i_lex_def)
  show thesis by (rule that[OF cells size combined])
qed

end
