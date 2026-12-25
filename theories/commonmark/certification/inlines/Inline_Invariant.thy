theory Inline_Invariant
  imports CommonMark_Grammar.Inline_Pass Bracket_Stack_Grouping Inline_Lexical_Step_Correct Lexer_Suffix
    Inline_Wrap_Correct Delimiter_Resolution_Correct
begin

section \<open>One input credit per unconsumed scalar\<close>

type_synonym i_configuration = "scalar option \<times> source \<times> piece list \<times> cvi_bracket list"

locale inline_room =
  fixes base :: source and rs :: references and n :: nat
  assumes space: "8192 * (length base + 1) \<le> n" and defs: "length (ref_tape rs) \<le> n"
begin

abbreviation archive where "archive \<equiv> ref_tape rs"

definition held :: "source \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow> clock_cell list \<Rightarrow> b_cell list \<Rightarrow> bool" where
  "held xs acc st ws zs \<longleftrightarrow> clock_on base st xs ws \<and> grouped rs acc st zs \<and>
    length st + length xs \<le> length base \<and> length zs + 3100 * length xs \<le> 3100 * length base"

fun i_post :: "i_configuration \<Rightarrow> in_store \<Rightarrow> bool" where
  "i_post (q,xs,acc,st) u \<longleftrightarrow> (\<exists>ws zs. u = i_live xs q archive ws zs \<and> held xs acc st ws zs)"

definition arrives :: "in_phrase \<Rightarrow> in_store \<Rightarrow> i_configuration \<Rightarrow> bool" where
  "arrives p s cfg \<longleftrightarrow> (\<exists>u. derives n p s [] u \<and> i_post cfg u)"

lemma arrival:
  assumes "derives n p s [] (i_live xs q archive ws zs)" "held xs acc st ws zs"
  shows "arrives p s (q,xs,acc,st)"
  using assms unfolding arrives_def by (simp only: i_post.simps; blast)

lemma before_arrival:
  "derives n a s [] t \<Longrightarrow> arrives b t cfg \<Longrightarrow> arrives (a ;; b) s cfg"
  unfolding arrives_def by (blast intro: derives_seq0)

lemma observe_arrival:
  "arrives (p (peek s)) s cfg \<Longrightarrow> arrives (Predict p) s cfg"
  unfolding arrives_def by (blast intro: derives.inspect)

lemma i_positive: "0<n" "4000\<le>n" "3100 * length base \<le> n" using space by simp_all

lemma held_sizes:
  assumes "held xs acc st ws zs"
  shows "32 * length xs \<le> n" "length ws \<le> n" "length zs \<le> n" "2 * length zs \<le> n"
proof -
  have c: "clock_on base st xs ws" and l: "length st + length xs \<le> length base"
    and z: "length zs + 3100 * length xs \<le> 3100 * length base" using assms unfolding held_def by blast+
  show "32 * length xs \<le> n" using l space by (simp add: distrib_left; linarith)
  show "length ws \<le> n" using l space clock_bound[OF c] by (simp add: distrib_left; linarith)
  show "length zs \<le> n" using z i_positive(3) by simp
  show "2 * length zs \<le> n" using z space by (simp add: distrib_left; linarith)
qed

lemma ordinary_step:
  assumes inv: "held (c#xs) acc st ws zs" and lex: "cvi_lex q (c#xs) = (ps,p,rest)"
  shows "arrives i_ordinary (i_live (c#xs) q archive ws zs) (p,rest,rev ps @ acc,st)"
proof -
  obtain w where cells: "pieces_on rs ps w" and size: "length w \<le> 32 * (length (c#xs) - length rest)"
    and run: "derives n i_lex (i_live (c#xs) q archive ws zs) [] (i_at rest p archive ws zs w)"
    by (rule i_lex_derives[OF held_sizes(1)[OF inv] lex])
  have c: "clock_on base st (c#xs) ws" and g: "grouped rs acc st zs"
    and a: "length st + length (c#xs) \<le> length base" and b: "length zs + 3100 * length (c#xs) \<le> 3100 * length base"
    using inv unfolding held_def by blast+
  have short: "length rest < length (c#xs)" using cvi_lex_length[of "c#xs" q] lex by simp
  have len: "length zs + length w \<le> n" using b size space short by (simp add: distrib_left; linarith)
  have out: "held rest (rev ps @ acc) st ws (b_word w @ zs)"
    unfolding held_def by (intro conjI clock_advance[OF c cvi_lex_suffix[OF lex]] grouped_add[OF g cells])
       (use a b short size in \<open>simp_all; linarith\<close>)+
  show ?thesis unfolding i_ordinary_def by (rule arrival[OF derives_seq0[OF run use_b_derives[OF b_join_derives[OF len]]] out])
qed

lemma begin_step:
  assumes inv: "held (pre @ xs) acc st ws zs" and size: "length pre = (if img then 2 else 1)"
  shows "arrives (i_begin img) (i_live (pre @ xs) q archive ws zs)
    (Some cvi_lbr,xs,[],Bracket img True xs acc#st)"
proof -
  have c: "clock_on base st (pre@xs) ws" and g: "grouped rs acc st zs"
    and a: "length st + length (pre@xs) \<le> length base" and b: "length zs + 3100 * length (pre@xs) \<le> 3100 * length base"
    using inv unfolding held_def by blast+
  have m: "0 < length pre" using size by simp
  have c': "clock_on base st xs ws" by (rule clock_advance[OF c]) blast
  have room: "length base + 4000 * Suc (length st) \<le> n" using a space by (simp add: distrib_left; linarith)
  have len: "length zs < n" using b space by (simp add: distrib_left; linarith)
  obtain v where run: "derives n ck_open (clock xs ws) [] (clock xs v)"
    and mark: "clock_on base (Bracket img True xs acc # st) xs v" by (rule clock_open[OF c' room])
  have out: "held xs [] (Bracket img True xs acc#st) v (BO img True # zs)"
    unfolding held_def by (intro conjI mark grouped_open[OF g]) (use a b m in \<open>simp_all; linarith\<close>)+
  show ?thesis unfolding i_begin_def cvi_lbr_def
    by (rule arrival[OF derives_seq0[OF i_eat_blank[OF i_positive(1) size]
       derives_seq0[OF i_push_marker[OF len] i_clock_blank[OF run]]] out])
qed

end

end
