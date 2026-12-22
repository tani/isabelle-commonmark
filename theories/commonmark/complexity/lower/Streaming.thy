theory Streaming
  imports Backtick_Runs
begin

section \<open>Space before the last input scalar\<close>

abbreviation letters where "letters \<equiv> {a,scalar_of 100}"
definition chunk where "chunk w = [a,b,a] @ w"

lemma plain_letters:
 "set w \<subseteq> letters \<Longrightarrow> emits [] w w"
proof (induction w)
 case Nil then show ?case by (simp add: emit_empty)
next
 case (Cons x xs)
 have h: "emits [] xs xs" using Cons by auto
 have hx: "x\<in>letters" using Cons by auto
 show ?case
  apply (rule emit_step[where u="[x]" and v=xs and x="Text [x]" and p="Some x" and t=xs, unfolded append_Cons append_Nil])
    apply simp
    using hx apply (simp only: insert_iff empty_iff; elim disjE; simp add: cvi_move_Cons cvi_lex_def cvi_text_def cvi_defs nums)
   using hx apply (auto simp: event_text_def nums)[1]
  apply (rule h)
  done
qed

lemma close_letters: "set w \<subseteq> letters \<Longrightarrow>
 cvi_close_run 1 acc (w @ s) = cvi_close_run 1 (rev w @ acc) s"
 by (induction w arbitrary: acc) (auto simp: cvi_tick_def)

lemma stream_derivations:
 assumes "set w \<subseteq> letters"
 shows "commonmark (chunk w @ [a]) (para (a#b#a#w@[a]))"
       "commonmark (chunk w @ [b]) (para (a#marked (a#w)))"
proof -
 have cl: "simple w" using assms by (auto simp: simple_def)
 have e: "emits [] (a#w@[a]) (a#w@[a])" by (rule plain_letters) (use assms in auto)
 have m: "cvi_close_run (Suc 0) [] (a#w@[a]) = None"
   using close_letters[of "a#w@[a]" "[]" "[]"] assms by auto
 note h = emit_ticks[OF m e]
 show "commonmark (chunk w @ [a]) (para (a#b#a#w@[a]))"
   using commonmark_emit[OF plain_block emit_a[OF h]] cl by (simp add: chunk_def)
 have hit: "cvi_close_run (Suc 0) [] (a#w@[b]) = Some (a#w,[])"
   using close_letters[of "a#w" "[]" "[b]"] assms by (simp add: cvi_tick_def Let_def)
 have h2: "emits [] (replicate (Suc 0) b @ a#w@[b]) (marked (a#w) @ [])"
   by (rule emit_code[OF hit _ emit_empty]) (simp add: cl)
 show "commonmark (chunk w @ [b]) (para (a#marked (a#w)))"
   using commonmark_emit[OF plain_block emit_a[OF h2]] cl by (simp add: chunk_def)
qed

lemma stream_outputs:
 assumes "set w \<subseteq> letters"
 shows "convert (chunk w @ [a]) = para (a#b#a#w@[a])"
       "convert (chunk w @ [b]) = para (a#marked (a#w))"
  using stream_derivations[OF assms] by (simp_all add: commonmark_convert)

text \<open>A streaming computation factors at each cut into an already printed word
and a continuation depending only on the internal configuration. We allow
arbitrary computation between input symbols and even knowledge of total length.\<close>
theorem streaming_states:
 fixes state :: "source \<Rightarrow> 'q"
 assumes stream: "\<And>w x. set w \<subseteq> letters \<Longrightarrow> length w = n \<Longrightarrow> x \<in> {a,b} \<Longrightarrow>
  convert (chunk w @ [x]) = out w @ finish (state w) x"
 shows "card (state ` {w. set w \<subseteq> letters \<and> length w = n}) = 2^n"
proof -
 let ?W = "{w. set w \<subseteq> letters \<and> length w = n}"
 have sh: "length (out w) \<le> 4" if "w\<in>?W" for w
 proof (rule ccontr)
   assume h: "\<not> length (out w) \<le> 4"
   have t: "take 5 (convert (chunk w @ [a])) = take 5 (convert (chunk w @ [b]))"
     using that h by (simp add: stream take_append)
   then show False using that by (simp add: stream_outputs para_def marked_def ascii_def take_Cons drop_Cons)
 qed
 have inj: "inj_on state ?W"
 proof (rule inj_onI)
  fix u v assume u: "u\<in>?W" and v: "v\<in>?W" and eq: "state u = state v"
  have d: "\<And>w. w\<in>?W \<Longrightarrow> drop 4 (convert (chunk w@[a])) =
    drop (4-length (out w)) (finish (state w) a)"
    using sh by (simp add: stream drop_append)
  have len: "length (convert (chunk u@[a])) = length (convert (chunk v@[a]))"
    using u v by (simp add: stream_outputs para_def)
  have l: "length (out u) = length (out v)" using len u v by (simp add: stream eq)
  have "drop 4 (convert (chunk u@[a])) = drop 4 (convert (chunk v@[a]))"
    by (simp only: d[OF u] d[OF v] eq l)
  with u v show "u=v" by (simp add: stream_outputs para_def ascii_def take_Cons drop_Cons)
 qed
 show ?thesis by (simp add: card_image[OF inj] card_lists_length_eq numeral_2_eq_2)
qed

text \<open>The state before the last scalar includes all private storage.
Its capacity is measured by the number of distinguishable configurations.
This permits an output tape that cannot be read back.\<close>
theorem stream_bits:
 fixes state :: "source \<Rightarrow> 'q"
 assumes stream: "\<And>u v. length u = n+3 \<Longrightarrow> length v = 1 \<Longrightarrow>
    convert (u@v) = out u @ finish (state u) v"
 and cap: "card (state ` {s. length s = n+3}) \<le> 2^r"
 shows "n \<le> r"
proof -
 have st: "\<And>w x. set w \<subseteq> letters \<Longrightarrow> length w = n \<Longrightarrow> x\<in>{a,b} \<Longrightarrow>
    convert (chunk w @ [x]) = out (chunk w) @ finish (state (chunk w)) [x]"
   by (rule stream) (auto simp: chunk_def)
 have c: "card ((\<lambda>w. state (chunk w)) ` {w. set w \<subseteq> letters \<and> length w=n}) = 2^n"
   by (rule streaming_states[where finish="\<lambda>q x. finish q [x]" and out="\<lambda>w. out (chunk w)"]) (rule st)
 have f: "finite {s::source. length s=n+3}"
   using finite_lists_length_eq[of "UNIV::scalar set" "n+3"] by simp
 have "2^n \<le> (2::nat)^r" by (rule order_trans[OF _ cap], subst c[symmetric],
      rule card_mono[OF finite_imageI[OF f]]) (auto simp: chunk_def)
 then show ?thesis by simp
qed

subsection \<open>The same statements for the specification\<close>

theorem stream_outputs_spec:
 assumes "set w \<subseteq> letters"
 shows "commonmark (chunk w @ [a]) (para (a#b#a#w@[a]))"
       "commonmark (chunk w @ [b]) (para (a#marked (a#w)))"
  using stream_derivations[OF assms] by simp_all

theorem streaming_states_spec:
 fixes state :: "source \<Rightarrow> 'q"
 assumes stream: "\<And>w x. set w \<subseteq> letters \<Longrightarrow> length w = n \<Longrightarrow> x \<in> {a,b} \<Longrightarrow>
  commonmark (chunk w @ [x]) (out w @ finish (state w) x)"
 shows "card (state ` {w. set w \<subseteq> letters \<and> length w = n}) = 2^n"
  by (rule streaming_states[where state=state and out=out and finish=finish, OF stream[unfolded commonmark_convert]])

theorem stream_bits_spec:
 fixes state :: "source \<Rightarrow> 'q"
 assumes stream: "\<And>u v. length u = n+3 \<Longrightarrow> length v = 1 \<Longrightarrow>
    commonmark (u@v) (out u @ finish (state u) v)"
 and cap: "card (state ` {s. length s = n+3}) \<le> 2^r"
 shows "n \<le> r"
  by (rule stream_bits[where state=state and out=out and finish=finish, OF stream[unfolded commonmark_convert] cap])

end
