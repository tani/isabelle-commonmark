theory Single_Pass_Memory
  imports CommonMark_Lower.Streaming
begin

section \<open>Memory of a single left-to-right pass\<close>

text \<open>A single-pass converter for sources of length N splits its result, at
  every cut of the source, into the word already printed and a continuation
  that depends only on the stored state and the unread suffix. The output is
  write-only. The state may depend on N, and the time between two input
  symbols is not restricted, so lower bounds for this model are strong. The
  capacity r counts bits: at each cut there are at most 2^r reachable states.\<close>

definition single_pass ::
  "(source \<Rightarrow> 'q) \<Rightarrow> (source \<Rightarrow> html) \<Rightarrow> ('q \<Rightarrow> source \<Rightarrow> html) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "single_pass state out finish N r \<longleftrightarrow>
     (\<forall>u v. length u + length v = N \<longrightarrow> commonmark (u @ v) (out u @ finish (state u) v)) \<and>
     (\<forall>m\<le>N. card (state ` {u. length u = m}) \<le> 2^r)"

theorem single_pass_lower:
  assumes "single_pass state out finish N r"
  shows "N \<le> r + 4"
proof (cases "4 \<le> N")
  case True
  let ?n = "N - 4"
  have cut: "?n + 3 + 1 = N" "?n + 3 \<le> N" using True by simp_all
  have "?n \<le> r"
  proof (rule stream_bits_spec[where state=state and out=out and finish=finish])
    fix u v :: source assume "length u = ?n + 3" "length v = 1"
    then have "length u + length v = N" using cut(1) by simp
    then show "commonmark (u @ v) (out u @ finish (state u) v)"
      using assms unfolding single_pass_def by blast
  next
    show "card (state ` {s. length s = ?n + 3}) \<le> 2^r"
      using assms cut(2) unfolding single_pass_def by blast
  qed
  then show ?thesis by simp
qed simp

text \<open>Storing the prefix read so far is enough. A scalar value takes 21 bits.
  The continuation can be computed by the linear-space machine of the
  grammar once the source is complete.\<close>

lemma scalar_card: "card (UNIV :: scalar set) \<le> 2^21"
proof -
  have "card (UNIV :: scalar set) = card (range point)"
    by (rule card_image[symmetric]) (simp add: inj_on_def point_inject)
  also have "\<dots> \<le> card {..<2^21::nat}"
  proof (rule card_mono)
    have "point c < 2^21" for c using point_valid[of c] by (simp add: scalar_valid_def)
    then show "range point \<subseteq> {..<2^21}" by auto
  qed simp
  finally show ?thesis by simp
qed

theorem single_pass_upper:
  "single_pass (\<lambda>u. u) (\<lambda>_. []) (\<lambda>u v. convert (u @ v)) N (21 * N)"
  unfolding single_pass_def
proof (intro conjI allI impI)
  fix u v :: source
  show "commonmark (u @ v) ([] @ convert (u @ v))" by (simp add: commonmark_convert)
next
  fix m assume m: "m \<le> N"
  have "card ((\<lambda>u. u) ` {u::source. length u = m}) = card (UNIV :: scalar set)^m"
    using card_lists_length_eq[of "UNIV :: scalar set" m] by simp
  also have "\<dots> \<le> (2^21)^m" by (rule power_mono[OF scalar_card]) simp
  also have "\<dots> = 2^(21*m)" by (simp only: power_mult)
  also have "\<dots> \<le> 2^(21*N)" by (rule power_increasing) (use m in simp_all)
  finally show "card ((\<lambda>u. u) ` {u::source. length u = m}) \<le> 2^(21*N)" .
qed

end
