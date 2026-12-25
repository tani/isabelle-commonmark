theory UTF16
  imports Unicode_Scalar
begin

section \<open>UTF-16 boundary conversions\<close>

text \<open>
  The JVM (\<open>String\<close>/\<open>char\<close>) and JavaScript (\<open>String\<close>/\<open>charCodeAt\<close>) both expose text as a
  sequence of 16-bit UTF-16 code units.  At that boundary a code unit is represented by a
  natural number.  Decoding is total: unpaired surrogates and values that are not 16-bit
  units become U+FFFD.  U+0000 is an ordinary scalar here;
  its later replacement belongs to normalization.  Encoding writes supplementary scalars
  as surrogate pairs.
\<close>

definition hi_surrogate :: "nat \<Rightarrow> bool" where
  "hi_surrogate u \<longleftrightarrow> 55296 \<le> u \<and> u < 56320"  \<comment> \<open>U+D800 .. U+DBFF\<close>

definition lo_surrogate :: "nat \<Rightarrow> bool" where
  "lo_surrogate u \<longleftrightarrow> 56320 \<le> u \<and> u < 57344"  \<comment> \<open>U+DC00 .. U+DFFF\<close>

text \<open>A lone code unit: values above 16 bits and surrogates (checked by \<open>scalar_of\<close>) become U+FFFD.\<close>

definition unit_scalar :: "nat \<Rightarrow> scalar" where
  "unit_scalar u = scalar_of (if u < 65536 then u else 65533)"

text \<open>The scalar denoted by a high/low surrogate pair.\<close>

definition pair_scalar :: "nat \<Rightarrow> nat \<Rightarrow> scalar" where
  "pair_scalar h l = scalar_of (65536 + (h - 55296) * 1024 + (l - 56320))"

fun decode_utf16 :: "nat list \<Rightarrow> source" where
  "decode_utf16 [] = []"
| "decode_utf16 [u] = [unit_scalar u]"
| "decode_utf16 (u # v # vs) =
    (if hi_surrogate u \<and> lo_surrogate v
     then pair_scalar u v # decode_utf16 vs
     else unit_scalar u # decode_utf16 (v # vs))"

definition encode_scalar :: "scalar \<Rightarrow> nat list" where
  "encode_scalar c =
    (let n = point c
     in if n < 65536 then [n]
        else [55296 + (n - 65536) div 1024, 56320 + (n - 65536) mod 1024])"

definition encode_utf16 :: "source \<Rightarrow> nat list" where
  "encode_utf16 xs = concat (map encode_scalar xs)"

subsection \<open>Decoding\<close>

lemma scalar_of_invalid:
  assumes "\<not> scalar_valid n"
  shows "scalar_of n = scalar_of 65533"
proof -
  have "scalar_valid 65533" by (simp add: scalar_valid_def)
  with assms show ?thesis by (simp add: point_inject[symmetric] point_scalar_of)
qed

lemma decode_utf16_unit_cons:
  assumes "\<not> (hi_surrogate u \<and> (case us of v # _ \<Rightarrow> lo_surrogate v | [] \<Rightarrow> False))"
  shows "decode_utf16 (u # us) = unit_scalar u # decode_utf16 us"
  using assms by (cases us) auto

lemma decode_utf16_pair_cons:
  "hi_surrogate u \<Longrightarrow> lo_surrogate v \<Longrightarrow>
   decode_utf16 (u # v # vs) = pair_scalar u v # decode_utf16 vs"
  by simp

lemma decode_utf16_append_complete:
  "(\<forall>u \<in> set us. \<not> hi_surrogate u) \<Longrightarrow>
   decode_utf16 (us @ vs) = map unit_scalar us @ decode_utf16 vs"
proof (induction us)
  case Nil
  then show ?case by simp
next
  case (Cons u us)
  then have "\<not> hi_surrogate u" by simp
  then have "decode_utf16 (u # (us @ vs)) = unit_scalar u # decode_utf16 (us @ vs)"
    by (intro decode_utf16_unit_cons) simp
  with Cons show ?case by simp
qed

lemma length_decode_utf16: "length (decode_utf16 us) \<le> length us"
  by (induction us rule: decode_utf16.induct) auto

lemma decode_utf16_nul: "decode_utf16 [0] = [scalar_of 0]"
  by (simp add: unit_scalar_def)

lemma decode_utf16_bmp:
  "u < 55296 \<or> (57344 \<le> u \<and> u < 65536) \<Longrightarrow> decode_utf16 [u] = [scalar_of u]"
  by (auto simp: unit_scalar_def)

lemma decode_utf16_lone_surrogate:
  "hi_surrogate u \<or> lo_surrogate u \<Longrightarrow> decode_utf16 [u] = [scalar_of 65533]"
  by (auto simp: unit_scalar_def hi_surrogate_def lo_surrogate_def scalar_valid_def
      intro!: scalar_of_invalid)

lemma decode_utf16_oversize:
  "65535 < u \<Longrightarrow> decode_utf16 [u] = [scalar_of 65533]"
  by (simp add: unit_scalar_def)

subsection \<open>Scalars of encoded units\<close>

lemma point_bounds:
  "point c \<le> 1114111" "point c < 55296 \<or> 57344 \<le> point c"
  using point_valid[of c] by (simp_all add: scalar_valid_def)

subsection \<open>Encoding\<close>

lemma encode_utf16_simps [simp]:
  "encode_utf16 [] = []"
  "encode_utf16 (c # cs) = encode_scalar c @ encode_utf16 cs"
  "encode_utf16 (xs @ ys) = encode_utf16 xs @ encode_utf16 ys"
  by (simp_all add: encode_utf16_def)

lemma encode_scalar_units:
  "u \<in> set (encode_scalar c) \<Longrightarrow> u < 65536"
  using point_bounds[of c] by (auto simp: encode_scalar_def Let_def split: if_splits)

lemma encode_utf16_units: "u \<in> set (encode_utf16 xs) \<Longrightarrow> u < 65536"
  by (auto simp: encode_utf16_def dest: encode_scalar_units)

lemma length_encode_scalar: "length (encode_scalar c) \<le> 2"
  by (simp add: encode_scalar_def Let_def)

lemma length_encode_utf16: "length (encode_utf16 xs) \<le> 2 * length xs"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons c xs)
  then show ?case using length_encode_scalar[of c] by simp
qed

lemma encode_scalar_bmp: "point c < 65536 \<Longrightarrow> encode_scalar c = [point c]"
  by (simp add: encode_scalar_def)

lemma encode_scalar_supplementary:
  "65536 \<le> point c \<Longrightarrow>
   encode_scalar c = [55296 + (point c - 65536) div 1024, 56320 + (point c - 65536) mod 1024]"
  by (simp add: encode_scalar_def Let_def)

subsection \<open>Round trip\<close>

lemma decode_encode_scalar:
  "decode_utf16 (encode_scalar c @ us) = c # decode_utf16 us"
proof (cases "point c < 65536")
  case True
  then have enc: "encode_scalar c = [point c]" by (rule encode_scalar_bmp)
  from point_bounds[of c] have "\<not> hi_surrogate (point c)"
    by (auto simp: hi_surrogate_def)
  then have "decode_utf16 (point c # us) = unit_scalar (point c) # decode_utf16 us"
    by (intro decode_utf16_unit_cons) simp
  with True enc show ?thesis by (simp add: unit_scalar_def)
next
  case False
  define n where "n = point c"
  define h where "h = 55296 + (n - 65536) div 1024"
  define l where "l = 56320 + (n - 65536) mod 1024"
  have n: "65536 \<le> n" "n \<le> 1114111" using False point_bounds[of c] unfolding n_def by auto
  have enc: "encode_scalar c = [h, l]"
    using False by (simp add: encode_scalar_supplementary n_def h_def l_def)
  have hh: "hi_surrogate h" using n by (simp add: hi_surrogate_def h_def)
  have ll: "lo_surrogate l" by (simp add: lo_surrogate_def l_def)
  have "pair_scalar h l = scalar_of n"
  proof -
    have "65536 + (h - 55296) * 1024 + (l - 56320) = n"
      using n by (simp add: h_def l_def)
    then show ?thesis by (simp add: pair_scalar_def)
  qed
  then show ?thesis using enc hh ll by (simp add: n_def)
qed

lemma decode_utf16_encode_append:
  "decode_utf16 (encode_utf16 xs @ us) = xs @ decode_utf16 us"
  by (induction xs) (simp_all add: decode_encode_scalar)

theorem decode_encode_utf16 [simp]: "decode_utf16 (encode_utf16 xs) = xs"
  using decode_utf16_encode_append[of xs "[]"] by simp

corollary encode_utf16_inj: "encode_utf16 xs = encode_utf16 ys \<Longrightarrow> xs = ys"
  by (metis decode_encode_utf16)

corollary decode_encode_decode_utf16 [simp]:
  "decode_utf16 (encode_utf16 (decode_utf16 us)) = decode_utf16 us"
  by simp

text \<open>Decoding is total on arbitrary unit sequences; re-encoding its result is well-formed UTF-16.\<close>

corollary encode_decode_utf16_unit_bound:
  "u \<in> set (encode_utf16 (decode_utf16 us)) \<Longrightarrow> u < 65536"
  by (rule encode_utf16_units)

subsection \<open>Stack-safe transport for long strings\<close>

definition decode_acc :: "nat list \<Rightarrow> source \<Rightarrow> source" where
  "decode_acc us acc = rev acc @ decode_utf16 us"

lemma decode_acc_code [code]:
  "decode_acc [] acc = rev acc"
  "decode_acc [u] acc = rev (unit_scalar u # acc)"
  "decode_acc (u # v # vs) acc =
    (if hi_surrogate u \<and> lo_surrogate v
     then decode_acc vs (pair_scalar u v # acc)
     else decode_acc (v # vs) (unit_scalar u # acc))"
  by (simp_all add: decode_acc_def)

declare [[code drop: decode_utf16]]
lemma decode_utf16_code [code]: "decode_utf16 us = decode_acc us []"
  by (simp add: decode_acc_def)

subsection \<open>Concrete cases\<close>

lemma "decode_utf16 [55357, 56832] = [scalar_of 128512]"
  by (simp add: pair_scalar_def hi_surrogate_def lo_surrogate_def)

lemma "decode_utf16 [55357, 65] = [scalar_of 65533, scalar_of 65]"
  by (simp add: unit_scalar_def hi_surrogate_def lo_surrogate_def scalar_of_invalid
      scalar_valid_def)

lemma "decode_utf16 [56832, 55357] = [scalar_of 65533, scalar_of 65533]"
  by (simp add: unit_scalar_def hi_surrogate_def lo_surrogate_def scalar_of_invalid
      scalar_valid_def)

lemma "encode_utf16 [scalar_of 0, scalar_of 128512] = [0, 55357, 56832]"
  by (simp add: encode_scalar_def Let_def point_scalar_of scalar_valid_def)

end
