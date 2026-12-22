theory Convert_Decode
  imports CommonMark_Base.Vocabulary
begin

section \<open>Converter stage: escapes, entities, label keys, first definition\<close>

text \<open>Scalar constants used by the lexer.\<close>

definition dc_amp :: scalar where "dc_amp = scalar_of 38"
definition dc_hash :: scalar where "dc_hash = scalar_of 35"
definition dc_semi :: scalar where "dc_semi = scalar_of 59"
definition dc_bslash :: scalar where "dc_bslash = scalar_of 92"
definition dc_space :: scalar where "dc_space = scalar_of 32"

subsection \<open>Numeric references\<close>

text \<open>Digit predicate and value for base 10 or 16. The value function is total; it is
  only applied to scalars accepted by the predicate.\<close>

definition dc_digit_p :: "nat \<Rightarrow> scalar \<Rightarrow> bool" where
  "dc_digit_p b c = (let n = point c in
     (48 \<le> n \<and> n \<le> 57) \<or> (b = 16 \<and> ((97 \<le> n \<and> n \<le> 102) \<or> (65 \<le> n \<and> n \<le> 70))))"

definition dc_digit_val :: "nat \<Rightarrow> scalar \<Rightarrow> nat" where
  "dc_digit_val b c = (let n = point c in
     if n \<le> 57 then n - 48 else if n \<ge> 97 then n - 87 else n - 55)"

definition dc_value :: "nat \<Rightarrow> source \<Rightarrow> nat" where
  "dc_value b ds = foldl (\<lambda>a c. a * b + dc_digit_val b c) 0 ds"

definition dc_codepoint :: "nat \<Rightarrow> scalar" where
  "dc_codepoint n = scalar_of (if n = 0 then 65533 else n)"

text \<open>@{text "dc_numeric b r"}: @{text r} follows @{text "&#"} (decimal) or
  @{text "&#x"} (hexadecimal). One to seven (six) digits, then a semicolon.\<close>

definition dc_numeric :: "nat \<Rightarrow> source \<Rightarrow> (source \<times> source) option" where
  "dc_numeric b r =
    (let ds = takeWhile (dc_digit_p b) r; k = length ds in
     case drop k r of
       d # r' \<Rightarrow>
         if d = dc_semi \<and> 1 \<le> k \<and> k \<le> (if b = 10 then 7 else 6)
         then Some ([dc_codepoint (dc_value b ds)], r') else None
     | [] \<Rightarrow> None)"

subsection \<open>Named references\<close>

definition dc_named :: "source \<Rightarrow> (source \<times> source) option" where
  "dc_named r =
    (let nm = takeWhile ascii_alnum r in
     case drop (length nm) r of
       d # r' \<Rightarrow>
         if d = dc_semi \<and> nm \<noteq> []
         then (case entity_name nm of Some v \<Rightarrow> Some (v, r') | None \<Rightarrow> None)
         else None
     | [] \<Rightarrow> None)"

fun dc_after_amp :: "source \<Rightarrow> (source \<times> source) option" where
  "dc_after_amp [] = None"
| "dc_after_amp (h # r) =
    (if h = dc_hash
     then (case r of
             x # r' \<Rightarrow> if x = scalar_of 120 \<or> x = scalar_of 88 then dc_numeric 16 r'
                       else dc_numeric 10 r
           | [] \<Rightarrow> None)
     else dc_named (h # r))"

text \<open>Input starts with an ampersand: the decoded scalars of the reference and the
  remaining source.\<close>

fun entity_at :: "source \<Rightarrow> (source \<times> source) option" where
  "entity_at [] = None"
| "entity_at (c # r) = (if c = dc_amp then dc_after_amp r else None)"

lemma dc_drop_len: "drop k r = x # r' \<Longrightarrow> length r' < length r"
proof -
  assume h: "drop k r = x # r'"
  then have "length (drop k r) = Suc (length r')" by simp
  then show ?thesis by (simp only: length_drop)
qed

lemma dc_numeric_len: "dc_numeric b r = Some (d, r') \<Longrightarrow> length r' < length r"
  by (auto simp: dc_numeric_def Let_def dc_drop_len split: list.splits if_splits)

lemma dc_named_len: "dc_named r = Some (d, r') \<Longrightarrow> length r' < length r"
  by (auto simp: dc_named_def Let_def dc_drop_len split: list.splits if_splits option.splits)

lemma dc_after_amp_len: "dc_after_amp r = Some (d, r') \<Longrightarrow> length r' < Suc (length r)"
  by (cases r; auto split: if_splits list.splits dest: dc_numeric_len dc_named_len)

lemma entity_at_len: "entity_at xs = Some (d, r) \<Longrightarrow> length r < length xs"
  by (cases xs) (auto split: if_splits dest: dc_after_amp_len)

subsection \<open>Decoding\<close>

text \<open>Left to right with an accumulator holding the decoded prefix in reverse.\<close>

function dc_go :: "source \<Rightarrow> source \<Rightarrow> source" where
  "dc_go acc [] = rev acc"
| "dc_go acc (c # xs) =
    (if c = dc_bslash then
       (case xs of
          d # r \<Rightarrow> if ascii_punct d then dc_go (d # acc) r else dc_go (c # acc) xs
        | [] \<Rightarrow> dc_go (c # acc) [])
     else if c = dc_amp then
       (case entity_at (c # xs) of
          Some (d, r) \<Rightarrow> dc_go (rev d @ acc) r
        | None \<Rightarrow> dc_go (c # acc) xs)
     else dc_go (c # acc) xs)"
  by pat_completeness auto

termination
  by (relation "measure (\<lambda>(acc, xs). length xs)")
     (auto dest: entity_at_len dc_after_amp_len)

definition decode_markup :: "source \<Rightarrow> source" where
  "decode_markup xs = dc_go [] xs"

subsection \<open>Labels\<close>

definition lk_blank :: "scalar \<Rightarrow> bool" where
  "lk_blank c = (c = scalar_of 32 \<or> c = scalar_of 9 \<or> c = scalar_of 10)"

text \<open>Maximal blank-free words of a text, in order.\<close>

function lk_words :: "source \<Rightarrow> source list" where
  "lk_words [] = []"
| "lk_words (c # xs) =
    (if lk_blank c then lk_words xs
     else (c # takeWhile (\<lambda>d. \<not> lk_blank d) xs) #
          lk_words (dropWhile (\<lambda>d. \<not> lk_blank d) xs))"
  by pat_completeness auto

termination
  by (relation "measure length")
     (auto simp: less_Suc_eq_le length_dropWhile_le)

definition lk_join :: "source list \<Rightarrow> source" where
  "lk_join ws = (case ws of [] \<Rightarrow> [] | w # vs \<Rightarrow> w @ concat (map (Cons (scalar_of 32)) vs))"

text \<open>@{text "label_key raw"}: case fold every scalar (complete expansions), then
  trim and collapse runs of space, tab and line feed.\<close>

definition label_key :: "source \<Rightarrow> source" where
  "label_key raw = lk_join (lk_words (concat (map full_fold raw)))"

subsection \<open>Earliest definition\<close>

text \<open>@{text "find_target refs k"}: @{text k} is a normalized key; the first matching
  entry in document order.\<close>

fun find_target :: "references \<Rightarrow> source \<Rightarrow> target option" where
  "find_target [] k = None"
| "find_target ((k', t) # rs) k = (if k' = k then Some t else find_target rs k)"

end
