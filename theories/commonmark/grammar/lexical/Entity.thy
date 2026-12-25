theory Entity
  imports Row_Budget Lookahead_Window RTG.RTG_Syntax RTG.RTG_Lexemes
begin

section \<open>Lookahead for character references\<close>

text \<open>If a key exceeds every high endpoint on the right spine, lookup
  descends that spine and misses. This needs no assumption about any
  other row or ordering invariant.\<close>

primrec right_limit :: "rtree \<Rightarrow> nat" where
  "right_limit RLeaf = 0"
| "right_limit (RNode l a b vs r) = max a (max b (right_limit r))"

lemma right_limit_miss: "right_limit tree < key \<Longrightarrow> rt_lookup tree key = None"
  by (induction tree) auto

lemma named_limit: "right_limit (row_table 3) < 128 ^ 31"
  by (simp add: row_table_def rows_3_def rows_3_chunk_63_def)

lemma name_key_magnitude:
  "list_all ascii_alnum xs \<Longrightarrow> 128 ^ length xs \<le> 128 * name_key xs + 1"
proof (induction xs rule: rev_induct)
  case Nil show ?case by (simp add: name_key_def)
next
  case (snoc c xs)
  then have x: "0 < point c" and y: "128 ^ length xs \<le> 128 * name_key xs + 1"
    by (auto dest: alnum_digit)
  then have "128 ^ length xs \<le> 128 * name_key xs + point c" by linarith
  then have "128 * 128 ^ length xs \<le> 128 * (128 * name_key xs + point c)"
    by (intro mult_left_mono) simp_all
  then show ?case by simp
qed

lemma name_key_width:
  assumes "entity_name xs = Some v"
  shows "length xs \<le> 31"
proof (rule ccontr)
  assume "\<not> length xs \<le> 31"
  then have lo: "(128 :: nat) ^ 32 \<le> 128 ^ length xs" by (intro power_increasing) auto
  have ok: "list_all ascii_alnum xs" using assms by (auto simp: entity_name_def split: if_splits)
  have "right_limit (row_table 3) < name_key xs"
    using order_trans[OF lo name_key_magnitude[OF ok]] named_limit by (simp; linarith)
  then have miss: "row_lookup 3 (name_key xs) = None" unfolding row_lookup_def by (rule right_limit_miss)
  show False using assms by (simp only: entity_name_def if_P[OF ok] miss option.map option.distinct)
qed

section \<open>A bounded fragment table\<close>

text \<open>Look for the terminator first, then interpret the bounded body.
  The body has at most 31 characters by the table bound above; numeric
  alternatives need at most eight. Only the leading 33 input symbols
  are restored to the decision point.\<close>

rtg_predicate ref_digit :: "nat \<Rightarrow> scalar \<Rightarrow> bool" where
  "ref_digit base c" ::=
    "(ascii_digit c \<or> (base = 16 \<and>
      ((65 \<le> point c \<and> point c \<le> 70) \<or> (97 \<le> point c \<and> point c \<le> 102))))"
rtg_end

rtg_token ref_digit_value :: "scalar \<Rightarrow> nat" where
  "ref_digit_value c" ::=
    "(if point c \<le> 57 then point c - 48
      else if 97 \<le> point c then point c - 87 else point c - 55)"
rtg_end

rtg_render numeric_body :: "nat \<Rightarrow> source \<Rightarrow> source option" where
  "numeric_body base ds" ::=
    "(if ds \<noteq> [] \<and> length ds \<le> (if base = 16 then 6 else 7) \<and> list_all (ref_digit base) ds then
      let n = fold (\<lambda>c v. base * v + ref_digit_value c) ds 0
      in Some [scalar_of (if n = 0 then 65533 else n)]
      else None)"
rtg_end

fun body_lookup :: "source \<Rightarrow> source option" where
  "body_lookup [] = None"
| "body_lookup (c # cs) =
   (if point c \<noteq> 35 then entity_name (c # cs)
    else if cs \<noteq> [] \<and> point (hd cs) \<in> {88,120} then numeric_body 16 (tl cs)
    else numeric_body 10 cs)"

fun fragment :: "source \<Rightarrow> (nat \<times> source) option" where
  "fragment [] = None"
| "fragment (c # cs) = (if point c = 38 \<and> scalar_of 59 \<in> set cs then
     let w = takeWhile (\<lambda>d. d \<noteq> scalar_of 59) cs
     in map_option (Pair (2 + length w)) (body_lookup w)
    else None)"

rtg_fragment entity_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ((nat \<times> source) option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "entity_probe i dec k" ::=
    bind_top "window i 33" "xs" (\<open>k (fragment (map dec xs))\<close>)
rtg_end

lemma entity_probe_derives:
  assumes inv: "\<And>c. dec (enc c) = c" and src: "s i = map enc xs" and cap: "length xs \<le> n"
    and run: "derives n (k (fragment (take 33 xs))) s ys t"
  shows "derives n (entity_probe i dec k) s ys t"
  unfolding entity_probe_def by (rule window_derives)
    (use src cap run in \<open>simp_all add: take_map comp_def inv\<close>)
section \<open>Repeated lexical translation\<close>

rtg_lexemes decode_chunk :: "source \<Rightarrow> nat \<times> source" where \<open>
  arguments xs
  scan xs head c tail cs
  token Backslash = scalar_of(92)
  predicate ascii_punct
  Empty  ::= end => (0, [])
  Escape ::= Backslash d:ascii_punct => (2, [d])
  Entity ::= any probe fragment(xs) as nd => nd
  Plain  ::= c:any => (1, [c])
\<close>

rtg_fragment translate :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('i,'a,scalar) phrase" where
  "translate src dst dec enc" ::=
    while "\<lambda>v. v src \<noteq> None" decreases "src" (
      bind_top "window src 33" "w" (
        case_top "decode_chunk (map dec w)"
          on "(k,d)" (\<open>discard src k\<close> \<open>pushes dst (map enc d)\<close>)))
rtg_end

lemma translate_more:
  assumes dis: "i \<noteq> j" and inv: "\<And>c. dec (raw c) = c" and top: "s i = map raw (p @ xs)"
    and space: "length (s i) \<le> n" and room: "length (s j) + length d \<le> n" and ne: "p \<noteq> []"
    and chunk: "decode_chunk (take 33 (p @ xs)) = (length p,d)"
    and tail: "derives n (translate i j dec enc) (s(i := map raw xs, j := rev (map enc d) @ s j)) [] t"
  shows "derives n (translate i j dec enc) s [] t"
proof -
  have guard: "peek s i \<noteq> None" using ne by (cases p) (auto simp: peek_def top)
  have drop: "derives n (discard i (length p)) s [] (s(i := map raw xs))"
    using discard_derives[where i=i and s=s and xs="map raw p" and ys="map raw xs" and n=n]
    by (simp only: top map_append length_map)
  let ?u = "s(i := map raw xs)"
  have same: "?u j = s j" using dis by simp
  have put: "derives n (pushes j (map enc d)) ?u [] (?u(j := rev (map enc d) @ s j))"
    using pushes_derives[where s="?u" and dst=j and xs="map enc d" and n=n]
    room by (simp only: same length_map)
  have peek: "map dec (take 33 (s i)) = take 33 (p @ xs)" using top by (simp add: take_map comp_def inv)
  have shrink: "length ((s(i := map raw xs, j := rev (map enc d) @ s j)) i) < length (s i)"
    using ne dis by (cases p; simp add: top)
  show ?thesis unfolding translate_def
    apply (rule derives_more0[OF _ _ tail[unfolded translate_def]])
      apply (rule guard)
     apply (rule window_derives)
      apply (rule space)
     apply (simp only: peek chunk prod.case derives_seq0[OF drop put])
    using shrink by simp
qed

end
