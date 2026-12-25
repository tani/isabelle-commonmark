theory Whitespace
  imports Offset_Probes RTG.RTG_Syntax
begin

section \<open>Optional gaps and line endings on an encoded track\<close>

text \<open>Pure descriptions, independent of the converter: a gap is horizontal
  blanks, at most one line feed, then horizontal blanks. An end of line is
  horizontal blanks followed by a line feed or the end of the text.\<close>

fun ws_tail :: "scalar list \<Rightarrow> scalar list" where
  "ws_tail [] = []"
| "ws_tail (c # cs) = (if horizontal c then ws_tail cs else c # cs)"

fun ws_gap_rest :: "scalar list \<Rightarrow> scalar list" where
  "ws_gap_rest [] = []"
| "ws_gap_rest (c # cs) =
    (if horizontal c then ws_gap_rest cs
     else if point c = 10 then ws_tail cs else c # cs)"

fun ws_gap_pre :: "scalar list \<Rightarrow> scalar list" where
  "ws_gap_pre [] = []"
| "ws_gap_pre (c # cs) =
    (if horizontal c then c # ws_gap_pre cs
     else if point c = 10 then c # takeWhile horizontal cs else [])"

fun ws_eol_rest :: "scalar list \<Rightarrow> scalar list option" where
  "ws_eol_rest [] = Some []"
| "ws_eol_rest (c # cs) =
    (if horizontal c then ws_eol_rest cs
     else if point c = 10 then Some cs else None)"

lemma ws_tail_eq: "ws_tail xs = dropWhile horizontal xs"
  by (induction xs) simp_all

lemma ws_gap_split: "ws_gap_pre xs @ ws_gap_rest xs = xs"
  by (induction xs) (simp_all add: ws_tail_eq)

lemma ws_gap_pre_length:
  "length (ws_gap_pre xs) + length (ws_gap_rest xs) = length xs"
  using arg_cong[where f=length, OF ws_gap_split[of xs]] by simp

lemma ws_gap_rest_length: "length (ws_gap_rest xs) \<le> length xs"
  using ws_gap_pre_length[of xs] by simp

lemma takeWhile_dropWhile_nil: "dropWhile p xs = [] \<Longrightarrow> takeWhile p xs = xs"
  by (induction xs) (auto split: if_splits)

lemma ws_gap_rest_cases:
  "ws_gap_rest xs = (case dropWhile horizontal xs of [] \<Rightarrow> []
     | c # r \<Rightarrow> if point c = 10 then dropWhile horizontal r else c # r)"
  by (induction xs) (auto simp: ws_tail_eq split: list.splits)

lemma dropWhile_all: "\<forall>x\<in>set xs. p x \<Longrightarrow> dropWhile p xs = []"
  by (induction xs) simp_all

lemma ws_gap_pre_cases:
  "ws_gap_pre xs = (case dropWhile horizontal xs of [] \<Rightarrow> xs
     | c # r \<Rightarrow> if point c = 10 then takeWhile horizontal xs @ c # takeWhile horizontal r
                else takeWhile horizontal xs)"
  by (induction xs) (auto simp: takeWhile_dropWhile_nil dropWhile_all split: list.splits)

section \<open>Moving a gap off an encoded track\<close>

rtg_fragment shift_gap :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a,scalar) phrase" where
  "shift_gap i j dec" ::=
    \<open>scan_while i j (\<lambda>a. horizontal (dec a))\<close>
    inspect "v" (
      case_top "v i"
        on "None" (empty)
        on "Some a" (
          when_top "point (dec a) = 10" (
            \<open>move1 i j\<close> \<open>scan_while i j (\<lambda>a. horizontal (dec a))\<close>
          ) otherwise_top (empty)))
rtg_end

lemma enc_takeWhile:
  assumes "\<And>x. dec (enc x) = x"
  shows "takeWhile (\<lambda>a. horizontal (dec a)) (map enc xs) = map enc (takeWhile horizontal xs)"
  using assms by (induction xs) simp_all

lemma enc_dropWhile:
  assumes "\<And>x. dec (enc x) = x"
  shows "dropWhile (\<lambda>a. horizontal (dec a)) (map enc xs) = map enc (dropWhile horizontal xs)"
  using assms by (induction xs) simp_all

lemma shift_gap_derives:
  assumes ij: "i \<noteq> j" and dec: "\<And>x. dec (enc x) = x" and input: "s i = map enc xs"
    and cap: "length (s i) + length (s j) \<le> n"
  shows "derives n (shift_gap i j dec) s []
    (s(i := map enc (ws_gap_rest xs), j := rev (map enc (ws_gap_pre xs)) @ s j))"
proof -
  let ?h = "takeWhile horizontal xs" and ?r = "dropWhile horizontal xs"
  let ?s1 = "s(i := map enc ?r, j := rev (map enc ?h) @ s j)"
  let ?T = "s(i := map enc (ws_gap_rest xs), j := rev (map enc (ws_gap_pre xs)) @ s j)"
  let ?p = "\<lambda>a. horizontal (dec a)"
  have scan: "derives n (scan_while i j ?p) s [] ?s1"
    using scan_while_derives[OF ij cap, of ?p]
    by (simp only: input enc_takeWhile[where dec=dec and enc=enc, OF dec]
        enc_dropWhile[where dec=dec and enc=enc, OF dec])
  have len: "length ?h + length ?r = length xs"
    by (simp only: length_append[symmetric] takeWhile_dropWhile_id)
  have top1: "?s1 i = map enc ?r" using ij by simp
  have cap1: "length (map enc ?r) + length (rev (map enc ?h) @ s j) \<le> n"
    using cap len input by simp
  show ?thesis unfolding shift_gap_def
  proof (rule derives_seq0[OF scan])
    show "derives n (Predict (\<lambda>v. case v i of None \<Rightarrow> Silent
      | Some a \<Rightarrow> if point (dec a) = 10
          then move1 i j ;; scan_while i j ?p else Silent)) ?s1 [] ?T"
    proof (cases ?r)
      case Nil
      have a: "ws_gap_rest xs = []" by (simp only: ws_gap_rest_cases[of xs] Nil list.case)
      have b: "ws_gap_pre xs = ?h"
        by (simp only: ws_gap_pre_cases[of xs] Nil list.case takeWhile_dropWhile_nil[OF Nil])
      have eq: "?s1 = ?T" by (simp only: a b Nil)
      have t0: "?s1 i = []" by (rule trans[OF top1]) (simp add: Nil)
      have pk: "peek ?s1 i = None" by (simp only: peek_def t0 list.case)
      show ?thesis unfolding eq[symmetric]
        by (rule derives.inspect) (simp only: pk option.case derives.skip)
    next
      case (Cons c r')
      have top: "?s1 i = enc c # map enc r'" using top1 Cons by simp
      have pk: "peek ?s1 i = Some (enc c)" by (simp only: peek_def top list.case)
      show ?thesis
      proof (cases "point c = 10")
        case False
        have a: "ws_gap_rest xs = ?r"
          by (simp only: ws_gap_rest_cases[of xs] Cons False list.case if_False)
        have b: "ws_gap_pre xs = ?h"
          by (simp only: ws_gap_pre_cases[of xs] Cons False list.case if_False)
        have eq: "?s1 = ?T" by (simp only: a b)
        show ?thesis unfolding eq[symmetric]
          by (rule derives.inspect) (simp only: pk option.case dec False if_False derives.skip)
      next
        case True
        let ?s2 = "?s1(i := map enc r', j := enc c # ?s1 j)"
        have room: "length (?s1 j) < n" using cap1 Cons ij by simp
        have mv: "derives n (move1 i j) ?s1 [] ?s2" by (rule move1_derives[OF ij top room])
        have e1: "?s2 i = map enc r'" using ij by simp
        have e2: "?s2 j = enc c # rev (map enc ?h) @ s j" by simp
        have cap2: "length (?s2 i) + length (?s2 j) \<le> n" using cap1 Cons e1 e2 by simp
        have base: "derives n (scan_while i j ?p) ?s2 []
          (?s2(i := dropWhile ?p (?s2 i), j := rev (takeWhile ?p (?s2 i)) @ ?s2 j))"
          by (rule scan_while_derives[OF ij cap2])
        have a: "ws_gap_rest xs = dropWhile horizontal r'"
          by (simp add: ws_gap_rest_cases[of xs] Cons True)
        have b: "ws_gap_pre xs = ?h @ c # takeWhile horizontal r'"
          by (simp add: ws_gap_pre_cases[of xs] Cons True)
        have eq: "?s2(i := dropWhile ?p (?s2 i), j := rev (takeWhile ?p (?s2 i)) @ ?s2 j) = ?T"
          by (rule ext) (simp add: e1 e2 a b enc_takeWhile[where dec=dec and enc=enc, OF dec]
              enc_dropWhile[where dec=dec and enc=enc, OF dec] ij not_sym[OF ij])
        have sc2: "derives n (scan_while i j ?p) ?s2 [] ?T" using base unfolding eq .
        have body: "derives n (move1 i j ;; scan_while i j ?p) ?s1 [] ?T"
          by (rule derives_seq0[OF mv sc2])
        show ?thesis
          by (rule derives.inspect) (simp add: pk dec True body)
      qed
    qed
  qed
qed

lemma shift_gap_total:
  "length (ws_gap_rest xs) + length (ws_gap_pre xs) = length xs"
  using ws_gap_pre_length[of xs] by simp

section \<open>Probing the suffix after a gap\<close>

text \<open>The gap is moved reversed onto the empty scratch track while the
  continuation-style probe looks at what follows; the original track is
  restored before the caller's continuation proceeds.\<close>

rtg_fragment gap_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a,'v) probe \<Rightarrow> ('i,'a,'v) probe" where
  "gap_probe i j dec q k" ::=
    \<open>shift_gap i j dec\<close> bind_top "q" "x" (\<open>drain j i\<close> \<open>k x\<close>)
rtg_end

lemma gap_probe_observes:
  assumes ij: "i \<noteq> j" and dec: "\<And>x. dec (enc x) = x" and input: "s i = map enc xs"
    and empty: "s j = []" and cap: "length (s i) \<le> n"
    and q: "observes n q (s(i := map enc (ws_gap_rest xs),
                           j := rev (map enc (ws_gap_pre xs)))) x"
  shows "observes n (gap_probe i j dec q) s x"
proof (rule observesI)
  fix k out t assume call: "derives n (k x) s out t"
  let ?u = "s(i := map enc (ws_gap_rest xs), j := rev (map enc (ws_gap_pre xs)))"
  have capij: "length (s i) + length (s j) \<le> n" using cap empty by simp
  have a: "derives n (shift_gap i j dec) s [] ?u"
    using shift_gap_derives[where s=s and n=n and i=i and j=j and dec=dec and enc=enc and xs=xs,
        OF ij dec input capij]
    by (simp only: empty append_Nil2)
  have space: "length (?u j) + length (?u i) \<le> n"
    using ij cap input ws_gap_pre_length[of xs] by simp
  have m: "map enc (ws_gap_pre xs) @ map enc (ws_gap_rest xs) = s i"
    by (simp only: input map_append[symmetric] ws_gap_split)
  have orig: "?u(j := [], i := rev (?u j) @ ?u i) = s"
    using ij empty m by (auto simp: fun_eq_iff)
  have b: "derives n (drain j i) ?u [] s"
    by (rule drain_derives[where s="?u" and src=j and dst=i, OF not_sym[OF ij] space, unfolded orig])  show "derives n (gap_probe i j dec q k) s out t" unfolding gap_probe_def
    by (rule derives_seq0[OF a], rule observes_derives[OF q], rule derives_seq0[OF b call])
qed

section \<open>Line endings\<close>

fun ws_eol_pre :: "scalar list \<Rightarrow> scalar list" where
  "ws_eol_pre [] = []"
| "ws_eol_pre (c # cs) =
    (if horizontal c then c # ws_eol_pre cs else if point c = 10 then [c] else [])"

lemma ws_eol_cases:
  "ws_eol_rest xs = (case dropWhile horizontal xs of [] \<Rightarrow> Some []
     | c # r \<Rightarrow> if point c = 10 then Some r else None)"
  by (induction xs) (auto split: list.splits)

lemma ws_eol_pre_cases:
  "ws_eol_rest xs = Some r \<Longrightarrow> ws_eol_pre xs = (case dropWhile horizontal xs of [] \<Rightarrow> xs
     | c # _ \<Rightarrow> takeWhile horizontal xs @ [c])"
  by (induction xs arbitrary: r)
     (auto simp: takeWhile_dropWhile_nil dropWhile_all split: list.splits if_splits)
lemma ws_eol_split: "ws_eol_rest xs = Some r \<Longrightarrow> ws_eol_pre xs @ r = xs"
  by (induction xs arbitrary: r) (auto split: if_splits)

lemma ws_eol_length:
  "ws_eol_rest xs = Some r \<Longrightarrow> length (ws_eol_pre xs) + length r = length xs"
  using arg_cong[where f=length, OF ws_eol_split[of xs r]] by simp

lemma ws_eol_rest_length: "ws_eol_rest xs = Some r \<Longrightarrow> length r \<le> length xs"
  using ws_eol_length[of xs r] by simp

rtg_fragment eol_probe :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a,bool) probe" where
  "eol_probe i j dec k" ::=
    \<open>scan_while i j (\<lambda>a. horizontal (dec a))\<close>
    inspect "v" (
      \<open>drain j i\<close>
      \<open>k (case v i of None \<Rightarrow> True | Some a \<Rightarrow> point (dec a) = 10)\<close>)
rtg_end

lemma eol_probe_observes:
  assumes ij: "i \<noteq> j" and dec: "\<And>x. dec (enc x) = x" and input: "s i = map enc xs"
    and empty: "s j = []" and cap: "length (s i) \<le> n"
  shows "observes n (eol_probe i j dec) s (ws_eol_rest xs \<noteq> None)"
proof (rule observesI)
  fix k out t assume call: "derives n (k (ws_eol_rest xs \<noteq> None)) s out t"
  let ?u = "s(i := map enc (dropWhile horizontal xs), j := rev (map enc (takeWhile horizontal xs)))"
  have capij: "length (s i) + length (s j) \<le> n" using cap empty by simp
  have a: "derives n (scan_while i j (\<lambda>a. horizontal (dec a))) s [] ?u"
    using scan_while_derives[OF ij capij, of "\<lambda>a. horizontal (dec a)"]
    by (simp only: input enc_takeWhile[where dec=dec and enc=enc, OF dec]
        enc_dropWhile[where dec=dec and enc=enc, OF dec] empty append_Nil2)
  have len: "length (takeWhile horizontal xs) + length (dropWhile horizontal xs) = length xs"
    by (simp only: length_append[symmetric] takeWhile_dropWhile_id)
  have space: "length (?u j) + length (?u i) \<le> n"
    using ij cap input len by simp
  have m: "map enc (takeWhile horizontal xs) @ map enc (dropWhile horizontal xs) = s i"
    by (simp only: input map_append[symmetric] takeWhile_dropWhile_id)
  have orig: "?u(j := [], i := rev (?u j) @ ?u i) = s"
    using ij empty m by (auto simp: fun_eq_iff)
  have b: "derives n (drain j i) ?u [] s"
    by (rule drain_derives[where s="?u" and src=j and dst=i, OF not_sym[OF ij] space, unfolded orig])
  have tu: "?u i = map enc (dropWhile horizontal xs)" using ij by simp
  have pk: "(case peek ?u i of None \<Rightarrow> True | Some a \<Rightarrow> point (dec a) = 10) = (ws_eol_rest xs \<noteq> None)"
  proof (cases "dropWhile horizontal xs")
    case Nil then show ?thesis
      by (simp only: peek_def tu Nil ws_eol_cases list.map list.case option.case, simp add: ij)
  next
    case (Cons c r') then show ?thesis by (simp add: peek_def tu ws_eol_cases dec ij)
  qed
  show "derives n (eol_probe i j dec k) s out t" unfolding eol_probe_def
    by (rule derives_seq0[OF a], rule derives.inspect, rule derives_seq0[OF b], simp only: pk, rule call)
qed

rtg_fragment eol_move :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow> ('i,'a,scalar) phrase" where
  "eol_move i j dec" ::=
    \<open>scan_while i j (\<lambda>a. horizontal (dec a))\<close>
    inspect "v" (
      case_top "v i"
        on "None" (empty)
        on "Some a" (when_top "point (dec a) = 10" (\<open>move1 i j\<close>) otherwise_top (empty)))
rtg_end

lemma eol_move_derives:
  assumes ij: "i \<noteq> j" and dec: "\<And>x. dec (enc x) = x" and input: "s i = map enc xs"
    and cap: "length (s i) + length (s j) \<le> n" and eol: "ws_eol_rest xs = Some r"
  shows "derives n (eol_move i j dec) s []
    (s(i := map enc r, j := rev (map enc (ws_eol_pre xs)) @ s j))"
proof -
  let ?h = "takeWhile horizontal xs" and ?r = "dropWhile horizontal xs"
  let ?s1 = "s(i := map enc ?r, j := rev (map enc ?h) @ s j)"
  let ?T = "s(i := map enc r, j := rev (map enc (ws_eol_pre xs)) @ s j)"
  let ?p = "\<lambda>a. horizontal (dec a)"
  have scan: "derives n (scan_while i j ?p) s [] ?s1"
    using scan_while_derives[OF ij cap, of ?p]
    by (simp only: input enc_takeWhile[where dec=dec and enc=enc, OF dec]
        enc_dropWhile[where dec=dec and enc=enc, OF dec])
  have len: "length ?h + length ?r = length xs"
    by (simp only: length_append[symmetric] takeWhile_dropWhile_id)
  have top1: "?s1 i = map enc ?r" using ij by simp
  have cap1: "length (map enc ?r) + length (rev (map enc ?h) @ s j) \<le> n"
    using cap len input by simp
  show ?thesis unfolding eol_move_def
  proof (rule derives_seq0[OF scan])
    show "derives n (Predict (\<lambda>v. case v i of None \<Rightarrow> Silent
      | Some a \<Rightarrow> if point (dec a) = 10 then move1 i j else Silent)) ?s1 [] ?T"
    proof (cases ?r)
      case Nil
      have a: "r = []" using eol by (simp add: ws_eol_cases Nil)
      have b: "ws_eol_pre xs = ?h"
        by (simp only: ws_eol_pre_cases[OF eol] Nil list.case takeWhile_dropWhile_nil[OF Nil])
      have eq: "?s1 = ?T" by (simp only: a b Nil)
      have t0: "?s1 i = []" by (rule trans[OF top1]) (simp add: Nil)
      have pk: "peek ?s1 i = None" by (simp only: peek_def t0 list.case)
      show ?thesis unfolding eq[symmetric]
        by (rule derives.inspect) (simp only: pk option.case derives.skip)
    next
      case (Cons c r')
      have top: "?s1 i = enc c # map enc r'" using top1 Cons by simp
      have pk: "peek ?s1 i = Some (enc c)" by (simp only: peek_def top list.case)
      have lf: "point c = 10" using eol Cons by (simp add: ws_eol_cases split: if_splits)
      have a: "r = r'" using eol Cons lf by (simp add: ws_eol_cases)
      have b: "ws_eol_pre xs = ?h @ [c]" using ws_eol_pre_cases[OF eol] Cons by simp
      let ?s2 = "?s1(i := map enc r', j := enc c # ?s1 j)"
      have room: "length (?s1 j) < n" using cap1 Cons ij by simp
      have mv: "derives n (move1 i j) ?s1 [] ?s2" by (rule move1_derives[OF ij top room])
      have eq: "?s2 = ?T"
        by (rule ext) (simp add: a b ij not_sym[OF ij])
      have mv': "derives n (move1 i j) ?s1 [] ?T" using mv unfolding eq .
      show ?thesis
        by (rule derives.inspect) (simp add: pk dec lf mv')
    qed
  qed
qed

end
