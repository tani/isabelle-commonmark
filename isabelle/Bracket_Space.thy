theory Bracket_Space
imports Inlines
begin

section \<open>Inline scan with observable intermediate states\<close>
text \<open>The production scan previously returned only the piece stack. Expose
the state at every iteration for the space analysis. This is a conservative
refactoring of the original evaluator.\<close>

primrec scanState :: "nat \<Rightarrow> tables \<Rightarrow> keys \<Rightarrow> scanner \<Rightarrow> scanner" where
 "scanState 0 t ks s = s"
| "scanState (Suc n) t ks s =
   (case suffixI s of [] \<Rightarrow> s
     | c#cs \<Rightarrow> scanState n t ks (nextInline t ks s c cs))"

lemma scan_state_projection:
 "pieces (scanState n t ks s) = scan n t ks s"
 by (induction n arbitrary: s) (auto split: list.splits)

section \<open>Why counting snapshots as ordinary words is insufficient\<close>

fun raw_length :: "bracket \<Rightarrow> nat" where
 "raw_length (Bracket raw k img stamp) = length raw"

definition raw_mass :: "bracket list \<Rightarrow> nat" where
 "raw_mass bs = sum_list (map raw_length bs)"

primrec triangular :: "nat \<Rightarrow> nat" where
 "triangular 0 = 0"
| "triangular (Suc n) = Suc n + triangular n"

lemma next_open:
 "nextInline t ks s 91 cs = openBracket s False (91#cs)"
 by (simp add: nextInline_def)

lemma raw_mass_open:
 "raw_mass (brackets (openBracket s img xs)) = length xs + raw_mass (brackets s)"
 by (simp add: openBracket_def raw_mass_def Let_def)

lemma open_suffix [simp]: "suffixI (openBracket s img xs) = tl xs"
 by (simp add: openBracket_def Let_def)

lemma opening_chain:
 assumes "suffixI s = replicate n 91"
 shows "raw_mass (brackets (scanState n t ks s)) = raw_mass (brackets s) + triangular n"
 using assms
proof (induction n arbitrary: s)
 case 0
 then show ?case by simp
next
 case (Suc n)
 let ?s = "openBracket s False (91#replicate n 91)"
 have h: "suffixI ?s = replicate n 91" by simp
 have "raw_mass (brackets (scanState n t ks ?s)) = raw_mass (brackets ?s) + triangular n"
   using Suc.IH[OF h] .
 thus ?case using Suc.prems by (simp add: next_open raw_mass_open add_ac)
qed

theorem bracket_snapshot_quadratic:
 "2 * raw_mass (brackets (scanState n t ks (Scan (replicate n 91) lf [] 0 [] 0))) = n * (n+1)"
proof -
 have "2 * triangular n = n * (n+1)"
   by (induction n) (simp_all add: algebra_simps)
 moreover have "raw_mass (brackets (scanState n t ks (Scan (replicate n 91) lf [] 0 [] 0))) = triangular n"
   using opening_chain[of "Scan (replicate n 91) lf [] 0 [] 0" n t ks]
   by (simp add: raw_mass_def)
 ultimately show ?thesis by simp
qed

theorem no_linear_snapshot_bound:
 "\<not> (\<exists>K. \<forall>n. raw_mass (brackets
      (scanState n t ks (Scan (replicate n 91) lf [] 0 [] 0))) \<le> K * (n+1))"
proof
 assume "\<exists>K. \<forall>n. raw_mass (brackets
      (scanState n t ks (Scan (replicate n 91) lf [] 0 [] 0))) \<le> K * (n+1)"
 then obtain K where b: "\<And>n. raw_mass (brackets
      (scanState n t ks (Scan (replicate n 91) lf [] 0 [] 0))) \<le> K * (n+1)" by blast
 let ?n = "2*K+1"
 have h: "2 * raw_mass (brackets (scanState ?n t ks (Scan (replicate ?n 91) lf [] 0 [] 0))) = ?n * (?n+1)"
   by (rule bracket_snapshot_quadratic)
 have le: "2 * raw_mass (brackets (scanState ?n t ks (Scan (replicate ?n 91) lf [] 0 [] 0))) \<le> 2 * (K * (?n+1))"
   using b[of ?n] by simp
 have bad: "(2*K+1) * (?n+1) \<le> (2*K) * (?n+1)" using h le by (simp add: mult.assoc)
 then show False by simp
qed

text \<open>This is a lower bound for expanded snapshot storage, not for every
implementation of the parser. Scala's immutable lists may share tails.
A finite-alphabet tape encoding must specify that sharing and the cost
of its addresses, or replace the snapshots with source markers.\<close>

section \<open>Source-position markers instead of suffix copies\<close>

text \<open>Keep one bit per source cell. A set bit means that the suffix
starting at this cell belongs to the raw snapshot stack. The following
decoder specifies the contents without requiring materialization of the
entire decoded stack. A client obtains any single suffix by scanning
the original source.\<close>

fun marked_suffixes :: "(nat \<times> bool) list \<Rightarrow> glyphs list" where
 "marked_suffixes [] = []"
| "marked_suffixes ((c,b)#xs) =
     (if b then (c#map fst xs)#marked_suffixes xs else marked_suffixes xs)"

fun mark_source :: "glyphs \<Rightarrow> nat set \<Rightarrow> (nat \<times> bool) list" where
 "mark_source [] I = []"
| "mark_source (c#cs) I = (c, 0\<in>I)#mark_source cs {i. Suc i\<in>I}"

lemma marker_length [simp]: "length (mark_source xs I) = length xs"
 by (induction xs arbitrary: I) simp_all
lemma marker_source [simp]: "map fst (mark_source xs I) = xs"
 by (induction xs arbitrary: I) simp_all

lemma suffix_mark_decode:
 "set (marked_suffixes (mark_source xs I)) = {drop i xs |i. i\<in>I \<and> i<length xs}"
proof (induction xs arbitrary: I)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have d: "{drop i (c#cs) |i. i\<in>I \<and> i<length (c#cs)} =
    (if 0\<in>I then {c#cs} else {}) \<union>
      {drop i cs |i. Suc i\<in>I \<and> i<length cs}"
 proof (rule set_eqI, rule iffI)
  fix y
  assume "y\<in>{drop i (c#cs) |i. i\<in>I \<and> i<length (c#cs)}"
  then obtain i where i: "i\<in>I" "i<length (c#cs)" "y=drop i (c#cs)" by blast
  show "y\<in>(if 0\<in>I then {c#cs} else {}) \<union> {drop i cs |i. Suc i\<in>I \<and> i<length cs}"
  proof (cases i)
   case 0
   with i show ?thesis by simp
  next
   case (Suc j)
   with i have "Suc j\<in>I" "j<length cs" "y=drop j cs" by simp_all
   then have "y\<in>{drop i cs |i. Suc i\<in>I \<and> i<length cs}" by blast
   then show ?thesis by blast
  qed
 next
  fix y
  assume "y\<in>(if 0\<in>I then {c#cs} else {}) \<union> {drop i cs |i. Suc i\<in>I \<and> i<length cs}"
  then have "(0\<in>I \<and> y=c#cs) \<or> (\<exists>i. Suc i\<in>I \<and> i<length cs \<and> y=drop i cs)"
    by (auto split: if_splits)
  then show "y\<in>{drop i (c#cs) |i. i\<in>I \<and> i<length (c#cs)}"
  proof
   assume "(0\<in>I \<and> y=c#cs)"
   then have "0\<in>I" "0<length (c#cs)" "y=drop 0 (c#cs)" by simp_all
   then show ?thesis by blast
  next
   assume "\<exists>i. Suc i\<in>I \<and> i<length cs \<and> y=drop i cs"
   then obtain i where i: "Suc i\<in>I" "i<length cs" "y=drop i cs" by blast
   then have "Suc i\<in>I" "Suc i<length (c#cs)" "y=drop (Suc i) (c#cs)" by simp_all
   then show ?thesis by blast
  qed
 qed
 have lhs: "set (marked_suffixes (mark_source (c#cs) I)) =
    (if 0\<in>I then {c#cs} else {}) \<union> {drop i cs |i. Suc i\<in>I \<and> i<length cs}"
   using Cons.IH[of "{i. Suc i\<in>I}"] by (cases "0\<in>I") simp_all
 show ?case by (rule trans[OF lhs d[symmetric]])
qed

lemma finite_marker_cells:
 assumes "set xs \<subseteq> {..1114111}"
 shows "set (mark_source xs I) \<subseteq> {..1114111} \<times> UNIV"
 using assms by (induction xs arbitrary: I) auto

text \<open>These lemmas provide a linear encoding of the raw suffix positions
alone. They do not encode bracket heights, state epochs, node attachments,
or the entire block parser call stack.\<close>

end
