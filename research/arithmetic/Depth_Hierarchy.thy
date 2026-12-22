theory Depth_Hierarchy
  imports RTG.Grammar_Resources
begin

section \<open>A uniform depth hierarchy with two Boolean stacks\<close>

text \<open>For every h the same two lanes and the same stack alphabet suffice.
  The first lane (False) carries n marks. The second (True) is a shared
  stack of frames. Each invocation delimits its frame with False. Each
  mark removed from the first lane is recorded as True in that frame.
  An inner invocation restores both lanes before its caller continues.\<close>

type_synonym bp = "(bool,bool,unit) phrase"

definition pair_store :: "nat \<Rightarrow> bool list \<Rightarrow> (bool,bool) store" where
  "pair_store n bs = (\<lambda>i. if i then bs else replicate n True)"

lemma pair_lanes [simp]:
  "pair_store n bs False = replicate n True" "pair_store n bs True = bs"
  by (simp_all add: pair_store_def)

lemma pair_update [simp]:
  "(pair_store n bs)(False := replicate m True) = pair_store m bs"
  "(pair_store n bs)(True := cs) = pair_store n cs"
  by (auto simp: pair_store_def fun_eq_iff)

definition marked :: "bool \<Rightarrow> (bool,bool) tops \<Rightarrow> bool" where
  "marked i v \<longleftrightarrow> v i = Some True"

definition advance :: "bp \<Rightarrow> bp" where
  "advance p = Repeat (Consume False) (marked False) (Discard False ;; Store True True ;; p)"

definition rewind_marks :: bp where
  "rewind_marks = Repeat (Consume True) (marked True) (Discard True ;; Store False True)"

fun enumerate_subsets :: "nat \<Rightarrow> bp" where
  "enumerate_subsets 0 = Yield ()"
| "enumerate_subsets (Suc h) =
    (Store True False ;; advance (enumerate_subsets h) ;; rewind_marks ;; Discard True)"

lemma enum_depth: "phrase_nesting (enumerate_subsets h) = h"
  by (induction h) (simp_all add: advance_def rewind_marks_def)

lemma push_frame:
  "length bs < B \<Longrightarrow>
    derives B (Store True b) (pair_store n bs) [] (pair_store n (b#bs))"
  using derives.put[where s="pair_store n bs" and i=True and a=b and n=B] by simp

lemma pop_frame:
  "derives B (Discard True) (pair_store n (b#bs)) [] (pair_store n bs)"
  using derives.toss[where s="pair_store n (b#bs)" and i=True and a=b and xs=bs and n=B] by simp

lemma push_mark:
  "n < B \<Longrightarrow> derives B (Store False True) (pair_store n bs) [] (pair_store (Suc n) bs)"
proof -
  assume h: "n < B"
  have d: "derives B (Store False True) (pair_store n bs) []
     ((pair_store n bs)(False := replicate (Suc n) True))"
    using derives.put[where s="pair_store n bs" and i=False and a=True and n=B] h by simp
  then show ?thesis by (simp only: pair_update)
qed

lemma pop_mark:
  "derives B (Discard False) (pair_store (Suc n) bs) [] (pair_store n bs)"
  using derives.toss[where s="pair_store (Suc n) bs" and i=False and a=True
    and xs="replicate n True" and n=B] by simp

lemma mark_step:
  assumes "length bs < B" "derives B p (pair_store n (True#bs)) ys (pair_store n (True#bs))"
  shows "derives B (Discard False ;; Store True True ;; p)
    (pair_store (Suc n) bs) ys (pair_store n (True#bs))"
  by (rule derives_seq0[OF pop_mark derives_seq0[OF push_frame[OF assms(1)] assms(2)]])

lemma rewind_correct:
  assumes "m+n \<le> B"
  shows "derives B rewind_marks (pair_store m (replicate n True @ False#bs))
    [] (pair_store (m+n) (False#bs))"
  using assms
proof (induction n arbitrary: m)
  case 0
  show ?case unfolding rewind_marks_def by (simp add: derives.stop marked_def peek_def)
next
  case (Suc n)
  let ?bs = "replicate n True @ False#bs"
  have b: "m < B" using Suc.prems by simp
  have body: "derives B (Discard True ;; Store False True)
      (pair_store m (True#?bs)) [] (pair_store (Suc m) ?bs)"
    by (rule derives_seq0[OF pop_frame push_mark[OF b]])
  have rest: "derives B rewind_marks (pair_store (Suc m) ?bs) [] (pair_store (m+Suc n) (False#bs))"
    using Suc.IH[of "Suc m"] Suc.prems by simp
  show ?case
    unfolding rewind_marks_def replicate_Suc append_Cons
    by (rule derives_more0[OF _ body rest[unfolded rewind_marks_def]]) (simp_all add: marked_def peek_def)
qed

lemma advance_correct:
  assumes step: "\<And>k cs. length cs + 2*k + 1 \<le> B \<Longrightarrow>
     derives B p (pair_store k cs) (replicate (k choose h) ()) (pair_store k cs)"
    and room: "length bs + 2*n \<le> B"
  shows "derives B (advance p) (pair_store n bs)
    (replicate (n choose Suc h) ()) (pair_store 0 (replicate n True @ bs))"
  using room
proof (induction n arbitrary: bs)
  case 0
  show ?case unfolding advance_def by (simp add: derives.stop marked_def peek_def)
next
  case (Suc n bs)
  have space1: "length bs < B" using Suc.prems by (simp; linarith)
  have space2: "length (True#bs) + 2*n + 1 \<le> B" using Suc.prems by (simp; linarith)
  have space3: "length (True#bs) + 2*n \<le> B" using Suc.prems by (simp; linarith)
  note space = space1 space2 space3
  note body = mark_step[OF space(1) step[OF space(2)]]
  note rest = Suc.IH[OF space(3)]
  have d: "derives B (advance p) (pair_store (Suc n) bs)
      (replicate (n choose h) () @ replicate (n choose Suc h) ())
      (pair_store 0 (replicate n True @ True#bs))"
    unfolding advance_def
    by (rule derives.more[OF _ body rest[unfolded advance_def]]) (simp_all add: marked_def peek_def)
  have rep: "replicate n True @ True#bs = True#(replicate n True @ bs)"
    by (induction n) simp_all
  show ?case using d by (simp add: replicate_add rep)
qed

theorem enumerate_correct:
  "length bs + 2*n + 1 \<le> B \<Longrightarrow>
   derives B (enumerate_subsets h) (pair_store n bs) (replicate (n choose h) ()) (pair_store n bs)"
proof (induction h arbitrary: n bs)
  case 0
  show ?case by (simp add: derives.send)
next
  case (Suc h n bs)
  have b1: "length bs < B" using Suc.prems by linarith
  have b2: "length (False#bs) + 2*n \<le> B" using Suc.prems by (simp; linarith)
  have b3: "0+n \<le> B" using Suc.prems by linarith
  note b = b1 b2 b3
  note run = advance_correct[OF Suc.IH b(2)]
  note rewound = rewind_correct[OF b(3), where bs=bs, simplified]
  show ?case unfolding enumerate_subsets.simps
    by (rule derives_seq0[OF push_frame[OF b(1)] derives_seq_end[OF run derives_seq0[OF rewound pop_frame]]])
qed

section \<open>The uniform certificate\<close>

definition subset_grammar :: "nat \<Rightarrow> (unit,bool,bool,unit,unit) grammar" where
  "subset_grammar h = Grammar 3 False (\<lambda>_. True) () [((), inline_rhs (enumerate_subsets h))]"

definition subset_output :: "nat \<Rightarrow> unit list \<Rightarrow> unit list" where
  "subset_output h x = replicate (length x choose h) ()"

lemma subset_ok: "well_formed (subset_grammar h)"
  by (simp add: well_formed_def subset_grammar_def inj_def)

lemma subset_start: "start_phrase (subset_grammar h) = enumerate_subsets h"
  by (simp add: subset_grammar_def Let_def)

lemma subset_input: "input_attributes (subset_grammar h) xs = pair_store (length xs) []"
proof -
  have eq: "map (\<lambda>_. True) xs = replicate (length xs) True"
    by (induction xs) auto
  show ?thesis by (auto simp: fun_eq_iff input_attributes_def subset_grammar_def pair_store_def eq)
qed

theorem subset_translates:
  "\<exists>b. translates (subset_grammar h) xs (subset_output h xs) b \<and> b \<le> 2 * length xs + 1"
  by (subst translates_within[OF subset_ok]) (simp, unfold subset_start subset_input subset_output_def,
      rule exI, rule enumerate_correct, simp)

theorem subset_certified: "certified (subset_grammar h)"
  unfolding certified_def
proof (intro conjI allI)
  show "well_formed (subset_grammar h)" by (rule subset_ok)
  fix xs :: "unit list"
  obtain b where tr: "translates (subset_grammar h) xs (subset_output h xs) b"
    and b: "b \<le> 2 * length xs + 1" using subset_translates by blast
  show "\<exists>ys b. translates (subset_grammar h) xs ys b \<and>
      b + 2 \<le> multiplier (subset_grammar h) * (length xs + 1)"
    by (intro exI conjI, rule tr) (use b in \<open>simp add: subset_grammar_def; linarith\<close>)
qed

theorem subset_function:
  "generates (subset_grammar h) xs ys \<longleftrightarrow> ys = subset_output h xs"
proof -
  have out: "generates (subset_grammar h) xs (subset_output h xs)"
    using subset_translates unfolding generates_def by blast
  show ?thesis using out generates_unique by blast
qed

theorem subset_depth: "grammar_nesting (subset_grammar h) = h"
  by (simp only: grammar_nesting_def subset_start enum_depth)

section \<open>Lower bound against arbitrary finite presentations\<close>

text \<open>In Pascal's recurrence, the last m increments are each at least
  the first increment of that block. This avoids division and asymptotics.\<close>

lemma choose_block:
  fixes m n h :: nat
  shows "m * (n choose h) \<le> ((n+m) choose Suc h)"
proof (induction m)
  case 0 then show ?case by simp
next
  case (Suc m)
  have mono: "(n choose h) \<le> ((n+m) choose h)" by (rule binomial_right_mono) simp
  show ?case using add_le_mono[OF mono Suc.IH] by (simp add: add.commute)
qed

lemma choose_power: "m ^ h \<le> ((h*m) choose h)" for m h :: nat
proof (induction h)
  case 0 show ?case by simp
next
  case (Suc h)
  have "m * m ^ h \<le> m * ((h*m) choose h)" by (rule mult_left_mono[OF Suc.IH]) simp
  also have "\<dots> \<le> ((h*m + m) choose Suc h)" by (rule choose_block)
  finally show ?case by (simp add: power_Suc mult.commute add.commute)
qed

lemma growth_obstruction:
  fixes h d w K :: nat
  assumes grow: "\<And>n. (n choose h) \<le> w * (2*K*(n+1)) ^ d"
  shows "h \<le> d"
proof (rule ccontr)
  assume "\<not> h \<le> d"
  then have hd: "Suc d \<le> h" by simp
  let ?a = "2 * K * (h + 1)"
  let ?c = "w * ?a ^ d"
  let ?m = "Suc ?c"
  have small: "h * ?m + 1 \<le> (h + 1) * ?m" by (simp add: add_mult_distrib)
  have "Suc ?c * ?m ^ d = ?m ^ Suc d" by (simp only: power_Suc)
  also have "\<dots> \<le> ?m ^ h" by (rule power_increasing[OF hd]) simp
  also have "\<dots> \<le> ((h * ?m) choose h)" by (rule choose_power)
  also have "\<dots> \<le> w * (2*K*(h*?m+1)) ^ d" by (rule grow)
  also have "\<dots> \<le> w * (2*K*((h+1)*?m)) ^ d"
    by (intro mult_left_mono power_mono small) simp_all
  also have "\<dots> = ?c * ?m ^ d" by (simp only: mult.assoc[symmetric] power_mult_distrib)
  finally have "Suc ?c * ?m ^ d \<le> ?c * ?m ^ d" .
  then show False by simp
qed

theorem subset_minimal:
  fixes G :: "('v,'i::finite,'a::finite,unit,unit) grammar"
  assumes cert: "certified G" and out: "\<And>xs. generates G xs (subset_output h xs)"
  shows "h \<le> grammar_nesting G"
proof (rule growth_obstruction[where w="grammar_work G" and K="multiplier G"])
  fix n :: nat
  show "(n choose h) \<le> grammar_work G * (2 * multiplier G * (n+1)) ^ grammar_nesting G"
    using grammar_output_bound[OF cert out, of "replicate n ()"] by (simp add: subset_output_def)
qed

theorem depth_hierarchy:
  fixes G :: "('v,'i::finite,'a::finite,unit,unit) grammar"
  assumes "certified G" "grammar_nesting G < h"
  shows "certified (subset_grammar h) \<and> grammar_nesting (subset_grammar h) = h \<and>
    generates G \<noteq> generates (subset_grammar h)"
proof -
  have neq: "generates G \<noteq> generates (subset_grammar h)"
  proof
    assume eq: "generates G = generates (subset_grammar h)"
    have "h \<le> grammar_nesting G" by (rule subset_minimal[OF assms(1)]) (simp only: eq subset_function)
    with assms(2) show False by simp
  qed
  then show ?thesis using subset_certified subset_depth by blast
qed

end
