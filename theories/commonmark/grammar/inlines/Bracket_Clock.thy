theory Bracket_Clock
  imports RTG.RTG_Syntax Two_Sided_Trimming
begin

section \<open>One shared unary scale for all live brackets\<close>

text \<open>The scale has one tick per source scalar. Inserting and removing a
  boundary uses a tandem scan against the unread suffix. In particular a
  bracket has no absolute position field. A close reads at most a thousand
  ticks between the cursor and the first boundary, then erases the boundary.
  Even if intervening code spans skipped closing brackets, this recovers the
  length test for a shortcut label.\<close>

datatype clock_lane = CkIn | CkAux | CkLine | CkBack | CkOut
datatype clock_cell = CkChar scalar | CkTick | CkGate | CkSize | CkKey scalar | CkEnd

instance clock_lane :: finite
proof
  have "UNIV = set [CkIn,CkAux,CkLine,CkBack,CkOut]" by (rule UNIV_eq_I; case_tac x; simp)
  then show "finite (UNIV :: clock_lane set)" by (metis finite_set)
qed

instance clock_cell :: finite
proof
  have u: "UNIV = range CkChar \<union> range CkKey \<union> {CkTick,CkGate,CkSize,CkEnd}"
    by (rule UNIV_eq_I; case_tac x; simp add: image_iff)
  show "finite (UNIV :: clock_cell set)" by (subst u) simp
qed

type_synonym ck_phrase = "(clock_lane,clock_cell,scalar) phrase"
type_synonym ck_store = "(clock_lane,clock_cell) store"

abbreviation ticks :: "nat \<Rightarrow> clock_cell list" where "ticks n \<equiv> replicate n CkTick"

fun ck_at :: "source \<Rightarrow> source \<Rightarrow> clock_cell list \<Rightarrow> nat \<Rightarrow> clock_cell list \<Rightarrow> ck_store" where
  "ck_at xs ys ws k out CkIn = map CkChar xs"
| "ck_at xs ys ws k out CkAux = map CkChar ys"
| "ck_at xs ys ws k out CkLine = ws"
| "ck_at xs ys ws k out CkBack = ticks k"
| "ck_at xs ys ws k out CkOut = out"

abbreviation clock where "clock xs ws \<equiv> ck_at xs [] ws 0 []"

rtg_fragment ck_count :: ck_phrase where
  "ck_count" ::=
    while "\<lambda>v. v CkIn \<noteq> None" decreases "CkIn"
      (\<open>move1 CkIn CkAux\<close>
       push "CkLine" "CkTick")
rtg_end

rtg_fragment ck_start :: ck_phrase where
  "ck_start" ::=
    ck_count
    \<open>drain CkAux CkIn\<close>
rtg_end

rtg_fragment ck_align :: ck_phrase where
  "ck_align" ::=
    \<open>tandem CkIn CkAux CkLine CkBack (\<lambda>_. True)\<close>
    \<open>drain CkAux CkIn\<close>
rtg_end

lemma ck_move_in:
  assumes "length ys < n"
  shows "derives n (move1 CkIn CkAux) (ck_at (x#xs) ys ws k out) [] (ck_at xs (x#ys) ws k out)"
proof -
  have eq: "(ck_at (x#xs) ys ws k out)(CkIn := map CkChar xs, CkAux := CkChar x # map CkChar ys) = ck_at xs (x#ys) ws k out"
    by (rule ext; case_tac xa; simp)
  show ?thesis using move1_derives[where src=CkIn and dst=CkAux and n=n and s="ck_at (x#xs) ys ws k out" and x="CkChar x" and xs="map CkChar xs"] assms eq by simp
qed

lemma ck_count_derives:
  assumes "length xs + length ys \<le> n" "length xs + m \<le> n"
  shows "derives n ck_count (ck_at xs ys (ticks m) 0 []) [] (ck_at [] (rev xs @ ys) (ticks (length xs + m)) 0 [])"
  using assms
proof (induction xs arbitrary: ys m)
  case Nil then show ?case unfolding ck_count_def by (simp add: derives.stop peek_def)
next
  case (Cons x xs)
  have len: "length ys < n" using Cons.prems by simp
  let ?s = "ck_at xs (x#ys) (ticks m) 0 []"
  have put: "derives n (Store CkLine CkTick) ?s [] (ck_at xs (x#ys) (ticks (Suc m)) 0 [])"
  proof -
    have eq: "?s(CkLine := CkTick # ?s CkLine) = ck_at xs (x#ys) (ticks (Suc m)) 0 []"
      by (rule ext; case_tac xa; simp)
    show ?thesis using scalar_put[where s="?s" and i=CkLine and a=CkTick and n=n] Cons.prems eq by simp
  qed
  have tail: "derives n ck_count (ck_at xs (x#ys) (ticks (Suc m)) 0 []) []
    (ck_at [] (rev (x#xs) @ ys) (ticks (length (x#xs) + m)) 0 [])" using Cons.IH[of "x#ys" "Suc m"] Cons.prems by simp
  show ?case unfolding ck_count_def by (rule derives_more0[OF _ derives_seq0[OF ck_move_in[OF len] put] tail[unfolded ck_count_def]]) (simp_all add: peek_def)
qed

lemma ck_restore_input:
  assumes "length xs \<le> n"
  shows "derives n (drain CkAux CkIn) (ck_at [] (rev xs) ws k out) [] (ck_at xs [] ws k out)"
proof -
  let ?s = "ck_at [] (rev xs) ws k out"
  have eq: "?s(CkAux := [], CkIn := map CkChar xs) = ck_at xs [] ws k out" by (rule ext; case_tac x; simp)
  show ?thesis using drain_derives[where src=CkAux and dst=CkIn and s="?s" and n=n] assms eq by (simp add: rev_map)
qed

lemma ck_start_derives:
  assumes "length xs \<le> n"
  shows "derives n ck_start (clock xs []) [] (clock xs (ticks (length xs)))"
proof -
  have c: "derives n ck_count (clock xs []) [] (ck_at [] (rev xs) (ticks (length xs)) 0 [])"
    using ck_count_derives[where n=n and xs=xs and ys="[]" and m=0] assms by simp
  show ?thesis unfolding ck_start_def by (rule derives_seq0[OF c ck_restore_input[OF assms]])
qed
lemma ck_tandem_derives:
  assumes "length xs + length ys \<le> n" "length xs + k \<le> n"
  shows "derives n (tandem CkIn CkAux CkLine CkBack (\<lambda>_. True)) (ck_at xs ys (ticks (length xs) @ ws) k []) []
    (ck_at [] (rev xs @ ys) ws (length xs + k) [])"
  using assms
proof (induction xs arbitrary: ys k)
  case Nil then show ?case unfolding tandem_def by (simp add: derives.stop peek_def match_head_def)
next
  case (Cons x xs)
  have len: "length ys < n" using Cons.prems by simp
  let ?ws = "ticks (length xs) @ ws"
  let ?s = "ck_at xs (x#ys) (CkTick # ?ws) k []"
  have step: "derives n (move1 CkLine CkBack) ?s [] (ck_at xs (x#ys) ?ws (Suc k) [])"
  proof -
    have eq: "?s(CkLine := ?ws, CkBack := CkTick # ticks k) = ck_at xs (x#ys) ?ws (Suc k) []"
      by (rule ext; case_tac xa; simp)
    show ?thesis using move1_derives[where s="?s" and src=CkLine and dst=CkBack and n=n and x=CkTick and xs="?ws"] Cons.prems eq by simp
  qed
  have tail: "derives n (tandem CkIn CkAux CkLine CkBack (\<lambda>_. True)) (ck_at xs (x#ys) ?ws (Suc k) []) []
    (ck_at [] (rev (x#xs) @ ys) ws (length (x#xs) + k) [])" using Cons.IH[of "x#ys" "Suc k"] Cons.prems by simp
  have b: "derives n (move1 CkIn CkAux ;; move1 CkLine CkBack) (ck_at (x#xs) ys (ticks (length (x#xs)) @ ws) k []) [] (ck_at xs (x#ys) ?ws (Suc k) [])"
    by (simp only: length_Cons replicate_Suc append_Cons, rule derives_seq0[OF ck_move_in[OF len] step])
  show ?case unfolding tandem_def by (rule derives_more0[OF _ b tail[unfolded tandem_def]]) (simp_all add: peek_def match_head_def)
qed

lemma ck_align_derives:
  assumes "length xs \<le> n"
  shows "derives n ck_align (clock xs (ticks (length xs) @ ws)) [] (ck_at xs [] ws (length xs) [])"
proof -
  have a: "derives n (tandem CkIn CkAux CkLine CkBack (\<lambda>_. True)) (clock xs (ticks (length xs) @ ws)) []
    (ck_at [] (rev xs) ws (length xs) [])" using ck_tandem_derives[where ys="[]" and k=0 and xs=xs and n=n and ws=ws] assms by simp
  show ?thesis unfolding ck_align_def by (rule derives_seq0[OF a ck_restore_input[OF assms]])
qed

lemma ck_unalign:
  assumes "k + length ws \<le> n"
  shows "derives n (drain CkBack CkLine) (ck_at xs [] ws k out) [] (ck_at xs [] (ticks k @ ws) 0 out)"
proof -
  let ?s = "ck_at xs [] ws k out"
  have eq: "?s(CkBack := [], CkLine := ticks k @ ws) = ck_at xs [] (ticks k @ ws) 0 out" by (rule ext; case_tac x; simp)
  show ?thesis using drain_derives[where src=CkBack and dst=CkLine and s="?s" and n=n] assms eq by simp
qed

lemma ck_mark:
  assumes cap: "length xs + length hint_cells + length ws \<le> n"
  shows "derives n (ck_align ;; pushes CkLine (rev hint_cells) ;; drain CkBack CkLine)
    (clock xs (ticks (length xs) @ ws)) [] (clock xs (ticks (length xs) @ hint_cells @ ws))"
proof -
  let ?s = "ck_at xs [] ws (length xs) []"
  have eq: "?s(CkLine := hint_cells @ ws) = ck_at xs [] (hint_cells @ ws) (length xs) []" by (rule ext; case_tac x; simp)
  have push: "derives n (pushes CkLine (rev hint_cells)) ?s [] (ck_at xs [] (hint_cells @ ws) (length xs) [])"
    using pushes_derives[where s="?s" and xs="rev hint_cells" and n=n and dst=CkLine] cap eq by (simp; arith)
  show ?thesis by (rule derives_seq0[OF ck_align_derives derives_seq0[OF push ck_unalign]]) (use cap in simp_all)
qed

lemma ck_window:
  "length (takeWhile (\<lambda>a. a=CkTick) (take 1000 (ticks k @ CkGate # ws))) = min 1000 k"
proof -
  have "takeWhile (\<lambda>a. a=CkTick) (take m (ticks k @ CkGate # ws)) = ticks (min m k)" for m
    by (induction k arbitrary: m; case_tac m; simp)
  then show ?thesis by simp
qed

lemma ck_skip_ticks:
  assumes cap: "k + 1 + length ws + m \<le> n"
  shows "derives n (scan_while CkLine CkBack (\<lambda>a. a=CkTick)) (ck_at xs [] (ticks k @ CkGate # ws) m []) []
    (ck_at xs [] (CkGate # ws) (m+k) [])"
proof -
  let ?s = "ck_at xs [] (ticks k @ CkGate # ws) m []"
  have pre: "takeWhile (\<lambda>a. a=CkTick) (ticks k @ CkGate # ws) = ticks k"
    "dropWhile (\<lambda>a. a=CkTick) (ticks k @ CkGate # ws) = CkGate # ws" by (induction k; simp_all)+
  have eq: "?s(CkLine := CkGate # ws, CkBack := ticks k @ ticks m) = ck_at xs [] (CkGate # ws) (m+k) []"
    by (rule ext; case_tac x; simp add: replicate_add add.commute)
  show ?thesis using scan_while_derives[where s="?s" and n=n and src=CkLine and dst=CkBack and p="\<lambda>a. a=CkTick"] cap eq
    by (simp add: pre; arith)
qed

end
