theory Shortcut_Link
  imports RTG.RTG_Syntax Bracket_Clock Reference_Key_Prediction
begin

section \<open>A candidate shortcut at each open bracket\<close>

fun ck_scalar :: "clock_cell \<Rightarrow> scalar" where
  "ck_scalar (CkChar c) = c" | "ck_scalar (CkKey c) = c" | "ck_scalar _ = scalar_of 0"

fun hint :: "(source \<times> nat) option \<Rightarrow> clock_cell list" where
  "hint None = [CkGate,CkEnd]"
| "hint (Some (key,m)) = CkGate # ticks m @ CkSize # map CkKey key @ [CkEnd]"

fun hint_body :: "clock_cell list \<Rightarrow> (source \<times> nat) option" where
  "hint_body (CkSize # cs) = Some (map ck_scalar (takeWhile (\<lambda>a. a \<noteq> CkEnd) cs),0)"
| "hint_body (CkTick # cs) = map_option (\<lambda>(key,m). (key,Suc m)) (hint_body cs)"
| "hint_body _ = None"

lemma hint_restore:
  "hint_body (tl (hint p @ ws)) = p"
proof (cases p)
  case None then show ?thesis by simp
next
  case (Some pair)
  obtain key m where pair: "pair = (key,m)" by (cases pair)
  have a: "takeWhile (\<lambda>a. a \<noteq> CkEnd) (map CkKey key @ CkEnd#ws) = map CkKey key" by (induction key; simp_all)
  have b: "hint_body (ticks m @ CkSize # map CkKey key @ CkEnd#ws) = Some (key,m)"
    by (induction m; simp_all add: a comp_def)
  show ?thesis using b by (simp add: Some pair)
qed

lemma hint_window:
  "length (hint p) \<le> 4000 \<Longrightarrow> hint_body (tl (take 4000 (hint p @ ws))) = p"
  by (simp add: min_absorb2 hint_restore)

fun ck_result :: "source option \<Rightarrow> clock_cell list" where
  "ck_result None = []" | "ck_result (Some key) = CkGate # map CkKey key"

fun ck_unresult :: "clock_cell list \<Rightarrow> source option" where
  "ck_unresult [] = None" | "ck_unresult (x#xs) = Some (map ck_scalar xs)"

lemma ck_unresult_ok [simp]: "ck_unresult (ck_result p) = p" by (cases p; simp add: comp_def)

rtg_fragment ck_open :: ck_phrase where
  "ck_open" ::=
    bind_top "window CkIn 1000" "xs"
      (ck_align
       \<open>pushes CkLine (rev (hint (prediction (map ck_scalar xs))))\<close>
       \<open>drain CkBack CkLine\<close>)
rtg_end

rtg_fragment ck_check :: "nat \<Rightarrow> ck_phrase" where
  "ck_check m" ::=
    bind_top "window CkLine 4000" "cs"
      (let_top "p" "hint_body (tl cs)"
         (\<open>discard CkLine (length (hint p))\<close>
          \<open>drain CkBack CkLine\<close>
          \<open>pushes CkOut (rev (ck_result (verify_prediction p m)))\<close>))
rtg_end

rtg_fragment ck_close :: ck_phrase where
  "ck_close" ::=
    ck_align
    bind_top "window CkLine 1000" "cs"
      (\<open>scan_while CkLine CkBack (\<lambda>a. a = CkTick)\<close>
       \<open>ck_check (length (takeWhile (\<lambda>a. a = CkTick) cs))\<close>)
rtg_end

lemma ck_open_derives:
  assumes cap: "length xs + length (hint p) + length ws \<le> n" and p: "prediction (take 1000 xs) = p"
  shows "derives n ck_open (clock xs (ticks (length xs) @ ws)) [] (clock xs (ticks (length xs) @ hint p @ ws))"
  unfolding ck_open_def by (rule window_derives) (use cap ck_mark[OF cap] in \<open>simp_all add: take_map comp_def p\<close>)

lemma ck_check_derives:
  assumes cap: "k + length (hint p) + length ws \<le> n" and len: "length (hint p) \<le> 4000"
  shows "derives n (ck_check m) (ck_at xs [] (hint p @ ws) k []) []
     (ck_at xs [] (ticks k @ ws) 0 (ck_result (verify_prediction p m)))"
proof -
  let ?s = "ck_at xs [] (hint p @ ws) k []"
  let ?t = "clock xs (ticks k @ ws)"
  let ?r = "ck_result (verify_prediction p m)"
  have top: "?s CkLine = hint p @ ws" by simp
  have eq: "?s(CkLine := ws) = ck_at xs [] ws k []" by (rule ext; case_tac x; simp)
  have toss: "derives n (discard CkLine (length (hint p))) ?s [] (ck_at xs [] ws k [])"
    using discard_derives[where s="?s" and i=CkLine and n=n, OF top] eq by simp
  have room: "k + length ws \<le> n" using cap by simp
  have len': "length ?r \<le> length (hint p)" by (cases p; simp add: verify_prediction_def split: prod.splits if_splits)
  have eq': "?t(CkOut := ?r) = ck_at xs [] (ticks k @ ws) 0 ?r" by (rule ext; case_tac x; simp)
  have push: "derives n (pushes CkOut (rev ?r)) ?t [] (ck_at xs [] (ticks k @ ws) 0 ?r)"
    using pushes_derives[where s="?t" and dst=CkOut and n=n and xs="rev ?r"] eq' cap len' by simp
  show ?thesis unfolding ck_check_def by (rule window_derives, use cap in simp)
    (simp only: ck_at.simps hint_window[OF len] Let_def derives_seq0[OF toss derives_seq0[OF ck_unalign[OF room] push]])
qed

lemma ck_close_derives:
  assumes cap: "length xs + k + length (hint p) + length ws \<le> n" and len: "length (hint p) \<le> 4000"
  shows "derives n ck_close (clock xs (ticks (length xs + k) @ hint p @ ws)) []
     (ck_at xs [] (ticks (length xs + k) @ ws) 0 (ck_result (verify_prediction p (min 1000 k))))"
proof -
  obtain v where h: "hint p = CkGate # v" by (cases p; auto)
  have a: "length xs \<le> n" using cap by simp
  have b: "k + 1 + length (v @ ws) + length xs \<le> n" using cap h by (simp; arith)
  have c: "derives n (scan_while CkLine CkBack (\<lambda>a. a=CkTick))
     (ck_at xs [] (ticks k @ hint p @ ws) (length xs) []) [] (ck_at xs [] (hint p @ ws) (length xs + k) [])"
    using ck_skip_ticks[OF b, where xs=xs] by (simp add: h)
  have win: "length (takeWhile (\<lambda>a. a=CkTick) (take 1000 (ticks k @ hint p @ ws))) = min 1000 k"
    by (simp only: h append_Cons ck_window)
  note rest = derives_seq0[OF c ck_check_derives[OF cap len, where m="min 1000 k"]]
  show ?thesis unfolding ck_close_def by (simp only: replicate_add append_assoc,
    rule derives_seq0[OF ck_align_derives[OF a]], rule window_derives, use cap in \<open>simp; arith\<close>)
    (simp only: ck_at.simps win, use rest in \<open>simp only: replicate_add append_assoc\<close>)
qed

end
