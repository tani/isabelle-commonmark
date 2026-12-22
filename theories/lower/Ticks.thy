theory Ticks imports Witness begin
lemma simples [simp]:
 "simple []" "simple (x#xs) = (x\<in>{a,b,scalar_of 100} \<and> simple xs)"
 "simple (xs@ys) = (simple xs \<and> simple ys)" "simple (replicate n b)"
 by (auto simp: simple_def)

lemma txt_lb: "simple s \<Longrightarrow> cvr_text s z = rev s @ z"
 unfolding cvr_text_def
 by (induction s arbitrary: z) (auto simp: cvr_text_char_def nums Let_def)

lemma code: "simple s \<Longrightarrow> cvi_code_text s = s"
proof -
 assume h: "simple s"
 have "map (\<lambda>c. if c = cvi_lf then cvi_sp else c) s = s"
   using h by (induction s) (auto simp: cvi_defs)
 with h show ?thesis by (cases s) (auto simp: cvi_code_text_def Let_def cvi_defs)
qed

lemma emit_a: "emits refs r y \<Longrightarrow> emits refs (a#r) (a#y)"
 by (rule emit_step[where u="[a]" and v=y and x="Text [a]" and p="Some a" and t=r, unfolded append_Cons append_Nil])
    (simp_all add: cvi_step_def cvi_lex_def cvi_text_def cvi_defs nums txt_lb)

lemma tick_scan [simp]:
 "takeWhile (\<lambda>x. x = b) (replicate n b @ a # s) = replicate n b"
 "dropWhile (\<lambda>x. x = b) (replicate n b @ a # s) = a # s"
 by (induction n) simp_all

definition marked where "marked w = ascii ''<code>'' @ w @ ascii ''</code>''"
lemma emit_ticks:
 assumes "cvi_close_run (Suc n) [] (a#s) = None" "emits refs (a#s) y"
 shows "emits refs (replicate (Suc n) b @ a#s) (replicate (Suc n) b @ y)"
 apply (rule emit_step[where x="Text (replicate (Suc n) b)" and p="Some b" and t="a#s"])
 using assms
 by (simp_all add: cvi_step_def cvi_lex_def cvi_text_def cvi_defs Let_def txt_lb del: cvi_close_run.simps)

lemma emit_code:
 assumes "cvi_close_run (Suc n) [] (a#s) = Some (w,t)" "simple w" "emits refs t y"
 shows "emits refs (replicate (Suc n) b @ a#s) (marked w @ y)"
 apply (rule emit_step[where x="CodeSpan w" and p="Some b" and t=t])
 using assms
 by (simp_all add: cvi_step_def cvi_lex_def cvi_defs Let_def code txt_lb marked_def cvr_lit_def cvr_put_def del: cvi_close_run.simps)

fun runs :: "nat list \<Rightarrow> source" where
 "runs [] = []"
| "runs (n#ns) = replicate n b @ a # runs ns"
abbreviation posruns where "posruns ns \<equiv> filter (\<lambda>i::nat. 0<i) ns"
lemma runs_app [simp]: "runs (xs@ys) = runs xs @ runs ys" by (induction xs) auto
lemma runs_clean [simp]: "simple (runs xs)" by (induction xs) auto
lemma runs_len: "length (runs xs) = sum_list xs + length xs" by (induction xs) auto
lemma close_block:
 "cvi_close_run n acc (runs (Suc k#ns)) =
  (if Suc k = n then Some (rev acc,a#runs ns)
   else cvi_close_run n (replicate (Suc k) b @ acc) (a#runs ns))"
 by (subst runs.simps, simp only: replicate.simps append_Cons,
     subst cvi_close_run.simps(2), simp add: Let_def cvi_tick_def del: cvi_close_run.simps)

lemma absent: "0<n \<Longrightarrow> (cvi_close_run n acc (runs ns) = None) = (n\<notin>set ns)"
proof (induction ns arbitrary: acc)
 case Nil then show ?case by simp
next
 case (Cons k ns)
 show ?case using Cons by (cases k) (simp_all add: close_block cvi_tick_def del: runs.simps(2),
   simp add: cvi_tick_def)
qed

lemma close_body:
 "cvi_close_run n acc s = Some (w,t) \<Longrightarrow> simple acc \<Longrightarrow> simple s \<Longrightarrow>
   simple w \<and> simple t \<and> length w + length t \<le> length acc + length s"
proof (induction n acc s rule: cvi_close_run.induct)
 case (1 n acc) then show ?case by simp
next
 case (2 n acc x xs)
 have sr: "simple (rev acc)" using 2 by (simp add: simple_def)
 have sd: "simple (dropWhile (\<lambda>c. c = b) (x#xs))"
   using "2.prems"(3) unfolding simple_def by (meson set_dropWhileD)
 have len: "length (takeWhile (\<lambda>c. c = b) (x#xs)) + length (dropWhile (\<lambda>c. c = b) (x#xs)) = length (x#xs)"
   by (metis length_append takeWhile_dropWhile_id)
 show ?case using 2 sr sd len
   by (auto simp: Let_def cvi_tick_def split: if_splits; metis add.assoc add.commute)
qed
lemma close_tail:
 "cvi_close_run n acc (runs ns) = Some (w,t) \<Longrightarrow> \<exists>ms. t = a#runs ms \<and> length ms < length ns"
proof (induction ns arbitrary: acc)
 case Nil then show ?case by simp
next
 case (Cons k ns)
 show ?case
 proof (cases k)
  case 0
  with Cons.prems have "cvi_close_run n (a#acc) (runs ns) = Some (w,t)" by (simp add: cvi_tick_def)
  then show ?thesis using Cons.IH by fastforce
 next
  case (Suc m)
  from Cons.prems[unfolded Suc close_block] show ?thesis
   using Cons.IH[of "a#(replicate (Suc m) b @ acc)"] by (auto simp: cvi_tick_def split: if_splits)
 qed
qed

lemma runs_emit:
 "\<exists>y. emits [] (runs ns) y \<and> length y \<le> 14*length (runs ns) \<and>
       (cmark \<notin> set y \<longleftrightarrow> distinct (posruns ns))"
proof (induction ns rule: length_induct)
 case (1 ns)
 show ?case
 proof (cases ns)
  case Nil then show ?thesis using emit_empty by fastforce
 next
  case (Cons k ks)
  obtain u where eu: "emits [] (runs ks) u" and lu: "length u \<le> 14*length (runs ks)"
     and cu: "cmark \<notin> set u \<longleftrightarrow> distinct (posruns ks)" using "1.IH"[THEN spec, of ks] Cons by auto
  show ?thesis
  proof (cases k)
   case 0
   with Cons eu lu cu show ?thesis by (intro exI[of _ "a#u"]) (simp add: emit_a)
  next
   case (Suc j)
   have miss: "(cvi_close_run (Suc j) [] (a#runs ks) = None) = (Suc j \<notin> set ks)"
    by (simp add: cvi_tick_def absent)
   show ?thesis
   proof (cases "Suc j \<in> set ks")
    case False
    have e: "emits [] (replicate (Suc j) b @ a#runs ks) (replicate (Suc j) b @ a#u)"
      by (rule emit_ticks[OF _ emit_a[OF eu]]) (simp add: miss False del: cvi_close_run.simps)
    show ?thesis using False Suc Cons e lu cu
      by (intro exI[of _ "replicate (Suc j) b @ a#u"]) (auto; linarith)
   next
    case True
    then obtain w t where h: "cvi_close_run (Suc j) [] (a#runs ks) = Some (w,t)"
      using miss by (cases "cvi_close_run (Suc j) [] (a#runs ks)") auto
    have body: "simple w \<and> simple t \<and> length w + length t \<le> length (a#runs ks)"
      using close_body[OF h] by simp
    obtain ms where mt: "t=a#runs ms" "length ms < length ks"
      using close_tail[of "Suc j" "[a]" ks w t] h by (simp add: cvi_tick_def) blast
    obtain v where ev: "emits [] (runs ms) v" and lv: "length v \<le> 14*length (runs ms)"
      using "1.IH"[THEN spec, of ms] Cons mt by auto
    have e: "emits [] (replicate (Suc j) b @ a#runs ks) (marked w @ a#v)"
     by (rule emit_code[OF h]) (use body mt ev in \<open>auto intro: emit_a\<close>)
    have ch: "cmark \<in> set (marked w)" by (simp add: marked_def ascii_def)
    have lh: "length (marked w) = 13 + length w" by (simp add: marked_def ascii_def)
    show ?thesis using Cons Suc True e ch lh body lv mt
      by (intro exI[of _ "marked w @ a#v"]) (simp; linarith)
   qed
  qed
 qed
qed

definition testCM where "testCM s \<longleftrightarrow> cmark \<notin> set (convert s)"
theorem run_observation:
 "testCM (a # runs ns) \<longleftrightarrow> distinct (posruns ns)"
 "length (convert (a # runs ns)) \<le> 14 * length (a # runs ns)"
proof -
 obtain y where e: "emits [] (runs ns) y" "length y \<le> 14*length (runs ns)"
    "cmark \<notin> set y \<longleftrightarrow> distinct (posruns ns)" using runs_emit by blast
 have h: "convert (a#runs ns) = para (a#y)"
   by (rule convert_emit[OF plain_block emit_a[OF e(1)]]) simp
 show "testCM (a # runs ns) \<longleftrightarrow> distinct (posruns ns)"
   by (simp add: testCM_def h para_def ascii_def e)
 show "length (convert (a # runs ns)) \<le> 14 * length (a # runs ns)"
   using e(2) by (simp add: h para_def ascii_def)
qed
end
