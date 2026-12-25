theory Search_Evaluator imports Stage_Compiler begin

definition step_eval :: "family3 \<Rightarrow> evaluator \<Rightarrow> evaluator \<Rightarrow> evaluator" where
 "step_eval F U V n d s =
   (if even n then U (n div 2) d s else
     (case prod_decode (n div 2) of (i,b) \<Rightarrow>
       stage_compile (\<lambda>x. x \<notin> set_decode b) (signal (F i) V) d s))"

primrec history :: "family3 \<Rightarrow> evaluator \<Rightarrow> nat \<Rightarrow> evaluator" where
 "history F U 0 = (\<lambda>_ _ _. None)"
| "history F U (Suc s) = (\<lambda>n d t. if t=s then step_eval F U (history F U s) n d s
        else history F U s n d t)"

definition machine :: "family3 \<Rightarrow> evaluator \<Rightarrow> evaluator" where
 "machine F U n d t = step_eval F U (history F U t) n d t"

lemma earlier: "t<s \<Longrightarrow> history F U s n d t = machine F U n d t"
  by (induction s; simp add: machine_def less_Suc_eq; blast)

lemma unfold_machine:
 "machine F U n d s = step_eval F U (machine F U) n d s"
proof -
  have e: "stage_compile W (signal R (history F U s)) d s =
        stage_compile W (signal R (machine F U)) d s" for W R
    by (rule compile_local; rule signal_local[OF earlier]; assumption)
  show ?thesis by (subst machine_def) (simp only: step_eval_def e split: prod.splits)
qed

lemma odd_program:
 "machine F U (2*prod_encode (i,b)+1) d s =
   stage_compile (\<lambda>x. x \<notin> set_decode b) (signal (F i) (machine F U)) d s"
  by (subst unfold_machine, simp add: step_eval_def)

theorem machine_builds_iff:
 "builds (machine F U) (shifted (signal (F i) (machine F U))) \<longleftrightarrow> third (F i)"
proof
  show "builds (machine F U) (shifted (signal (F i) (machine F U))) \<Longrightarrow> third (F i)"
    unfolding signal_def using defeat_selectors[where U="machine F U" and R="F i"] by blast
next
  assume yes: "third (F i)"
  let ?V = "machine F U"
  let ?e = "signal (F i) ?V"
  let ?W = "occurred ?e"
  let ?X = "{x. \<not>?W x}"
  let ?n = "2*prod_encode (i,set_encode ?X)+1"
  have f: "finite ?X" unfolding signal_def single_labels domain_of_def[symmetric]
    by (rule cofinite_injury[OF yes])
  have eq: "(\<lambda>x. x \<notin> set_decode (set_encode ?X)) = ?W" by (simp add: f)
  have run: "?V ?n d s = stage_compile ?W ?e d s" for d s by (simp only: odd_program eq)
  have total: "\<exists>s. ?V ?n d s = Some (compile ?W ?e d)" for d
  proof -
    let ?b = "wait_all ?W ?e (cyc d)"
    have r: "ready_at ?W ?e (cyc d) ?b" unfolding ready_at_def by (rule wait_all_terminates)
    have t: "\<exists>b\<le>max (pre d) ?b + cyc d. ready_at ?W ?e (cyc d) b \<and>
               max (pre d) b + cyc d \<le> max (pre d) ?b + cyc d"
        by (rule exI[of _ ?b]) (simp add: r)
    show ?thesis by (rule exI[of _ "max (pre d) ?b + cyc d"]) (simp only: run stage_compile_def t if_True)
  qed
  have inv: "inverse_codes (shifted ?e) (compile ?W ?e)" unfolding signal_def
    by (rule Inversion.compile_inverse_codes[OF single_unique])
  show "builds ?V (shifted ?e)" unfolding builds_def
    by (rule exI[of _ ?n], rule exI[of _ "compile ?W ?e"], rule conjI, rule inv, rule conjI, rule allI, rule total)
       (simp only: run stage_compile_def; auto split: if_splits)
qed
end
