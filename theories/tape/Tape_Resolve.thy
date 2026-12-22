theory Tape_Resolve
  imports Tape_EShift Tape_EHit
begin

section \<open>Searching for and resolving delimiter pairs\<close>

definition e_seek :: "scalar \<Rightarrow> residue \<Rightarrow> bool \<Rightarrow> e_script" where
  "e_seek d r co = (scan_while EStack EBack (\<lambda>a. \<not> admissible d r co a) ;;
      Inspect (\<lambda>v. if v EStack = None then drain EBack EStack ;; e_miss else e_hit))"

definition e_turn :: e_script where
  "e_turn = Inspect (\<lambda>v. case v EReg of Some (RunHead (Desc d r co _)) \<Rightarrow> e_seek d r co | _ \<Rightarrow> e_shift)"

definition e_active :: "(e_lane,piece_cell) tops \<Rightarrow> bool" where
  "e_active v = (v EReg \<noteq> None \<or> v EInput \<noteq> None)"

definition e_resolve :: e_script where
  "e_resolve = (Loop (Consume2 EInput EPending) e_active e_turn ;; route EStack EInput settle)"

text \<open>Each turn that is followed by another turn consumes input or
  pending run cells, so the combined length of both tracks drops.\<close>

lemma e_loop_more:
  assumes guard: "e_active (peek s)" and one: "runs n e_turn s [] u" and rest: "runs n e_resolve u [] t"
    and prog: "e_active (peek u) \<Longrightarrow> length (u EInput) + length (u EPending) < length (s EInput) + length (s EPending)"
  shows "runs n e_resolve s [] t"
proof -
  obtain v where a: "runs n (Loop (Consume2 EInput EPending) e_active e_turn) u [] v"
    and b: "runs n (route EStack EInput settle) v [] t"
    using rest[unfolded e_resolve_def] by (cases rule: runs.cases) auto
  show ?thesis unfolding e_resolve_def by (rule runs_seq0[OF runs_more0[OF guard one a] b]) (use prog in simp)
qed

lemma e_loop_finish:
  assumes "length s \<le> n"
  shows "runs n e_resolve (e_idle [] s) [] (e_idle (rev (settled s)) [])"
proof -
  have a: "runs n (Loop (Consume2 EInput EPending) e_active e_turn) (e_idle [] s) [] (e_idle [] s)"
    by (rule runs.stop) (simp add: e_active_def peek_def)
  have b: "runs n (route EStack EInput settle) (e_idle [] s) [] (e_idle (rev (settled s)) [])"
    using route_runs[where src=EStack and dst=EInput and s="e_idle [] s" and f=settle and n=n]
      order_trans[OF settled_length[of s] assms] by simp
  show ?thesis unfolding e_resolve_def by (rule runs_seq0[OF a b])
qed

lemma e_loop_shift:
  assumes ne: "xs \<noteq> []" and one: "runs n e_shift (e_idle xs s) [] u" and rest: "runs n e_resolve u [] t"
    and prog: "length (u EInput) + length (u EPending) < length xs"
  shows "runs n e_resolve (e_idle xs s) [] t"
proof -
  have a: "runs n e_turn (e_idle xs s) [] u" unfolding e_turn_def by (rule runs.inspect) (simp add: peek_def one)
  have g: "e_active (peek (e_idle xs s))" using ne by (cases xs; simp add: e_active_def peek_def)
  show ?thesis by (rule e_loop_more[OF g a rest]) (use prog in simp)
qed

lemma e_loop_word:
  assumes cap: "length (finished w @ xs) + length s \<le> n"
    and tail: "runs n e_resolve (e_idle xs (rev (finished w) @ s)) [] t"
  shows "runs n e_resolve (e_idle (finished w @ xs) s) [] t"
  using cap tail
proof (induction w arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons a w)
  have a: "runs n e_shift (e_idle (finished (a#w) @ xs) s) [] (e_idle (finished w @ xs) (DoneCell a # s))"
    by (simp only: list.map append_Cons; rule e_shift_done; use Cons.prems(1) in simp)
  have prog: "length (e_idle (finished w @ xs) (DoneCell a # s) EInput) + length (e_idle (finished w @ xs) (DoneCell a # s) EPending)
      < length (finished (a#w) @ xs)" by simp
  show ?case by (rule e_loop_shift[OF _ a _ prog], simp, rule Cons.IH) (use Cons.prems in simp_all)
qed

lemma e_loop_seek:
  assumes step: "runs n (e_seek d r co) (e_pending xs s d r m co) [] u" and rest: "runs n e_resolve u [] t"
    and prog: "length (u EInput) + length (u EPending) < length xs + m"
  shows "runs n e_resolve (e_pending xs s d r m co) [] t"
proof -
  have a: "runs n e_turn (e_pending xs s d r m co) [] u" unfolding e_turn_def
    by (rule runs.inspect) (simp add: peek_def step)
  have g: "e_active (peek (e_pending xs s d r m co))" by (simp add: e_active_def peek_def)
  show ?thesis by (rule e_loop_more[OF g a rest]) (use prog in simp)
qed

lemma e_scan_skipped:
  assumes pre: "list_all (\<lambda>a. \<not> admissible d r co a) prefix" and endp: "ys=[] \<or> admissible d r co (hd ys)"
    and cap: "length (prefix @ ys) \<le> n"
  shows "runs n (scan_while EStack EBack (\<lambda>a. \<not> admissible d r co a)) (e_pending xs (prefix@ys) d r m co) []
      (e_at xs ys (replicate m RunUnit) [RunHead (Desc d r co True)] (rev prefix))"
proof -
  let ?p = "\<lambda>a. \<not> admissible d r co a"
  have eq: "takeWhile ?p (prefix@ys) = prefix \<and> dropWhile ?p (prefix@ys) = ys"
    using pre by (induction prefix; use endp in \<open>cases ys; simp_all\<close>)
  show ?thesis using scan_while_runs[where src=EStack and dst=EBack and p="?p" and n=n
         and s="e_pending xs (prefix@ys) d r m co"] cap eq by simp
qed

lemma e_seek_none:
  assumes pre: "list_all (\<lambda>a. \<not> admissible d r co a) s" and m: "0 < m" and cap: "length xs + length s + (m+1) \<le> n"
  shows "runs n (e_seek d r co) (e_pending xs s d r m co) []
      (e_idle xs (e_shelve d r m co True @ s))"
proof -
  let ?v = "e_at xs [] (replicate m RunUnit) [RunHead (Desc d r co True)] (rev s)"
  have a: "runs n (scan_while EStack EBack (\<lambda>a. \<not> admissible d r co a)) (e_pending xs s d r m co) [] ?v"
    using e_scan_skipped[OF pre, where ys="[]" and n=n and xs=xs and m=m] cap by simp
  have b: "runs n (drain EBack EStack) ?v [] (e_pending xs s d r m co)"
    using drain_runs[where s="?v" and src=EBack and dst=EStack and n=n] cap by simp
  show ?thesis unfolding e_seek_def
    by (rule runs_seq0[OF a], rule runs.inspect) (simp only: peek_def e_rows list.case HOL.refl if_True
       runs_seq0[OF b e_miss_runs[OF m cap]])
qed
definition e_reduce :: "bool \<Rightarrow> piece_cell list \<Rightarrow> scalar \<Rightarrow> residue \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> piece_cell list \<Rightarrow> piece_cell list" where
  "e_reduce strong pre d a k cc s = (let u = (if strong then 2 else 1) in
     e_tag strong False # settled pre @ e_tag strong True #
       (if u < k then replicate (k-u) (OpenUnit d a cc) @ Bottom # s else s))"

definition e_recheck :: "piece_cell list \<Rightarrow> piece_cell list \<Rightarrow> scalar \<Rightarrow> residue \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> e_store" where
  "e_recheck xs z d r m co u = (if u<m then e_pending xs z d r (m-u) co else e_idle xs z)"

lemma e_seek_some:
  assumes pre: "list_all (\<lambda>a. \<not> admissible d r co a) prefix" and pass: "admissible d r co (OpenUnit d a cc)"
    and k: "0 < k" and m: "0 < m"
    and cap: "length xs + (length prefix + (k + 1 + length s)) + (m+1) \<le> n"
  shows "runs n (e_seek d r co) (e_pending xs (prefix @ replicate k (OpenUnit d a cc) @ Bottom # s) d r m co) []
    (e_recheck xs (e_reduce (2\<le>k \<and> 2\<le>m) prefix d a k cc s) d r m co (if 2\<le>k \<and> 2\<le>m then 2 else 1))"
proof -
  let ?ys = "replicate k (OpenUnit d a cc) @ Bottom # s"
  let ?t = "e_at xs ?ys (replicate m RunUnit) [RunHead (Desc d r co True)] (rev prefix)"
  have e: "?ys=[] \<or> admissible d r co (hd ?ys)" using k pass by (cases k; simp)
  have len: "length (prefix@?ys) \<le> n" using cap by simp
  have pk: "peek ?t EStack \<noteq> None" using k by (cases k; simp add: peek_def)
  note scan = e_scan_skipped[where xs=xs and m=m, OF pre e len]
  note hit = e_hit_runs[OF k m cap, where a=a and d=d and r=r and co=co and cc=cc]
  show ?thesis unfolding e_seek_def by (rule runs_seq0[OF scan], rule runs.inspect)
    (simp only: pk if_False e_reduce_def e_recheck_def Let_def hit)
qed

lemma reduce_budget:
  assumes "0 < k" "0 < m" "length xs + (length prefix + (k+1+length s)) + (m+1) \<le> n"
    "strong = (2 \<le> k \<and> 2 \<le> m)" "u = (if strong then 2 else 1)"
  shows "length xs + length (e_reduce strong prefix d a k cc s) + (if u < m then m-u+1 else 0) \<le> n"
  by (rule order_trans[OF e_hit_budget[where d=d and a=a and cc=cc, OF assms(1,2,4,5)] assms(3)]) (simp only: e_reduce_def Let_def assms(5))

end
