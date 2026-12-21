theory CM_Tape_Offset
  imports CM_Tape_Window
begin

section \<open>Read-only decisions at a bounded displacement\<close>

type_synonym ('i,'a,'v) probe = "('v \<Rightarrow> ('i,'a) script) \<Rightarrow> ('i,'a) script"

text \<open>Like a window, the displacement is fixed when the subprogram is
  selected. Unlike a window, the probe may use additional empty tracks
  to examine an arbitrarily long suffix. The caller sees the entire input.\<close>

fun offset_probe :: "'i \<Rightarrow> nat \<Rightarrow> ('i,'a,'v) probe \<Rightarrow> ('i,'a,'v) probe" where
  "offset_probe i 0 q k = q k"
| "offset_probe i (Suc m) q k = Inspect (\<lambda>v. case v i of None \<Rightarrow> q k
    | Some x \<Rightarrow> Toss i ;; offset_probe i m q (\<lambda>b. Put i x ;; k b))"

lemma offset_probe_runs:
  assumes cap: "length (s i) \<le> n"
    and scan: "\<And>h. runs n (h answer) (s(i := drop m (s i))) out t \<Longrightarrow>
                   runs n (q h) (s(i := drop m (s i))) out t"
    and call: "runs n (k answer) s out t"
  shows "runs n (offset_probe i m q k) s out t"
  using cap scan call
proof (induction m arbitrary: k s)
  case 0 then show ?case by simp
next
  case (Suc m)
  show ?case
  proof (cases "s i")
    case Nil
    have eq: "s(i := drop (Suc m) (s i)) = s" using Nil by (auto simp: fun_eq_iff)
    show ?thesis by (simp only: offset_probe.simps, rule runs.inspect)
      (simp only: peek_def Nil list.case option.simps; rule Suc.prems(2)[where h=k, unfolded eq, OF Suc.prems(3)])
  next
    case (Cons x xs)
    let ?r = "s(i := xs)"
    have room: "length (?r i) < n" using Suc.prems(1) Cons by simp
    have pop: "runs n (Toss i) s [] ?r" by (rule runs.toss[where a=x]) (rule Cons)
    have eq: "?r(i := x # ?r i) = s" using Cons by (auto simp: fun_eq_iff)
    have put: "runs n (Put i x) ?r [] s"
      by (rule runs.put[where s="?r" and i=i and a=x, OF room, unfolded eq])
    have scan: "runs n (offset_probe i m q (\<lambda>b. Put i x ;; k b)) ?r out t"
      apply (rule Suc.IH[where s="?r" and k="\<lambda>b. Put i x ;; k b", OF less_imp_le[OF room] _ runs_seq0[OF put Suc.prems(3)]])
      apply (simp only: fun_upd_same fun_upd_upd)
      by (rule Suc.prems(2)[unfolded Cons drop_Suc_Cons])
    show ?thesis by (simp only: offset_probe.simps, rule runs.inspect)
       (simp only: peek_def Cons list.case option.simps runs_seq0[OF pop scan])
  qed
qed
section \<open>Composition of read-only passes\<close>

definition observes :: "nat \<Rightarrow> ('i,'a,'v) probe \<Rightarrow> ('i,'a) store \<Rightarrow> 'v \<Rightarrow> bool" where
  "observes n q s x \<longleftrightarrow> (\<forall>k out t. runs n (k x) s out t \<longrightarrow> runs n (q k) s out t)"

definition answer :: "'v \<Rightarrow> ('i,'a,'v) probe" where
  "answer b k = k b"

definition ask_then :: "('i,'a,'v) probe \<Rightarrow> ('v \<Rightarrow> ('i,'a,'w) probe) \<Rightarrow> ('i,'a,'w) probe" where
  "ask_then q f k = q (\<lambda>x. f x k)"

lemma observes_runs:
  "observes n q s x \<Longrightarrow> runs n (k x) s out t \<Longrightarrow> runs n (q k) s out t"
  unfolding observes_def by blast

lemma observesI:
  "(\<And>k out t. runs n (k x) s out t \<Longrightarrow> runs n (q k) s out t) \<Longrightarrow> observes n q s x"
  unfolding observes_def by blast

lemma immediate: "observes n (answer b) s b" by (simp add: observes_def answer_def)

lemma ask_then_observes:
  "observes n q s x \<Longrightarrow> observes n (f x) s y \<Longrightarrow> observes n (ask_then q f) s y"
  by (rule observesI) (unfold ask_then_def; erule observes_runs; erule observes_runs; assumption)

lemma offset_observes:
  "length (s i) \<le> n \<Longrightarrow> observes n q (s(i := drop m (s i))) b \<Longrightarrow>
     observes n (offset_probe i m q) s b"
  by (rule observesI) (rule offset_probe_runs[where answer=b], assumption, erule observes_runs, assumption+)

lemma bounded_peek: "length (s i) \<le> n \<Longrightarrow> observes n (window i m) s (take m (s i))"
  by (rule observesI) (rule window_runs, assumption+)

text \<open>For a prefix of unbounded width, hold the reversed prefix in a
  separate scratch track throughout the suffix probe.\<close>

definition past_run :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a,'v) probe \<Rightarrow> ('i,'a,'v) probe" where
  "past_run i j p q k = (scan_while i j p ;; q (\<lambda>x. drain j i ;; k x))"

lemma past_run_observes:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and cap: "length (s i) \<le> n"
    and q: "observes n q (s(i := dropWhile p (s i), j := rev (takeWhile p (s i)))) x"
  shows "observes n (past_run i j p q) s x"
proof (rule observesI)
  fix k out t assume call: "runs n (k x) s out t"
  let ?u = "s(i := dropWhile p (s i), j := rev (takeWhile p (s i)))"
  have a: "runs n (scan_while i j p) s [] ?u"
    using scan_while_runs[of i j s n p] ij empty cap by simp
  have part: "length (takeWhile p (s i)) + length (dropWhile p (s i)) = length (s i)"
    by (metis length_append takeWhile_dropWhile_id)
  have space: "length (?u j) + length (?u i) \<le> n" using ij part cap by simp
  have orig: "?u(j := [], i := rev (?u j) @ ?u i) = s" using ij empty by (auto simp: fun_eq_iff)
  have b: "runs n (drain j i) ?u [] s"
    by (rule drain_runs[where s="?u" and src=j and dst=i, OF not_sym[OF ij] space, unfolded orig])
  show "runs n (past_run i j p q k) s out t" unfolding past_run_def
    by (rule runs_seq0[OF a], rule observes_runs[OF q], rule runs_seq0[OF b call])
qed

end
