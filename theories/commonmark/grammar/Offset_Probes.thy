theory Offset_Probes
  imports Lookahead_Window
begin

section \<open>Read-only decisions at a bounded displacement\<close>

type_synonym ('i,'a,'v) probe = "('v \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase"

text \<open>Like a window, the displacement is fixed when the subprogram is
  selected. Unlike a window, the probe may use additional empty tracks
  to examine an arbitrarily long suffix. The caller sees the entire input.\<close>

fun offset_probe :: "'i \<Rightarrow> nat \<Rightarrow> ('i,'a,'v) probe \<Rightarrow> ('i,'a,'v) probe" where
  "offset_probe i 0 q k = q k"
| "offset_probe i (Suc m) q k = Predict (\<lambda>v. case v i of None \<Rightarrow> q k
    | Some x \<Rightarrow> Discard i ;; offset_probe i m q (\<lambda>b. Store i x ;; k b))"

lemma offset_probe_derives:
  assumes cap: "length (s i) \<le> n"
    and scan: "\<And>h. derives n (h answer) (s(i := drop m (s i))) out t \<Longrightarrow>
                   derives n (q h) (s(i := drop m (s i))) out t"
    and call: "derives n (k answer) s out t"
  shows "derives n (offset_probe i m q k) s out t"
  using cap scan call
proof (induction m arbitrary: k s)
  case 0 then show ?case by simp
next
  case (Suc m)
  show ?case
  proof (cases "s i")
    case Nil
    have eq: "s(i := drop (Suc m) (s i)) = s" using Nil by (auto simp: fun_eq_iff)
    show ?thesis by (simp only: offset_probe.simps, rule derives.inspect)
      (simp only: peek_def Nil list.case option.simps; rule Suc.prems(2)[where h=k, unfolded eq, OF Suc.prems(3)])
  next
    case (Cons x xs)
    let ?r = "s(i := xs)"
    have room: "length (?r i) < n" using Suc.prems(1) Cons by simp
    have pop: "derives n (Discard i) s [] ?r" by (rule scalar_toss[where a=x]) (rule Cons)
    have eq: "?r(i := x # ?r i) = s" using Cons by (auto simp: fun_eq_iff)
    have put: "derives n (Store i x) ?r [] s"
      by (rule scalar_put[where s="?r" and i=i and a=x, OF room, unfolded eq])
    have scan: "derives n (offset_probe i m q (\<lambda>b. Store i x ;; k b)) ?r out t"
      apply (rule Suc.IH[where s="?r" and k="\<lambda>b. Store i x ;; k b", OF less_imp_le[OF room] _ derives_seq0[OF put Suc.prems(3)]])
      apply (simp only: fun_upd_same fun_upd_upd)
      by (rule Suc.prems(2)[unfolded Cons drop_Suc_Cons])
    show ?thesis by (simp only: offset_probe.simps, rule derives.inspect)
       (simp only: peek_def Cons list.case option.simps derives_seq0[OF pop scan])
  qed
qed
section \<open>Composition of read-only passes\<close>

definition observes :: "nat \<Rightarrow> ('i,'a,'v) probe \<Rightarrow> ('i,'a) store \<Rightarrow> 'v \<Rightarrow> bool" where
  "observes n q s x \<longleftrightarrow> (\<forall>k out t. derives n (k x) s out t \<longrightarrow> derives n (q k) s out t)"

definition answer :: "'v \<Rightarrow> ('i,'a,'v) probe" where
  "answer b k = k b"

definition ask_then :: "('i,'a,'v) probe \<Rightarrow> ('v \<Rightarrow> ('i,'a,'w) probe) \<Rightarrow> ('i,'a,'w) probe" where
  "ask_then q f k = q (\<lambda>x. f x k)"

lemma observes_derives:
  "observes n q s x \<Longrightarrow> derives n (k x) s out t \<Longrightarrow> derives n (q k) s out t"
  unfolding observes_def by blast

lemma observesI:
  "(\<And>k out t. derives n (k x) s out t \<Longrightarrow> derives n (q k) s out t) \<Longrightarrow> observes n q s x"
  unfolding observes_def by blast

lemma immediate: "observes n (answer b) s b" by (simp add: observes_def answer_def)

lemma ask_then_observes:
  "observes n q s x \<Longrightarrow> observes n (f x) s y \<Longrightarrow> observes n (ask_then q f) s y"
  by (rule observesI) (unfold ask_then_def; erule observes_derives; erule observes_derives; assumption)

lemma offset_observes:
  "length (s i) \<le> n \<Longrightarrow> observes n q (s(i := drop m (s i))) b \<Longrightarrow>
     observes n (offset_probe i m q) s b"
  by (rule observesI) (rule offset_probe_derives[where answer=b], assumption, erule observes_derives, assumption+)

lemma bounded_peek: "length (s i) \<le> n \<Longrightarrow> observes n (window i m) s (take m (s i))"
  by (rule observesI) (rule window_derives, assumption+)

text \<open>For a prefix of unbounded width, hold the reversed prefix in a
  separate scratch track throughout the suffix probe.\<close>

definition past_run :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a,'v) probe \<Rightarrow> ('i,'a,'v) probe" where
  "past_run i j p q k = (scan_while i j p ;; q (\<lambda>x. drain j i ;; k x))"

lemma past_run_observes:
  assumes ij: "i \<noteq> j" and empty: "s j = []" and cap: "length (s i) \<le> n"
    and q: "observes n q (s(i := dropWhile p (s i), j := rev (takeWhile p (s i)))) x"
  shows "observes n (past_run i j p q) s x"
proof (rule observesI)
  fix k out t assume call: "derives n (k x) s out t"
  let ?u = "s(i := dropWhile p (s i), j := rev (takeWhile p (s i)))"
  have a: "derives n (scan_while i j p) s [] ?u"
    using scan_while_derives[of i j s n p] ij empty cap by simp
  have part: "length (takeWhile p (s i)) + length (dropWhile p (s i)) = length (s i)"
    by (metis length_append takeWhile_dropWhile_id)
  have space: "length (?u j) + length (?u i) \<le> n" using ij part cap by simp
  have orig: "?u(j := [], i := rev (?u j) @ ?u i) = s" using ij empty by (auto simp: fun_eq_iff)
  have b: "derives n (drain j i) ?u [] s"
    by (rule drain_derives[where s="?u" and src=j and dst=i, OF not_sym[OF ij] space, unfolded orig])
  show "derives n (past_run i j p q k) s out t" unfolding past_run_def
    by (rule derives_seq0[OF a], rule observes_derives[OF q], rule derives_seq0[OF b call])
qed

end
