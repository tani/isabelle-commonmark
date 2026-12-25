theory Emphasis_Lower
  imports LBT.LBT
begin

section \<open>One-way disagreement suffices for splicing\<close>

text \<open>True denotes a star and False an underscore. The orientation of the
  last difference matters: the star is an opener and the underscore is a closer.
  In this direction there is an earlier underscore to skip to, even if the
  common suffix consumes all the other underscore openers. An initial unmatched
  underscore supplies this sentinel. We need a statement about one orientation
  only, because two equal crossing sequences can be spliced both ways.\<close>

definition star_first :: "bool list \<Rightarrow> bool list \<Rightarrow> bool" where
  "star_first x y \<longleftrightarrow> (\<exists>u v z. x = u @ True # z \<and> y = v @ False # z \<and> length u = length v)"

lemma star_last:
  "star_first x y \<Longrightarrow> star_first (x @ [b]) (y @ [b])"
proof -
  assume "star_first x y"
  then obtain u v z where h: "x = u @ True # z" "y = v @ False # z" "length u = length v"
    by (auto simp: star_first_def)
  show ?thesis unfolding star_first_def
    by (intro exI[of _ u] exI[of _ v] exI[of _ "z @ [b]"]) (simp add: h)
qed

lemma oriented:
  assumes "length x = length y" "x \<noteq> y"
  shows "star_first x y \<or> star_first y x"
  using assms
proof (induction x arbitrary: y rule: rev_induct)
  case Nil then show ?case by simp
next
  case (snoc b x)
  obtain a v where y: "y = v @ [a]" using snoc.prems(1)
    by (cases y rule: rev_cases) auto
  have len: "length x = length v" using snoc.prems(1) y by simp
  show ?case
  proof (cases "b = a")
    case True
    have "x \<noteq> v" using snoc.prems(2) y True by auto
    then show ?thesis using snoc.IH[OF len] by (auto simp: y True intro: star_last)
  next
    case False
    have step: "star_first (u @ [True]) (w @ [False])" if "length u = length w" for u w
      unfolding star_first_def by (intro exI[of _ u] exI[of _ w] exI[of _ "[]"]) (simp add: that)
    show ?thesis using False len by (cases a; cases b; auto simp: y intro: step)
  qed
qed

section \<open>The reduced delimiter stack\<close>

text \<open>The scanner on these words is expected to have open-only singleton
  runs followed by close-only singleton runs. In the reduced model, the head
  of the opener list is the most recent live opener. A failed search keeps
  the stack and produces literal text. A hit consumes all entries through the
  nearest matching opener, turning skipped openers into literal text. Keeping
  the pair (star present in text, number of matches) suffices for the bound.
  The link from this reduced model to the full grammar is a separate obligation.\<close>

fun match_profile :: "bool list \<Rightarrow> bool list \<Rightarrow> bool \<times> nat" where
  "match_profile st [] = (True \<in> set st, 0)"
| "match_profile st (b # bs) =
     (case dropWhile (\<lambda>v. v \<noteq> b) st of
        [] \<Rightarrow> (let z = match_profile st bs in (b \<or> fst z, snd z))
      | w # ws \<Rightarrow> (let z = match_profile ws bs in
          (True \<in> set (takeWhile (\<lambda>v. v \<noteq> b) st) \<or> fst z, Suc (snd z))))"

definition profile where
  "profile x y = match_profile (rev x @ [False]) (rev y)"

lemma match_common:
  "match_profile (u @ st) (u @ cs) =
   (fst (match_profile st cs), length u + snd (match_profile st cs))"
  by (induction u) (simp_all add: Let_def)

lemma diagonal_profile: "profile x x = (False, length x)"
  unfolding profile_def using match_common[of "rev x" "[False]" "[]"] by simp

lemma underscore_hit:
  "dropWhile (\<lambda>v. v \<noteq> False) (u @ [False]) \<noteq> []"
  by (induction u) (auto split: if_splits)

lemma skipped_star:
  "fst (match_profile (True # u @ [False]) (False # cs))"
  using underscore_hit[of u] by (simp add: Let_def split: list.splits)

lemma mismatch_profile:
  assumes "star_first x y"
  shows "fst (profile x y)"
proof -
  obtain u v z where h: "x = u @ True # z" "y = v @ False # z"
    using assms by (auto simp: star_first_def)
  show ?thesis by (simp only: profile_def h rev_append rev.simps append_assoc
    append_Cons append_Nil match_common fst_conv skipped_star)
qed

locale emphasis_grid =
  fixes a sp star under :: 'i
begin

definition left_word where
  "left_word x = [a,sp,under,a,sp] @ concat (map (\<lambda>b. [if b then star else under, a, sp]) x)"
definition right_word where
  "right_word y = concat (map (\<lambda>b. [sp, a, if b then star else under]) (rev y)) @ [sp,a]"
definition doc where
  "doc x g y = left_word x @ replicate g a @ right_word y"

lemma left_length: "length (left_word x) = 5 + 3 * length x"
  unfolding left_word_def by (induction x) simp_all

lemma right_length: "length (right_word y) = 3 * length y + 2"
  unfolding right_word_def by (induction y rule: rev_induct) (simp_all add: algebra_simps)

lemma doc_length: "length (doc x g y) = 3 * length x + 3 * length y + g + 7"
  by (simp add: doc_def left_length right_length; linarith)

text \<open>The following hypotheses are the semantic interface. The computational
  lower bound below does not assume an implementation of emphasis resolution.\<close>

lemma cut_splice:
  assumes wx: "crossing_walk c (tableL M) (initialL M (doc x g x)) ex"
      and wy: "crossing_walk c (tableL M) (initialL M (doc y g y)) ey"
      and lx: "length x=m" and ly: "length y=m"
      and cut: "i \<in> {6+3*m..<6+3*m+g}"
      and equal: "seqAt i ex = seqAt i ey"
  shows "passes c (tableL M) (initialL M (doc x g y))"
proof -
  let ?j = "i - (6 + 3*m)"
  let ?e = "encodeL M"
  let ?L = "\<lambda>u. leftL M # map ?e (left_word u) @ replicate ?j (?e a)"
  let ?R = "\<lambda>v. replicate (g-?j) (?e a) @ map ?e (right_word v) @ paddingL M (6*m+g+7)"
  have join: "initialL M (doc u g v) = Conf (startL M) [] (?L u @ ?R v) []"
    if "length u=m" "length v=m" for u v
  proof -
    have len: "length (doc u g v) = 6*m+g+7" using that by (simp add: doc_length; linarith)
    have gap: "replicate ?j (?e a) @ replicate (g-?j) (?e a) = replicate g (?e a)"
      using cut by (simp add: replicate_add[symmetric]; linarith)
    show ?thesis unfolding initialL_def raw_def len unfolding doc_def map_append map_replicate
      by (simp only: append_Cons append_assoc; metis append_assoc gap)
  qed
  have l: "length (?L u) = i" if "length u=m" for u
    using cut by (simp add: left_length that; linarith)
  have r: "?R v \<noteq> []" for v by (simp add: right_word_def)
  have pos: "0<i" using cut by simp
  show ?thesis unfolding join[OF lx ly]
    by (rule passes_splice[OF wx[unfolded join[OF lx lx]] wy[unfolded join[OF ly ly]]
          l[OF lx] l[OF ly] pos r r equal])
qed

lemma emphasis_scale:
  fixes A N :: nat
  assumes ap: "0 < A" and big: "26+2*A \<le> N"
  obtains k where "0<k" "13+A*k \<le> N" "N \<le> 2*A*k"
proof -
  let ?k = "(N - 13) div A"
  have div: "A * ?k + (N-13) mod A = N-13" by simp
  have r: "(N-13) mod A < A" by (rule mod_less_divisor[OF ap])
  have lo: "13+A*?k \<le> N" using big div r by linarith
  have hi: "N \<le> 2*A*?k" unfolding mult.assoc using big div r by linarith
  have "?k \<noteq> 0"
  proof
    assume z: "?k = 0"
    have "N \<le> 0" using hi[unfolded z] by simp
    then show False using big by linarith
  qed
  then show thesis using that[of ?k] lo hi by auto
qed

lemma run_walk:
  assumes valid: "validL M" and runs: "computesL M s w" and clean: "c \<notin> set w"
  shows "\<exists>es. crossing_walk c (tableL M) (initialL M s) es \<and>
    snd ` set es \<subseteq> statesL M \<and> timeL M s (length es) w"
proof -
  obtain t k where t: "stepsL (tableL M) k (initialL M s) t" "acceptingL M t" "result t = w"
    using runs unfolding computesL_time timeL_def by blast
  have fc: "finite_control (statesL M) UNIV UNIV (tableL M)" using valid by (simp add: validL_def)
  have walk: "crossing_walk c (tableL M) t []"
    by (rule crossing_walk.stop) (use t clean in \<open>auto simp: acceptingL_def\<close>)
  obtain es where es: "crossing_walk c (tableL M) (initialL M s) es"
    "length es=k" "snd ` set es \<subseteq> statesL M"
    using walk_backward[OF fc initialL_alphabet[OF valid] t(1) walk] by auto
  show ?thesis by (intro exI[of _ es] conjI es(1,3)) (use es(2) t in \<open>auto simp: timeL_def\<close>)
qed

lemma passes_clean:
  assumes ok: "computesL M s w" and p: "passes c (tableL M) (initialL M s)"
  shows "c \<notin> set w"
proof -
  obtain k t where t: "stepsL (tableL M) k (initialL M s) t" "result t=w"
    using ok unfolding computesL_time timeL_def by blast
  show ?thesis using walk_forward[OF t(1) p] t(2) pristine unfolding passes_def by metis
qed

lemma scale_square: "(2*A*k)^2 = (4*A^2)*(k*k)" for A k :: nat
  by (simp add: power_mult_distrib power2_eq_square)
lemma scale_double: "(4*A^2)*(2*l) = 8*A^2*l" for A l :: nat
  by (simp add: ac_simps)

theorem emphasis_quadratic:
  fixes M :: "('q,'t,'i,'o) lbt" and f :: "'i list \<Rightarrow> 'o list"
  assumes valid: "validL M"
    and runs: "\<And>s. computesL M s (f s)"
    and diag: "\<And>x g. 0 < g \<Longrightarrow> c \<notin> set (f (doc x g x)) \<and>
                 length (f (doc x g x)) = 13 * length x + g + 15"
    and mixed: "\<And>x y g. 0 < g \<Longrightarrow> star_first x y \<Longrightarrow> c \<in> set (f (doc x g y))"
    and big: "26 + 2 * (6 * (card (statesL M) + 1) + 1) \<le> N"
  shows "\<exists>x g t. 0 < g \<and> length (doc x g x) = N \<and>
           length (f (doc x g x)) \<le> 3*N \<and>
           timeL M (doc x g x) t (f (doc x g x)) \<and>
           N^2 \<le> 8 * (6 * (card (statesL M) + 1) + 1)^2 * t"
proof -
  let ?Q = "statesL M"
  let ?A = "6 * (card ?Q + 1) + 1"
  have ap: "0 < ?A" by simp
  obtain k where k: "0 < k" "13+?A*k \<le> N" "N \<le> 2*?A*k"
    using emphasis_scale[OF ap big] by blast
  let ?m = "dimension ?Q k"
  let ?g = "N - (6*?m+7)"
  have fit: "6*?m + 7 + k \<le> N" using k(2)
    by (simp only: dimension_def distrib_right distrib_left mult.assoc mult_1_left; linarith)
  have g: "k \<le> ?g" "0 < ?g" using k(1) fit by linarith+
  let ?I = "{6 + 3*?m..<6 + 3*?m + ?g}"
  let ?s = "\<lambda>x. doc x ?g x"
  have fin: "finite ?Q" using valid by (simp add: validL_def finite_control_def)
  have choose: "\<forall>x\<in>bits ?m. \<exists>es. crossing_walk c (tableL M) (initialL M (?s x)) es \<and>
    snd ` set es \<subseteq> ?Q \<and> timeL M (?s x) (length es) (f (?s x))"
    by (intro ballI run_walk[OF valid runs]) (use diag[OF g(2)] in blast)
  then obtain E where E: "\<And>x. x \<in> bits ?m \<Longrightarrow>
      crossing_walk c (tableL M) (initialL M (?s x)) (E x) \<and>
      snd ` set (E x) \<subseteq> ?Q \<and> timeL M (?s x) (length (E x)) (f (?s x))" by (metis bchoice)
  have ok: "snd ` set (E x) \<subseteq> ?Q" if "x \<in> bits ?m" for x using E[OF that] by blast
  have inj: "inj_on (\<lambda>x. seqAt i (E x)) (bits ?m)" if cut: "i \<in> ?I" for i
  proof (rule inj_onI)
    fix x y
    assume x: "x \<in> bits ?m" and y: "y \<in> bits ?m" and eq: "seqAt i (E x) = seqAt i (E y)"
    have no: "\<not> star_first u v" if u: "u \<in> bits ?m" and v: "v \<in> bits ?m"
        and e: "seqAt i (E u) = seqAt i (E v)" for u v
    proof -
      have p: "passes c (tableL M) (initialL M (doc u ?g v))"
        by (rule cut_splice[OF _ _ bits_len[OF u] bits_len[OF v] cut e]) (use E[OF u] E[OF v] in auto)
      show ?thesis using passes_clean[OF runs p] mixed[OF g(2), of u v] by blast
    qed
    show "x=y" using no[OF x y eq] no[OF y x eq[symmetric]]
      oriented[of x y] bits_len[OF x] bits_len[OF y] by auto
  qed
  have fi: "finite ?I" by simp
  obtain x where x: "x \<in> bits ?m" "k * card ?I \<le> 2 * length (E x)"
    using crossing_lower_bound[where I="?I" and E=E and m="?m", OF fin k(1) HOL.refl _ _ fi] ok inj by blast
  have kg: "k*k \<le> 2 * length (E x)"
    by (rule order_trans[of _ "k*?g"], rule mult_left_mono[OF g(1)], simp) (use x(2) in simp)
  have lb: "N^2 \<le> 8 * ?A^2 * length (E x)"
  proof -
    have "N^2 \<le> (2 * ?A * k)^2" by (rule power_mono[OF k(3)]) simp
    also have "\<dots> = (4 * ?A^2) * (k*k)" by (rule scale_square)
    also have "\<dots> \<le> (4 * ?A^2) * (2 * length (E x))" by (rule mult_left_mono[OF kg]) simp
    also have "\<dots> = 8 * ?A^2 * length (E x)" by (rule scale_double)
    finally show ?thesis .
  qed
  have len: "length (?s x) = N" using fit doc_length[of x ?g x] bits_len[OF x(1)] by linarith
  have out: "length (f (?s x)) \<le> 3*N" using diag[OF g(2), of x] len doc_length[of x ?g x] by linarith
  have time: "timeL M (?s x) (length (E x)) (f (?s x))" by (rule conjunct2[OF conjunct2[OF E[OF x(1)]]])
  show ?thesis by (rule exI[of _ x], rule exI[of _ ?g], rule exI[of _ "length (E x)"],
                   intro conjI g(2) len out lb time)
qed

text \<open>The HTML length on this restricted family is the raw length, plus
  eight characters for the paragraph wrapper and final newline, plus seven
  for each pair of delimiters replaced by a matching pair of emphasis tags.
  The corollary isolates the bridge to the full CommonMark grammar as one
  explicit hypothesis about output statistics. No claim about that bridge
  follows from testing finitely many exported runs.\<close>

definition realizes_profile where
  "realizes_profile f c \<longleftrightarrow>
    (\<forall>x g y. 0 < g \<longrightarrow> length x = length y \<longrightarrow>
      (c \<in> set (f (doc x g y)) \<longleftrightarrow> fst (profile x y)) \<and>
      length (f (doc x g y)) = length (doc x g y) + 8 + 7 * snd (profile x y))"

corollary quadratic_from_profile:
  fixes M :: "('q,'t,'i,'o) lbt" and f :: "'i list \<Rightarrow> 'o list"
  assumes valid: "validL M"
    and runs: "\<And>s. computesL M s (f s)"
    and bridge: "realizes_profile f c"
    and big: "26 + 2 * (6 * (card (statesL M) + 1) + 1) \<le> N"
  shows "\<exists>s t. length s=N \<and> length (f s) \<le> 3*N \<and>
               timeL M s t (f s) \<and>
               N^2 \<le> 8 * (6 * (card (statesL M) + 1) + 1)^2 * t"
proof -
  have obs: "(c \<in> set (f (doc x g y)) \<longleftrightarrow> fst (profile x y)) \<and>
      length (f (doc x g y)) = length (doc x g y) + 8 + 7 * snd (profile x y)"
    if "0 < g" "length x = length y" for x g y
    using bridge that unfolding realizes_profile_def by blast
  have diag: "c \<notin> set (f (doc x g x)) \<and> length (f (doc x g x)) = 13*length x+g+15"
    if "0 < g" for x g
    using obs[OF that HOL.refl, of x] by (simp add: diagonal_profile doc_length; linarith)
  have bad: "c \<in> set (f (doc x g y))" if g: "0 < g" and xy: "star_first x y" for x y g
  proof -
    have len: "length x=length y" using xy by (auto simp: star_first_def)
    show ?thesis using obs[OF g len] mismatch_profile[OF xy] by blast
  qed
  have main: "\<exists>x g t. 0 < g \<and> length (doc x g x) = N \<and>
           length (f (doc x g x)) \<le> 3*N \<and>
           timeL M (doc x g x) t (f (doc x g x)) \<and>
           N^2 \<le> 8 * (6 * (card (statesL M) + 1) + 1)^2 * t"
    by (rule emphasis_quadratic[OF valid runs _ _ big, where c=c], rule diag, assumption, rule bad, assumption+)
  from main obtain x g t where
    hit: "length (doc x g x) = N" "length (f (doc x g x)) \<le> 3*N"
       "timeL M (doc x g x) t (f (doc x g x))"
       "N^2 \<le> 8 * (6 * (card (statesL M) + 1) + 1)^2 * t"
    by blast
  show ?thesis by (intro exI[of _ "doc x g x"] exI[of _ t] conjI hit)
qed

end

ML \<open>
  val endpoints = @{thms emphasis_grid.emphasis_quadratic emphasis_grid.quadratic_from_profile}
  val _ = if null (Thm_Deps.all_oracles endpoints) andalso forall (null o Thm.hyps_of) endpoints
          then () else error "Unexpected oracle or local dependency"
\<close>

end
