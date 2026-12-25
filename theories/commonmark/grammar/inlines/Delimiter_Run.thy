theory Delimiter_Run
  imports RTG.RTG_Syntax Track_Transfer
begin

section \<open>Delimiter run scanner\<close>

text \<open>One run of @{text "*"} or @{text "_"} is consumed from the source
  track. The run length stays in unary on a separate track, as that many
  copies of the delimiter cell. A single cell on the register track carries
  the length modulo 3 while scanning and, finally, the finite descriptor of
  the run. Whether the run can open or close depends only on the one cell
  before it (kept on a context track) and the one cell after it.\<close>

subsection \<open>Residues modulo three\<close>

datatype residue = R0 | R1 | R2

fun advance :: "residue \<Rightarrow> residue" where
  "advance R0 = R1"
| "advance R1 = R2"
| "advance R2 = R0"

primrec residue_of :: "nat \<Rightarrow> residue" where
  "residue_of 0 = R0"
| "residue_of (Suc n) = advance (residue_of n)"

fun residue_nat :: "residue \<Rightarrow> nat" where
  "residue_nat R0 = 0"
| "residue_nat R1 = 1"
| "residue_nat R2 = 2"

instance residue :: finite
proof
  have "(UNIV :: residue set) = {R0, R1, R2}" by (auto intro: residue.exhaust)
  then show "finite (UNIV :: residue set)" by (metis finite.emptyI finite.insertI)
qed

lemma residue_nat_of: "residue_nat (residue_of n) = n mod 3"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have "n mod 3 = 0 \<or> n mod 3 = 1 \<or> n mod 3 = 2" by arith
  then show ?case using Suc.IH
    by (cases "residue_of n") (auto simp: mod_Suc)
qed

lemma residue_of_eq: "residue_of m = residue_of n \<longleftrightarrow> m mod 3 = n mod 3"
proof -
  have inj: "residue_nat a = residue_nat b \<Longrightarrow> a = b" for a b by (cases a; cases b; simp)
  show ?thesis by (metis inj residue_nat_of)
qed

lemma residue_of_zero_iff: "residue_of n = R0 \<longleftrightarrow> n mod 3 = 0"
  using residue_of_eq[of n 0] by simp

lemma residue_of_mod: "residue_of (n mod 3) = residue_of n"
  by (simp add: residue_of_eq)

lemma residue_advance_nat: "residue_nat (advance r) = Suc (residue_nat r) mod 3"
  by (cases r) simp_all

subsection \<open>Run descriptors\<close>

text \<open>The descriptor records the delimiter, the run length modulo 3 and
  the two flanking-derived abilities.\<close>

datatype desc = Desc scalar residue bool bool

instance desc :: finite
proof
  have "(UNIV :: desc set) = (\<lambda>(d, r, (o1, c1)). Desc d r o1 c1) ` UNIV"
    by (auto simp: image_iff) (metis desc.exhaust)
  then show "finite (UNIV :: desc set)" by (metis finite_UNIV finite_imageI)
qed

text \<open>Independent flanking logic (CommonMark 6.2). The edge of the leaf
  counts as whitespace. A punctuation neighbour is one that is not
  whitespace but is ASCII or Unicode punctuation.\<close>

rtg_predicate edge_blank :: "scalar option \<Rightarrow> bool" where
  "edge_blank x" ::= "case x of None \<Rightarrow> True | Some c \<Rightarrow> unicode_space c"
rtg_end

rtg_predicate edge_mark :: "scalar option \<Rightarrow> bool" where
  "edge_mark x" ::=
    "case x of None \<Rightarrow> False
     | Some c \<Rightarrow> \<not> unicode_space c \<and> (ascii_punct c \<or> unicode_punct c)"
rtg_end

rtg_predicate flank_ahead :: "scalar option \<Rightarrow> scalar option \<Rightarrow> bool" where
  "flank_ahead before after" ::=
    "\<not> edge_blank after \<and> (edge_blank before \<or> edge_mark before \<or> \<not> edge_mark after)"
rtg_end

rtg_predicate flank_behind :: "scalar option \<Rightarrow> scalar option \<Rightarrow> bool" where
  "flank_behind before after" ::=
    "\<not> edge_blank before \<and> (edge_blank after \<or> edge_mark after \<or> \<not> edge_mark before)"
rtg_end

rtg_predicate run_can_open :: "scalar option \<Rightarrow> scalar \<Rightarrow> scalar option \<Rightarrow> bool" where
  "run_can_open before d after" ::=
    "flank_ahead before after \<and>
      (d \<noteq> scalar_of (ASCII ''_'') \<or> \<not> flank_behind before after \<or> edge_mark before)"
rtg_end

rtg_predicate run_can_close :: "scalar option \<Rightarrow> scalar \<Rightarrow> scalar option \<Rightarrow> bool" where
  "run_can_close before d after" ::=
    "flank_behind before after \<and>
      (d \<noteq> scalar_of (ASCII ''_'') \<or> \<not> flank_ahead before after \<or> edge_mark after)"
rtg_end

rtg_token delim_desc :: "scalar option \<Rightarrow> scalar \<Rightarrow> residue \<Rightarrow> scalar option \<Rightarrow> desc" where
  "delim_desc before d r after" ::=
    "Desc d r (run_can_open before d after) (run_can_close before d after)"
rtg_end

subsection \<open>Scanning production\<close>

locale delim_codec =
  fixes enc :: "scalar \<Rightarrow> 'a" and dec :: "'a \<Rightarrow> scalar"
    and renc :: "residue \<Rightarrow> 'a" and rdec :: "'a \<Rightarrow> residue"
    and denc :: "desc \<Rightarrow> 'a" and ddec :: "'a \<Rightarrow> desc"
  assumes dec_enc: "\<And>c. dec (enc c) = c"
    and rdec_renc: "\<And>r. rdec (renc r) = r"
    and ddec_denc: "\<And>d. ddec (denc d) = d"
begin

lemma enc_inject: "enc c = enc d \<longleftrightarrow> c = d"
  by (metis dec_enc)

rtg_fragment bump :: "'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "bump reg" ::=
    inspect "v"
      (case_top "v reg"
         on "None" (empty)
         on "Some a" (pop "reg" push "reg" "renc (advance (rdec a))"))
rtg_end

rtg_fragment run_loop :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('i,'a,scalar) phrase" where
  "run_loop src dst reg x" ::=
    while "\<lambda>v. v src = Some x" decreases "src"
      (\<open>move1 src dst\<close>
       \<open>bump reg\<close>)
rtg_end

rtg_fragment seal :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "seal src dst reg prev" ::=
    inspect "v"
      (case_top "(v dst, v reg)"
         on "(Some y, Some a)"
           (pop "reg"
            push "reg"
              "denc (delim_desc (map_option dec (v prev)) (dec y) (rdec a) (map_option dec (v src)))")
         on "_" (empty))
rtg_end

rtg_fragment delim_run :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "delim_run src dst reg prev" ::=
    push "reg" "renc R0"
    inspect "v"
      (case_top "v src"
         on "None" (empty)
         on "Some x" (\<open>run_loop src dst reg x\<close> \<open>seal src dst reg prev\<close>))
rtg_end

lemma bump_derives:
  assumes "s reg = a # xs" "length xs < n"
  shows "derives n (bump reg) s [] (s(reg := renc (advance (rdec a)) # xs))"
proof -
  have pop: "derives n (Discard reg) s [] (s(reg := xs))" using assms(1) by (rule derives.toss)
  have push: "derives n (Store reg (renc (advance (rdec a)))) (s(reg := xs)) []
    (s(reg := renc (advance (rdec a)) # xs))"
    using scalar_put[of "s(reg := xs)" reg n "renc (advance (rdec a))"] assms(2) by simp
  have "derives n (Discard reg ;; Store reg (renc (advance (rdec a)))) s ([] @ []) (s(reg := renc (advance (rdec a)) # xs))"
    by (rule derives.seq[OF pop push])
  then show ?thesis using assms(1) by (simp add: bump_def peek_def derives.inspect)
qed

lemma run_loop_derives:
  assumes dis: "src \<noteq> dst" "src \<noteq> reg" "dst \<noteq> reg"
    and src: "s src = xs" and reg: "s reg = [renc (residue_of m)]"
    and cap: "length xs + length (s dst) \<le> n" and pos: "0 < n"
  shows "derives n (run_loop src dst reg x) s []
    (s(src := dropWhile (\<lambda>y. y = x) xs,
       dst := rev (takeWhile (\<lambda>y. y = x) xs) @ s dst,
       reg := [renc (residue_of (m + length (takeWhile (\<lambda>y. y = x) xs)))]))"
  using src reg cap
proof (induction xs arbitrary: s m)
  case Nil
  have stop: "derives n (run_loop src dst reg x) s [] s"
    unfolding run_loop_def by (rule derives.stop) (use Nil in \<open>simp add: peek_def\<close>)
  have "s(src := [], dst := s dst, reg := [renc (residue_of m)]) = s"
    using Nil by (auto simp: fun_eq_iff)
  then show ?case using stop by (simp only: takeWhile.simps dropWhile.simps rev.simps append_Nil list.size add.right_neutral)
next
  case (Cons y ys)
  show ?case
  proof (cases "y = x")
    case False
    have stop: "derives n (run_loop src dst reg x) s [] s"
      unfolding run_loop_def by (rule derives.stop) (use Cons False in \<open>simp add: peek_def\<close>)
    have "s(src := y # ys, dst := s dst, reg := [renc (residue_of m)]) = s"
      using Cons by (auto simp: fun_eq_iff)
    then show ?thesis using stop False by (simp only: takeWhile.simps dropWhile.simps if_False rev.simps append_Nil list.size add.right_neutral)
  next
    case True
    define t0 where "t0 = s(src := ys, dst := y # s dst)"
    define t where "t = t0(reg := [renc (residue_of (Suc m))])"
    have room: "length (s dst) < n" using Cons.prems by simp
    have mv: "derives n (move1 src dst) s [] t0"
      unfolding t0_def by (rule move1_derives[OF dis(1) Cons.prems(1) room])
    have r0: "t0 reg = [renc (residue_of m)]" using dis Cons.prems by (simp add: t0_def)
    have bp: "derives n (bump reg) t0 [] t"
      using bump_derives[where s=t0 and reg=reg and a="renc (residue_of m)" and xs="[]" and n=n] r0 pos unfolding t_def by (simp add: rdec_renc)
    have body: "derives n (move1 src dst ;; bump reg) s [] t" by (rule derives_seq0[OF mv bp])
    have ts: "t src = ys" using dis by (simp add: t_def t0_def)
    have tr: "t reg = [renc (residue_of (Suc m))]" by (simp add: t_def)
    have td: "t dst = y # s dst" using dis by (simp add: t_def t0_def)
    have ih: "derives n (run_loop src dst reg x) t []
      (t(src := dropWhile (\<lambda>y. y = x) ys, dst := rev (takeWhile (\<lambda>y. y = x) ys) @ t dst,
         reg := [renc (residue_of (Suc m + length (takeWhile (\<lambda>y. y = x) ys)))]))"
      by (rule Cons.IH[OF ts tr]) (use Cons.prems td in simp)
    have eq: "t(src := dropWhile (\<lambda>y. y = x) ys, dst := rev (takeWhile (\<lambda>y. y = x) ys) @ t dst,
         reg := [renc (residue_of (Suc m + length (takeWhile (\<lambda>y. y = x) ys)))]) =
      s(src := dropWhile (\<lambda>z. z = x) (y # ys), dst := rev (takeWhile (\<lambda>z. z = x) (y # ys)) @ s dst,
        reg := [renc (residue_of (m + length (takeWhile (\<lambda>z. z = x) (y # ys))))])"
      using True dis td by (auto simp: t_def t0_def fun_eq_iff)
    have guard: "(\<lambda>v. v src = Some x) (peek s)" using Cons.prems True by (simp add: peek_def)
    have prog: "(\<lambda>v. v src = Some x) (peek t) \<Longrightarrow> decreases (Consume src) s t" using ts Cons.prems(1) by simp
    show ?thesis unfolding run_loop_def
      by (rule derives_more0[where g="\<lambda>v. v src = Some x" and t=t, OF guard body _ prog]) (use ih eq in \<open>simp only: run_loop_def\<close>)
  qed
qed


lemma equal_prefix_replicate:
  "takeWhile (\<lambda>y. y = x) xs = replicate (length (takeWhile (\<lambda>y. y = x) xs)) x"
  by (induction xs) auto

lemma delim_run_derives:
  assumes dis: "distinct [src,dst,reg,prev]"
    and inp: "s src = x # xs" and dst: "s dst = []" and reg: "s reg = []"
    and cap: "length (s src) \<le> n"
  defines "run \<equiv> takeWhile (\<lambda>y. y = x) (s src)"
    and "rest \<equiv> dropWhile (\<lambda>y. y = x) (s src)"
  shows "derives n (delim_run src dst reg prev) s []
    (s(src := rest, dst := replicate (length run) x,
       reg := [denc (delim_desc (map_option dec (peek s prev)) (dec x)
                   (residue_of (length run)) (map_option dec (case rest of [] \<Rightarrow> None | z # _ \<Rightarrow> Some z))) ]))"
proof -
  have pos: "0 < n" using cap inp by simp
  define a where "a = s(reg := [renc R0])"
  define b where "b = a(src := rest, dst := replicate (length run) x, reg := [renc (residue_of (length run))])"
  define z where "z = s(src := rest, dst := replicate (length run) x,
       reg := [denc (delim_desc (map_option dec (peek s prev)) (dec x)
                   (residue_of (length run)) (map_option dec (case rest of [] \<Rightarrow> None | z # _ \<Rightarrow> Some z)))])"
  have put: "derives n (Store reg (renc R0)) s [] a"
    using scalar_put[where s=s and i=reg and n=n and a="renc R0"] reg pos by (simp add: a_def)
  have asrc: "a src = s src" and adst: "a dst = []" and areg: "a reg = [renc (residue_of 0)]"
    using dis dst by (auto simp: a_def)
  have loop: "derives n (run_loop src dst reg x) a [] b"
    using run_loop_derives[where src=src and dst=dst and reg=reg and s=a and xs="s src" and m=0 and n=n and x=x]
      dis asrc adst areg cap pos equal_prefix_replicate[of x "s src"]
    by (simp add: b_def run_def rest_def flip: equal_prefix_replicate[of x "s src"]) (metis equal_prefix_replicate rev_replicate)
  have rpos: "0 < length run" using inp by (simp add: run_def)
  have bd: "b dst = replicate (length run) x" and br: "b reg = [renc (residue_of (length run))]"
    and bs: "b src = rest" and bp: "peek b prev = peek s prev"
    using dis by (auto simp: b_def a_def peek_def)
  have pop: "derives n (Discard reg) b [] (b(reg := []))" by (rule scalar_toss[where a="renc (residue_of (length run))"]) (rule br)
  have pu: "derives n (Store reg (denc (delim_desc (map_option dec (peek s prev)) (dec x)
                   (residue_of (length run)) (map_option dec (case rest of [] \<Rightarrow> None | z # _ \<Rightarrow> Some z))))) (b(reg := [])) [] z"
    using scalar_put[where s="b(reg := [])" and i=reg and n=n and a="denc (delim_desc (map_option dec (peek s prev)) (dec x) (residue_of (length run)) (map_option dec (case rest of [] \<Rightarrow> None | z # _ \<Rightarrow> Some z)))"] pos dis
    by (simp add: z_def b_def a_def fun_upd_twist)
  have seal: "derives n (seal src dst reg prev) b [] z"
    unfolding seal_def
    by (rule derives.inspect) (use derives_seq0[OF pop pu] bd br bs bp rpos in
      \<open>cases "length run"; simp add: peek_def rdec_renc\<close>)
  have ins: "derives n (Predict (\<lambda>v. case v src of None \<Rightarrow> Silent | Some x \<Rightarrow> run_loop src dst reg x ;; seal src dst reg prev)) a [] z"
    by (rule derives.inspect) (use derives_seq0[OF loop seal] inp asrc in \<open>simp add: peek_def\<close>)
  have all: "derives n (delim_run src dst reg prev) s [] z"
    unfolding delim_run_def by (rule derives_seq0[OF put ins])
  show ?thesis using all unfolding z_def .
qed

end

end
