theory Definition_Cut_Bank
  imports RTG.RTG_Syntax Shared_Track_Relocation Two_Sided_Trimming
begin

section \<open>Reversible traversal of potential definition lines\<close>

text \<open>A setext underline must not take precedence if a paragraph consists
  entirely of definitions. Until this is decided even the original quoting
  and trailing whitespace must be recoverable. Each step moves one prefix
  into the left half of a zipper, preserving its spelling. Failure may stop
  partway through the attempted prefix.\<close>

datatype cut_lane = CutSrc | CutSaved | CutFlag | CutA | CutB | CutC | CutD | CutE | CutF | CutG

instance cut_lane :: finite
proof
  have u: "UNIV = set [CutSrc,CutSaved,CutFlag,CutA,CutB,CutC,CutD,CutE,CutF,CutG]"
    by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: cut_lane set)" by (subst u) simp
qed

type_synonym cut_store = "(cut_lane,scalar) store"
type_synonym cut_phrase = "(cut_lane,scalar,scalar) phrase"

definition cut_at :: "source \<Rightarrow> source \<Rightarrow> bool \<Rightarrow> cut_store" where
  "cut_at xs ys flag = (\<lambda>_. [])(CutSrc := xs, CutSaved := ys, CutFlag := (if flag then [scalar_of 1] else []))"

lemma cut_rows [simp]:
  "cut_at xs ys f CutSrc = xs" "cut_at xs ys f CutSaved = ys"
  "cut_at xs ys f CutFlag = (if f then [scalar_of 1] else [])"
  "cut_at xs ys f CutA = []" "cut_at xs ys f CutB = []" "cut_at xs ys f CutC = []"
  "cut_at xs ys f CutD = []" "cut_at xs ys f CutE = []" "cut_at xs ys f CutF = []" "cut_at xs ys f CutG = []"
  by (simp_all add: cut_at_def)

definition cuts :: "nat \<Rightarrow> cut_phrase \<Rightarrow> source \<Rightarrow> source \<Rightarrow> source option \<Rightarrow> bool" where
  "cuts n p xs ys opt \<longleftrightarrow> (\<exists>u r. xs = u @ r \<and> (opt = None \<or> opt = Some r) \<and>
     derives n p (cut_at xs ys False) [] (cut_at r (rev u @ ys) (opt \<noteq> None)))"

lemma cuts_none:
  "xs = u @ r \<Longrightarrow> derives n p (cut_at xs ys False) [] (cut_at r (rev u @ ys) False) \<Longrightarrow> cuts n p xs ys None"
  unfolding cuts_def by auto

lemma cuts_some:
  "xs = u @ r \<Longrightarrow> derives n p (cut_at xs ys False) [] (cut_at r (rev u @ ys) True) \<Longrightarrow> cuts n p xs ys (Some r)"
  unfolding cuts_def by auto

lemma cut_flag_put:
  assumes "0<n"
  shows "derives n (Store CutFlag (scalar_of 1)) (cut_at xs ys False) [] (cut_at xs ys True)"
  using scalar_put[where n=n and i=CutFlag and s="cut_at xs ys False" and a="scalar_of 1"] assms by (simp add: cut_at_def)

lemma cut_flag_toss:
  "derives n (Discard CutFlag) (cut_at xs ys True) [] (cut_at xs ys False)"
  using scalar_toss[where n=n and i=CutFlag and s="cut_at xs ys True" and a="scalar_of 1" and xs="[]"] by (simp add: cut_at_def)

rtg_fragment then_cut :: "cut_phrase \<Rightarrow> cut_phrase \<Rightarrow> cut_phrase" where
  "then_cut p q" ::=
    p
    inspect "v" (
      when_top "v CutFlag = None" (empty)
      otherwise_top (pop "CutFlag" q))
  rtg_end

lemma then_cut_derives:
  assumes cap: "length xs + length ys \<le> n" and one: "cuts n p xs ys opt"
    and two: "\<And>r u. opt = Some r \<Longrightarrow> xs = u @ r \<Longrightarrow> length r + length (rev u @ ys) \<le> n \<Longrightarrow> cuts n q r (rev u @ ys) (next r)"
  shows "cuts n (then_cut p q) xs ys (Option.bind opt next)"
proof -
  obtain u r where x: "xs = u @ r" and d: "opt = None \<or> opt = Some r"
    and a: "derives n p (cut_at xs ys False) [] (cut_at r (rev u @ ys) (opt \<noteq> None))" using one unfolding cuts_def by blast
  show ?thesis
  proof (rule disjE[OF d])
    assume nil: "opt = None"
    have none: "Option.bind opt next = None" by (simp add: nil)
    show ?thesis unfolding then_cut_def by (simp only: none,
      rule cuts_none[OF x], rule derives_seq0[OF a], rule derives.inspect) (simp add: nil peek_def derives.skip)
  next
    assume hit: "opt = Some r"
    have len: "length r + length (rev u @ ys) \<le> n" using cap x by (simp; linarith)
    obtain v z where y: "r = v @ z" and nz: "next r = None \<or> next r = Some z"
      and b: "derives n q (cut_at r (rev u @ ys) False) [] (cut_at z (rev v @ rev u @ ys) (next r \<noteq> None))"
      using two[OF hit x len] unfolding cuts_def by blast
    have eq: "xs = (u @ v) @ z" using x y by simp
    have some: "Option.bind opt next = next r" by (simp add: hit)
    show ?thesis unfolding then_cut_def cuts_def by (simp only: some,
      intro exI[of _ "u@v"] exI[of _ z] conjI eq nz, rule derives_seq0[OF a], rule derives.inspect)
      (use derives_seq0[OF cut_flag_toss b] in \<open>simp add: hit peek_def\<close>)
  qed
qed

end
