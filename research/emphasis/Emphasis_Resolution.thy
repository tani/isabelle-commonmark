theory Emphasis_Resolution imports Emphasis_Lower CommonMark_Attributes.Delimiter_Attributes begin

definition mark :: "bool \<Rightarrow> scalar" where
  "mark b = scalar_of (if b then 42 else 95)"

lemma mark_inj[simp]: "(mark b = mark c) = (b=c)"
  by (cases b; cases c; auto simp: mark_def point_inject[symmetric] point_scalar_of scalar_valid_def)

fun ast :: "inline \<Rightarrow> bool \<times> nat" where
  "ast (Text s) = (mark True \<in> set s, 0)"
| "ast (Emphasis xs) = ((\<exists>x\<in>set xs. fst (ast x)), Suc (sum_list (map (\<lambda>x. snd (ast x)) xs)))"
| "ast _ = (False,0)"

definition stats where
  "stats xs = ((\<exists>x\<in>set xs. fst (ast x)), sum_list (map (\<lambda>x. snd (ast x)) xs))"

definition plusP (infixl "\<oplus>" 65) where
  "x \<oplus> y = (fst x \<or> fst y, (snd x::nat) + snd y)"

lemma stats_simps[simp]:
  "stats [] = (False,0)"
  "stats (x#xs) = ast x \<oplus> stats xs"
  "ast (Emphasis xs) = (False,1) \<oplus> stats xs"
  by (simp_all add: stats_def plusP_def)

fun good where
  "good [] = True"
| "good (EcDone i # s) = good s"
| "good (EcOpen d l n c # s) = ((\<exists>b. d = mark b) \<and> l=1 \<and> n=1 \<and> \<not>c \<and> good s)"

fun live where
  "live [] = []"
| "live (EcDone i # s) = live s"
| "live (EcOpen d l n c # s) = ((d = mark True) # live s)"

fun frozen where
  "frozen [] = (False,0::nat)"
| "frozen (EcDone i # s) = ast i \<oplus> frozen s"
| "frozen (EcOpen d l n c # s) = frozen s"

lemma collect:
  "good s \<Longrightarrow> stats (ec_collect s acc) = stats acc \<oplus> frozen s \<oplus> match_profile (live s) []"
proof (induction s arbitrary: acc)
  case Nil show ?case by (simp add: plusP_def)
next
  case (Cons e s) then show ?case by (cases e; auto simp: ec_inline_def plusP_def ac_simps)
qed

lemma seek:
  assumes "good s"
  shows "case dropWhile (\<lambda>v. v \<noteq> b) (live s) of
    [] \<Rightarrow> ec_seek (mark b) 1 False s acc = None
  | w#ws \<Rightarrow> (\<exists>i t. ec_seek (mark b) 1 False s acc = Some (EcHit i 1 1 False t) \<and>
       good t \<and> live t = ws \<and> stats i \<oplus> frozen t =
       stats acc \<oplus> frozen s \<oplus> (True \<in> set (takeWhile (\<lambda>v. v \<noteq> b) (live s)),0))"
  using assms
proof (induction s arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons e s)
  show ?case
  proof (cases e)
    case (EcDone i)
    then show ?thesis using Cons.IH[of "i#acc"] Cons.prems
      by (simp add: EcDone plusP_def ac_simps cong: list.case_cong)
  next
    case (EcOpen d l n c)
    obtain a where h: "e = EcOpen (mark a) 1 1 False" "good s" using Cons.prems EcOpen by auto
    show ?thesis
    proof (cases "a=b")
      case True then show ?thesis unfolding h(1) by (simp only: True live.simps frozen.simps mark_inj ec_seek.simps ec_fits_def; simp add: h(2) plusP_def)
    next
      case False
      show ?thesis unfolding h(1) using False Cons.IH[OF h(2), of "Text [mark a] # acc"]
        by (simp only: live.simps frozen.simps mark_inj ec_seek.simps ec_fits_def; cases a; cases b; simp add: plusP_def ac_simps cong: list.case_cong)
    qed
  qed
qed

inductive closes :: "piece list \<Rightarrow> bool list \<Rightarrow> bool" where
  fin: "closes [] []"
| lit: "ast i = (False,0) \<Longrightarrow> closes ps bs \<Longrightarrow> closes (Node i#ps) bs"
| shut: "closes ps bs \<Longrightarrow> closes (Delims (mark b) 1 False True # ps) (b#bs)"

lemma resolution:
  "closes ps bs \<Longrightarrow> good s \<Longrightarrow>
   stats (ec_loop s EcIdle ps) = frozen s \<oplus> match_profile (live s) bs"
proof (induction arbitrary: s rule: closes.induct)
  case fin then show ?case by (simp add: collect plusP_def)
next
  case (lit i ps bs) then show ?case by (simp add: plusP_def)
next
  case (shut ps bs b)
  let ?p = "\<lambda>v. v \<noteq> b"
  note search = seek[OF shut.prems, of b "[]"]
  show ?case
  proof (cases "dropWhile ?p (live s)")
    case Nil
    have miss: "ec_seek (mark b) 1 False s [] = None" using search by (simp only: Nil list.case)
    show ?thesis by (simp only: match_profile.simps Nil list.case; simp add: miss[simplified] Nil shut.IH shut.prems Let_def plusP_def ac_simps)
  next
    case (Cons w ws)
    obtain i t where hit: "ec_seek (mark b) 1 False s [] = Some (EcHit i 1 1 False t)"
      "good t" "live t = ws"
      "stats i \<oplus> frozen t = stats [] \<oplus> frozen s \<oplus> (True \<in> set (takeWhile ?p (live s)),0)"
      using search by (simp only: Cons list.case; blast)
    have eq: "frozen (EcDone (Emphasis i)#t) = (False,1) \<oplus> (stats i \<oplus> frozen t)"
      by (simp add: plusP_def stats_def)
    show ?thesis
      by (simp only: match_profile.simps Cons list.case; simp add: hit(1)[simplified] hit(2,3,4) Cons shut.IH Let_def eq del: frozen.simps; simp add: plusP_def ac_simps)
  qed
qed

inductive opens :: "piece list \<Rightarrow> bool list \<Rightarrow> bool" where
  empty: "opens [] []"
| plain: "ast i = (False,0) \<Longrightarrow> opens ps bs \<Longrightarrow> opens (Node i#ps) bs"
| start: "opens ps bs \<Longrightarrow> opens (Delims (mark b) 1 True False # ps) (b#bs)"

lemma full_resolution:
  "opens ps xs \<Longrightarrow> closes qs ys \<Longrightarrow> good s \<Longrightarrow>
   stats (ec_loop s EcIdle (ps@qs)) = frozen s \<oplus> match_profile (rev xs @ live s) ys"
proof (induction arbitrary: s rule: opens.induct)
  case empty then show ?case by (simp add: resolution)
next
  case (plain i ps bs) then show ?case by (simp add: plusP_def)
next
  case (start ps bs b)
  have g: "good (EcOpen (mark b) 1 1 False # s)" using start.prems by auto
  show ?case using start.IH[OF start.prems(1) g] by simp
qed

theorem runs_profile:
  assumes "opens ps (False#x)" "closes qs (rev y)"
  shows "stats (resolve_runs (ps@qs)) = profile x y"
  using full_resolution[OF assms, of "[]"] by (simp add: resolve_runs_def profile_def plusP_def)


abbreviation aa where "aa \<equiv> scalar_of 97"
abbreviation spc where "spc \<equiv> scalar_of 32"

lemma flanks:
  "make_delims (Some spc) (mark b) 1 (Some aa) = Delims (mark b) 1 True False"
  "make_delims (Some aa) (mark b) 1 (Some spc) = Delims (mark b) 1 False True"
  by (simp_all add: make_delims_def nb_class_def unicode_space_def unicode_punct_def
    ascii_punct_def row_lookup_def row_table_def rows_0_def rows_1_def
    rows_0_chunk_0_def rows_1_chunk_0_def point_scalar_of scalar_valid_def Let_def)

definition front where
 "front xs g = Node (Text [aa,spc]) #
    concat (map (\<lambda>b. [make_delims (Some spc) (mark b) 1 (Some aa), Node (Text [aa,spc])]) xs)
    @ [Node (Text (replicate g aa))]"
definition suffix_pieces where
 "suffix_pieces ys = concat (map (\<lambda>b. [Node (Text [spc,aa]),make_delims (Some aa) (mark b) 1 (Some spc)]) ys)
    @ [Node (Text [spc,aa])]"

lemma no_star[simp]: "mark True \<noteq> aa" "mark True \<noteq> spc"
  by (simp_all add: mark_def point_inject[symmetric] point_scalar_of scalar_valid_def)
lemma front_ok: "opens (front xs g) xs"
  unfolding front_def apply (rule opens.plain, simp) by (induction xs; simp only: list.map concat.simps append.simps flanks; intro opens.intros; auto simp: set_replicate)
lemma suffix_pieces_ok: "closes (suffix_pieces ys) ys"
  unfolding suffix_pieces_def by (induction ys; simp only: list.map concat.simps append.simps flanks; intro closes.intros; auto)
theorem concrete_profile:
  "stats (resolve_runs (front (False#x) g @ suffix_pieces (rev y))) = profile x y"
  by (rule runs_profile[OF front_ok suffix_pieces_ok])
end
