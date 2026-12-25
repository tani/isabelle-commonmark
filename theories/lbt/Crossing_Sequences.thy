theory Crossing_Sequences
  imports LBT_Resources
begin

section \<open>Crossing sequences for local runs\<close>

text \<open>Zero denotes a stationary step. A positive edge number separates
that many cells on the left from the rest. Only the arriving state is recorded.\<close>
fun headpos where "headpos (Conf q l r ys) = length l"
definition edge where "edge s t = (if headpos s = headpos t then 0 else max (headpos s) (headpos t))"
definition seqAt where "seqAt i es = map snd (filter (\<lambda>e. fst e = i) es)"
inductive crossing_walk for c d where
 stop: "stepL d s = None \<Longrightarrow> c\<notin>set (result s) \<Longrightarrow> crossing_walk c d s []"
| go: "stepL d s = Some t \<Longrightarrow> crossing_walk c d t es \<Longrightarrow> crossing_walk c d s ((edge s t,control t)#es)"
definition passes where "passes c d s \<longleftrightarrow> (\<exists>es. crossing_walk c d s es)"
definition traceAt where "traceAt c d i s xs \<longleftrightarrow> (\<exists>es. crossing_walk c d s es \<and> seqAt i es = xs)"

lemma walk_forward:
 "stepsL d k s t \<Longrightarrow> passes c d s \<Longrightarrow> passes c d t"
proof (induction rule: stepsL.induct)
 case refl then show ?case .
next
 case (extend n s u v)
 obtain es where "crossing_walk c d u es" using extend.IH extend.prems unfolding passes_def by blast
 then show ?case using extend.hyps(2) by (cases rule: crossing_walk.cases) (auto simp: passes_def)
qed

lemma walk_backward:
 assumes fc: "finite_control Q A B d" and ok: "alphabet_ok Q A B s"
   and st: "stepsL d k s t"
 shows "crossing_walk c d t fs \<Longrightarrow> \<exists>es. crossing_walk c d s (es@fs) \<and> length es=k \<and> snd ` set es \<subseteq> Q"
 using st ok
proof (induction arbitrary: fs rule: stepsL.induct)
 case refl then show ?case by (intro exI[of _ "[]"]) simp
next
 case (extend k s u v)
 have alph: "alphabet_ok Q A B v" by (rule local_alphabet_invariant[OF reachL.extend[OF stepsL_reachL[OF extend.hyps(1)] extend.hyps(2)] fc extend.prems(2)])
 have q: "control v \<in> Q" using alph by (cases v) simp
 obtain es where es: "crossing_walk c d s (es@(edge u v,control v)#fs)" "length es=k" "snd ` set es \<subseteq> Q"
   using extend.IH[OF crossing_walk.go[OF extend.hyps(2) extend.prems(1)] extend.prems(2)] by blast
 show ?case by (intro exI[of _ "es@[(edge u v,control v)]"]) (use q es in auto)
qed

text \<open>True means the head is on the left. The inactive half P is
stored nearest cell first. The output history is stored in reverse.\<close>
definition frame where
 "frame u q l r P ys = (if u then Conf q l (r@P) ys else Conf q (l@P) r ys)"
definition cut_fits where
 "cut_fits i u l r P \<longleftrightarrow> P\<noteq>[] \<and> r\<noteq>[] \<and> (if u then i=length l+length r else i=length P)"
definition enter where
 "enter u q A P ys = (if u then frame True q (tl A) [hd A] P ys else frame False q [] A P ys)"
definition aligned where
 "aligned i u A P \<longleftrightarrow> A\<noteq>[] \<and> P\<noteq>[] \<and> i=length (if u then A else P)"

lemma local_move:
 assumes f: "cut_fits i u l (x#r) P"
   and s: "stepL d (frame u q l (x#r) P ys) = Some t"
 shows "(\<exists>p ls rs zs. t = frame u p ls rs P (zs@ys) \<and> cut_fits i u ls rs P \<and>
    edge (frame u q l (x#r) P ys) t \<noteq> i \<and>
    (\<forall>B os. B\<noteq>[] \<longrightarrow> stepL d (frame u q l (x#r) B os) = Some (frame u p ls rs B (zs@os)))) \<or>
   (\<exists>p S zs. t = enter (\<not>u) p P S (zs@ys) \<and> aligned i (\<not>u) P S \<and>
    edge (frame u q l (x#r) P ys) t = i \<and>
    (\<forall>B os. B\<noteq>[] \<longrightarrow> stepL d (frame u q l (x#r) B os) = Some (enter (\<not>u) p B S (zs@os))))"
proof -
 obtain p y m opt where h: "d q x = Some (Write p y m opt)"
   using s by (cases "d q x"; auto simp: frame_def split: if_splits instruction.splits)
 let ?z = "case opt of None \<Rightarrow> [] | Some v \<Rightarrow> [v]"
 show ?thesis
 proof (cases m)
  case Stay
  then show ?thesis using f s
    apply -
    apply (rule disjI1)
    apply (rule exI[of _ p])
    apply (rule exI[of _ l])
    apply (rule exI[of _ "y#r"])
    apply (rule exI[of _ ?z])
      by (cases u; cases opt; simp_all add: Let_def cut_fits_def frame_def edge_def h; clarsimp simp: max_def)
 next
  case MoveRight
  show ?thesis
  proof (cases "u \<and> r=[]")
   case True
   show ?thesis using f s True MoveRight
    apply -
    apply (rule disjI2)
    apply (rule exI[of _ p])
    apply (rule exI[of _ "y#l"])
    apply (rule exI[of _ ?z])
       by (cases opt; simp_all add: Let_def frame_def enter_def aligned_def cut_fits_def edge_def h; clarsimp simp: max_def)
  next
   case False
   show ?thesis using f s False MoveRight
    apply -
    apply (rule disjI1)
    apply (rule exI[of _ p])
    apply (rule exI[of _ "y#l"])
    apply (rule exI[of _ r])
    apply (rule exI[of _ ?z])
       by (cases u; cases r; cases opt; simp_all add: Let_def cut_fits_def frame_def edge_def h split: if_splits; clarsimp simp: max_def)
  qed
 next
  case MoveLeft
  show ?thesis
  proof (cases "\<not>u \<and> l=[]")
   case True
   show ?thesis using f s True MoveLeft
    apply -
    apply (rule disjI2)
    apply (rule exI[of _ p])
    apply (rule exI[of _ "y#r"])
    apply (rule exI[of _ ?z])
       by (cases P; cases opt; simp_all add: Let_def frame_def enter_def aligned_def cut_fits_def edge_def h split: list.splits; clarsimp simp: max_def)
  next
   case False
   show ?thesis using f s False MoveLeft
    apply -
    apply (rule disjI1)
    apply (rule exI[of _ p])
    apply (rule exI[of _ "tl l"])
    apply (rule exI[of _ "hd l#y#r"])
    apply (rule exI[of _ ?z])
       by (cases u; cases l; cases opt; simp_all add: Let_def cut_fits_def frame_def edge_def h split: list.splits; clarsimp simp: max_def)
  qed
 qed
qed

end
