theory Splicing
  imports Crossing_Sequences
begin

section \<open>Splicing runs at a tape boundary\<close>

lemma local_stop:
 "cut_fits i u l r P \<Longrightarrow> stepL d (frame u q l r P ys) = None \<Longrightarrow> B\<noteq>[] \<Longrightarrow>
   stepL d (frame u q l r B os) = None"
 by (cases r; cases u; cases l; cases B; cases P;
     simp_all add: frame_def cut_fits_def Let_def split: option.splits instruction.splits motion.splits if_splits)

lemma passes_step: "stepL d s = Some t \<Longrightarrow> passes c d t \<Longrightarrow> passes c d s"
 unfolding passes_def by (blast intro: crossing_walk.go)
lemma pristine: "crossing_walk c d s es \<Longrightarrow> c\<notin>set (result s)"
proof (induction rule: crossing_walk.induct)
 case (stop s) then show ?case by simp
next
 case (go s t es)
 obtain q l r ys where h: "s = Conf q l r ys" by (cases s)
 show ?case using go.hyps(1) go.IH h
   by (cases r) (auto simp: Let_def split: option.splits instruction.splits motion.splits list.splits if_splits)
qed

definition phase where
 "phase c d i u P F xs \<longleftrightarrow>
  (case xs of
     [] \<Rightarrow> (\<forall>B os. B\<noteq>[] \<longrightarrow> c\<notin>set os \<longrightarrow> passes c d (F B os))
   | p#ps \<Rightarrow> (\<exists>S zs. aligned i (\<not>u) P S \<and> traceAt c d i (enter (\<not>u) p P S zs) ps \<and>
       (\<forall>B os. B\<noteq>[] \<longrightarrow> c\<notin>set os \<longrightarrow>
         (\<forall>ws. c\<notin>set ws \<longrightarrow> passes c d (enter (\<not>u) p B S ws)) \<longrightarrow> passes c d (F B os))))"

lemma phase_back:
 assumes "phase c d i u P G xs"
   "\<And>B os. B\<noteq>[] \<Longrightarrow> stepL d (F B os) = Some (G B (zs@os))" "c\<notin>set zs"
 shows "phase c d i u P F xs"
 using assms(1) unfolding phase_def
 apply (cases xs; simp)
  apply (intro allI impI, rule passes_step[OF assms(2)], use assms(3) in auto)[1]
 apply (elim exE conjE)
 subgoal for p ps S ts
  apply (rule exI[of _ S])
  apply (intro conjI allI impI, assumption, rule exI[of _ ts], assumption)
  apply (rule passes_step[OF assms(2)])
  using assms(3) by auto
 done

lemma phase_walk:
 assumes w: "crossing_walk c d s es"
 shows "s=frame u q l r P ys \<Longrightarrow> cut_fits i u l r P \<Longrightarrow> phase c d i u P (frame u q l r) (seqAt i es)"
 using w
proof (induction arbitrary: q l r ys rule: crossing_walk.induct)
 case (stop s)
 then show ?case unfolding phase_def seqAt_def passes_def
  apply simp
  apply (intro allI impI exI[of _ "[]"] crossing_walk.stop)
  apply (metis local_stop)
  by (simp add: frame_def split: if_splits)
next
 case (go s t es)
 obtain x rs where r: "r=x#rs" using go.prems(2) by (cases r) (auto simp: cut_fits_def)
 have clean: "c\<notin>set (result t)" by (rule pristine[OF go.hyps(2)])
 note move = local_move[OF go.prems(2)[unfolded r] go.hyps(1)[unfolded go.prems(1) r]]
 from move show ?case
 proof
  assume "\<exists>p ls rr zs. t = frame u p ls rr P (zs@ys) \<and> cut_fits i u ls rr P \<and>
    edge (frame u q l (x#rs) P ys) t \<noteq> i \<and>
    (\<forall>B os. B\<noteq>[] \<longrightarrow> stepL d (frame u q l (x#rs) B os) = Some (frame u p ls rr B (zs@os)))"
  then obtain p ls rr zs where h: "t = frame u p ls rr P (zs@ys)" "cut_fits i u ls rr P"
    "edge s t \<noteq> i" "\<And>B os. B\<noteq>[] \<Longrightarrow> stepL d (frame u q l r B os) = Some (frame u p ls rr B (zs@os))"
     unfolding go.prems(1) r by blast
  have z: "c\<notin>set zs" using clean h(1) by (simp add: frame_def split: if_splits)
  show ?thesis using phase_back[OF go.IH[OF h(1,2)] h(4) z] h(3) by (simp add: seqAt_def)
 next
  assume "\<exists>p S zs. t = enter (\<not>u) p P S (zs@ys) \<and> aligned i (\<not>u) P S \<and>
    edge (frame u q l (x#rs) P ys) t = i \<and>
    (\<forall>B os. B\<noteq>[] \<longrightarrow> stepL d (frame u q l (x#rs) B os) = Some (enter (\<not>u) p B S (zs@os)))"
  then obtain p S zs where h: "t = enter (\<not>u) p P S (zs@ys)" "aligned i (\<not>u) P S"
    "edge s t = i" "\<And>B os. B\<noteq>[] \<Longrightarrow> stepL d (frame u q l r B os) = Some (enter (\<not>u) p B S (zs@os))"
     unfolding go.prems(1) r by blast
  have z: "c\<notin>set zs" "control t=p" using clean h(1) by (simp_all add: enter_def frame_def split: if_splits)
  have eq: "seqAt i ((edge s t,control t)#es) = p#seqAt i es" by (simp add: seqAt_def h(3) z)
  have t: "traceAt c d i (enter (\<not>u) p P S (zs@ys)) (seqAt i es)" unfolding traceAt_def
     using h(1) go.hyps(2) by blast
  show ?thesis unfolding eq phase_def list.case
    apply (intro exI[of _ S] exI[of _ "zs@ys"] conjI)
    apply (rule h(2))
    apply (rule t)
    apply (intro allI impI)
    apply (rule passes_step[OF h(4)])
    using z by auto
 qed
qed

lemma phase_start:
 "traceAt c d i (enter u q A P ys) xs \<Longrightarrow> aligned i u A P \<Longrightarrow> phase c d i u P (enter u q A) xs"
proof -
 assume h: "traceAt c d i (enter u q A P ys) xs" "aligned i u A P"
 then obtain es where es: "crossing_walk c d (enter u q A P ys) es" "seqAt i es = xs"
  unfolding traceAt_def by blast
 show ?thesis unfolding es(2)[symmetric] using es(1) h(2)
   apply (cases u; cases A; simp add: aligned_def)
   unfolding enter_def[abs_def]
   apply (simp, rule phase_walk[OF _ HOL.refl], assumption, simp add: cut_fits_def)+
   done
qed
lemma combine_phases:
 assumes "phase c d i u P F xs" "phase c d i u B G xs" "B\<noteq>[]" "c\<notin>set os"
 shows "passes c d (F B os)"
 using assms
proof (induction xs arbitrary: u P F B G os)
 case Nil then show ?case by (auto simp: phase_def)
next
 case (Cons p ps)
 obtain S zs where h: "aligned i (\<not>u) P S" "traceAt c d i (enter (\<not>u) p P S zs) ps"
  "\<forall>B os. B\<noteq>[] \<longrightarrow> c\<notin>set os \<longrightarrow>
         (\<forall>ws. c\<notin>set ws \<longrightarrow> passes c d (enter (\<not>u) p B S ws)) \<longrightarrow> passes c d (F B os)"
   using Cons.prems(1) unfolding phase_def list.case by blast
 obtain T ts where k: "aligned i (\<not>u) B T" "traceAt c d i (enter (\<not>u) p B T ts) ps"
   using Cons.prems(2) unfolding phase_def list.case by blast
 have sn: "S\<noteq>[]" using h(1) unfolding aligned_def by simp
 have ih: "\<forall>ws. c\<notin>set ws \<longrightarrow> passes c d (enter (\<not>u) p B S ws)"
    by (intro allI impI, rule Cons.IH[OF phase_start[OF k(2,1)] phase_start[OF h(2,1)] sn], assumption)
 show ?case using h(3) Cons.prems(3,4) ih by blast
qed

theorem passes_splice:
 assumes "crossing_walk c d (Conf q [] (A@P) []) es" "crossing_walk c d (Conf q [] (C@B) []) fs"
  "length A = i" "length C = i" "0<i" "P\<noteq>[]" "B\<noteq>[]" "seqAt i es = seqAt i fs"
 shows "passes c d (Conf q [] (A@B) [])"
proof -
 have h: "phase c d i True P (frame True q [] A) (seqAt i es)"
  by (rule phase_walk[OF assms(1), where ys="[]"]) (use assms in \<open>auto simp: frame_def cut_fits_def\<close>)
 have k: "phase c d i True B (frame True q [] C) (seqAt i fs)"
  by (rule phase_walk[OF assms(2), where ys="[]"]) (use assms in \<open>auto simp: frame_def cut_fits_def\<close>)
 show ?thesis using combine_phases[OF h[unfolded assms(8)] k assms(7), of "[]"] by (simp add: frame_def)
qed

end
