theory Gate_Grammars imports RTG_Indices.Counter_Grammar begin

lemma branch_depth: "phrase_nesting (if b then p else q) = (if b then phrase_nesting p else phrase_nesting q)" by (cases b; simp)
abbreviation spaceC where "spaceC xs \<equiv> 3*(length xs+1)-2"

lemma finishC:
  assumes fr: "fresh_pairs ((a,b)#l)"
  and final: "\<And>xs. \<exists>T. derives (spaceC xs)
    (if alarms P q A (length xs) then yes else no) (finalC P q xs ((a,b)#l)) (f xs) T"
  defines "G \<equiv> compileC P q a b l A yes no"
  shows "certified G" "\<And>xs. generates G xs (f xs)"
proof -
  have ok: "well_formed G" unfolding G_def by (rule okC)
  have tr: "\<exists>k. translates G xs (f xs) k \<and> k\<le>spaceC xs" for xs
  proof -
    obtain T where t: "derives (spaceC xs) (if alarms P q A (length xs) then yes else no)
        (finalC P q xs ((a,b)#l)) (f xs) T" using final by blast
    have r: "length xs < spaceC xs" by arith
    show ?thesis apply (subst translates_within[OF ok less_imp_le[OF r]])
      unfolding G_def startC initC
      by (rule exI[of _ T], rule derives_seq0[OF runC_correct[OF fr r]], rule derives.inspect,
          simp only: readC, rule t[unfolded alarms_def])
  qed
  show "certified G" unfolding certified_def
  proof (intro conjI ok allI)
    fix xs
    obtain k where t: "translates G xs (f xs) k" "k\<le>spaceC xs" using tr by blast
    show "\<exists>ys k. translates G xs ys k \<and> k+2\<le>multiplier G*(length xs+1)"
      by (intro exI conjI, rule t(1)) (use t(2) in \<open>simp add: G_def compileC_def; arith\<close>)
  qed
  show "\<And>xs. generates G xs (f xs)" using tr unfolding generates_def by blast
qed

definition trapC :: "('q,'i) counter \<Rightarrow> 'q \<Rightarrow> ('q \<Rightarrow> bool) \<Rightarrow> ('q,'i,bool,unit) grammarC" where
 "trapC P q A = compileC P q False True [] A (Discard (Inr True)) Silent"

lemma trap_depth: "grammar_nesting (trapC P q A) = 1"
 unfolding trapC_def grammar_nesting_def startC by (simp only: phrase_nesting.simps run_depth branch_depth if_cancel; simp)

theorem trap_certified_iff:
 "certified (trapC P q A) \<longleftrightarrow> (\<forall>n. \<not> alarms P q A n)"
proof
  assume cert: "certified (trapC P q A)"
  show "\<forall>n. \<not> alarms P q A n"
  proof (intro allI notI)
    fix n assume a: "alarms P q A n"
    let ?xs = "replicate n ()"
    let ?l = "[(False,True)]"
    let ?S = "raw (Inl (Some None)) (map Inl ?xs)"
    let ?F = "finalC P q ?xs ?l"
    obtain ys k where t: "translates (trapC P q A) ?xs ys k"
      using cert unfolding certified_def by blast
    obtain u S j v T m where pre: "derive (runC P q False True []) ?S (u::unit list) S j"
       and post: "derive (if A (projr (the (peek S (Inl None)))) then Discard (Inr True) else Silent)
            S (v::unit list) T m"
      using t unfolding trapC_def translates_def start_expansion startC initC derive.simps by blast
    have r: "derives (Suc n) (runC P q False True []) ?S ([]::unit list) ?F"
      by (rule runC_correct) simp_all
    have eq: "S=?F" using r pre derive_deterministic[of "runC P q False True []"]
      unfolding derives_iff deterministic_def by blast
    have e: "?F (Inr True) = []" by (simp add: finalC_def clocksC_def inc_def attach_def)
    show False using post a unfolding eq readC alarms_def by (auto simp: e)
  qed
next
  assume h: "\<forall>n. \<not> alarms P q A n"
  show "certified (trapC P q A)" unfolding trapC_def
    by (rule finishC(1)[where f="\<lambda>_. []"]) (auto simp: h intro: derives.skip)
qed

definition bitC :: "('q,'i) counter \<Rightarrow> 'q \<Rightarrow> ('q \<Rightarrow> bool) \<Rightarrow> ('q,'i,bool,bool) grammarC" where
 "bitC P q A = compileC P q False True [] A (Yield True) (Yield False)"

theorem bit_grammar_correct:
 "certified (bitC P q A)"
 "generates (bitC P q A) xs [alarms P q A (length xs)]"
 "grammar_nesting (bitC P q A)=1"
proof -
  have f: "\<exists>T. derives (spaceC xs) (if alarms P q A (length xs) then Yield True else Yield False)
    (finalC P q xs [(False,True)]) [alarms P q A (length xs)] T" for xs
    by (cases "alarms P q A (length xs)") (auto intro: derives.send)
  have fr: "fresh_pairs [(False,True)]" by simp
  show "certified (bitC P q A)" unfolding bitC_def by (rule finishC(1)[OF fr f])
  show "generates (bitC P q A) xs [alarms P q A (length xs)]" unfolding bitC_def
    by (rule finishC(2)[OF fr f])
  show "grammar_nesting (bitC P q A)=1" unfolding bitC_def grammar_nesting_def startC by (simp only: phrase_nesting.simps run_depth branch_depth if_cancel; simp)
qed
end
