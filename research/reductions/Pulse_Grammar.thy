theory Pulse_Grammar imports Gate_Grammars begin

definition pulseG :: "('q,'i) counter \<Rightarrow> 'q \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> ('k \<times> 'k) list
    \<Rightarrow> ('q \<Rightarrow> bool) \<Rightarrow> ('q,'i,'k,unit) grammarC" where
 "pulseG P q a b l A = compileC P q a b l A
     (nest (Inl undefined) ((a,b)#l) (Yield ())) (nest (Inl undefined) ((a,b)#l) Silent)"

lemma pulse_depth:
 "grammar_nesting (pulseG P q a b l A) = Suc (length l)"
proof -
  have dep: "phrase_nesting (if x then nest m ((a,b)#l) (Yield ()) else nest m ((a,b)#l) Silent)
      = Suc (length l)" for x m by (cases x; simp only: if_True if_False nest_depth phrase_nesting.simps; simp)
  show ?thesis unfolding pulseG_def grammar_nesting_def startC
    by (simp only: phrase_nesting.simps run_depth dep; simp)
qed

lemma pulse_output:
 fixes W :: "('i option,unit+'q) store"
 assumes fr: "fresh_pairs l" and r: "ready N C l" and b: "N\<le>B"
 shows "derives B (if x then nest (Inl undefined) l (Yield ()) else nest (Inl undefined) l Silent)
        (attach W C) (if x then replicate (N^length l) () else []) (attach W C)"
proof -
  let ?M = "N^length l"
  let ?Y = "\<lambda>t. if x then replicate t () else []"
  let ?p = "if x then Yield () else Silent"
  interpret tr: clock_trace "\<lambda>_. W" ?Y "Inl undefined" B ?M .
  have body: "tr.performs ?p t 1 D D" for t and D :: "'k \<Rightarrow> nat"
  proof (cases x)
    case True then show ?thesis unfolding clock_trace.performs_def
      by (rule_tac x="[()]" in exI, simp only: if_True replicate_add, simp add: derives.send clock_trace.augment_def)
  next
    case False then show ?thesis by (auto simp: clock_trace.performs_def clock_trace.augment_def intro!: derives.skip)
  qed
  have run: "tr.performs (nest (Inl undefined) l ?p) 0 (?M*1) C C"
    by (rule tr.nested[OF _ b fr r], rule body, simp)
  show ?thesis using run by (cases x; auto simp: clock_trace.performs_def clock_trace.augment_def attach_def)
qed

theorem pulse_semantics:
  assumes fr: "fresh_pairs ((a,b)#l)"
  shows "certified (pulseG P q a b l A)"
   "generates (pulseG P q a b l A) xs (bursts (alarms P q A) (Suc (length l)) (length xs))"
proof -
  let ?l = "(a,b)#l"
  let ?f = "\<lambda>xs. bursts (alarms P q A) (Suc (length l)) (length xs)"
  have final: "\<exists>T. derives (spaceC xs) (if alarms P q A (length xs) then nest (Inl undefined) ?l (Yield ())
        else nest (Inl undefined) ?l Silent) (finalC P q xs ?l) (?f xs) T" for xs
  proof -
    have b: "length xs+1\<le>spaceC xs" by arith
    have sz: "length ?l = Suc (length l)" by simp
    show ?thesis unfolding finalC_def bursts_def clocksC_def
      by (rule exI, rule pulse_output[OF fr clocks_ready[OF fr] b, unfolded sz, where x="alarms P q A (length xs)"])
  qed
  show "certified (pulseG P q a b l A)" unfolding pulseG_def by (rule finishC(1)[OF fr final])
  show "generates (pulseG P q a b l A) xs (?f xs)" unfolding pulseG_def by (rule finishC(2)[OF fr final])
qed

theorem minimize_counter:
 assumes fr: "fresh_pairs ((a,b)#l)" and k: "k<Suc (length l)"
 shows "minimizes_to (pulseG P q a b l A) k \<longleftrightarrow> finite {n. alarms P q A n}"
proof -
  let ?G = "pulseG P q a b l A"
  let ?f = "\<lambda>xs. bursts (alarms P q A) (Suc (length l)) (length xs)"
  have g: "generates ?G xs (?f xs)" for xs by (rule pulse_semantics(2)[OF fr])
  have eq: "generates ?G = generates H \<longleftrightarrow> (\<forall>xs. generates H xs (?f xs))" for H :: tiny
  proof
    assume "generates ?G = generates H" then show "\<forall>xs. generates H xs (?f xs)" using g by metis
  next
    assume h: "\<forall>xs. generates H xs (?f xs)"
    show "generates ?G = generates H" by (rule ext, rule ext) (metis h g generates_unique)
  qed
  show ?thesis unfolding minimizes_to_def finite_support_iff[OF k, symmetric] low_depth_def eq by blast
qed
end
