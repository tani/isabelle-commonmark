theory Parikh imports Ticks begin
text \<open>Regular languages via the operations of Kleene algebra.\<close>
definition catL where "catL X Y = {x@y|x y. x\<in>X \<and> y\<in>Y}"
definition iterL where "iterL X = {concat ws |ws. set ws \<subseteq> X}"
inductive regL :: "source set \<Rightarrow> bool" where
 basic: "finite X \<Longrightarrow> regL X"
| cat: "regL X \<Longrightarrow> regL Y \<Longrightarrow> regL (catL X Y)"
| star: "regL X \<Longrightarrow> regL (iterL X)"
| plus: "regL X \<Longrightarrow> regL Y \<Longrightarrow> regL (X \<union> Y)"

lemma iter_letters: "regL {x. set x \<subseteq> A}"
proof -
 have e: "{x. set x \<subseteq> A} = iterL ((\<lambda>c. [c]) ` A)"
 proof (rule set_eqI, rule iffI)
   fix x assume "x\<in>{x. set x \<subseteq> A}"
   then show "x \<in> iterL ((\<lambda>c. [c]) ` A)" unfolding iterL_def
    by (intro CollectI exI[of _ "map (\<lambda>c. [c]) x"]) (auto simp: concat_map_singleton)
 next
   fix x assume "x \<in> iterL ((\<lambda>c. [c]) ` A)"
   then show "x\<in>{x. set x \<subseteq> A}" by (fastforce simp: iterL_def)
 qed
 show ?thesis unfolding e by (intro regL.intros) simp
qed
definition domainR where "domainR = {a#runs ns |ns. 0\<notin>set ns}"
definition allowed where "allowed = {y. cmark\<notin>set y}"
lemma output_regular: "regL allowed"
proof -
 have "allowed = {x. set x \<subseteq> -{cmark}}" by (auto simp: allowed_def)
 then show ?thesis using iter_letters by metis
qed

lemma input_regular: "regL domainR"
proof -
 let ?X = "{replicate (Suc n) b @ [a] | n. True}"
 have eq: "?X = catL {[b]} (catL {x. set x \<subseteq> {b}} {[a]})"
 proof -
   have "x = replicate (length x) b" if "set x \<subseteq> {b}" for x
      using that by (induction x) auto
   then show ?thesis by (auto simp: catL_def; force)
 qed
 have e: "domainR = catL {[a]} (iterL ?X)"
 proof -
  have fg: "0\<notin>set ns \<Longrightarrow> runs ns \<in> iterL ?X" for ns
  proof (induction ns)
   case Nil show ?case unfolding iterL_def by (intro CollectI exI[of _ "[]"]) simp
  next
   case (Cons k ns)
   then obtain ws where ws: "runs ns = concat ws" "set ws \<subseteq> ?X" unfolding iterL_def by auto
   obtain m where m: "k = Suc m" using Cons.prems by (cases k) auto
   show ?case unfolding iterL_def by (intro CollectI exI[of _ "(replicate k b @ [a])#ws"]) (use ws m in auto)
  qed
  have bg: "set ws \<subseteq> ?X \<Longrightarrow> \<exists>ns. 0\<notin>set ns \<and> concat ws = runs ns" for ws
  proof (induction ws)
   case Nil then show ?case by (intro exI[of _ "[]"]) simp
  next
   case (Cons w ws)
   then obtain ns where ns: "0\<notin>set ns" "concat ws = runs ns" by auto
   obtain m where w: "w = replicate (Suc m) b @ [a]" using Cons.prems by auto
   show ?case by (intro exI[of _ "Suc m#ns"]) (simp add: ns w)
  qed
  show ?thesis unfolding domainR_def catL_def using fg bg unfolding iterL_def by fastforce
 qed
 show ?thesis unfolding e eq by (intro regL.cat regL.basic regL.star iter_letters) auto
qed
definition counts where "counts s = (count_list s a, count_list s b)"
definition pairsCM where "pairsCM = counts ` (domainR \<inter> convert -` allowed)"
lemma counts_runs: "counts (a#runs ns) = (Suc (length ns),sum_list ns)"
proof -
 have aux: "count_list (replicate n b) a = 0 \<and> count_list (replicate n b) b = n" for n
   by (induction n) simp_all
 show ?thesis by (induction ns) (simp_all add: counts_def count_list_append aux)
qed
lemma pairs_iff: "(k,m)\<in>pairsCM \<longleftrightarrow> (\<exists>ns. 0\<notin>set ns \<and> distinct ns \<and> k = Suc (length ns) \<and> m=sum_list ns)"
proof -
 have ok: "0\<notin>set ns \<Longrightarrow> (convert (a#runs ns)\<in>allowed \<longleftrightarrow> distinct ns)" for ns
 proof -
  assume h: "0\<notin>set ns"
  have "posruns ns = ns" using h by (induction ns) auto
  then show ?thesis using run_observation(1)[of ns] by (simp add: allowed_def testCM_def)
 qed
 show ?thesis unfolding pairsCM_def domainR_def by (auto simp: image_iff counts_runs ok; rule_tac x="a#runs ns" in bexI; auto simp: counts_runs ok)
qed
text \<open>A linear set has one base vector and any finite multiset of periods.
Order is immaterial. The coordinates are counts of the only two input symbols.\<close>
definition cone :: "(nat \<times> nat) \<Rightarrow> (nat \<times> nat) set \<Rightarrow> (nat \<times> nat) set" where
 "cone z P = {(fst z + sum_list (map fst vs),snd z + sum_list (map snd vs)) |vs. set vs \<subseteq> P}"
definition semilinear2 where
 "semilinear2 S \<longleftrightarrow> (\<exists>F. finite F \<and> (\<forall>p\<in>F. finite (snd p)) \<and> S = (\<Union>p\<in>F. cone (fst p) (snd p)))"

lemma parabola: "(k,m) \<in> pairsCM \<Longrightarrow> k*k \<le> 2*m + 3*k"
proof -
 assume "(k,m)\<in>pairsCM"
 then obtain ns where ns: "distinct ns" "k=Suc (length ns)" "m=sum_list ns" using pairs_iff by blast
 have lo: "sum id {0..<length ns} \<le> m"
   using card_sum_le_nat_sum[of "set ns"] ns by (simp add: distinct_card distinct_sum_list_conv_Sum id_def)
 have gauss: "2 * sum id {0..<n} + n = n*n" for n::nat
   by (induction n) (simp_all add: id_def algebra_simps)
 show ?thesis using lo gauss[of "length ns"] unfolding ns(2) by (simp add: algebra_simps; linarith)
qed

lemma no_period:
 assumes sub: "cone z P \<subseteq> pairsCM" and v: "v\<in>P"
 shows "fst v = 0"
proof (rule ccontr)
 assume h: "fst v \<noteq> 0"
 let ?r = "2*snd z + 3*fst z"
 let ?q = "2*snd v + 3*fst v"
 let ?n = "Suc (?r+?q)"
 have h1: "(fst z + ?n * fst v,snd z + ?n * snd v)\<in>cone z P"
  unfolding cone_def by (intro CollectI exI[of _ "replicate ?n v"]) (auto simp: v sum_list_replicate)
 have h2: "?n \<le> fst z + ?n * fst v" using h by (cases "fst v") (simp_all add: algebra_simps)
 have h3: "?n * ?n \<le> 2*(snd z + ?n * snd v) + 3*(fst z + ?n * fst v)"
   by (rule order_trans[OF mult_le_mono[OF h2 h2] parabola[OF subsetD[OF sub h1]]])
 have h4: "?n * ?n \<le> ?r + ?n * ?q" using h3 by (simp add: algebra_simps)
 have e: "r + Suc (r+q)*q < Suc (r+q)*Suc (r+q)" for r q::nat
   by (simp add: algebra_simps)
 show False using e[of ?r ?q] h4 by simp
qed

theorem nonsemilinear: "\<not> semilinear2 pairsCM"
proof
 assume "semilinear2 pairsCM"
 then obtain F where fin: "finite F" and eq: "pairsCM = (\<Union>p\<in>F. cone (fst p) (snd p))"
   unfolding semilinear2_def by blast
 let ?N = "Max ((fst \<circ> fst) ` F)"
 have hi: "(Suc ?N,sum_list [1..<Suc ?N]) \<in> pairsCM"
   unfolding pairs_iff by (intro exI[of _ "[1..<Suc ?N]"]) simp
 then obtain p where p: "p\<in>F" "(Suc ?N,sum_list [1..<Suc ?N])\<in>cone (fst p) (snd p)"
   using eq by blast
 have z: "fst v = 0" if "v\<in>snd p" for v
   by (rule no_period[OF _ that, of "fst p"]) (use eq p in blast)
 have zero: "set vs \<subseteq> snd p \<Longrightarrow> sum_list (map fst vs) = 0" for vs
   by (induction vs) (auto simp: z)
 have "Suc ?N = fst (fst p)" using p(2) by (auto simp: cone_def zero)
 moreover have "fst (fst p) \<le> ?N" using Max_ge[OF finite_imageI[OF fin] imageI[OF p(1)], of "fst \<circ> fst"] by simp
 ultimately show False by simp
qed
theorem regular_observation:
 "\<exists>D R. regL D \<and> regL R \<and> \<not> semilinear2 (counts ` (D \<inter> convert -` R))"
 using input_regular output_regular nonsemilinear unfolding pairsCM_def by blast
end
