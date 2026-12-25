theory Hard_Inputs
  imports LBT.Crossing_Counting LBT.Splicing Equality_Grid
begin

section \<open>Hard inputs with linear output\<close>

definition sizeN where "sizeN Q k = 2 + 2*widthN (dimension Q k) + k*k"

lemma grid_inj:
 fixes d :: "('q,'t,scalar) transition"
 assumes yes: "\<And>xs. xs\<in>bits m \<Longrightarrow> crossing_walk cmark d (raw z q enc pad (grid xs g xs)) (E xs)"
 and no: "\<And>xs ys. xs\<in>bits m \<Longrightarrow> ys\<in>bits m \<Longrightarrow> passes cmark d (raw z q enc pad (grid xs g ys)) \<Longrightarrow> xs=ys"
 and cut: "i\<in>{Suc (Suc (widthN m))..<Suc (Suc (widthN m))+g}"
 shows "inj_on (\<lambda>xs. seqAt i (E xs)) (bits m)"
proof (rule inj_onI)
 fix xs ys
 assume xs: "xs\<in>bits m" and ys: "ys\<in>bits m" and eq: "seqAt i (E xs) = seqAt i (E ys)"
 let ?j = "i - Suc (Suc (widthN m))"
 let ?L = "\<lambda>ws. z # map enc (leftN ws) @ replicate ?j (enc a)"
 let ?R = "\<lambda>ws. replicate (g-?j) (enc a) @ map enc (rightN ws) @ pad (2 + widthN m + g + widthN m)"
 have join: "raw z q enc pad (grid us g vs) = Conf q [] (?L us @ ?R vs) []"
    if "us\<in>bits m" "vs\<in>bits m" for us vs
 proof -
   have len: "length (grid us g vs) = 2+widthN m+g+widthN m"
     by (simp add: grid_length bits_len[OF that(1)] bits_len[OF that(2)])
   have r: "replicate ?j (enc a) @ replicate (g-?j) (enc a) = replicate g (enc a)"
     using cut by (simp add: replicate_add[symmetric]; linarith)
   show ?thesis unfolding raw_def len unfolding grid_def map_append map_replicate
    by (simp only: append_Cons append_assoc; metis append_assoc r)
 qed
 have l: "length (?L ws) = i" if "ws\<in>bits m" for ws
   using cut by (simp add: leftN_def width_keys bits_len[OF that]; linarith)
 have r: "?R ws \<noteq> []" for ws by (simp add: rightN_def)
 have i: "0<i" using cut by simp
 show "xs=ys" by (rule no[OF xs ys], unfold join[OF xs ys],
    rule passes_splice[OF yes[OF xs, unfolded join[OF xs xs]] yes[OF ys, unfolded join[OF ys ys]]
       l[OF xs] l[OF ys] i r r eq])
qed


abbreviation family where "family \<equiv> range (\<lambda>ns. a#Backtick_Runs.runs ns)"
lemma grid_in_family: "grid xs g ys \<in> family"
 apply (rule range_eqI[where x="keysN xs @ replicate g 0 @ [0] @ keysN (map Not ys)"])
 by (simp add: grid_def leftN_def rightN_def zero_runs)

lemma restricted_grid:
 fixes d :: "('q,'t,scalar) transition"
 assumes fin: "finite Q" and k: "0<k" and room: "sizeN Q k \<le> N"
 and y: "\<And>x. length x = N \<Longrightarrow> x\<in>family \<Longrightarrow> testCM x \<Longrightarrow>
       \<exists>es. crossing_walk cmark d (raw z q enc pad x) es \<and> snd ` set es \<subseteq> Q \<and> length es \<le> cost x"
 and n: "\<And>x. length x = N \<Longrightarrow> x\<in>family \<Longrightarrow> passes cmark d (raw z q enc pad x) \<Longrightarrow> testCM x"
 shows "\<exists>x. length x=N \<and> x\<in>range (\<lambda>ns. a#Backtick_Runs.runs ns) \<and> testCM x \<and> length (convert x) \<le> 14*N \<and>
      k*k*k \<le> 2 * cost x"
proof -
 let ?m = "dimension Q k"
 let ?g = "N - (2 + 2*widthN ?m)"
 let ?I = "{Suc (Suc (widthN ?m))..<Suc (Suc (widthN ?m))+?g}"
 have len: "length (grid xs ?g ys)=N" if "xs\<in>bits ?m" "ys\<in>bits ?m" for xs ys
  using room unfolding sizeN_def by (simp add: grid_length bits_len[OF that(1)] bits_len[OF that(2)]; linarith)
 have choose: "\<forall>xs\<in>bits ?m. \<exists>es. crossing_walk cmark d (raw z q enc pad (grid xs ?g xs)) es \<and> snd ` set es \<subseteq> Q \<and> length es \<le> cost (grid xs ?g xs)"
    by (intro ballI y len grid_in_family; simp add: grid_test)
 then obtain E where E: "\<And>xs. xs\<in>bits ?m \<Longrightarrow> crossing_walk cmark d (raw z q enc pad (grid xs ?g xs)) (E xs) \<and>
    snd ` set (E xs) \<subseteq> Q \<and> length (E xs) \<le> cost (grid xs ?g xs)" by (metis bchoice)
 have inj: "inj_on (\<lambda>xs. seqAt i (E xs)) (bits ?m)" if "i\<in>?I" for i
   apply (rule grid_inj[OF _ _ that, where z=z and d=d and q=q and pad=pad and enc=enc])
    apply (blast dest: E)
   subgoal for xs ys using n[OF len[of xs ys] grid_in_family] grid_test(1)[of xs ys ?g] by (auto simp: bits_def)
   done
 have ok: "\<And>xs. xs\<in>bits ?m \<Longrightarrow> snd ` set (E xs) \<subseteq> Q" using E by blast
 have fi: "finite ?I" by simp
 obtain xs where x: "xs\<in>bits ?m" "k * card ?I \<le> 2*length (E xs)"
   using crossing_lower_bound[where I="?I" and E=E and m="?m", OF fin k HOL.refl _ _ fi] ok inj by blast
 have lower: "k*k*k \<le> 2*cost (grid xs ?g xs)"
 proof -
  have le: "k*k \<le> card ?I" using room by (simp add: sizeN_def)
  show ?thesis using mult_left_mono[OF le, of k] x(2) E[OF x(1)] by (simp add: ac_simps; linarith)
 qed
 show ?thesis
   apply (rule exI[of _ "grid xs ?g xs"])
   using grid_test[of xs xs ?g] len[OF x(1,1)] lower grid_in_family[of xs ?g xs] by auto
qed

end
