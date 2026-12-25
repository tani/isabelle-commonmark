theory Loop_Invariants
  imports Phrase_Contracts
begin

section \<open>Resource caps of derivations\<close>

text \<open>A derivation whose peak is at most @{term n} cannot make a stack higher than
  @{term n}, if no stack was higher at the start (@{thm derive_fits}). This is what
  makes the cap of a growing loop rank automatic once the contract of a body fixes
  the bound.\<close>

lemma fits_mono: "fits m s \<Longrightarrow> m \<le> n \<Longrightarrow> fits n s"
  unfolding fits_def by (meson order_trans)

lemma fits_input_attributes:
  "fits n (input_attributes G xs) \<longleftrightarrow> length xs \<le> n"
proof
  assume "fits n (input_attributes G xs)"
  then have "length (input_attributes G xs (raw_lane G)) \<le> n" unfolding fits_def by blast
  then show "length xs \<le> n" by (simp add: input_attributes_def)
next
  assume "length xs \<le> n"
  then show "fits n (input_attributes G xs)" by (simp add: fits_def input_attributes_def)
qed

section \<open>Rank checks of loops\<close>

text \<open>Every repetition carries a rank in the sense of @{const decreases}. A
  consuming rank decreases a natural number. An accumulating rank increases the
  height of a stack, and is therefore only a termination argument below a cap on the
  height of all stacks; @{const rank_value} measures the distance to the cap.

  The obligation of one iteration is @{term "ranked n R g s t"}. If the guard fails
  on the new store the loop stops and nothing is owed. Only if the loop continues,
  the rank must have decreased and the new store must respect the cap
  @{term n}.\<close>

definition ranked :: "nat \<Rightarrow> 'i loop_rank \<Rightarrow> (('i,'a) tops \<Rightarrow> bool) \<Rightarrow>
    ('i,'a) store \<Rightarrow> ('i,'a) store \<Rightarrow> bool" where
  "ranked n R g s t \<longleftrightarrow> (g (peek t) \<longrightarrow> decreases R s t \<and> fits n t)"

lemma rankedI:
  "(g (peek t) \<Longrightarrow> decreases R s t) \<Longrightarrow> (g (peek t) \<Longrightarrow> fits n t) \<Longrightarrow> ranked n R g s t"
  unfolding ranked_def by blast

lemma ranked_stop: "\<not> g (peek t) \<Longrightarrow> ranked n R g s t"
  unfolding ranked_def by blast

lemma ranked_continue:
  "ranked n R g s t \<Longrightarrow> g (peek t) \<Longrightarrow> decreases R s t \<and> fits n t"
  unfolding ranked_def by blast

lemma ranked_of_fits:
  assumes "fits n t" "g (peek t) \<Longrightarrow> decreases R s t"
  shows "ranked n R g s t"
  using assms unfolding ranked_def by blast

lemma ranked_decrease:
  "ranked n R g s t \<Longrightarrow> g (peek t) \<Longrightarrow> rank_value n R t < rank_value n R s"
  using ranked_continue rank_value_drop by blast

lemma ranked_mono: "ranked n R g s t \<Longrightarrow> n \<le> m \<Longrightarrow> ranked m R g s t"
  unfolding ranked_def using fits_mono by blast

text \<open>If the store entering a body fits below the cap and the body stays within
  the cap, the cap check of the next store is free; only the rank decrease on a
  continuing step remains.\<close>

lemma ranked_of_derive:
  assumes "derive p s y t b" "fits n s" "b \<le> n" "g (peek t) \<Longrightarrow> decreases R s t"
  shows "ranked n R g s t"
  using derive_fits[OF assms(1-3)] assms(4) by (rule ranked_of_fits)

section \<open>Existence of an iteration from a loop invariant\<close>

text \<open>The invariant @{term H} relates the output produced so far and the current
  store. Every body step from an invariant store with a true guard must give
  a derivation of the body that re-establishes the invariant, stays below the cap
  @{term n} and satisfies the rank check against the guard of its result. Then the
  repetition has a derivation to a store at which the guard is false and the
  invariant holds. The proof is by strong induction on the rank value, which is
  only ever compared on continuing steps.\<close>

lemma iterate_invariant:
  fixes A :: "('i,'a,'out) translation"
  assumes body: "\<And>u s. H u s \<Longrightarrow> g (peek s) \<Longrightarrow>
      \<exists>v t k. A s v t k \<and> H (u @ v) t \<and> k \<le> n \<and> ranked n R g s t"
  shows "H u s \<Longrightarrow> \<exists>v t l. iterate_rule R g A s v t l \<and> l \<le> n \<and> H (u @ v) t \<and> \<not> g (peek t)"
proof (induction "rank_value n R s" arbitrary: s u rule: less_induct)
  case less
  show ?case
  proof (cases "g (peek s)")
    case False
    then have "iterate_rule R g A s [] s 0" by (rule iterate_rule.exit)
    with less.prems False show ?thesis by (intro exI[of _ "[]"] exI[of _ s] exI[of _ 0]) simp
  next
    case True
    obtain v t k where st: "A s v t k" and Ht: "H (u @ v) t" and kn: "k \<le> n"
      and rk: "ranked n R g s t"
      using body[OF less.prems True] by blast
    show ?thesis
    proof (cases "g (peek t)")
      case False
      have "iterate_rule R g A t [] t 0" using False by (rule iterate_rule.exit)
      from iterate_rule.step[OF True st this] False
      have "iterate_rule R g A s (v @ []) t (max k 0)" by simp
      with Ht kn False show ?thesis by (intro exI[of _ v] exI[of _ t] exI[of _ "max k 0"]) simp
    next
      case cont: True
      have lt: "rank_value n R t < rank_value n R s" using ranked_decrease[OF rk cont] .
      obtain v' t' l where it: "iterate_rule R g A t v' t' l" and ln: "l \<le> n"
        and Ht': "H ((u @ v) @ v') t'" and stop: "\<not> g (peek t')"
        using less.hyps[OF lt Ht] by blast
      have dec: "g (peek t) \<Longrightarrow> decreases R s t" using ranked_continue[OF rk] by blast
      have "iterate_rule R g A s (v @ v') t' (max k l)" by (rule iterate_rule.step[OF True st it dec])
      with Ht' ln kn stop show ?thesis
        by (intro exI[of _ "v @ v'"] exI[of _ t'] exI[of _ "max k l"]) simp
    qed
  qed
qed

end
