theory Transduction
  imports LBT_Execution
begin

section \<open>Endmarked linear bounded transducers\<close>

text \<open>The input and output alphabets are independent. The tape starts
  with a left marker, the pointwise encoding of the input, blank cells and
  a right marker. In particular neither the control nor the padding can
  encode a preprocessing pass. Only terminal configurations whose state
  is designated accepting contribute to the relation.\<close>

datatype ('q,'a,'i,'o) lbt = LBT
  (statesL: "'q set") (startL: 'q) (finalL: "'q set")
  (tableL: "('q,'a,'o) transition") (widthL: nat)
  (leftL: 'a) (rightL: 'a) (blankL: 'a) (encodeL: "'i \<Rightarrow> 'a")

definition validL :: "('q,'a,'i,'o) lbt \<Rightarrow> bool" where
  "validL M \<longleftrightarrow> 2 \<le> widthL M \<and> inj (encodeL M) \<and>
     startL M \<in> statesL M \<and> finite_control (statesL M) UNIV UNIV (tableL M)"

definition raw where
  "raw z q encode pad s = Conf q [] (z # map encode s @ pad (length s)) []"

definition paddingL where
  "paddingL M n = replicate (widthL M * (n + 1) - 2 - n) (blankL M) @ [rightL M]"

definition initialL :: "('q,'a,'i,'o) lbt \<Rightarrow> 'i list \<Rightarrow> ('q,'a,'o) configuration" where
  "initialL M = raw (leftL M) (startL M) (encodeL M) (paddingL M)"

definition acceptingL where
  "acceptingL M t \<longleftrightarrow> control t \<in> finalL M \<and> stepL (tableL M) t = None"

definition computesL where
  "computesL M x y \<longleftrightarrow> (\<exists>t. reachL (tableL M) (initialL M x) t \<and>
     acceptingL M t \<and> result t = y)"

theorem computesL_unique:
  "computesL M x y \<Longrightarrow> computesL M x z \<Longrightarrow> y = z"
  unfolding computesL_def acceptingL_def by (metis reachL_terminal_unique)

lemma initialL_alphabet:
  "validL M \<Longrightarrow> alphabet_ok (statesL M) UNIV UNIV (initialL M x)"
  by (simp add: validL_def initialL_def raw_def)

lemma finite_inputL:
  fixes M :: "('q,'a,'i,'o) lbt"
  assumes "validL M"
  shows "finite (UNIV :: 'i set)"
proof -
  have "finite (UNIV :: 'a set)" and "inj (encodeL M)"
    using assms unfolding validL_def finite_control_def by auto
  then show ?thesis by (meson finite_imageD finite_subset subset_UNIV)
qed

end
