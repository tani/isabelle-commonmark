theory Derivation_Checker
  imports Observation
begin

section \<open>Checking a supplied document and HTML against an observed derivation\<close>

text \<open>The checker accepts a document and an output for a source exactly
  when they are those of an observed run of the grammar: there are stages,
  each with the store before it and after it and what it wrote, that form a
  derivation of the logged start phrase, such that the output is the
  HTML of the derivation and the document is the one read from the
  observations. The checker does not parse the source, does not render the
  document and does not consult the converter; it takes the trace of the
  grammar once and compares.\<close>

definition valid_observation :: "source \<Rightarrow> document \<Rightarrow> html \<Rightarrow> bool" where
  "valid_observation xs doc ys \<longleftrightarrow> (\<exists>vs. valid_run xs ys vs \<and> doc = tree_of_trace (ys, vs))"

definition check_trace :: "(html \<times> cm_visit list) option \<Rightarrow> document \<Rightarrow> html \<Rightarrow> bool" where
  "check_trace tr doc ys = (case tr of None \<Rightarrow> False | Some r \<Rightarrow> ys = fst r \<and> doc = tree_of_trace r)"

definition check_derivation :: "source \<Rightarrow> document \<Rightarrow> html \<Rightarrow> bool" where
  "check_derivation xs doc ys = check_trace (run_observed xs) doc ys"

theorem check_derivation_iff:
  "check_derivation xs doc ys \<longleftrightarrow> valid_observation xs doc ys"
proof
  assume "check_derivation xs doc ys"
  then obtain r where run: "run_observed xs = Some r" and out: "ys = fst r" and tree: "doc = tree_of_trace r"
    unfolding check_derivation_def check_trace_def by (auto split: option.splits)
  obtain y vs where r: "r = (y, vs)" by (cases r)
  from run r have "valid_run xs y vs" by (simp add: run_observed_iff)
  with out tree r show "valid_observation xs doc ys" unfolding valid_observation_def by auto
next
  assume "valid_observation xs doc ys"
  then obtain vs where v: "valid_run xs ys vs" and tree: "doc = tree_of_trace (ys, vs)"
    unfolding valid_observation_def by blast
  from v have "run_observed xs = Some (ys, vs)" by (simp add: run_observed_iff)
  with tree show "check_derivation xs doc ys" unfolding check_derivation_def check_trace_def by simp
qed

corollary checked_output: "check_derivation xs doc ys \<Longrightarrow> commonmark xs ys"
  unfolding check_derivation_iff valid_observation_def using run_observed_iff run_observed_sound
  by blast

corollary checked_convert: "check_derivation xs doc ys \<Longrightarrow> convert xs = ys"
  using checked_output commonmark_convert by blast

text \<open>The accepted pair is unique, so a document or an output that differs
  from the observed ones in any respect is rejected.\<close>

corollary check_derivation_unique:
  assumes "check_derivation xs doc ys" and "check_derivation xs doc' ys'"
  shows "doc = doc'" and "ys = ys'"
proof -
  from assms obtain vs vs' where v: "valid_run xs ys vs" "valid_run xs ys' vs'"
    and d: "doc = tree_of_trace (ys, vs)" "doc' = tree_of_trace (ys', vs')"
    unfolding check_derivation_iff valid_observation_def by blast
  from valid_run_unique[OF v] show "ys = ys'" "doc = doc'" using d by simp_all
qed

theorem check_complete:
  "\<exists>doc. parse_tree xs = Some doc \<and> check_derivation xs doc (convert xs)"
proof -
  from run_observed_convert obtain vs where run: "run_observed xs = Some (convert xs, vs)" by blast
  then show ?thesis
    by (auto simp: parse_tree_def check_derivation_def check_trace_def)
qed

corollary check_complete_tree:
  assumes "parse_tree xs = Some doc"
  shows "check_derivation xs doc (convert xs)"
proof -
  from check_complete obtain d where "parse_tree xs = Some d" "check_derivation xs d (convert xs)" by blast
  with assms show ?thesis by simp
qed

corollary check_derivation_tree:
  assumes "check_derivation xs doc ys"
  shows "parse_tree xs = Some doc" and "convert xs = ys"
proof -
  from check_complete obtain d where d: "parse_tree xs = Some d" "check_derivation xs d (convert xs)" by blast
  from check_derivation_unique[OF assms d(2)] have "doc = d" "ys = convert xs" by simp_all
  with d(1) show "parse_tree xs = Some doc" "convert xs = ys" by simp_all
qed

text \<open>The serialization of a document into the events of the formal
  output walk is an independent reading of the document. Agreement with
  the HTML of the observed run is checked in addition, not assumed.\<close>

definition check_serialization :: "document \<Rightarrow> html \<Rightarrow> bool" where
  "check_serialization doc ys \<longleftrightarrow> walk True (block_stream (inline_stream False) False doc) = ys"

definition check_document :: "(html \<times> cm_visit list) option \<Rightarrow> document \<Rightarrow> html \<Rightarrow> bool" where
  "check_document tr doc ys = (check_trace tr doc ys \<and> check_serialization doc ys)"

lemma check_document_sound:
  "check_document (run_observed xs) doc ys \<Longrightarrow> commonmark xs ys \<and> check_serialization doc ys"
  unfolding check_document_def check_derivation_def[symmetric]
  using checked_output by blast

end
