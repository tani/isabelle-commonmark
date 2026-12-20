theory Tree_Red_Body
imports Tree_Red
begin

section \<open>Constructing inline nodes during delimiter reduction\<close>

text \<open>The postfix representation adds the head of a list after the code
of its tail. Building an emphasis node uses the very same list followed
by its closing token.\<close>

lemma builds_prependL:
 assumes node: "builds P A (\<lambda>s. tokensL t (enc_span (v s)))"
     and tail: "builds P A (\<lambda>s. bodyL t (vs s))"
 shows "builds P A (\<lambda>s. bodyL t (v s # vs s))"
 unfolding enc_nodes_def list.map node_sequence.simps
 by (rule builds_append[OF tail[unfolded enc_nodes_def] builds_append[OF node builds_const]])

lemma builds_emphL:
 assumes body: "builds P A (\<lambda>s. bodyL t (vs s))"
 shows "builds P A (\<lambda>s. pieceL t (Node (Emphasis b (vs s))))"
 unfolding pieceL.simps enc_span.simps
 by (rule builds_fork[OF builds_nil builds_append[OF body[unfolded enc_nodes_def] builds_const]])

text \<open>For an unmatched run the finite delimiter determines the mark.
Each unary width cell becomes one copy of that mark, with no bound on
the residual width.\<close>

lemma text_runL:
 "text_cells (replicate n c) =
     [BeginText] @ map (\<lambda>_. GlyphToken c) (replicate n ())"
 by (induction n) (simp_all add: replicate_append_same)

lemma builds_plainL:
 assumes width: "builds P A (\<lambda>s. widthTree (k s))"
 shows "builds P A (\<lambda>s. tokensL t (enc_span (Plain (replicate (k s) c))))"
 unfolding enc_span.simps text_runL
 apply (rule builds_append[OF builds_append[OF builds_const _] builds_const])
 apply (rule builds_map[where Q="\<lambda>_. True", OF width])
 by (rule builds_const, simp)

lemma builds_literalL:
 "builds (\<lambda>p. small_p p) (pieceL t) (\<lambda>p. tokensL t (enc_span (literalPiece p)))"
proof -
 let ?G = "\<lambda>p. case p of Node v \<Rightarrow> NilL | Run d k \<Rightarrow> doneL (delimL d)"
 let ?B = "\<lambda>p. case p of Node v \<Rightarrow> tokensL t (enc_span v) | Run d k \<Rightarrow> widthTree k"
 let ?P = "\<lambda>p. small_p p \<and> ?G p \<noteq> NilL"
 let ?Q = "\<lambda>p. small_p p \<and> ?G p = NilL"
 let ?out = "\<lambda>p. tokensL t (enc_span (literalPiece p))"
 have parts: "builds P (pieceL t) (\<lambda>p. PairL (?G p) (?B p))" for P
   by (rule builds_change[OF builds_id], rename_tac p, case_tac p) simp_all
 show ?thesis
 proof (rule builds_test[OF builds_left[OF parts]])
   let ?run = "\<lambda>p. case p of Node v \<Rightarrow> (Delim 42 0 False False,0) | Run d k \<Rightarrow> (d,k)"
   let ?d = "\<lambda>p. fst (?run p)"
   let ?k = "\<lambda>p. snd (?run p)"
   have mark: "builds ?P (pieceL t) (\<lambda>p. delimL (?d p))"
     apply (rule builds_right[where B="\<lambda>_. NilL"])
     by (rule builds_change[OF builds_left[OF parts]], rename_tac p, case_tac p) simp_all
   have width: "builds ?P (pieceL t) (\<lambda>p. widthTree (?k p))"
     by (rule builds_change[OF builds_right[OF parts]], rename_tac p, case_tac p) simp_all
   show "builds ?P (pieceL t) ?out"
   proof (rule builds_cases[OF mark delimSet_finite inj_symbolL[OF delimSet_finite]])
     fix p assume "?P p"
     then show "?d p \<in> delimSetL" by (cases p) simp_all
   next
     fix i assume "i \<in> delimSetL"
     show "builds (\<lambda>p. ?P p \<and> ?d p = i) (pieceL t) ?out"
       apply (rule builds_change[OF builds_weaken[OF builds_plainL[OF width, where c="mark i"]]])
       subgoal by simp
       by (rename_tac p, case_tac p) auto
   qed
 next
   show "builds ?Q (pieceL t) ?out"
     by (rule builds_change[OF builds_right[OF parts]], rename_tac p, case_tac p) simp_all
 qed
qed

end
