theory Emphasis_Program
imports Document_Program Tree_Programs Stack_Machine
begin

text \<open>Turn delimiter reduction into a tree program. A finite residue records the original
  width modulo three while unary data retain the outstanding run length.\<close>

section \<open>A tree representation for emphasis reduction\<close>

text \<open>Encode a sequence of span cells using the alphabet fixed by the tables.\<close>
abbreviation tokensL where "tokensL t \<equiv> listL (symbolL (span_alphabet (ref_chars t)))"

text \<open>Represent a count by a list of unit leaves so each unmatched marker costs a fixed
  number of bits.\<close>
abbreviation widthTree where "widthTree k \<equiv> listL (\<lambda>_. NilL) (replicate k ())"

text \<open>Collect the finitely many compact delimiter descriptions.\<close>
abbreviation delimSetL where "delimSetL \<equiv> {d. small_d d}"

text \<open>Encode the marker, flanking flags and residue for the reduction program.\<close>
abbreviation delimL where "delimL \<equiv> symbolL delimSetL"

text \<open>Limit delimiter metadata to finitely many combinations of marker, flags and
  residue. Used in delimL_bound.\<close>
lemma delimSet_finite: "finite delimSetL"
proof -
 let ?A = "(\<lambda>(m,k,a,b). Delim m k a b) ` ({42,95} \<times> {..<3} \<times> UNIV \<times> UNIV)"
 have sub: "delimSetL \<subseteq> ?A"
   by (rule subsetI, rename_tac d, case_tac d, auto simp: small_d_def image_iff)
 show ?thesis by (rule finite_subset[OF sub]) simp
qed

text \<open>Represent a zero-width run by an empty tree. The simplifier applies this rule
  automatically.\<close>
lemma width_zero [simp]: "widthTree 0 = NilL" by simp

text \<open>Expose a single unary cell for the successor of a width. The simplifier applies
  this rule automatically.\<close>
lemma width_suc [simp]: "widthTree (Suc n) = doneL (widthTree n)" by simp

text \<open>Distinguish a completed node from a compact pending run in tree form.\<close>
fun pieceL where
 "pieceL t (Node v) = PairL NilL (tokensL t (enc_span v))"
| "pieceL t (Run d k) = PairL (doneL (delimL d)) (widthTree k)"

text \<open>Encode a pending stack as a list of piece codes.\<close>
abbreviation stackL where "stackL t \<equiv> listL (pieceL t)"

text \<open>Encode the collected inline body needed during matching.\<close>
abbreviation bodyL where "bodyL t vs \<equiv> tokensL t (enc_nodes vs)"

text \<open>Represent each stage of the explicit reduction by a tagged tree.\<close>
fun redDataL where
 "redDataL t (RScan ps todo) =
   PairL NilL (PairL (stackL t ps) (stackL t todo))"
| "redDataL t (RClose n b k ps todo) =
   PairL (widthTree 1) (PairL (widthTree n) (PairL (delimL b) (PairL (widthTree k)
     (PairL (stackL t ps) (stackL t todo)))))"
| "redDataL t (RFind n b k ps todo rs acc) =
   PairL (widthTree 2) (PairL (widthTree n) (PairL (delimL b) (PairL (widthTree k)
     (PairL (stackL t ps) (PairL (stackL t todo) (PairL (stackL t rs) (bodyL t acc)))))))"
| "redDataL t (RFinish ps acc) =
   PairL (widthTree 3) (PairL (stackL t ps) (bodyL t acc))"

text \<open>Read the accumulated body when the reduction program reaches its terminal state.\<close>
fun redEndL where
 "redEndL (RFinish ps acc) = acc"
| "redEndL _ = []"

text \<open>Turn a reduction transition into a tagged iteration result.\<close>
definition redActionL where
 "redActionL t s = (case red_next s of None \<Rightarrow> doneL (bodyL t (redEndL s))
                     | Some u \<Rightarrow> moreL (redDataL t u))"

text \<open>Reuse an implementation after rewriting its output on the relevant domain. Used in
  builds_literalL.\<close>
lemma builds_change:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> B" "\<And>x. P x \<Longrightarrow> B x = C x"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> C" by (rule builds_cong[OF assms(1), where f=id]) (simp_all add: assms(2))

section \<open>The encoded input pays for the initial reduction stack\<close>

text \<open>Relate the charge for a node sequence to the space occupied by its encoding. Used
  in span_mass_lowerL.\<close>
lemma node_sequence_lowerL:
 assumes ih: "\<And>x. x \<in> set xs \<Longrightarrow> span_mass x \<le> length (enc_span x)"
 shows "nodes_mass xs \<le> length (node_sequence (map enc_span xs))"
 using ih
proof (induction xs)
 case Nil then show ?case by simp
next
 case (Cons x xs)
 have h: "span_mass x \<le> length (enc_span x)" by (rule Cons.prems) simp
 have r: "nodes_mass xs \<le> length (node_sequence (map enc_span xs))"
   by (rule Cons.IH, rule Cons.prems) simp
 show ?case using h r by (simp; arith)
qed

text \<open>Relate a span charge to the length of its serialized representation. Used in
  enc_stack_lowerL.\<close>
lemma span_mass_lowerL: "span_mass x \<le> length (enc_span x)"
proof (induction x)
 case (Emphasis b xs)
 show ?case using node_sequence_lowerL[where xs=xs, OF Emphasis.IH] by simp
next
 case (Link b d xs)
 have a: "Suc (address_mass d) \<le> length (address_cells b d)" by (cases d) (auto split: prod.splits)
 show ?case using node_sequence_lowerL[where xs=xs, OF Link.IH] a by (simp; arith)
qed simp_all

text \<open>Recover the contribution of pending pieces from the serialized stack length. Used
  in stack_mass_lowerL.\<close>
lemma enc_stack_lowerL: "stack_mass ps \<le> length (enc_stack ps)"
proof (induction ps)
 case Nil then show ?case by simp
next
 case (Cons p ps)
 show ?case
 proof (cases p)
  case (Node v)
  with Cons.IH span_mass_lowerL[of v] show ?thesis by (simp; arith)
 next
  case (Run d k)
  with Cons.IH show ?thesis by (simp; arith)
 qed
qed

text \<open>Compare stack mass with its encoded word for use as the initial reduction budget.
  Used in builds_reduceL.\<close>
theorem stack_mass_lowerL: "Suc (stack_mass ps) \<le> \<parallel>tokensL t (enc_stack ps)\<parallel>"
 by (rule order_trans[OF _ listL_length_bound]) (simp add: enc_stack_lowerL)

section \<open>Uniform upper bounds on reduction configurations\<close>

text \<open>The factor for each token includes its list constructor. The
  delimiter field has a finite range even for runs outside the
  well-formed domain of the reduction machine.\<close>

text \<open>Choose a uniform allowance for one encoded span token.\<close>
definition tokenCostL where
 "tokenCostL t = Suc (Suc (symbol_widthL (span_alphabet (ref_chars t))))"

text \<open>Bound the storage used for compact delimiter metadata.\<close>
definition delimCostL where
 "delimCostL = Suc (symbol_widthL delimSetL)"

text \<open>Choose a common encoding allowance for both kinds of piece.\<close>
definition pieceCostL where
 "pieceCostL t = 8 + tokenCostL t * 6 + delimCostL"

text \<open>Bound the tree encoding of the token stream by the number of tokens. Used in
  pieceL_bound.\<close>
lemma tokensL_bound: "\<parallel>tokensL t xs\<parallel> \<le> Suc (tokenCostL t * length xs)"
 unfolding tokenCostL_def
 by (rule listL_upper, rule symbol_widthL_total[OF finite_span_alphabet[OF finite_ref_chars]])

text \<open>Use finiteness to bound every compact delimiter code. Used in pieceL_bound.\<close>
lemma delimL_bound: "\<parallel>delimL d\<parallel> \<le> delimCostL"
 unfolding delimCostL_def by (rule symbol_widthL_total[OF delimSet_finite])

text \<open>Compute the tree cost of a unary run width. Used in pieceL_bound.\<close>
lemma widthTree_cost: "\<parallel>widthTree k\<parallel> = Suc (2*k)" by (induction k) simp_all

text \<open>Pay for the tree representing one pending piece. Used in stackL_bound.\<close>
lemma pieceL_bound: "Suc (\<parallel>pieceL t p\<parallel>) \<le> pieceCostL t * piece_mass p"
proof (cases p)
 case (Node v)
 have h: "tokenCostL t * length (enc_span v) \<le> tokenCostL t * (6 * span_mass v)"
   by (rule mult_le_mono2) (use length_enc_span[of v] in arith)
 have m: "0 < span_mass v" by (cases v) simp_all
 show ?thesis
   using h m tokensL_bound[of t "enc_span v"]
   by (simp add: Node pieceCostL_def distrib_right mult.assoc; arith)
next
 case (Run d k)
 show ?thesis using delimL_bound[of d]
   by (simp add: Run pieceCostL_def widthTree_cost distrib_right; arith)
qed

text \<open>Sum the charges of piece representations over a stack. Used in redData_bound.\<close>
lemma stackL_bound: "\<parallel>stackL t ps\<parallel> \<le> Suc (pieceCostL t * stack_mass ps)"
proof (induction ps)
 case Nil then show ?case by simp
next
 case (Cons p ps)
 show ?case using Cons.IH pieceL_bound[of t p] by (simp add: distrib_left; arith)
qed

text \<open>Bound the encoding of an accumulated inline body. Used in redData_bound.\<close>
lemma bodyL_bound:
 "\<parallel>bodyL t vs\<parallel> \<le> Suc (tokenCostL t + tokenCostL t * 6 * nodes_mass vs)"
proof -
 have h: "tokenCostL t * length (enc_nodes vs) \<le> tokenCostL t * (6 * nodes_mass vs + 1)"
   by (rule mult_le_mono2[OF length_enc_nodes])
 show ?thesis using tokensL_bound[of t "enc_nodes vs"] h
   by (simp add: mult.assoc distrib_left; arith)
qed

text \<open>Cover every reduction phase by a common representation bound. Used in
  builds_reduceL.\<close>
theorem redData_bound:
 "\<exists>C. \<forall>r. \<parallel>redDataL t r\<parallel> \<le> C * Suc (reduction_mass r)"
proof -
 let ?C = "pieceCostL t + 24 + tokenCostL t + delimCostL"
 have body: "\<parallel>bodyL t vs\<parallel> \<le> Suc (tokenCostL t + pieceCostL t * nodes_mass vs)" for vs
   by (rule order_trans[OF bodyL_bound]) (simp add: pieceCostL_def distrib_right)
 show ?thesis
 proof (intro exI[of _ ?C] allI)
  fix r
  show "\<parallel>redDataL t r\<parallel> \<le> ?C * Suc (reduction_mass r)"
  proof (cases r)
   case (RScan ps todo)
   show ?thesis using stackL_bound[of t ps] stackL_bound[of t todo]
     by (simp add: RScan distrib_left distrib_right; arith)
  next
   case (RClose n b k ps todo)
   show ?thesis using stackL_bound[of t ps] stackL_bound[of t todo] delimL_bound[of b]
     by (simp add: RClose widthTree_cost distrib_left distrib_right; arith)
  next
   case (RFind n b k ps todo rs acc)
   show ?thesis using stackL_bound[of t ps] stackL_bound[of t todo] delimL_bound[of b]
       stackL_bound[of t rs] body[of acc]
     by (simp add: RFind widthTree_cost distrib_left distrib_right; arith)
  next
   case (RFinish ps acc)
   show ?thesis using stackL_bound[of t ps] body[of acc]
     by (simp add: RFinish widthTree_cost distrib_left distrib_right; arith)
  qed
 qed
qed

section \<open>Constructing inline nodes during delimiter reduction\<close>

text \<open>The postfix representation adds the head of a list after the code
of its tail. Building an emphasis node uses the very same list followed
by its closing token.\<close>

text \<open>Prepend a fixed encoded component while retaining the computed tail. Used in
  builds_doneL.\<close>
lemma builds_prependL:
 assumes node: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. tokensL t (enc_span (v s)))"
     and tail: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. bodyL t (vs s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. bodyL t (v s # vs s))"
 unfolding enc_nodes_def list.map node_sequence.simps
 by (rule builds_append[OF tail[unfolded enc_nodes_def] builds_append[OF node builds_const]])

text \<open>For an unmatched run the finite delimiter determines the mark.
Each unary width cell becomes one copy of that mark, with no bound on
the residual width.\<close>

text \<open>Expand a literal marker run into the corresponding repeated glyph cells. Used in
  builds_plainL.\<close>
lemma text_runL:
 "text_cells (replicate n c) =
     [BeginText] @ map (\<lambda>_. GlyphToken c) (replicate n ())"
 by (induction n) (simp_all add: replicate_append_same)

text \<open>Construct literal marker text from a unary width. Used in builds_literalL.\<close>
lemma builds_plainL:
 assumes width: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (k s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. tokensL t (enc_span (Plain (replicate (k s) c))))"
 unfolding enc_span.simps text_runL
 apply (rule builds_append[OF builds_append[OF builds_const _] builds_const])
 apply (rule builds_map[where Q="\<lambda>_. True", OF width])
 by (rule builds_const, simp)

text \<open>Implement conversion of an unmatched piece to literal span output. Used in
  builds_doneL.\<close>
lemma builds_literalL:
 "(\<lambda>p. small_p p) \<turnstile>\<^sub>L (pieceL t) \<longmapsto> (\<lambda>p. tokensL t (enc_span (literalPiece p)))"
proof -
 let ?G = "\<lambda>p. case p of Node v \<Rightarrow> NilL | Run d k \<Rightarrow> doneL (delimL d)"
 let ?B = "\<lambda>p. case p of Node v \<Rightarrow> tokensL t (enc_span v) | Run d k \<Rightarrow> widthTree k"
 let ?P = "\<lambda>p. small_p p \<and> ?G p \<noteq> NilL"
 let ?Q = "\<lambda>p. small_p p \<and> ?G p = NilL"
 let ?out = "\<lambda>p. tokensL t (enc_span (literalPiece p))"
 have parts: "P \<turnstile>\<^sub>L (pieceL t) \<longmapsto> (\<lambda>p. PairL (?G p) (?B p))" for P
   by (rule builds_change[OF builds_id], rename_tac p, case_tac p) simp_all
 show ?thesis
 proof (rule builds_test[OF builds_left[OF parts]])
   let ?run = "\<lambda>p. case p of Node v \<Rightarrow> (Delim 42 0 False False,0) | Run d k \<Rightarrow> (d,k)"
   let ?d = "\<lambda>p. fst (?run p)"
   let ?k = "\<lambda>p. snd (?run p)"
   have mark: "?P \<turnstile>\<^sub>L (pieceL t) \<longmapsto> (\<lambda>p. delimL (?d p))"
     apply (rule builds_right[where B="\<lambda>_. NilL"])
     by (rule builds_change[OF builds_left[OF parts]], rename_tac p, case_tac p) simp_all
   have width: "?P \<turnstile>\<^sub>L (pieceL t) \<longmapsto> (\<lambda>p. widthTree (?k p))"
     by (rule builds_change[OF builds_right[OF parts]], rename_tac p, case_tac p) simp_all
   show "?P \<turnstile>\<^sub>L (pieceL t) \<longmapsto> ?out"
   proof (rule builds_cases[OF mark delimSet_finite inj_symbolL[OF delimSet_finite]])
     fix p assume "?P p"
     then show "?d p \<in> delimSetL" by (cases p) simp_all
   next
     fix i assume "i \<in> delimSetL"
     show "(\<lambda>p. ?P p \<and> ?d p = i) \<turnstile>\<^sub>L (pieceL t) \<longmapsto> ?out"
       apply (rule builds_change[OF builds_weaken[OF builds_plainL[OF width, where c="mark i"]]])
       subgoal by simp
       by (rename_tac p, case_tac p) auto
   qed
 next
   show "?Q \<turnstile>\<^sub>L (pieceL t) \<longmapsto> ?out"
     by (rule builds_change[OF builds_right[OF parts]], rename_tac p, case_tac p) simp_all
 qed
qed

section \<open>Grouping a stream of piece tags and payloads\<close>

text \<open>A tag starts a fresh piece with an empty payload. Each following
cell is prepended to that payload. Reversal of the postfix word provides
the tags first, and the payloads and pieces both in the required order.\<close>

text \<open>Group a tag with its data while converting a flat span stream into pieces.\<close>
type_synonym chunkL = "datumL \<times> datumL list"

text \<open>Form a tree list whose components already have tree codes.\<close>
abbreviation rawList where "rawList \<equiv> listL (\<lambda>x. x)"

text \<open>Place the chunk header before its reversed data for grouped processing.\<close>
definition chunkWordL where
 "chunkWordL z = moreL (fst z) # map (\<lambda>b. doneL b) (rev (snd z))"

text \<open>Package a group as the data expected by the reduction program.\<close>
definition chunkDataL where
 "chunkDataL z = PairL (fst z) (rawList (snd z))"

text \<open>Extend or finish the current group according to the next token.\<close>
definition groupStepL where
 "groupStepL =
  (let head = ThenL LeftL LeftL; value = ThenL head RightL; top = ThenL RightL LeftL
   in TestL LeftL
     (ForkL (ForkL UnitL UnitL)
       (ForkL (ThenL LeftL RightL)
         (TestL (ThenL head LeftL)
           (ForkL (ForkL value UnitL) RightL)
           (ForkL (ForkL (ThenL top LeftL) (ForkL value (ThenL top RightL)))
             (ThenL RightL RightL)))))
     (ForkL UnitL RightL))"

text \<open>Project the left component of a computed pair within the same budget. Used in
  group_startL.\<close>
lemma read_leftL:
 "k \<turnstile>\<^sub>E p : x \<Down> (PairL y z) \<Longrightarrow> k \<turnstile>\<^sub>E (ThenL p LeftL) : x \<Down> y"
 by (rule evalL.seq[OF _ evalL.left]) (auto dest: evalL_cost)

text \<open>Project the right component of a computed pair within the same budget. Used in
  group_startL.\<close>
lemma read_rightL:
 "k \<turnstile>\<^sub>E p : x \<Down> (PairL y z) \<Longrightarrow> k \<turnstile>\<^sub>E (ThenL p RightL) : x \<Down> z"
 by (rule evalL.seq[OF _ evalL.right]) (auto dest: evalL_cost)

text \<open>Initialize the grouping invariant at a chunk header. Used in eval_groupL.\<close>
lemma group_startL:
 assumes cap: "\<parallel>PairL (PairL (moreL a) w) z\<parallel> + 2 \<le> k"
 shows "k \<turnstile>\<^sub>E groupStepL : (PairL (PairL (moreL a) w) z) \<Down>
          (moreL (PairL w (PairL (PairL a NilL) z)))"
proof -
 have fit: "\<parallel>PairL (PairL (moreL a) w) z\<parallel> \<le> k" using cap by arith
 note l = evalL.left[OF fit]
 note r = evalL.right[OF fit]
 note u = evalL.unit[OF fit]
 note h = read_leftL[OF l]
 show ?thesis unfolding groupStepL_def Let_def
   apply (rule evalL.yes[OF l])
   apply (rule evalL.fork[OF evalL.fork[OF u u]
       evalL.fork[OF read_rightL[OF l]
         evalL.yes[OF read_leftL[OF h] evalL.fork[OF
          evalL.fork[OF read_rightL[OF h] u] r]]]])
   by ((use cap in \<open>simp; arith\<close>)+)
qed

text \<open>Extend the current group by one stored token. Used in group_payloadL.\<close>
lemma group_addL:
 assumes cap: "\<parallel>PairL (PairL (doneL b) w) (PairL (PairL a ys) z)\<parallel> + 2 \<le> k"
 shows "k \<turnstile>\<^sub>E groupStepL : (PairL (PairL (doneL b) w) (PairL (PairL a ys) z)) \<Down>
          (moreL (PairL w (PairL (PairL a (PairL b ys)) z)))"
proof -
 have fit: "\<parallel>PairL (PairL (doneL b) w) (PairL (PairL a ys) z)\<parallel> \<le> k" using cap by arith
 note l = evalL.left[OF fit]
 note r = evalL.right[OF fit]
 note u = evalL.unit[OF fit]
 note h = read_leftL[OF l]
 note t = read_leftL[OF r]
 show ?thesis unfolding groupStepL_def Let_def
   apply (rule evalL.yes[OF l])
   apply (rule evalL.fork[OF evalL.fork[OF u u]
       evalL.fork[OF read_rightL[OF l]
         evalL.no[OF read_leftL[OF h] evalL.fork[OF
          evalL.fork[OF read_leftL[OF t] evalL.fork[OF read_rightL[OF h] read_rightL[OF t]]]
          read_rightL[OF r]]]]])
   by ((use cap in \<open>simp; arith\<close>)+)
qed

text \<open>Collect the groups produced by the token pass.\<close>
abbreviation groupedL where
 "groupedL w a ys z \<equiv> PairL (rawList w) (PairL (PairL a (rawList ys)) z)"

text \<open>Process all remaining payload tokens of a single chunk. Used in eval_groupL.\<close>
lemma group_payloadL:
 assumes cap: "\<parallel>groupedL (map (\<lambda>b. doneL b) bs @ w) a ys z\<parallel> + 2 \<le> k"
     and cont: "\<parallel>groupedL w a (rev bs @ ys) z\<parallel> + 2 \<le> k \<Longrightarrow>
    k \<turnstile>\<^sub>E (LoopL groupStepL) : (groupedL w a (rev bs @ ys) z) \<Down> out"
 shows "k \<turnstile>\<^sub>E (LoopL groupStepL) : (groupedL (map (\<lambda>b. doneL b) bs @ w) a ys z) \<Down> out"
 using cap cont
proof (induction bs arbitrary: ys)
 case Nil
 then show ?case by simp
next
 case (Cons b bs)
 let ?w = "map (\<lambda>b. doneL b) bs @ w"
 have fit: "\<parallel>PairL (PairL (doneL b) (rawList ?w)) (PairL (PairL a (rawList ys)) z)\<parallel> + 2 \<le> k"
   using Cons.prems(1) by (simp add: id_def)
 have rest: "k \<turnstile>\<^sub>E (LoopL groupStepL) : (groupedL ?w a (b#ys) z) \<Down> out"
   apply (rule Cons.IH)
   subgoal using Cons.prems(1) by (simp add: id_def; arith)
   subgoal using Cons.prems(2) by (simp add: id_def)
   done
 show ?case using evalL.again[OF group_addL[OF fit] rest[simplified listL.simps id_apply]] by (simp add: id_def)
qed

text \<open>Recover the grouped representation by executing the loop. Used in builds_groupL.\<close>
lemma eval_groupL:
 assumes cap: "\<parallel>PairL (rawList (concat (map chunkWordL fs))) (rawList zs)\<parallel> + 2 \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL groupStepL) :
    (PairL (rawList (concat (map chunkWordL fs))) (rawList zs)) \<Down>
    (rawList (rev (map chunkDataL fs) @ zs))"
 using cap
proof (induction fs arbitrary: zs)
 case Nil
 have fit: "\<parallel>doneL (rawList zs)\<parallel> \<le> k" using Nil.prems by (simp; arith)
 show ?case unfolding groupStepL_def Let_def
   apply simp
   by (rule evalL.stop[OF evalL.no[OF evalL.left[OF fit]
       evalL.fork[OF evalL.unit[OF fit] evalL.right[OF fit] fit]]])
next
 case (Cons z fs)
 let ?w = "concat (map chunkWordL fs)"
 let ?ws = "map (\<lambda>b. doneL b) (rev (snd z)) @ ?w"
 let ?a = "fst z"
 let ?out = "rawList (rev (map chunkDataL fs) @ chunkDataL z # zs)"
 have fit: "\<parallel>PairL (PairL (moreL ?a) (rawList ?ws)) (rawList zs)\<parallel> + 2 \<le> k"
   using Cons.prems by (simp add: chunkWordL_def[of z])
 have cont: "k \<turnstile>\<^sub>E (LoopL groupStepL) : (groupedL ?ws ?a [] (rawList zs)) \<Down> ?out"
 proof (rule group_payloadL)
  show "\<parallel>groupedL ?ws ?a [] (rawList zs)\<parallel> + 2 \<le> k"
    using fit by (simp; arith)
 next
  show "\<parallel>groupedL ?w ?a (rev (rev (snd z)) @ []) (rawList zs)\<parallel> + 2 \<le> k \<Longrightarrow>
    k \<turnstile>\<^sub>E (LoopL groupStepL) : (groupedL ?w ?a (rev (rev (snd z)) @ []) (rawList zs)) \<Down> ?out"
    using Cons.IH[of "chunkDataL z # zs"] by (simp add: chunkDataL_def[of z])
 qed
 show ?case using evalL.again[OF group_startL[OF fit] cont[simplified listL.simps]]
    by (simp add: chunkWordL_def[of z])
qed

text \<open>Regroup the tagged stream into its constituent chunks with a bounded loop. Used in
  builds_read_stackL.\<close>
theorem builds_groupL:
 "(\<lambda>_. True) \<turnstile>\<^sub>L (\<lambda>fs. rawList (concat (map chunkWordL fs))) \<longmapsto>
                    (\<lambda>fs. rawList (rev (map chunkDataL fs)))"
proof (rule buildsI[where c=5 and p="ThenL (ForkL IdL UnitL) (LoopL groupStepL)"])
 fix fs :: "chunkL list"
 let ?x = "rawList (concat (map chunkWordL fs))"
 have pos: "0 < \<parallel>?x\<parallel>" by (rule bitsL_positive)
 have init: "(5 * \<parallel>?x\<parallel>) \<turnstile>\<^sub>E (ForkL IdL UnitL) : ?x \<Down> (PairL ?x (rawList []))"
   unfolding listL.simps
   by (rule evalL.fork[OF evalL.id evalL.unit]) ((use pos in \<open>simp; arith\<close>)+)
 have fit: "\<parallel>PairL ?x (rawList [])\<parallel> + 2 \<le> 5 * \<parallel>?x\<parallel>" using pos by (simp; arith)
 show "(5 * \<parallel>?x\<parallel>) \<turnstile>\<^sub>E (ThenL (ForkL IdL UnitL) (LoopL groupStepL)) : ?x \<Down>
      (rawList (rev (map chunkDataL fs)))" using evalL.seq[OF init eval_groupL[OF fit]] by simp
qed

section \<open>Reading the scanner's postfix code\<close>

text \<open>Each ordinary cell carries its own symbol. A width cell carries
the unit datum. The finite control stores just the residue of the run
width. Its final marker provides the remaining delimiter attributes.\<close>

text \<open>Represent the three residue classes by the three values of an optional Boolean.\<close>
definition residueCodeL :: "nat \<Rightarrow> bool option" where
 "residueCodeL n = (if n mod 3 = 0 then None else Some (n mod 3 = 1))"

text \<open>Recover the residue used in the delimiter compatibility test.\<close>
fun residueValueL :: "bool option \<Rightarrow> nat" where
 "residueValueL None = 0"
| "residueValueL (Some b) = (if b then 1 else 2)"

text \<open>Decode the stored width residue modulo three. Used in residueCodeL_step.\<close>
lemma residueValueL_code [simp]: "residueValueL (residueCodeL k) = k mod 3"
 by (simp add: residueCodeL_def; presburger)

text \<open>Update the residue when one more marker is scanned. Used in tagStreamL_width.\<close>
lemma residueCodeL_step:
 "residueCodeL (Suc (residueValueL (residueCodeL k))) = residueCodeL (Suc k)"
proof -
 have m: "Suc (k mod 3) mod 3 = Suc k mod 3" by presburger
 show ?thesis by (simp only: residueValueL_code residueCodeL_def[of "Suc _"] m)
qed

text \<open>Mark a span symbol as payload so it is distinguished from a group header.\<close>
abbreviation payloadL where
 "payloadL t c \<equiv> doneL (symbolL (span_alphabet (ref_chars t)) c)"

text \<open>Track run metadata while translating span symbols into tagged fields.\<close>
fun tagStepL where
 "tagStepL t q BeginStack = (None,[])"
| "tagStepL t q BeginWidth = (None,[])"
| "tagStepL t q IncWidth = (residueCodeL (Suc (residueValueL q)),[doneL NilL])"
| "tagStepL t q (EndWidth b o' c) =
    (None,[moreL (doneL (delimL (Delim (if b then 42 else 95) (residueValueL q) o' c)))])"
| "tagStepL t q AddPiece = (None,[moreL NilL])"
| "tagStepL t q c = (None,[payloadL t c])"

text \<open>Apply the tagging pass to a complete encoded stack.\<close>
abbreviation tagStreamL where "tagStreamL t \<equiv> mealyL (tagStepL t) (\<lambda>_. []) None"

text \<open>Move an additional repeated symbol to the end of a run. Used in tagStreamL_width.\<close>
lemma repeat_snocL: "replicate (Suc n) x = replicate n x @ [x]" by (induction n) auto

text \<open>Track the residue and width through the tagging pass. Used in tagStreamL_run.\<close>
lemma tagStreamL_width:
 "tagStreamL t (replicate n IncWidth @ w) =
    replicate n (doneL NilL) @ mealyL (tagStepL t) (\<lambda>_. []) (residueCodeL n) w"
proof (induction n arbitrary: w)
 case 0
 show ?case by (simp add: residueCodeL_def)
next
 case (Suc n)
 show ?case
   by (simp only: repeat_snocL append_assoc Suc.IH append_Cons append_Nil
           mealyL.simps tagStepL.simps fst_conv snd_conv residueCodeL_step)
qed

text \<open>Identify the tokens emitted for a literal text field. Used in tagStreamL_address.\<close>
lemma tagStreamL_text:
 "tagStreamL t (text_cells xs @ w) = map (payloadL t) (text_cells xs) @ tagStreamL t w"
 by (induction xs arbitrary: w) simp_all

text \<open>Identify the tokens emitted for a link address. Used in tagStreamL_span.\<close>
lemma tagStreamL_address:
 "tagStreamL t (address_cells b d @ w) = map (payloadL t) (address_cells b d) @ tagStreamL t w"
proof (cases d)
 case (Direct a)
 then show ?thesis by (cases a) (simp add: tagStreamL_text)
next
 case (Indirect key)
 then show ?thesis by (simp add: tagStreamL_text)
qed

text \<open>Pass a sequence of completed nodes through the tagging scan. Used in
  tagStreamL_span.\<close>
lemma tagStreamL_nodes:
 assumes step: "\<And>x w. x \<in> set xs \<Longrightarrow>
   tagStreamL t (enc_span x @ w) = map (payloadL t) (enc_span x) @ tagStreamL t w"
 shows "tagStreamL t (node_sequence (map enc_span xs) @ w) =
          map (payloadL t) (node_sequence (map enc_span xs)) @ tagStreamL t w"
 using step by (induction xs arbitrary: w) simp_all

text \<open>Pass one serialized span through the tagging scan. Used in tagStreamL_stack.\<close>
lemma tagStreamL_span:
 "tagStreamL t (enc_span x @ w) = map (payloadL t) (enc_span x) @ tagStreamL t w"
proof (induction x arbitrary: w)
 case (Emphasis b xs)
 show ?case by (simp add: tagStreamL_nodes[OF Emphasis.IH])
next
 case (Link b d xs)
 show ?case by (simp add: tagStreamL_nodes[OF Link.IH] tagStreamL_address)
qed (simp_all add: tagStreamL_text)

text \<open>Describe the chunk corresponding to one pending piece.\<close>
fun pieceChunkL where
 "pieceChunkL t (Node v) =
    (NilL,map (symbolL (span_alphabet (ref_chars t))) (enc_span v))"
| "pieceChunkL t (Run d k) = (doneL (delimL d),replicate k NilL)"

text \<open>Relate the chunk produced for a piece to its tree representation. Used in
  builds_read_stackL.\<close>
lemma pieceChunkL_data:
 "chunkDataL (pieceChunkL t p) = pieceL t p"
proof (cases p)
 case (Node v)
 then show ?thesis by (simp add: chunkDataL_def listL_map)
next
 case (Run d k)
 have "rawList (replicate k NilL) = widthTree k" by (induction k) simp_all
 then show ?thesis by (simp add: Run chunkDataL_def)
qed

text \<open>Translate a pending delimiter run into its tagged chunk. Used in tagStreamL_stack.\<close>
lemma tagStreamL_run:
 assumes canon: "run_canonical (Run d k)"
 shows "tagStreamL t (BeginWidth # replicate k IncWidth @
      EndWidth (mark d = 42) (opens d) (closes d) # w) =
    rev (chunkWordL (pieceChunkL t (compact_piece (Run d k)))) @ tagStreamL t w"
proof -
 have m: "(if mark d = 42 then 42 else 95) = mark d" and i: "initial d = k"
   using canon by auto
 show ?thesis
   by (simp add: tagStreamL_width chunkWordL_def compact_delim_def m i rev_map)
qed

text \<open>Obtain the chunks of an entire stack from the tag pass. Used in builds_read_stackL.\<close>
lemma tagStreamL_stack:
 assumes canon: "\<forall>p\<in>set ps. run_canonical p"
 shows "tagStreamL t (enc_stack ps @ w) =
    rev (concat (map chunkWordL (map (pieceChunkL t) (map compact_piece ps)))) @ tagStreamL t w"
 using canon
proof (induction ps arbitrary: w)
 case Nil
 show ?case by simp
next
 case (Cons p ps)
 have cp: "run_canonical p" and cs: "\<forall>p\<in>set ps. run_canonical p" using Cons.prems by auto
 show ?case
 proof (cases p)
  case (Node v)
  show ?thesis
    by (simp add: Node Cons.IH[OF cs] tagStreamL_span chunkWordL_def[of "(NilL,_)"] rev_map comp_def)
 next
  case (Run d k)
  have run: "run_canonical (Run d k)" using cp Run by simp
  show ?thesis
    by (simp add: Run Cons.IH[OF cs] tagStreamL_run[OF run] del: compact_piece.simps mealyL.simps)
 qed
qed

text \<open>Recover the program representation of a piece stack from the serialized scanner.
  Used in builds_resolveRuns.\<close>
theorem builds_read_stackL:
 "(\<lambda>ps. set (enc_stack ps) \<subseteq> span_alphabet (ref_chars t) \<and> (\<forall>p\<in>set ps. run_canonical p)) \<turnstile>\<^sub>L
         (\<lambda>ps. tokensL t (enc_stack ps)) \<longmapsto>
         (\<lambda>ps. stackL t (rev (map compact_piece ps)))"
proof -
 let ?S = "span_alphabet (ref_chars t)"
 let ?P = "\<lambda>ps. set (enc_stack ps) \<subseteq> ?S \<and> (\<forall>p\<in>set ps. run_canonical p)"
 let ?A = "\<lambda>ps. tokensL t (enc_stack ps)"
 let ?F = "\<lambda>ps. map (pieceChunkL t) (map compact_piece ps)"
 have fin: "finite ?S" by (rule finite_span_alphabet[OF finite_ref_chars])
 have label: "(\<lambda>xs. set xs \<subseteq> ?S) \<turnstile>\<^sub>L (tokensL t) \<longmapsto> (\<lambda>xs. rawList (tagStreamL t xs))"
   by (rule builds_mealy[OF fin inj_symbolL[OF fin]]) simp
 have tags: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>ps. rawList (tagStreamL t (enc_stack ps)))"
   by (rule builds_cong[OF label, where f=enc_stack]) simp_all
 have words: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>ps. rawList (concat (map chunkWordL (?F ps))))"
 proof (rule builds_change[OF builds_rev[OF tags]])
  fix ps assume a: "?P ps"
  have c: "\<forall>p\<in>set ps. run_canonical p" using a by simp
  have h: "tagStreamL t (enc_stack ps) = rev (concat (map chunkWordL (?F ps)))"
    using tagStreamL_stack[OF c, where t=t and w="[]"] by simp
  show "rawList (rev (tagStreamL t (enc_stack ps))) =
        rawList (concat (map chunkWordL (?F ps)))" by (simp only: h rev_rev_ident)
 qed
 have grouped: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>ps. rawList (rev (map chunkDataL (?F ps))))"
   by (rule builds_seq[OF _ builds_groupL, where f="?F"]) (rule words, simp)
 show ?thesis
   by (rule builds_change[OF grouped]) (simp only: rev_map listL_map pieceChunkL_data)
qed

section \<open>Residual widths after a matching opener\<close>

text \<open>Compare unary tree representations of widths. The simplifier applies this rule
  automatically.\<close>
lemma widthTree_eq [simp]: "(widthTree n = NilL) = (n=0)" by (cases n) simp_all

text \<open>Combine two programs by testing a computed condition. Used in builds_foundL.\<close>
lemma builds_ifL:
 assumes g: "P \<turnstile>\<^sub>L A \<longmapsto> G"
 and eq: "\<And>s. P s \<Longrightarrow> (G s \<noteq> NilL) = b s"
 and y: "(\<lambda>s. P s \<and> b s) \<turnstile>\<^sub>L A \<longmapsto> B"
 and n: "(\<lambda>s. P s \<and> \<not> b s) \<turnstile>\<^sub>L A \<longmapsto> C"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if b s then B s else C s)"
proof (rule builds_test[OF g])
 show "(\<lambda>s. P s \<and> G s \<noteq> NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if b s then B s else C s)"
   by (rule builds_change[OF builds_weaken[OF y]]) (use eq in auto)
next
 show "(\<lambda>s. P s \<and> G s = NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if b s then B s else C s)"
   by (rule builds_change[OF builds_weaken[OF n]]) (use eq in auto)
qed

text \<open>Remove one unit from a unary run width with saturation at zero. Used in
  builds_subL.\<close>
lemma builds_predL:
 assumes h: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (j s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (j s - 1))"
proof (rule builds_test[OF h])
 let ?Q = "\<lambda>s. P s \<and> widthTree (j s) \<noteq> NilL"
 have r: "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. PairL NilL (widthTree (j s - 1)))"
 proof (rule builds_change[OF builds_weaken[OF h]])
  fix x assume "?Q x" then show "P x" by simp
 next
  fix x assume "?Q x" then show "widthTree (j x) = PairL NilL (widthTree (j x - 1))"
    by (cases "j x") simp_all
 qed
 show "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (j s - 1))" by (rule builds_right[OF r])
next
 show "(\<lambda>s. P s \<and> widthTree (j s) = NilL) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (j s - 1))"
   by (rule builds_change[OF builds_nil]) simp
qed

text \<open>Subtract a fixed matching width from the remaining run. Used in builds_foundL.\<close>
lemma builds_subL:
 assumes "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (j s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (j s - w))"
proof (induction w)
 case 0 then show ?case using assms by simp
next
 case (Suc w) then show ?case using builds_predL[OF Suc.IH] by (simp add: diff_diff_left)
qed

text \<open>Implement the branch reached when the search finds a compatible opener. Used in
  builds_findL.\<close>
lemma builds_foundL:
 assumes n: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (n s))"
 and b: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. delimL (b s))"
 and k: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (k s))"
 and todo: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. stackL t (todo s))"
 and a: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. delimL (a s))"
 and j: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. widthTree (j s))"
 and acc: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. bodyL t (acc s))"
 and rs: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. stackL t (rs s))"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. moreL (redDataL t (found_run (n s) (b s) (k s) (todo s) (a s) (j s) (acc s) (rs s))))"
proof -
 let ?tail = "\<lambda>w s. if j s > w then Run (a s) (j s - w) # rs s else rs s"
 let ?reduced = "\<lambda>d w s. Node (Emphasis d (acc s)) # ?tail w s"
 let ?r = "\<lambda>d w s. if k s > w then RClose (n s) (b s) (k s-w) (?reduced d w s) (todo s)
                       else RScan (?reduced d w s) (todo s)"
 have tail: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. stackL t (?tail w s))" for w
 proof -
  have cons: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. stackL t (Run (a s) (j s - w)#rs s))"
    unfolding listL.simps pieceL.simps
    by (rule builds_fork[OF builds_fork[OF builds_fork[OF builds_nil a] builds_subL[OF j]] rs])
  have h: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if j s > w then stackL t (Run (a s) (j s-w)#rs s) else stackL t (rs s))"
   by (rule builds_ifL[OF builds_subL[OF j, where w=w] _ builds_weaken[OF cons] builds_weaken[OF rs]];
      auto; arith)
  show ?thesis by (rule builds_change[OF h]) simp
 qed
 have emph: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. pieceL t (Node (Emphasis d (acc s))))" for d
   unfolding pieceL.simps enc_span.simps
   by (rule builds_fork[OF builds_nil builds_append[OF acc[unfolded enc_nodes_def] builds_const]])
 have red: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. stackL t (?reduced d w s))" for d w
   unfolding listL.simps by (rule builds_fork[OF emph tail])
 have pass: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. moreL (redDataL t (?r d w s)))" for d w
 proof -
  have close: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. redDataL t (RClose (n s) (b s) (k s-w) (?reduced d w s) (todo s)))"
    unfolding redDataL.simps
    by (rule builds_fork[OF builds_const builds_fork[OF n builds_fork[OF b
      builds_fork[OF builds_subL[OF k] builds_fork[OF red todo]]]]])
  have scan: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. redDataL t (RScan (?reduced d w s) (todo s)))"
   unfolding redDataL.simps by (rule builds_fork[OF builds_const builds_fork[OF red todo]])
  have h: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if k s > w then redDataL t (RClose (n s) (b s) (k s-w)
       (?reduced d w s) (todo s)) else redDataL t (RScan (?reduced d w s) (todo s)))"
    by (rule builds_ifL[OF builds_subL[OF k, where w=w] _ builds_weaken[OF close] builds_weaken[OF scan]];
       auto; arith)
  show ?thesis by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"] h]]) simp
 qed
 let ?strong = "\<lambda>s. j s \<ge> 2 \<and> k s \<ge> 2"
 have guard: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if j s \<ge> 2 then widthTree (k s-1) else NilL)"
   by (rule builds_ifL[OF builds_predL[OF j] _ builds_weaken[OF builds_predL[OF k]] builds_nil];
      auto; arith)
 have choose: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if ?strong s then moreL (redDataL t (?r True 2 s))
                            else moreL (redDataL t (?r False 1 s)))"
    by (rule builds_ifL[OF guard _ builds_weaken[OF pass] builds_weaken[OF pass]];
       auto split: if_splits; arith)
 show ?thesis
 proof (rule builds_change[OF choose])
  fix s assume "P s"
  show "(if ?strong s then moreL (redDataL t (?r True 2 s)) else moreL (redDataL t (?r False 1 s))) =
        moreL (redDataL t (found_run (n s) (b s) (k s) (todo s) (a s) (j s) (acc s) (rs s)))"
   unfolding found_run_def Let_def by (cases "j s >= 2"; cases "k s >= 2") (simp_all only: simp_thms if_True if_False)
 qed
qed

section \<open>Scanning and closing delimiter runs\<close>

text \<open>Implement the closing-run phase of explicit reduction. Used in builds_redActionL.\<close>
lemma builds_closeL:
 "(\<lambda>s. small_red s \<and> (\<exists>n b k ps todo. s=RClose n b k ps todo)) \<turnstile>\<^sub>L
    (redDataL t) \<longmapsto> (redActionL t)"
proof -
 let ?R = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. True"
 let ?n = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. fst s"
 let ?b = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. fst (snd s)"
 let ?k = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. fst (snd (snd s))"
 let ?ps = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. fst (snd (snd (snd s)))"
 let ?todo = "\<lambda>s::nat \<times> delimiter \<times> nat \<times> stack \<times> stack. snd (snd (snd (snd s)))"
 let ?A = "\<lambda>s. redDataL t (RClose (?n s) (?b s) (?k s) (?ps s) (?todo s))"
 let ?B = "\<lambda>s. redActionL t (RClose (?n s) (?b s) (?k s) (?ps s) (?todo s))"
 have raw: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (widthTree 1)
     (PairL (widthTree (?n s)) (PairL (delimL (?b s)) (PairL (widthTree (?k s))
       (PairL (stackL t (?ps s)) (stackL t (?todo s)))))))" for P
    unfolding redDataL.simps by (rule builds_id)
 note fields = builds_right[OF raw]
 note fuel = builds_left[OF fields]
 note header = builds_right[OF fields]
 note width = builds_right[OF header]
 note both = builds_right[OF width]
 note ps = builds_left[OF both]
 note todo = builds_right[OF both]
 have step: "?R \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
 proof (rule builds_test[OF fuel])
  let ?P = "\<lambda>s. ?R s \<and> widthTree (?n s) \<noteq> NilL"
  have pred: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. doneL (widthTree (?n s - 1)))"
    by (rule builds_change[OF fuel], rename_tac s, case_tac "?n s") simp_all
  note tail = builds_fork[OF ps builds_fork[OF todo builds_fork[OF ps
    builds_const[where a="bodyL t []"]]]]
  note data = builds_fork[OF builds_right[OF pred] builds_fork[OF builds_left[OF header]
    builds_fork[OF builds_left[OF width] tail]]]
  show "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
   by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"]
       builds_fork[OF builds_const[where a="widthTree 2"] data]]],
       rename_tac s, case_tac "?n s") (simp_all add: redActionL_def)
 next
  show "(\<lambda>s. ?R s \<and> widthTree (?n s) = NilL) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
   by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"]
       builds_fork[OF builds_nil both]]],
       rename_tac s, case_tac "?n s") (simp_all add: redActionL_def)
 qed
 show ?thesis
   by (rule builds_cong[OF step, where f="\<lambda>s. case s of RClose n b k ps todo \<Rightarrow> (n,b,k,ps,todo)
           | _ \<Rightarrow> (0,Delim 0 0 False False,0,[],[])"]) auto
qed

text \<open>Process the next pending piece in the scan phase. Used in builds_redActionL.\<close>
lemma builds_scanL:
 "(\<lambda>s. small_red s \<and> (\<exists>ps todo. s=RScan ps todo)) \<turnstile>\<^sub>L (redDataL t) \<longmapsto> (redActionL t)"
proof -
 let ?todo = "\<lambda>s::stack \<times> stack. snd s"
 let ?R = "\<lambda>s. small_ps (?todo s)"
 let ?A = "\<lambda>s. redDataL t (RScan (fst s) (?todo s))"
 let ?B = "\<lambda>s. redActionL t (RScan (fst s) (?todo s))"
 let ?p = "\<lambda>s. hd (?todo s)"
 let ?guard = "\<lambda>s. stackL t (?todo s)"
 have raw: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL NilL (PairL (stackL t (fst s)) (?guard s)))" for P
   unfolding redDataL.simps by (rule builds_id)
 note ps = builds_left[OF builds_right[OF raw]]
 note todo = builds_right[OF builds_right[OF raw]]
 have step: "?R \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
 proof (rule builds_test[OF todo])
  let ?P = "\<lambda>s. ?R s \<and> ?guard s \<noteq> NilL"
  let ?tag = "\<lambda>s. case ?p s of Node v \<Rightarrow> NilL | Run d k \<Rightarrow> doneL (delimL d)"
  let ?run = "\<lambda>s. case ?p s of Node v \<Rightarrow> (Delim 42 0 False False,0) | Run d k \<Rightarrow> (d,k)"
  let ?d = "\<lambda>s. fst (?run s)"
  let ?k = "\<lambda>s. snd (?run s)"
  have cell: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (pieceL t (?p s)) (stackL t (tl (?todo s))))"
    by (rule builds_change[OF todo], rename_tac s, case_tac "?todo s") simp_all
  note head = builds_left[OF cell]
  note rest = builds_right[OF cell]
  have tag: "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?tag"
    apply (rule builds_left[where C="\<lambda>s. case ?p s of
        Node v \<Rightarrow> tokensL t (enc_span v) | Run d k \<Rightarrow> widthTree k"])
    by (rule builds_change[OF head], rename_tac s, case_tac "?p s") simp_all
  note push = builds_fork[OF builds_const[where a="PairL NilL NilL"]
    builds_fork[OF builds_nil builds_fork[OF builds_fork[OF head ps] rest]]]
  show "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
  proof (rule builds_test[OF tag])
   let ?Q = "\<lambda>s. ?P s \<and> ?tag s \<noteq> NilL"
   have parts: "?Q \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (doneL (delimL (?d s))) (widthTree (?k s)))"
     apply (rule builds_change[OF builds_weaken[OF head]])
     subgoal by simp
     by (rename_tac s, case_tac "?p s") simp_all
   note width = builds_right[OF parts]
   note mark = builds_right[OF builds_left[OF parts]]
   show "?Q \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
   proof (rule builds_cases[OF mark delimSet_finite inj_symbolL[OF delimSet_finite]])
    fix s assume "?Q s"
    then show "?d s \<in> delimSetL" by (cases "?todo s") (auto split: piece.splits)
   next
    fix i assume "i \<in> delimSetL"
    show "(\<lambda>s. ?Q s \<and> ?d s = i) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
    proof (cases "closes i")
     case True
     have tail: "?Q \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (stackL t (fst s)) (stackL t (tl (?todo s))))"
       by (rule builds_fork[OF ps builds_weaken[OF rest]]) simp
     note emit = builds_fork[OF builds_const[where a="PairL NilL NilL"]
        builds_fork[OF builds_const[where a="widthTree 1"] builds_fork[OF width
        builds_fork[OF mark builds_fork[OF width tail]]]]]
     show ?thesis
       apply (rule builds_change[OF builds_weaken[OF emit]])
       subgoal by simp
       by (rename_tac s, case_tac "?todo s")
          (auto simp: redActionL_def True split: piece.splits)
    next
     case False
     show ?thesis
       apply (rule builds_change[OF builds_weaken[OF push]])
       subgoal by simp
       by (rename_tac s, case_tac "?todo s")
          (auto simp: redActionL_def False split: piece.splits)
    qed
   qed
  next
   show "(\<lambda>s. ?P s \<and> ?tag s = NilL) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
     apply (rule builds_change[OF builds_weaken[OF push]])
     subgoal by simp
     by (rename_tac s, case_tac "?todo s") (auto simp: redActionL_def split: piece.splits)
  qed
 next
  show "(\<lambda>s. ?R s \<and> ?guard s = NilL) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
    by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"]
         builds_fork[OF builds_const[where a="widthTree 3"]
         builds_fork[OF ps builds_const[where a="bodyL t []"]]]]],
         rename_tac s, case_tac "?todo s") (simp_all add: redActionL_def)
 qed
 show ?thesis
   by (rule builds_cong[OF step, where f="\<lambda>s. case s of RScan ps todo \<Rightarrow> (ps,todo) | _ \<Rightarrow> ([],[])"])
      auto
qed

section \<open>Finalizing the reduced stack\<close>

text \<open>Implement the terminating branch of delimiter reduction. Used in builds_redActionL.\<close>
lemma builds_doneL:
 "(\<lambda>s. small_red s \<and> (\<exists>ps acc. s=RFinish ps acc)) \<turnstile>\<^sub>L (redDataL t) \<longmapsto> (redActionL t)"
proof -
 let ?ps = "\<lambda>s::stack \<times> inline list. fst s"
 let ?R = "\<lambda>s. small_ps (?ps s)"
 let ?A = "\<lambda>s. redDataL t (RFinish (?ps s) (snd s))"
 let ?B = "\<lambda>s. redActionL t (RFinish (?ps s) (snd s))"
 let ?guard = "\<lambda>s. stackL t (?ps s)"
 have raw: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (widthTree 3) (PairL (?guard s) (bodyL t (snd s))))" for P
   unfolding redDataL.simps by (rule builds_id)
 note ps = builds_left[OF builds_right[OF raw]]
 note acc = builds_right[OF builds_right[OF raw]]
 have step: "?R \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
 proof (rule builds_test[OF ps])
  let ?P = "\<lambda>s. ?R s \<and> ?guard s \<noteq> NilL"
  have cell: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (pieceL t (hd (?ps s))) (stackL t (tl (?ps s))))"
    by (rule builds_change[OF ps], rename_tac s, case_tac "?ps s") simp_all
  have node: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. tokensL t (enc_span (literalPiece (hd (?ps s)))))"
    by (rule builds_seq[OF builds_left[OF cell] builds_literalL],
        rename_tac s, case_tac "?ps s") simp_all
  note tail = builds_fork[OF builds_right[OF cell] builds_prependL[OF node acc]]
  show "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
    by (rule builds_change[OF builds_fork[OF builds_const[where a="PairL NilL NilL"]
       builds_fork[OF builds_const[where a="widthTree 3"] tail]]],
       rename_tac s, case_tac "?ps s") (simp_all add: redActionL_def)
 next
  show "(\<lambda>s. ?R s \<and> ?guard s = NilL) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
    by (rule builds_change[OF builds_fork[OF builds_nil acc]],
        rename_tac s, case_tac "?ps s") (simp_all add: redActionL_def)
 qed
 show ?thesis
   by (rule builds_cong[OF step, where f="\<lambda>s. case s of RFinish ps acc \<Rightarrow> (ps,acc) | _ \<Rightarrow> ([],[])"])
      auto
qed

section \<open>Searching for a matching emphasis opener\<close>

text \<open>The delimiter test uses only the finite metadata, including
the initial length modulo three. The remaining widths stay on the
work tape and play no role in the decision table.\<close>

text \<open>Dispatch over the finite set of compact delimiters. Used in builds_findL.\<close>
lemma builds_delimiter_case:
 assumes a: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. delimL (a s))"
     and b: "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. delimL (b s))"
     and small: "\<And>s. P s \<Longrightarrow> small_d (a s) \<and> small_d (b s)"
     and yes: "P \<turnstile>\<^sub>L A \<longmapsto> Hit"
     and no: "P \<turnstile>\<^sub>L A \<longmapsto> Miss"
 shows "P \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if a s \<sim>\<^sub>d b s then Hit s else Miss s)"
proof (rule builds_cases[OF a delimSet_finite inj_symbolL[OF delimSet_finite]])
 show "\<And>s. P s \<Longrightarrow> a s\<in>delimSetL" using small by simp
next
 fix i assume "i \<in> delimSetL"
 let ?Q = "\<lambda>s. P s \<and> a s=i"
 have test: "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. delimL (b s))" by (rule builds_weaken[OF b]) simp
 show "?Q \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if a s \<sim>\<^sub>d b s then Hit s else Miss s)"
 proof (rule builds_cases[OF test delimSet_finite inj_symbolL[OF delimSet_finite]])
  show "\<And>s. ?Q s \<Longrightarrow> b s\<in>delimSetL" using small by auto
 next
  fix j assume "j \<in> delimSetL"
  show "(\<lambda>s. ?Q s \<and> b s=j) \<turnstile>\<^sub>L A \<longmapsto> (\<lambda>s. if a s \<sim>\<^sub>d b s then Hit s else Miss s)"
  proof (cases "i \<sim>\<^sub>d j")
   case True
   show ?thesis by (rule builds_change[OF builds_weaken[OF yes]]) (auto simp: True)
  next
   case False
   show ?thesis by (rule builds_change[OF builds_weaken[OF no]]) (auto simp: False)
  qed
 qed
qed

text \<open>Collect the search registers needed to implement a backward opener search.\<close>
type_synonym findTupleL = "nat \<times> delimiter \<times> nat \<times> stack \<times> stack \<times> stack \<times> inline list"

text \<open>A nonmatching piece is converted to a literal and prepended to the
accumulator. The original stack is retained until the search terminates.
On exhaustion the closing run is put back on that original stack.\<close>

text \<open>Implement one step of backward search for a matching opener. Used in
  builds_redActionL.\<close>
theorem builds_findL:
 "(\<lambda>s. small_red s \<and> (\<exists>n b k ps todo rs acc. s=RFind n b k ps todo rs acc)) \<turnstile>\<^sub>L
           (redDataL t) \<longmapsto> (redActionL t)"
proof -
 let ?n = "\<lambda>s::findTupleL. fst s"
 let ?b = "\<lambda>s::findTupleL. fst (snd s)"
 let ?k = "\<lambda>s::findTupleL. fst (snd (snd s))"
 let ?ps = "\<lambda>s::findTupleL. fst (snd (snd (snd s)))"
 let ?todo = "\<lambda>s::findTupleL. fst (snd (snd (snd (snd s))))"
 let ?rs = "\<lambda>s::findTupleL. fst (snd (snd (snd (snd (snd s)))))"
 let ?acc = "\<lambda>s::findTupleL. snd (snd (snd (snd (snd (snd s)))))"
 let ?R = "\<lambda>s. small_d (?b s) \<and> small_ps (?rs s)"
 let ?A = "\<lambda>s. PairL (widthTree 2) (PairL (widthTree (?n s)) (PairL (delimL (?b s))
           (PairL (widthTree (?k s)) (PairL (stackL t (?ps s)) (PairL (stackL t (?todo s))
             (PairL (stackL t (?rs s)) (bodyL t (?acc s))))))))"
 let ?B = "\<lambda>s. redActionL t (RFind (?n s) (?b s) (?k s) (?ps s) (?todo s) (?rs s) (?acc s))"
 have raw: "P \<turnstile>\<^sub>L ?A \<longmapsto> ?A" for P by (rule builds_id)
 note fields = builds_right[OF raw]
 note fuel = builds_left[OF fields]
 note metadata = builds_right[OF fields]
 note closer = builds_left[OF metadata]
 note counts = builds_right[OF metadata]
 note width = builds_left[OF counts]
 note stacks = builds_right[OF counts]
 note orig = builds_left[OF stacks]
 note pending = builds_right[OF stacks]
 note todo = builds_left[OF pending]
 note search = builds_right[OF pending]
 note rs = builds_left[OF search]
 note acc = builds_right[OF search]
 have step: "?R \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
 proof (rule builds_test[OF rs])
  let ?P = "\<lambda>s. ?R s \<and> stackL t (?rs s) \<noteq> NilL"
  let ?p = "\<lambda>s. hd (?rs s)"
  let ?rest = "\<lambda>s. tl (?rs s)"
  have pieces: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (pieceL t (?p s)) (stackL t (?rest s)))"
    by (rule builds_change[OF rs], rename_tac s, case_tac "?rs s") simp_all
  note head = builds_left[OF pieces]
  note tail = builds_right[OF pieces]
  have small: "\<And>s. ?P s \<Longrightarrow> small_p (?p s)" by (rename_tac s, case_tac "?rs s") auto
  have lit: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. tokensL t (enc_span (literalPiece (?p s))))"
    by (rule builds_seq[where f="?p" and B="pieceL t", OF head builds_literalL small])
  let ?skip = "\<lambda>s. moreL (redDataL t (RFind (?n s) (?b s) (?k s) (?ps s) (?todo s)
     (?rest s) (literalPiece (?p s)#?acc s)))"
  have skip: "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?skip"
    unfolding redDataL.simps
    by (rule builds_fork, rule builds_const, rule builds_fork, rule builds_const,
        rule builds_fork, rule fuel, rule builds_fork, rule closer, rule builds_fork, rule width,
        rule builds_fork, rule orig, rule builds_fork, rule todo, rule builds_fork, rule tail,
        rule builds_prependL[OF lit acc])
  let ?G = "\<lambda>s. case ?p s of Node v \<Rightarrow> NilL | Run d k \<Rightarrow> doneL (delimL d)"
  let ?V = "\<lambda>s. case ?p s of Node v \<Rightarrow> tokensL t (enc_span v) | Run d k \<Rightarrow> widthTree k"
  have parts: "?P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. PairL (?G s) (?V s))"
    by (rule builds_change[OF head], rename_tac s, case_tac "?p s") simp_all
  show "?P \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
  proof (rule builds_test[OF builds_left[OF parts]])
   let ?Q = "\<lambda>s. ?P s \<and> ?G s \<noteq> NilL"
   let ?a = "\<lambda>s. case ?p s of Node v \<Rightarrow> Delim 42 0 False False | Run d j \<Rightarrow> d"
   let ?j = "\<lambda>s. case ?p s of Node v \<Rightarrow> 0 | Run d j \<Rightarrow> j"
   have mark: "?Q \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. delimL (?a s))"
     apply (rule builds_right[where B="\<lambda>_. NilL"], rule builds_change[OF builds_weaken[OF builds_left[OF parts]]])
     subgoal by simp
     by (rename_tac s, case_tac "?p s") simp_all
   have amount: "?Q \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. widthTree (?j s))"
     apply (rule builds_change[OF builds_weaken[OF builds_right[OF parts]]])
     subgoal by simp
     by (rename_tac s, case_tac "?p s") simp_all
   have bounded: "\<And>s. ?Q s \<Longrightarrow> small_d (?a s) \<and> small_d (?b s)"
   proof -
     fix s assume q: "?Q s"
     have h: "small_p (?p s)" by (rule small) (use q in simp)
     show "small_d (?a s) \<and> small_d (?b s)" using h q by (cases "?p s") auto
   qed
   have hit: "?Q \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. moreL (redDataL t
       (found_run (?n s) (?b s) (?k s) (?todo s) (?a s) (?j s) (?acc s) (?rest s))))"
     by (rule builds_foundL, rule fuel, rule closer, rule width, rule todo,
         rule mark, rule amount, rule acc, rule builds_weaken[OF tail]) simp
   have miss: "?Q \<turnstile>\<^sub>L ?A \<longmapsto> ?skip" by (rule builds_weaken[OF skip]) simp
   show "?Q \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
     apply (rule builds_change[OF builds_delimiter_case[OF mark closer bounded hit miss]])
     subgoal by assumption
     subgoal for s
       apply (cases "?rs s")
       subgoal by simp
       subgoal for p z by (cases p) (simp_all add: redActionL_def split: if_splits)
       done
     done
  next
   show "(\<lambda>s. ?P s \<and> ?G s = NilL) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
     apply (rule builds_change[OF builds_weaken[OF skip]])
     subgoal by simp
     subgoal for s
       apply (cases "?rs s")
       subgoal by simp
       subgoal for p z by (cases p) (simp_all add: redActionL_def)
       done
     done
  qed
 next
  have exhausted: "P \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>s. moreL (redDataL t
      (RScan (Run (?b s) (?k s)#?ps s) (?todo s))))" for P
    unfolding redDataL.simps listL.simps pieceL.simps
    by (rule builds_fork, rule builds_const, rule builds_fork, rule builds_nil,
        rule builds_fork, rule builds_fork, rule builds_fork,
        rule builds_fork, rule builds_nil, rule closer, rule width, rule orig, rule todo)
  show "(\<lambda>s. ?R s \<and> stackL t (?rs s) = NilL) \<turnstile>\<^sub>L ?A \<longmapsto> ?B"
    by (rule builds_change[OF exhausted], rename_tac s, case_tac "?rs s")
       (simp_all add: redActionL_def)
 qed
 show ?thesis
   by (rule builds_cong[OF step, where f="\<lambda>s. case s of RFind n b k ps todo rs acc \<Rightarrow>
           (n,b,k,ps,todo,rs,acc) | _ \<Rightarrow> (0,Delim 0 0 False False,0,[],[],[],[])"]) auto
qed

section \<open>Branching on the phase of delimiter reduction\<close>

text \<open>Combine all reduction phases into one bounded loop action. Used in
  builds_resolveRuns.\<close>
theorem builds_redActionL:
 "small_red \<turnstile>\<^sub>L (redDataL t) \<longmapsto> (redActionL t)"
proof -
 let ?tag = "\<lambda>s. case redDataL t s of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> a"
 let ?fields = "\<lambda>s. case redDataL t s of NilL \<Rightarrow> NilL | PairL a b \<Rightarrow> b"
 have tag: "P \<turnstile>\<^sub>L (redDataL t) \<longmapsto> ?tag" for P
   by (rule builds_left[where C="?fields"], rule builds_change[OF builds_id],
       rename_tac s, case_tac s) simp_all
 show ?thesis
   apply (rule builds_equal[OF tag, where a=NilL])
   subgoal by (rule builds_weaken[OF builds_scanL], rename_tac s, case_tac s)
              (auto simp: numeral_eq_Suc)
   apply (rule builds_equal[OF tag, where a="widthTree 1"])
   subgoal by (rule builds_weaken[OF builds_closeL], rename_tac s, case_tac s)
              (auto simp: numeral_eq_Suc)
   apply (rule builds_equal[OF tag, where a="widthTree 2"])
   subgoal by (rule builds_weaken[OF builds_findL], rename_tac s, case_tac s)
              (auto simp: numeral_eq_Suc)
   by (rule builds_weaken[OF builds_doneL], rename_tac s, case_tac s)
      (auto simp: numeral_eq_Suc)
qed

section \<open>Executing the emphasis machine at a fixed capacity\<close>

text \<open>Turn the bounded sequence of reduction states into a loop evaluation. Used in
  builds_reduceL.\<close>
lemma red_to_loopL:
 assumes steps: "B \<turnstile>\<^sub>R r \<longrightarrow>\<^sup>* y"
  and end_state: "y = RDone vs"
  and small: "small_red r"
  and step: "\<And>s. small_red s \<Longrightarrow> reduction_mass s \<le> B \<Longrightarrow>
    k \<turnstile>\<^sub>E p : (redDataL t s) \<Down> (redActionL t s)"
 shows "k \<turnstile>\<^sub>E (LoopL p) : (redDataL t r) \<Down> (bodyL t vs)"
 using steps end_state small
proof (induction rule: red_steps.induct)
 case (stop s)
 have h: "k \<turnstile>\<^sub>E p : (redDataL t s) \<Down> (doneL (bodyL t vs))"
  using step[OF stop.prems(2) stop.hyps] by (simp add: redActionL_def stop.prems(1))
 show ?case by (rule evalL.stop[OF h])
next
 case (advance s u y)
 have h: "k \<turnstile>\<^sub>E p : (redDataL t s) \<Down> (moreL (redDataL t u))"
  using step[OF advance.prems(2) advance.hyps(1)] by (simp add: redActionL_def advance.hyps(2))
 show ?case by (rule evalL.again[OF h advance.IH[OF advance.prems(1)
            small_red_next[OF advance.prems(2) advance.hyps(2)]]])
qed

text \<open>Execute delimiter reduction by iterating the action within the derived mass bound.
  Used in builds_resolveRuns.\<close>
lemma builds_reduceL:
 assumes read: "(resolveDomainL t) \<turnstile>\<^sub>L (\<lambda>ps. tokensL t (enc_stack ps)) \<longmapsto>
      (\<lambda>ps. stackL t (rev (map compact_piece ps)))"
 and tick: "small_red \<turnstile>\<^sub>L (redDataL t) \<longmapsto> (redActionL t)"
 shows "(resolveDomainL t) \<turnstile>\<^sub>L (\<lambda>ps. tokensL t (enc_stack ps)) \<longmapsto>
          (\<lambda>ps. bodyL t (resolveRuns ps))"
proof -
 let ?init = "\<lambda>ps. RScan [] (rev (map compact_piece ps))"
 let ?A = "\<lambda>ps. tokensL t (enc_stack ps)"
 have init: "(resolveDomainL t) \<turnstile>\<^sub>L ?A \<longmapsto> (\<lambda>ps. redDataL t (?init ps))"
   unfolding redDataL.simps by (rule builds_fork[OF builds_const builds_fork[OF builds_const read]])
 obtain p a where first: "\<And>ps. resolveDomainL t ps \<Longrightarrow>
         (a * \<parallel>?A ps\<parallel>) \<turnstile>\<^sub>E p : (?A ps) \<Down> (redDataL t (?init ps))"
   using init by (elim buildsE) blast
 obtain q b where tick_eval: "\<And>r. small_red r \<Longrightarrow>
      (b * \<parallel>redDataL t r\<parallel>) \<turnstile>\<^sub>E q : (redDataL t r) \<Down> (redActionL t r)"
   using tick by (elim buildsE) blast
 obtain c where cost: "\<And>r. \<parallel>redDataL t r\<parallel> \<le> c * Suc (reduction_mass r)"
   using redData_bound[of t] by blast
 let ?K = "a + b * c * 3"
 show ?thesis
 proof (rule buildsI[where p="ThenL p (LoopL q)" and c="?K"])
  fix ps assume dom: "resolveDomainL t ps"
  let ?k = "?K * \<parallel>?A ps\<parallel>"
  have marks: "mark d = 42 \<or> mark d = 95" if "Run d k \<in> set ps" for d k
   using that dom unfolding resolveDomainL_def by auto
  have small: "small_red (?init ps)"
   by (rule conjunct1[OF reduction_prefix_bound[OF marks red_reaches.start]])
  have start: "?k \<turnstile>\<^sub>E p : (?A ps) \<Down> (redDataL t (?init ps))"
   by (rule evalL_mono[OF first[OF dom]]) (simp add: add_mult_distrib)
  have one: "?k \<turnstile>\<^sub>E q : (redDataL t s) \<Down> (redActionL t s)"
     if h: "small_red s" "reduction_mass s \<le> 3 * stack_mass ps" for s
  proof -
   have l: "Suc (reduction_mass s) \<le> 3 * \<parallel>?A ps\<parallel>"
     using h(2) stack_mass_lowerL[of ps t] by arith
   have z: "b * \<parallel>redDataL t s\<parallel> \<le> b * (c * (3 * \<parallel>?A ps\<parallel>))"
    by (rule mult_le_mono2, rule order_trans[OF cost mult_le_mono2[OF l]])
   show ?thesis apply (rule evalL_mono[OF tick_eval[OF h(1)]], rule order_trans[OF z])
       unfolding add_mult_distrib mult.assoc by (rule le_add2)
  qed
  show "?k \<turnstile>\<^sub>E (ThenL p (LoopL q)) : (?A ps) \<Down> (bodyL t (resolveRuns ps))"
   by (rule evalL.seq[OF start red_to_loopL[OF reduction_execution HOL.refl small one]])
 qed
qed

end
