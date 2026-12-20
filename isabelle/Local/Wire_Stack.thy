theory Wire_Stack
imports Wire_Inline
begin

section \<open>Delimiting whole pieces in a postfix word\<close>

text \<open>A node ends with AddPiece and a run ends with EndWidth.
Neither constructor occurs in nested inline content. Thus reversing the
word after its initial BeginStack exposes each piece by its first cell.\<close>

fun insidePieceW :: "span_cell \<Rightarrow> bool" where
 "insidePieceW AddPiece = False"
| "insidePieceW (EndWidth _ _ _) = False"
| "insidePieceW _ = True"

lemma span_membershipW:
 assumes "finite (S::span_cell set)"
 shows "C wire (\<lambda>c. c\<in>S)"
 using assms
proof (induction S rule: finite_induct)
 case empty
 show ?case by (simp add: builds_nil)
next
 case (insert a S)
 have eq: "C wire (\<lambda>c. c=a)"
   apply (rule builds_equal[OF builds_id, where a="wire a"])
   subgoal by (rule builds_replace[OF builds_const[where a="wire True"]])
      (simp add: inj_eq[OF inj_wire_span])
   by (rule builds_replace[OF builds_const[where a="wire False"]]) (simp add: inj_eq[OF inj_wire_span])
 show ?case using C_or[OF eq insert.IH] by simp
qed

lemma C_insidePieceW: "C wire insidePieceW"
proof -
 let ?S = "insert AddPiece ((\<lambda>(b,c,d). EndWidth b c d) ` UNIV)"
 have fin: "finite ?S" by simp
 have eq: "insidePieceW c = (c\<notin>?S)" for c by (cases c) auto
 show ?thesis by (rule builds_replace[OF C_not[OF span_membershipW[OF fin]]]) (simp only: eq)
qed

definition spanGoodW where
 "spanGoodW A xs = ((\<forall>c\<in>set xs. insidePieceW c) \<and> set xs \<subseteq> span_alphabet A)"

lemma spanGoodW_simps [simp]:
 "spanGoodW A []"
 "spanGoodW A (x#xs) = (insidePieceW x \<and> x \<in> span_alphabet A \<and> spanGoodW A xs)"
 "spanGoodW A (xs @ ys) = (spanGoodW A xs \<and> spanGoodW A ys)"
 by (auto simp: spanGoodW_def)

lemma spanGoodW_text [simp]: "spanGoodW A (text_cells xs) = (set xs \<subseteq> A)"
 by (induction xs) auto

lemma spanGoodW_address [simp]:
 "spanGoodW A (address_cells b d) = (address_letters d \<subseteq> A)"
 by (cases d, rename_tac p, case_tac p) auto

lemma spanGoodW_nodes:
 assumes "\<And>x. x\<in>set xs \<Longrightarrow> spanGoodW A (enc_span x) = (span_letters x \<subseteq> A)"
 shows "spanGoodW A (node_sequence (map enc_span xs)) = (nodes_letters xs \<subseteq> A)"
 using assms by (induction xs) auto

lemma spanGoodW_span:
 "spanGoodW A (enc_span v) = (span_letters v \<subseteq> A)"
proof (induction v)
 case (Emphasis b xs)
 show ?case by (simp add: spanGoodW_nodes[OF Emphasis.IH])
next
 case (Link b d xs)
 show ?case by (auto simp: spanGoodW_nodes[OF Link.IH])
qed simp_all

lemma inside_spanW: "\<forall>c\<in>set (enc_span v). insidePieceW c"
 using spanGoodW_span[where A=UNIV and v=v] unfolding spanGoodW_def by simp

lemma span_alphabet_invW:
 "set (enc_span v) \<subseteq> span_alphabet A \<Longrightarrow> span_letters v \<subseteq> A"
 using spanGoodW_span[of A v] inside_spanW[of v] unfolding spanGoodW_def by blast

fun stackBodyW where
 "stackBodyW [] = []"
| "stackBodyW (p#ps) = rev (pieceCellsW p) @ stackBodyW ps"

lemma enc_stack_bodyW: "enc_stack ps = BeginStack # rev (stackBodyW ps)"
 by (induction ps) (simp_all add: stack_consW del: enc_stack.simps(2))

lemma stackBodyW_boundary:
 "dropWhile insidePieceW (stackBodyW ps) = stackBodyW ps"
 by (cases ps, simp, rename_tac p rs, case_tac p) simp_all

lemma strip_inputW:
 assumes "\<forall>c\<in>set xs. insidePieceW c"
 shows "dropWhile insidePieceW (rev xs @ stackBodyW ps) = stackBodyW ps"
proof -
 have gen: "dropWhile insidePieceW (ys @ stackBodyW ps) = stackBodyW ps"
    if "\<forall>c\<in>set ys. insidePieceW c" for ys
    using that by (induction ys) (auto simp: stackBodyW_boundary)
 show ?thesis by (rule gen) (use assms in simp)
qed

lemma strip_pieceW:
 "dropWhile insidePieceW (tl (stackBodyW (p#ps))) = stackBodyW ps"
proof (cases p)
 case (Node v)
 show ?thesis by (simp add: Node strip_inputW[OF inside_spanW])
next
 case (Run d k)
 have h: "\<forall>c\<in>set (BeginWidth # replicate k IncWidth). insidePieceW c"
   by auto
 show ?thesis using strip_inputW[OF h, where ps=ps] by (simp add: Run)
qed

section \<open>Cutting an encoded stack at a computed piece count\<close>

primrec popPiecesW where
 "popPiecesW 0 w = w"
| "popPiecesW (Suc n) w = popPiecesW n (dropWhile insidePieceW (tl w))"

lemma popPiecesW_correct:
 "popPiecesW n (stackBodyW ps) = stackBodyW (drop n ps)"
proof (induction n arbitrary: ps)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases ps)
  case Nil
  show ?thesis using Suc.IH[of "[]"] by (simp add: Nil)
 next
  case (Cons p rs)
  show ?thesis unfolding Cons popPiecesW.simps strip_pieceW Suc.IH by simp
 qed
qed

lemma popPieceW_cost:
 "costL (wire (dropWhile insidePieceW (tl w))) \<le> costL (wire w)"
proof -
 have le: "costL (wire (dropWhile insidePieceW xs)) \<le> costL (wire xs)" for xs
   by (induction xs) (auto split: if_splits)
 show ?thesis using le[of "tl w"] by (cases w) simp_all
qed

lemma C_popPiecesW [wired]:
 assumes "C A n" "C A w"
 shows "C A (\<lambda>s. popPiecesW (n s) (w s))"
proof -
 let ?step = "\<lambda>u::nat \<times> span_cell list.
    if fst u=0 then Inl (snd u) else Inr (fst u-1, dropWhile insidePieceW (tl (snd u)))"
 have body: "C wire ?step" by (wire C_insidePieceW)
 have exec: "C wire (\<lambda>u. popPiecesW (fst u) (snd u))"
 proof (rule C_tail_decreasing[OF body])
  fix u :: "nat \<times> span_cell list"
  show "(case ?step u of Inl y \<Rightarrow> y | Inr v \<Rightarrow> popPiecesW (fst v) (snd v)) =
      popPiecesW (fst u) (snd u)"
    by (cases "fst u") simp_all
 next
  fix u z :: "nat \<times> span_cell list"
  obtain m xs where u: "u=(m,xs)" by (cases u)
  show "?step u=Inr z \<Longrightarrow> costL (wire z) < costL (wire u)"
   using popPieceW_cost[of xs] by (cases m) (auto simp: u)
 qed
 show ?thesis using C_comp[OF C_pair[OF assms] exec] by simp
qed

lemma C_enc_dropW [wired]:
 assumes n: "C A n" and stack: "C A (\<lambda>s. enc_stack (ps s))"
 shows "C A (\<lambda>s. enc_stack (drop (n s) (ps s)))"
proof -
 have body: "C A (\<lambda>s. stackBodyW (ps s))"
    using C_rev[OF C_tl[OF stack]] by (simp add: enc_stack_bodyW)
 have rest: "C A (\<lambda>s. BeginStack # rev (popPiecesW (n s) (stackBodyW (ps s))))"
    by (wire body n)
 show ?thesis using rest by (simp only: popPiecesW_correct enc_stack_bodyW)
qed

lemma stack_cutW:
 "stackBodyW ps = stackBodyW (take n ps) @ stackBodyW (drop n ps)"
proof (induction n arbitrary: ps)
 case 0 show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases ps)
  case Nil show ?thesis by (simp add: Nil)
 next
  case (Cons p rs)
  show ?thesis by (simp add: Cons, subst Suc.IH[of rs], simp)
 qed
qed

lemma enc_takeW:
 "enc_stack (take n ps) = BeginStack # drop (length (enc_stack (drop n ps))) (enc_stack ps)"
proof -
 have h: "rev (stackBodyW ps) = rev (stackBodyW (drop n ps)) @ rev (stackBodyW (take n ps))"
    by (subst stack_cutW[of ps n]) simp
 show ?thesis unfolding enc_stack_bodyW by (subst h) simp
qed

lemma C_enc_takeW [wired]:
 "C A n \<Longrightarrow> C A (\<lambda>s. enc_stack (ps s)) \<Longrightarrow> C A (\<lambda>s. enc_stack (take (n s) (ps s)))"
 unfolding enc_takeW by wire

section \<open>Changing the alphabet around emphasis resolution\<close>

lemma resolve_lettersW:
 "resolveDomainL t ps \<Longrightarrow> stack_letters ps \<subseteq> ref_chars t"
proof (induction ps)
 case Nil then show ?case by simp
next
 case (Cons p ps)
 have tail: "resolveDomainL t ps" using Cons.prems by (auto simp: resolveDomainL_def)
 have head: "piece_letters p \<subseteq> ref_chars t"
 proof (cases p)
  case (Node v)
  have "set (enc_span v) \<subseteq> span_alphabet (ref_chars t)"
    using Cons.prems by (auto simp: resolveDomainL_def Node)
  then show ?thesis by (simp add: Node span_alphabet_invW)
 next
  case (Run d k)
  have mark: "mark d = 42 \<or> mark d = 95" using Cons.prems by (auto simp: resolveDomainL_def Run)
  show ?thesis using mark by (auto simp: Run ref_chars_def)
 qed
 show ?case using head Cons.IH[OF tail] by simp
qed

theorem builds_resolvedW:
 "builds (resolveDomainL t) (\<lambda>ps. wire (enc_stack ps)) (\<lambda>ps. wire (enc_nodes (resolveRuns ps)))"
proof -
 let ?S = "span_alphabet (ref_chars t)"
 let ?A = "\<lambda>ps. wire (enc_stack ps)"
 have fin: "finite ?S" by (rule finite_span_alphabet[OF finite_ref_chars])
 have a: "builds (\<lambda>c. c\<in>?S) wire (symbolL ?S)"
   by (rule builds_finite[OF fin inj_on_subset[OF inj_wire_span]]) simp
 have b: "builds (\<lambda>c. c\<in>?S) (symbolL ?S) wire"
   by (rule builds_finite[OF fin inj_symbolL[OF fin]])
 have read: "builds (resolveDomainL t) ?A (\<lambda>ps. spansL t (enc_stack ps))"
   unfolding wire_list_def by (rule builds_listL[OF builds_id a]) (auto simp: resolveDomainL_def)
 have resolved: "builds (resolveDomainL t) ?A (\<lambda>ps. spansL t (enc_nodes (resolveRuns ps)))"
   by (rule builds_seq[where f="\<lambda>ps. ps", OF read builds_resolveRuns]) simp
 have ok: "set (enc_nodes (resolveRuns ps)) \<subseteq> ?S" if "resolveDomainL t ps" for ps
   by (rule enc_nodes_alphabet[OF reduce_letters[OF resolve_lettersW[OF that]]])
 show ?thesis
   apply (subst wire_list_def[of "enc_nodes _"])
   by (rule builds_listL[OF resolved b]) (use ok in blast)
qed

end
