theory Wire_Front
imports Wire_Advance Wire_Read Wire_Emit
begin

section \<open>The complete inline transition\<close>

lemma activePieces_domainW:
 assumes h: "frontDomainL t (d,x,s)"
 shows "resolveDomainL t (activePiecesW s)"
proof -
 let ?ks = "map fst (unpack_refs d)"
 obtain i where i: "i < length x" and s: "s = truncateL (scanned t ?ks x i)"
   and x: "valid_ref_word t x" using h by (elim front_originW)
 have ps: "pieces s = pieces (scanned t ?ks x i)" by (simp add: s truncateL_def)
 have canonical: "\<forall>p\<in>set (pieces s). run_canonical p"
   unfolding ps by (rule scanner_bracket_bound(4)[OF nextInline_suffix less_imp_le[OF i]]) simp
 have valid: "valid_stack (ref_chars t) (pieces s)"
   unfolding ps by (rule scan_letters[OF x])
 show ?thesis unfolding resolveDomainL_def activePiecesW_def
   by (intro conjI enc_stack_alphabet stack_take_letters valid)
      (rule ballI, rule bspec[OF canonical], erule subsetD[OF set_take_subset])
qed

text \<open>An active bracket can call emphasis resolution on a whole
prefix of the piece stack. Preparing that prefix even on a branch that
will ignore it makes the finite control independent of the destination.\<close>

theorem builds_frontTickL:
 "builds (frontDomainL t) (frontArgsL t) (frontTickL t)"
proof (rule builds_onW)
 fix g :: "frontInputW \<Rightarrow> frontInputW"
 assume q: "\<And>i. frontDomainL t (g i)"
 let ?A = "\<lambda>i. frontArgsL t (g i)"
 let ?d = "\<lambda>i. fst (g i)"
 let ?x = "\<lambda>i. fst (snd (g i))"
 let ?s = "\<lambda>i. snd (snd (g i))"
 let ?ks = "\<lambda>i. map fst (unpack_refs (?d i))"
 let ?u = "\<lambda>i. advanceI t (?ks i) (?s i)"
 have domain: "frontDomainL t (?d i,?x i,?s i)" for i using q[of i] by simp
 have args: "C ?A (\<lambda>i. (?d i,?x i,frontState (?s i)))"
   by (rule builds_cong[OF builds_frontArgsW, where f=g]) (simp_all add: q case_prod_beta)
 have x: "C ?A ?x" using C_fst[OF C_snd[OF args]] by simp
 have d: "C ?A ?d" using C_fst[OF args] by simp
 have st: "D ?A ?s" using C_snd[OF C_snd[OF args]] by simp
 have keys: "C ?A ?ks" by (wire d)
 have sub: "C ?A (\<lambda>i. enc_stack (activePiecesW (?s i)))" by (rule D_activeW[OF st])
 have body: "C ?A (\<lambda>i. enc_nodes (bodyW (?s i)))"
   by (rule builds_seq[where f="\<lambda>i. activePiecesW (?s i)", OF sub builds_resolvedW[where t=t]])
      (rule activePieces_domainW[OF domain])
 have run: "D ?A ?u" by (rule D_advanceI[OF keys st body])
 have emit: "builds (\<lambda>_. True) (\<lambda>i. wire (?x i,frontState (?u i)))
           (\<lambda>i. PairL (scanCodeL t (frontPrefixL (?x i) (?u i))) (scanCodeL t (frontPiecesL (?u i))))"
   by (rule builds_emitW) (rule front_bracketsW[OF domain], rule front_scannerW[OF domain])
 show "builds (\<lambda>_. True) ?A (\<lambda>i. frontTickL t (g i))"
   by (rule builds_change[OF builds_seq[where f="\<lambda>x. x", OF C_pair[OF x run] emit]])
      (simp_all add: frontTickL_def case_prod_beta Let_def)
qed

corollary frontTick_classical:
 "classicalL (frontDomainL t) (\<lambda>v. bitsL (frontArgsL t v)) (\<lambda>v. bitsL (frontTickL t v))"
 by (rule builds_classical[OF builds_frontTickL])
end
