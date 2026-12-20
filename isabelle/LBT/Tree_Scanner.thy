theory Tree_Scanner
imports Tree_Step
begin

section \<open>Routing the scanner fields and consuming one fuel cell\<close>

text \<open>An active scan uses exactly the reference tape, source and
scanner word. At exhaustion only the scanner word is inspected. The
event queue and reference tape then resume their original roles.\<close>

definition scannerDomain where
 "scannerDomain t u \<equiv> reachableL t u \<and> (\<exists>d e x j z. u = ScannerStore d e x j z)"

definition nextDomainL where
 "nextDomainL t v = (case v of (d,x,z) \<Rightarrow>
    (\<exists>e j. reachableL t (ScannerStore d e x (()#j) z)))"

definition finishDomainL where
 "finishDomainL t z \<equiv> (\<exists>d e x. reachableL t (ScannerStore d e x [] z))"

definition scannerArgsL where
 "scannerArgsL t v = (case v of (d,x,z) \<Rightarrow>
   PairL (listL (symbolL (ref_alphabet t)) d)
    (PairL (listL (symbolL (ref_chars t)) x) (listL (symbolL (scanner_cells t)) z)))"

definition scannerTickL where
 "scannerTickL t v = (case v of (d,x,z) \<Rightarrow>
    listL (symbolL (scanner_cells t))
     (scan_word (compact_next t (map fst (unpack_refs d)) x (unpack_scan z))))"

type_synonym scanFieldsL =
 "nat option list \<times> (tagB + nat option) list \<times> glyphs \<times> unit list \<times> scanner_cell list"

abbreviation scannerStoreL :: "scanFieldsL \<Rightarrow> storeCM" where
 "scannerStoreL s \<equiv> ScannerStore (fst s) (fst (snd s)) (fst (snd (snd s)))
     (fst (snd (snd (snd s)))) (snd (snd (snd (snd s))))"

lemma scanner_resultL:
 assumes "builds P A B" "\<And>s. P s \<Longrightarrow> C s = B s"
 shows "builds P A C"
 by (rule builds_cong[OF assms(1), where f=id]) (simp_all add: assms(2))

theorem builds_scanner:
 assumes tick: "builds (nextDomainL t) (scannerArgsL t) (scannerTickL t)"
     and finish: "builds (finishDomainL t) (listL (symbolL (scanner_cells t)))
       (\<lambda>z. outL t (writeSpans (resolveRuns (fst (snd (unpack_scan z))))))"
 shows "builds (scannerDomain t) (storeL t) (decisionL t)"
proof -
 let ?R = "\<lambda>s. reachableL t (scannerStoreL s)"
 let ?A = "\<lambda>s. storeL t (scannerStoreL s)"
 let ?B = "\<lambda>s. decisionL t (scannerStoreL s)"
 let ?d = "\<lambda>s::scanFieldsL. fst s"
 let ?x = "\<lambda>s::scanFieldsL. fst (snd (snd s))"
 let ?j = "\<lambda>s::scanFieldsL. fst (snd (snd (snd s)))"
 let ?z = "\<lambda>s::scanFieldsL. snd (snd (snd (snd s)))"
 let ?F = "\<lambda>s. listL (symbolL UNIV) (?j s)"
 let ?V = "\<lambda>s. (?d s, ?x s, ?z s)"

 have raw: "builds P ?A (\<lambda>s.
    PairL (moreL NilL)
      (PairL (listL (symbolL (ref_alphabet t)) (?d s))
       (PairL (listL (symbolL (block_cells t)) (fst (snd s)))
        (PairL (listL (symbolL (ref_chars t)) (?x s))
         (PairL (?F s) (listL (symbolL (scanner_cells t)) (?z s)))))))" for P
   unfolding storeL.simps by (rule builds_id)
 note fields = builds_right[OF raw]
 note refs = builds_left[OF fields]
 note rest = builds_right[OF fields]
 note queue = builds_left[OF rest]
 note body = builds_right[OF rest]
 note source = builds_left[OF body]
 note inner = builds_right[OF body]
 note fuel = builds_left[OF inner]
 note scan = builds_right[OF inner]

 have step: "builds ?R ?A ?B"
 proof (rule builds_test[OF fuel])
   let ?P = "\<lambda>s. ?R s \<and> ?F s \<noteq> NilL"
   have args: "builds ?P ?A (\<lambda>s. scannerArgsL t (?V s))"
     unfolding scannerArgsL_def by (simp only: case_prod_conv, rule builds_fork[OF refs builds_fork[OF source scan]])
   have call: "builds ?P ?A (\<lambda>s. scannerTickL t (?V s))"
   proof (rule builds_seq[OF args tick])
     fix s assume h: "?P s"
     show "nextDomainL t (?V s)"
       using h by (cases "?j s") (auto simp: nextDomainL_def)
   qed
   have cell: "builds ?P ?A (\<lambda>s. PairL (symbolL UNIV ()) (listL (symbolL UNIV) (tl (?j s))))"
     by (rule scanner_resultL[OF fuel], rename_tac s, case_tac "?j s") simp_all
   note updated = builds_fork[OF refs builds_fork[OF queue
     builds_fork[OF source builds_fork[OF builds_right[OF cell] call]]]]
   show "builds ?P ?A ?B"
     by (rule scanner_resultL[OF builds_fork[OF builds_nil
         builds_fork[OF builds_const[where a="moreL NilL"] updated]]],
         rename_tac s, case_tac "?j s") (simp_all add: decisionL_def scannerTickL_def)
 next
   let ?P = "\<lambda>s. ?R s \<and> ?F s = NilL"
   have emit: "builds ?P ?A
       (\<lambda>s. outL t (writeSpans (resolveRuns (fst (snd (unpack_scan (?z s)))))))"
   proof (rule builds_seq[OF scan finish])
     fix s assume h: "?P s"
     show "finishDomainL t (?z s)"
       using h by (cases "?j s") (auto simp: finishDomainL_def)
   qed
   note resume = builds_fork[OF builds_const[where a="doneL NilL"] builds_fork[OF refs queue]]
   show "builds ?P ?A ?B"
     by (rule scanner_resultL[OF builds_fork[OF emit resume]],
         rename_tac s, case_tac "?j s") (simp_all add: decisionL_def)
 qed

 let ?view = "\<lambda>u. case u of ScannerStore d e x j z \<Rightarrow> (d,e,x,j,z) | _ \<Rightarrow> ([],[],[],[],[])"
 show ?thesis by (rule builds_cong[OF step, where f="?view"]) (auto simp: scannerDomain_def)
qed

end
