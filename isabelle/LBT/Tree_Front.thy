theory Tree_Front
imports Tree_Finish Tree_Driver Tree_Front_View
begin

section \<open>Preserving the older opening brackets across an inline step\<close>

text \<open>The call sees one cursor and at most two opening brackets, together
with the source, reference tape and current pieces. Its two results are
the new cursor and bracket prefix, and the new piece stream. The caller
inserts the untouched older records between these two words.\<close>

definition frontDomainL where
 "frontDomainL t v \<equiv> (case v of (d,x,s) \<Rightarrow>
    (\<exists>i<length x. let u = scanned t (map fst (unpack_refs d)) x i
       in nextDomainL t (d,x,enc_scanner x u) \<and> s = truncateL u))"

definition frontArgsL where
 "frontArgsL t v = (case v of (d,x,s) \<Rightarrow> scannerArgsL t (d,x,enc_scanner x s))"

definition frontPrefixL :: "glyphs \<Rightarrow> scanner \<Rightarrow> scanner_cell list" where
 "frontPrefixL x s = Inl (prior s) # map (\<lambda>b. Inr (Inl b)) (bracket_code x s)"

definition frontPiecesL :: "scanner \<Rightarrow> scanner_cell list" where
 "frontPiecesL s = map (\<lambda>c. Inr (Inr c)) (enc_stack (pieces s))"

abbreviation scanCodeL where "scanCodeL t \<equiv> listL (symbolL (scanner_cells t))"

definition frontTickL where
 "frontTickL t v = (case v of (d,x,s) \<Rightarrow>
   let u = advanceI t (map fst (unpack_refs d)) s
   in PairL (scanCodeL t (frontPrefixL x u)) (scanCodeL t (frontPiecesL u)))"

lemma next_fieldsL:
 assumes live: "nextDomainL t (d,x,z)"
 shows "set z \<subseteq> scanner_cells t"
       "frontDomainL t (d,x,front_scan x (unpack_scan z))"
       "frontWordL z = enc_scanner x (front_scan x (unpack_scan z))"
       "tailWordL z = map (\<lambda>b. Inr (Inl b)) (older_code (snd (snd (unpack_scan z))))"
proof -
 obtain e js where r: "reachableL t (ScannerStore d e x (()#js) z)"
   using live by (auto simp: nextDomainL_def)
 show "set z \<subseteq> scanner_cells t" using reachableL_valid[OF r] by simp
 obtain q where c: "canonicalCM t q" and eq: "ScannerStore d e x (()#js) z = saveCM q"
   using reachableL_task[OF r] by blast
 obtain ds es n s where q: "q = Scanning ds es x n s" and d: "d = encode_refs ds"
     and n: "()#js = replicate n ()" and z: "z = enc_scanner x s"
   using eq by (cases q) auto
 obtain i where k: "n + i = length x" and s: "s = scanned t (map fst ds) x i"
   using c unfolding q canonicalCM.simps by blast
 have i: "i < length x" using k arg_cong[OF n, of length] by (simp; arith)
 note inv = scanner_bracket_bound[OF nextInline_suffix less_imp_le[OF i] s]
 have unpack: "unpack_scan z = squash x s"
   unfolding z by (rule unpack_scan_inverse[OF inv(4)])
 have front: "front_scan x (unpack_scan z) = truncateL s"
   unfolding unpack truncateL_def by (rule read_front_scan[OF inv(1)])
 show "frontDomainL t (d,x,front_scan x (unpack_scan z))"
   unfolding frontDomainL_def case_prod_conv front
   by (rule exI[of _ i], rule conjI[OF i]) (use live in \<open>simp add: Let_def d z s\<close>)
 show "frontWordL z = enc_scanner x (front_scan x (unpack_scan z))"
   unfolding front by (simp only: z frontWordL_scanner)
 show "tailWordL z = map (\<lambda>b. Inr (Inl b)) (older_code (snd (snd (unpack_scan z))))"
   unfolding unpack by (simp only: z tailWordL_scanner squash_def fst_conv snd_conv)
qed

lemma splice_scannerL:
 assumes h: "nextDomainL t (d,x,z)"
 defines "u \<equiv> advanceI t (map fst (unpack_refs d)) (front_scan x (unpack_scan z))"
 shows "scannerTickL t (d,x,z) =
    scanCodeL t (frontPrefixL x u @ tailWordL z @ frontPiecesL u)"
 unfolding scannerTickL_def case_prod_conv compact_next_def scan_word_def
           frontPrefixL_def frontPiecesL_def u_def next_fieldsL(4)[OF h]
 by (simp add: Let_def comp_def)

type_synonym scanInputL = "nat option list \<times> glyphs \<times> scanner_cell list"

theorem builds_scannerTickL:
 assumes local_step: "builds (frontDomainL t) (frontArgsL t) (frontTickL t)"
 shows "builds (nextDomainL t) (scannerArgsL t) (scannerTickL t)"
proof -
 let ?P = "nextDomainL t"
 let ?A = "scannerArgsL t"
 let ?d = "\<lambda>v::scanInputL. fst v"
 let ?x = "\<lambda>v::scanInputL. fst (snd v)"
 let ?z = "\<lambda>v::scanInputL. snd (snd v)"
 let ?s = "\<lambda>v. front_scan (?x v) (unpack_scan (?z v))"
 let ?call = "\<lambda>v. (?d v, ?x v, ?s v)"
 let ?u = "\<lambda>v. advanceI t (map fst (unpack_refs (?d v))) (?s v)"
 have raw: "builds ?P ?A (\<lambda>v. PairL (listL (symbolL (ref_alphabet t)) (?d v))
      (PairL (listL (symbolL (ref_chars t)) (?x v)) (scanCodeL t (?z v))))"
   by (rule scanner_resultL[OF builds_id]) (simp add: scannerArgsL_def split: prod.splits)
 note tape = builds_left[OF raw]
 note source = builds_left[OF builds_right[OF raw]]
 note word = builds_right[OF builds_right[OF raw]]
 have live: "?P v \<Longrightarrow> nextDomainL t (?d v,?x v,?z v)" for v by simp
 have valid: "?P v \<Longrightarrow> set (?z v) \<subseteq> scanner_cells t" for v
   by (rule next_fieldsL(1)[OF live])
 have project: "builds ?P ?A (\<lambda>v. scanCodeL t (frontWordL (?z v)))"
   by (rule builds_seq[where f="?z", OF word builds_frontWordL valid])
 have older: "builds ?P ?A (\<lambda>v. scanCodeL t (tailWordL (?z v)))"
   by (rule builds_seq[where f="?z", OF word builds_tailWordL valid])
 have args: "builds ?P ?A (\<lambda>v. frontArgsL t (?call v))"
   by (rule scanner_resultL[OF builds_fork[OF tape builds_fork[OF source project]]])
      (simp add: frontArgsL_def scannerArgsL_def next_fieldsL(3)[OF live])
 have tick: "builds ?P ?A (\<lambda>v. frontTickL t (?call v))"
   by (rule builds_seq[where f="?call", OF args local_step next_fieldsL(2)[OF live]])
 have parts: "builds ?P ?A (\<lambda>v. PairL (scanCodeL t (frontPrefixL (?x v) (?u v)))
                                    (scanCodeL t (frontPiecesL (?u v))))"
   using tick by (simp add: frontTickL_def Let_def)
 note splice = builds_append[OF builds_left[OF parts] builds_append[OF older builds_right[OF parts]]]
 show ?thesis
 proof (rule scanner_resultL[OF splice])
   fix v assume h: "?P v"
   show "scannerTickL t v = scanCodeL t
     (frontPrefixL (?x v) (?u v) @ tailWordL (?z v) @ frontPiecesL (?u v))"
     using splice_scannerL[OF live[OF h]] by simp
 qed
qed

end
