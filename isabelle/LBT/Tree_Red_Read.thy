theory Tree_Red_Read
imports Tree_Red Tree_Mealy
begin

section \<open>Grouping a stream of piece tags and payloads\<close>

text \<open>A tag starts a fresh piece with an empty payload. Each following
cell is prepended to that payload. Reversal of the postfix word provides
the tags first, and the payloads and pieces both in the required order.\<close>

type_synonym chunkL = "datumL \<times> datumL list"

abbreviation rawList where "rawList \<equiv> listL (\<lambda>x. x)"

definition chunkWordL where
 "chunkWordL z = moreL (fst z) # map (\<lambda>b. doneL b) (rev (snd z))"

definition chunkDataL where
 "chunkDataL z = PairL (fst z) (rawList (snd z))"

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

lemma read_leftL:
 "evalL k p x (PairL y z) \<Longrightarrow> evalL k (ThenL p LeftL) x y"
 by (rule evalL.seq[OF _ evalL.left]) (auto dest: evalL_cost)

lemma read_rightL:
 "evalL k p x (PairL y z) \<Longrightarrow> evalL k (ThenL p RightL) x z"
 by (rule evalL.seq[OF _ evalL.right]) (auto dest: evalL_cost)

lemma group_startL:
 assumes cap: "costL (PairL (PairL (moreL a) w) z) + 2 \<le> k"
 shows "evalL k groupStepL (PairL (PairL (moreL a) w) z)
          (moreL (PairL w (PairL (PairL a NilL) z)))"
proof -
 have fit: "costL (PairL (PairL (moreL a) w) z) \<le> k" using cap by arith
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

lemma group_addL:
 assumes cap: "costL (PairL (PairL (doneL b) w) (PairL (PairL a ys) z)) + 2 \<le> k"
 shows "evalL k groupStepL (PairL (PairL (doneL b) w) (PairL (PairL a ys) z))
          (moreL (PairL w (PairL (PairL a (PairL b ys)) z)))"
proof -
 have fit: "costL (PairL (PairL (doneL b) w) (PairL (PairL a ys) z)) \<le> k" using cap by arith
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

abbreviation groupedL where
 "groupedL w a ys z \<equiv> PairL (rawList w) (PairL (PairL a (rawList ys)) z)"

lemma group_payloadL:
 assumes cap: "costL (groupedL (map (\<lambda>b. doneL b) bs @ w) a ys z) + 2 \<le> k"
     and cont: "costL (groupedL w a (rev bs @ ys) z) + 2 \<le> k \<Longrightarrow>
           evalL k (LoopL groupStepL) (groupedL w a (rev bs @ ys) z) out"
 shows "evalL k (LoopL groupStepL) (groupedL (map (\<lambda>b. doneL b) bs @ w) a ys z) out"
 using cap cont
proof (induction bs arbitrary: ys)
 case Nil
 then show ?case by simp
next
 case (Cons b bs)
 let ?w = "map (\<lambda>b. doneL b) bs @ w"
 have fit: "costL (PairL (PairL (doneL b) (rawList ?w)) (PairL (PairL a (rawList ys)) z)) + 2 \<le> k"
   using Cons.prems(1) by (simp add: id_def)
 have rest: "evalL k (LoopL groupStepL) (groupedL ?w a (b#ys) z) out"
   apply (rule Cons.IH)
   subgoal using Cons.prems(1) by (simp add: id_def; arith)
   subgoal using Cons.prems(2) by (simp add: id_def)
   done
 show ?case using evalL.again[OF group_addL[OF fit] rest[simplified listL.simps id_apply]] by (simp add: id_def)
qed

lemma eval_groupL:
 assumes cap: "costL (PairL (rawList (concat (map chunkWordL fs))) (rawList zs)) + 2 \<le> k"
 shows "evalL k (LoopL groupStepL)
    (PairL (rawList (concat (map chunkWordL fs))) (rawList zs))
    (rawList (rev (map chunkDataL fs) @ zs))"
 using cap
proof (induction fs arbitrary: zs)
 case Nil
 have fit: "costL (doneL (rawList zs)) \<le> k" using Nil.prems by (simp; arith)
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
 have fit: "costL (PairL (PairL (moreL ?a) (rawList ?ws)) (rawList zs)) + 2 \<le> k"
   using Cons.prems by (simp add: chunkWordL_def[of z])
 have cont: "evalL k (LoopL groupStepL) (groupedL ?ws ?a [] (rawList zs)) ?out"
 proof (rule group_payloadL)
  show "costL (groupedL ?ws ?a [] (rawList zs)) + 2 \<le> k"
    using fit by (simp; arith)
 next
  show "costL (groupedL ?w ?a (rev (rev (snd z)) @ []) (rawList zs)) + 2 \<le> k \<Longrightarrow>
    evalL k (LoopL groupStepL) (groupedL ?w ?a (rev (rev (snd z)) @ []) (rawList zs)) ?out"
    using Cons.IH[of "chunkDataL z # zs"] by (simp add: chunkDataL_def[of z])
 qed
 show ?case using evalL.again[OF group_startL[OF fit] cont[simplified listL.simps]]
    by (simp add: chunkWordL_def[of z])
qed

theorem builds_groupL:
 "builds (\<lambda>_. True) (\<lambda>fs. rawList (concat (map chunkWordL fs)))
                    (\<lambda>fs. rawList (rev (map chunkDataL fs)))"
proof (rule buildsI[where c=5 and p="ThenL (ForkL IdL UnitL) (LoopL groupStepL)"])
 fix fs :: "chunkL list"
 let ?x = "rawList (concat (map chunkWordL fs))"
 have pos: "0 < costL ?x" by (rule bitsL_positive)
 have init: "evalL (5 * costL ?x) (ForkL IdL UnitL) ?x (PairL ?x (rawList []))"
   unfolding listL.simps
   by (rule evalL.fork[OF evalL.id evalL.unit]) ((use pos in \<open>simp; arith\<close>)+)
 have fit: "costL (PairL ?x (rawList [])) + 2 \<le> 5 * costL ?x" using pos by (simp; arith)
 show "evalL (5 * costL ?x) (ThenL (ForkL IdL UnitL) (LoopL groupStepL)) ?x
      (rawList (rev (map chunkDataL fs)))" using evalL.seq[OF init eval_groupL[OF fit]] by simp
qed

section \<open>Reading the scanner's postfix code\<close>

text \<open>Each ordinary cell carries its own symbol. A width cell carries
the unit datum. The finite control stores just the residue of the run
width. Its final marker provides the remaining delimiter attributes.\<close>

definition residueCodeL :: "nat \<Rightarrow> bool option" where
 "residueCodeL n = (if n mod 3 = 0 then None else Some (n mod 3 = 1))"
fun residueValueL :: "bool option \<Rightarrow> nat" where
 "residueValueL None = 0"
| "residueValueL (Some b) = (if b then 1 else 2)"

lemma residueValueL_code [simp]: "residueValueL (residueCodeL k) = k mod 3"
 by (simp add: residueCodeL_def; presburger)

lemma residueCodeL_step:
 "residueCodeL (Suc (residueValueL (residueCodeL k))) = residueCodeL (Suc k)"
proof -
 have m: "Suc (k mod 3) mod 3 = Suc k mod 3" by presburger
 show ?thesis by (simp only: residueValueL_code residueCodeL_def[of "Suc _"] m)
qed

abbreviation payloadL where
 "payloadL t c \<equiv> doneL (symbolL (span_alphabet (ref_chars t)) c)"

fun tagStepL where
 "tagStepL t q BeginStack = (None,[])"
| "tagStepL t q BeginWidth = (None,[])"
| "tagStepL t q IncWidth = (residueCodeL (Suc (residueValueL q)),[doneL NilL])"
| "tagStepL t q (EndWidth b o' c) =
    (None,[moreL (doneL (delimL (Delim (if b then 42 else 95) (residueValueL q) o' c)))])"
| "tagStepL t q AddPiece = (None,[moreL NilL])"
| "tagStepL t q c = (None,[payloadL t c])"

abbreviation tagStreamL where "tagStreamL t \<equiv> mealyL (tagStepL t) (\<lambda>_. []) None"

lemma repeat_snocL: "replicate (Suc n) x = replicate n x @ [x]"
 by (induction n) auto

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

lemma tagStreamL_text:
 "tagStreamL t (text_cells xs @ w) = map (payloadL t) (text_cells xs) @ tagStreamL t w"
 by (induction xs arbitrary: w) simp_all

lemma tagStreamL_address:
 "tagStreamL t (address_cells b d @ w) = map (payloadL t) (address_cells b d) @ tagStreamL t w"
proof (cases d)
 case (Direct a)
 then show ?thesis by (cases a) (simp add: tagStreamL_text)
next
 case (Indirect key)
 then show ?thesis by (simp add: tagStreamL_text)
qed

lemma tagStreamL_nodes:
 assumes step: "\<And>x w. x \<in> set xs \<Longrightarrow>
   tagStreamL t (enc_span x @ w) = map (payloadL t) (enc_span x) @ tagStreamL t w"
 shows "tagStreamL t (node_sequence (map enc_span xs) @ w) =
          map (payloadL t) (node_sequence (map enc_span xs)) @ tagStreamL t w"
 using step by (induction xs arbitrary: w) simp_all

lemma tagStreamL_span:
 "tagStreamL t (enc_span x @ w) = map (payloadL t) (enc_span x) @ tagStreamL t w"
proof (induction x arbitrary: w)
 case (Emphasis b xs)
 show ?case by (simp add: tagStreamL_nodes[OF Emphasis.IH])
next
 case (Link b d xs)
 show ?case by (simp add: tagStreamL_nodes[OF Link.IH] tagStreamL_address)
qed (simp_all add: tagStreamL_text)

fun pieceChunkL where
 "pieceChunkL t (Node v) =
    (NilL,map (symbolL (span_alphabet (ref_chars t))) (enc_span v))"
| "pieceChunkL t (Run d k) = (doneL (delimL d),replicate k NilL)"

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

theorem builds_read_stackL:
 "builds (\<lambda>ps. set (enc_stack ps) \<subseteq> span_alphabet (ref_chars t) \<and> (\<forall>p\<in>set ps. run_canonical p))
         (\<lambda>ps. tokensL t (enc_stack ps))
         (\<lambda>ps. stackL t (rev (map compact_piece ps)))"
proof -
 let ?S = "span_alphabet (ref_chars t)"
 let ?P = "\<lambda>ps. set (enc_stack ps) \<subseteq> ?S \<and> (\<forall>p\<in>set ps. run_canonical p)"
 let ?A = "\<lambda>ps. tokensL t (enc_stack ps)"
 let ?F = "\<lambda>ps. map (pieceChunkL t) (map compact_piece ps)"
 have fin: "finite ?S" by (rule finite_span_alphabet[OF finite_ref_chars])
 have label: "builds (\<lambda>xs. set xs \<subseteq> ?S) (tokensL t) (\<lambda>xs. rawList (tagStreamL t xs))"
   by (rule builds_mealy[OF fin inj_symbolL[OF fin]]) simp
 have tags: "builds ?P ?A (\<lambda>ps. rawList (tagStreamL t (enc_stack ps)))"
   by (rule builds_cong[OF label, where f=enc_stack]) simp_all
 have words: "builds ?P ?A (\<lambda>ps. rawList (concat (map chunkWordL (?F ps))))"
 proof (rule builds_change[OF builds_rev[OF tags]])
  fix ps assume a: "?P ps"
  have c: "\<forall>p\<in>set ps. run_canonical p" using a by simp
  have h: "tagStreamL t (enc_stack ps) = rev (concat (map chunkWordL (?F ps)))"
    using tagStreamL_stack[OF c, where t=t and w="[]"] by simp
  show "rawList (rev (tagStreamL t (enc_stack ps))) =
        rawList (concat (map chunkWordL (?F ps)))" by (simp only: h rev_rev_ident)
 qed
 have grouped: "builds ?P ?A (\<lambda>ps. rawList (rev (map chunkDataL (?F ps))))"
   by (rule builds_seq[OF _ builds_groupL, where f="?F"]) (rule words, simp)
 show ?thesis
   by (rule builds_change[OF grouped]) (simp only: rev_map listL_map pieceChunkL_data)
qed

end
