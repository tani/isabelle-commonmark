theory Wire_Advance
imports Wire_Link Wire_Stack
begin

section \<open>Computing the active bracket body and replacing a stack segment\<close>

definition openHeightW where
 "openHeightW s = fst (snd (hd (map bracketState (brackets s))))"

definition activePiecesW where
 "activePiecesW s = take (heightI s - openHeightW s - 1) (pieces s)"

abbreviation bodyW where "bodyW s \<equiv> resolveRuns (activePiecesW s)"

lemma D_heightW [wired]: "D A s \<Longrightarrow> C A (\<lambda>x. openHeightW (s x))"
 unfolding openHeightW_def by wire

lemma D_activeW [wired]: "D A s \<Longrightarrow> C A (\<lambda>x. enc_stack (activePiecesW (s x)))"
 unfolding activePiecesW_def by wire

lemma C_enc_linkW [wired]:
 "C A b \<Longrightarrow> C A d \<Longrightarrow> C A (\<lambda>s. enc_nodes (body s)) \<Longrightarrow>
    C A (\<lambda>s. enc_span (Link (b s) (d s) (body s)))"
 by (simp only: enc_span.simps enc_nodes_def[symmetric]) wire

definition closeW where
 "closeW t ks s xs =
    (let bs = map bracketState (brackets s); ps = pieces s; h = heightI s; e = epoch s;
         b = hd bs; raw = fst b; k = openHeightW s; img = fst (snd (snd b));
         stamp = snd (snd (snd b)); older = tl (brackets s)
     in if bs=[] then emitI s (Plain [93]) 93 xs
        else case (if img \<or> stamp=e then linkEnd t ks raw xs else None) of
          None \<Rightarrow> Scan xs 93 (Node (Plain [93])#ps) (Suc h) older e
        | Some ((dest,c),ys) \<Rightarrow>
            Scan ys c (Node (Link img dest (bodyW s)) # drop (h-k) ps)
               (Suc k) older (if img then e else Suc e))"

lemma closeW_correct: "closeW t ks s xs = closeBracket t ks s xs"
 unfolding closeW_def closeBracket_def activePiecesW_def openHeightW_def Let_def
 by (cases "brackets s") (simp, case_tac a, auto split: option.splits prod.splits if_splits)

lemma C_olderW [wired]:
 "D A s \<Longrightarrow> C A (\<lambda>x. map bracketState (tl (brackets (s x))))"
 by (simp only: map_tl) wire

lemma D_closeBracket [wired]:
 "C A ks \<Longrightarrow> D A s \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>x. enc_nodes (bodyW (s x))) \<Longrightarrow>
    D A (\<lambda>x. closeBracket t (ks x) (s x) (xs x))"
 unfolding closeW_correct[symmetric] closeW_def by wire

lemma D_nextInline [wired]:
 "C A ks \<Longrightarrow> D A s \<Longrightarrow> C A c \<Longrightarrow> C A cs \<Longrightarrow> C A (\<lambda>x. enc_nodes (bodyW (s x))) \<Longrightarrow>
    D A (\<lambda>x. nextInline t (ks x) (s x) (c x) (cs x))"
 unfolding nextInline_def by wire

lemma D_advanceI [wired]:
 assumes "C A ks" "D A s" "C A (\<lambda>x. enc_nodes (bodyW (s x)))"
 shows "D A (\<lambda>x. advanceI t (ks x) (s x))"
proof -
 have h: "advanceI t k u = (if suffixI u = [] then u
   else nextInline t k u (hd (suffixI u)) (tl (suffixI u)))" for k u
   by (cases "suffixI u") (simp_all add: advanceI_def)
 show ?thesis unfolding h using assms by wire
qed
end
