theory Output_G
 imports Initial_G
begin

section \<open>Sharing encoded destinations and titles\<close>

text \<open>Prepare each reference field once. A command with an empty key
  carries its own bits. Other commands request a field by a tagged key.
  The last literal closes the encoded HTML list.\<close>

type_synonym chunkG = "glyphs \<times> bool list"
type_synonym chunksG = "chunkG list"

definition lowerCommandG :: "cmdH \<Rightarrow> chunkG" where
 "lowerCommandG c = (if fst c = 4 \<or> fst c = 5 then (fst c # snd c,[])
    else ([],payloadH (fragH [] c)))"

definition lowerEntryG :: "glyphs \<times> target \<Rightarrow> chunksG" where
 "lowerEntryG e = [(4 # fst e,payloadH (uri (fst (snd e)))),
                   (5 # fst e,payloadH (titleAttr (snd (snd e))))]"

definition lowerTapeG where "lowerTapeG ds = concat (map lowerEntryG ds)"

definition prepareG :: "planH \<times> tape \<Rightarrow> bool list \<times> chunksG \<times> chunksG" where
 "prepareG p = ([],map lowerCommandG (fst p) @ [([],[False])],lowerTapeG (snd p))"

definition pieceBitsG :: "chunksG \<Rightarrow> chunkG \<Rightarrow> bool list" where
 "pieceBitsG ds c = (if fst c = [] then snd c else case_option [] id (map_of ds (fst c)))"

definition playBitsG where "playBitsG ds cs = concat (map (pieceBitsG ds) cs)"

lemma fieldBitsG:
 "case_option [] id (map_of (lowerTapeG ds) (4#x)) = payloadH (uri (fst (addressOf ds (Indirect x))))"
 "case_option [] id (map_of (lowerTapeG ds) (5#x)) = payloadH (titleAttr (snd (addressOf ds (Indirect x))))"
 by (induction ds) (auto simp: lowerTapeG_def lowerEntryG_def titleAttr_def uri_def
    escapeHTML_def payloadH_def split: if_splits)

lemma pieceBits_correctG:
 "pieceBitsG (lowerTapeG ds) (lowerCommandG c) = payloadH (fragH ds c)"
 by (cases c) (auto simp: pieceBitsG_def lowerCommandG_def fieldBitsG fragH_def split: if_splits)

lemma playBits_correctG:
 "playBitsG (lowerTapeG ds) (map lowerCommandG cs @ [([],[False])]) = bitsL (wire (playH ds cs))"
 by (induction cs) (simp_all add: playBitsG_def pieceBits_correctG payload_bitsH payloadH_def
      pieceBitsG_def[where c="([], [False])"])

lemma prepare_correctG:
 "playBitsG (snd (snd (prepareG (compiledH d)))) (fst (snd (prepareG (compiledH d)))) =
     htmlBitsW (render (resolveRefs d))"
 unfolding prepareG_def fst_conv snd_conv playBits_correctG compiled_correctH by simp

lemma C_payloadG [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. payloadH (f s))"
 unfolding payloadH_def by (wire)

lemma C_prepareG: "wire \<turnstile>\<^sub>C prepareG"
proof -
 have command: "wire \<turnstile>\<^sub>C lowerCommandG" unfolding lowerCommandG_def[abs_def] by wire
 have entry: "wire \<turnstile>\<^sub>C lowerEntryG" unfolding lowerEntryG_def[abs_def] by wire
 show ?thesis unfolding prepareG_def[abs_def] lowerTapeG_def by (wire command entry)
qed

section \<open>A closed program for bit output\<close>

definition chunkStepG where
 "chunkStepG = (let
    plan = ThenL RightL LeftL;
    cmd = ThenL plan LeftL;
    key = ThenL cmd LeftL;
    defs = ThenL RightL RightL;
    lookup = ThenL (ForkL key defs) (LoopL (lookupStepG keyCompareG NilL));
    refill = ForkL (TestL key lookup (ThenL cmd RightL)) (ForkL (ThenL plan RightL) defs);
    send = ForkL (ThenL LeftL LeftL) (ForkL (ThenL LeftL RightL) RightL)
   in TestL LeftL (ForkL UnitL send)
       (TestL plan (ForkL (ForkL UnitL UnitL) refill) (ForkL UnitL UnitL)))"

abbreviation bufferG where
 "bufferG (bs::bool list) (cs::chunksG) (ds::chunksG) \<equiv> wire (bs,cs,ds)"

lemma piece_lookupG:
 fixes ds :: chunksG and a :: glyphs
 assumes fit: "\<parallel>PairL (wire a) (wire ds)\<parallel> + 6 \<le> k"
 shows "k \<turnstile>\<^sub>E (LoopL (lookupStepG keyCompareG NilL)) :
    (PairL (wire a) (wire ds)) \<Down> (wire (case_option [] id (map_of ds a)))"
proof -
 have code: "wire ds = listL (\<lambda>(a,b). PairL (wire a) (wire b)) ds"
   by (induction ds) (auto split: prod.splits)
 show ?thesis using lookupStepG_correct[OF keyCompareG_eval fit[unfolded code], where z="[]"]
   by (simp only: code wire_eqs, use fit in \<open>simp; arith\<close>)
qed

lemma piece_boundG:
 "\<parallel>wire (pieceBitsG ds c)\<parallel> \<le> \<parallel>wire (c#cs,ds)\<parallel>"
proof -
 have bound: "\<parallel>wire (case_option [] id (map_of ds key))\<parallel> \<le> \<parallel>wire ds\<parallel>" for key
   by (induction ds) (auto split: if_splits prod.splits)
 show ?thesis using bound[of "fst c"]
   by (cases c) (auto simp: pieceBitsG_def split: if_splits)
qed

lemma refillG:
 assumes room: "\<parallel>wire (c#cs,ds)\<parallel> \<le> B" and lim: "2*B + 10 \<le> k"
 shows "k \<turnstile>\<^sub>E chunkStepG : (bufferG [] (c#cs) ds) \<Down>
     (moreL (bufferG (pieceBitsG ds c) cs ds))"
proof -
 obtain a b where c: "c=(a,b)" by (cases c)
 let ?x = "bufferG [] (c#cs) ds"
 let ?cmd = "ThenL (ThenL RightL LeftL) LeftL"
 let ?key = "ThenL ?cmd LeftL"
 let ?defs = "ThenL RightL RightL"
 have key: "k \<turnstile>\<^sub>E ?key : ?x \<Down> (wire a)"
   unfolding c wire_eqs
   apply (rule evalL.seq[OF evalL.seq[OF evalL.seq[OF evalL.right evalL.left] evalL.left] evalL.left])
   by ((use room lim in \<open>simp add: c; arith\<close>)+)
 have loaded: "k \<turnstile>\<^sub>E (TestL ?key
     (ThenL (ForkL ?key ?defs) (LoopL (lookupStepG keyCompareG NilL)))
     (ThenL ?cmd RightL)) : ?x \<Down> (wire (pieceBitsG ds c))"
 proof (cases a)
   case Nil
   have no: "k \<turnstile>\<^sub>E ?key : ?x \<Down> NilL" using key Nil by simp
   have ret: "pieceBitsG ds c = b" by (simp add: pieceBitsG_def c Nil)
   show ?thesis unfolding ret unfolding c Nil wire_eqs
     apply (rule evalL.no[OF no[unfolded c Nil wire_eqs]])
     apply (rule evalL.seq[OF evalL.seq[OF evalL.seq[OF evalL.right evalL.left] evalL.left] evalL.right])
     by ((use room lim in \<open>simp add: c Nil; arith\<close>)+)
 next
   case (Cons h t)
   have yes: "k \<turnstile>\<^sub>E ?key : ?x \<Down> (PairL (wire h) (wire t))" using key Cons by simp
   have ret: "pieceBitsG ds c = case_option [] id (map_of ds a)" by (simp add: pieceBitsG_def c Cons)
   show ?thesis unfolding ret
     apply (rule evalL.yes[OF yes evalL.seq[OF evalL.fork[OF key _ _] piece_lookupG]])
     unfolding wire_eqs
     apply (rule evalL.seq[OF evalL.right evalL.right])
     by ((use room lim in \<open>simp add: c; arith\<close>)+)
 qed
 show ?thesis unfolding chunkStepG_def Let_def wire_eqs
   apply (rule evalL.no[OF evalL.left evalL.yes[OF evalL.seq[OF evalL.right evalL.left]
       evalL.fork[OF evalL.fork[OF evalL.unit evalL.unit] evalL.fork[OF loaded[unfolded wire_eqs]
        evalL.fork[OF evalL.seq[OF evalL.seq[OF evalL.right evalL.left] evalL.right]
           evalL.seq[OF evalL.right evalL.right]]]]]])
   by ((use room lim piece_boundG[of ds c cs] in \<open>simp; arith\<close>)+)
qed


lemma resume_streamG:
 assumes "k \<turnstile>\<^sub>E p : x \<Down> (moreL y)" "k \<turnstile>\<^sub>H (LoopL p) : y \<Down> bs"
 shows "k \<turnstile>\<^sub>H (LoopL p) : x \<Down> bs"
 using assms(2) by (cases rule: streamW.cases)
   (auto intro: streamW.intros evalL.again[OF assms(1)])

lemma send_bufferG:
 assumes rest: "k \<turnstile>\<^sub>H (LoopL chunkStepG) : (bufferG [] cs ds) \<Down> w"
 and space: "\<parallel>wire (cs,ds)\<parallel> \<le> B" "\<parallel>wire bs\<parallel> \<le> B" "2*B + 10 \<le> k"
 shows "k \<turnstile>\<^sub>H (LoopL chunkStepG) : (bufferG bs cs ds) \<Down> (bs@w)"
 using space(2)
proof (induction bs)
 case Nil then show ?case using rest by simp
next
 case (Cons b bs)
 have send: "k \<turnstile>\<^sub>E chunkStepG : (bufferG (b#bs) cs ds) \<Down>
         (doneL (PairL (wire b) (bufferG bs cs ds)))"
   unfolding chunkStepG_def Let_def wire_eqs
   apply (rule evalL.yes[OF evalL.left evalL.fork[OF evalL.unit
     evalL.fork[OF evalL.seq[OF evalL.left evalL.left]
      evalL.fork[OF evalL.seq[OF evalL.left evalL.right] evalL.right]]]])
   by ((use Cons.prems space(1,3) in \<open>simp; arith\<close>)+)
 show ?case unfolding append_Cons
   by (rule streamW.emit[OF evalL.stop[OF send] Cons.IH]) (use Cons.prems in \<open>simp; arith\<close>)
qed

lemma stream_chunksG:
 assumes room: "\<parallel>wire (cs,ds)\<parallel> \<le> B" and lim: "2*B + 10 \<le> k"
 shows "k \<turnstile>\<^sub>H (LoopL chunkStepG) : (bufferG [] cs ds) \<Down> (playBitsG ds cs)"
 using room
proof (induction cs)
 case Nil
 show ?case unfolding playBitsG_def chunkStepG_def Let_def wire_eqs list.map concat.simps
   apply (rule streamW.stop[OF evalL.stop[OF evalL.no[OF evalL.left
      evalL.no[OF evalL.seq[OF evalL.right evalL.left] evalL.fork[OF evalL.unit evalL.unit]]]]])
   by ((use Nil.prems lim in \<open>simp; arith\<close>)+)
next
 case (Cons c cs)
 have room: "\<parallel>wire (cs,ds)\<parallel> \<le> B" using Cons.prems by (simp; arith)
 have eq: "playBitsG ds (c#cs) = pieceBitsG ds c @ playBitsG ds cs" by (simp add: playBitsG_def)
 show ?case unfolding eq
   by (rule resume_streamG[OF refillG[OF Cons.prems lim]
        send_bufferG[OF Cons.IH[OF room] room order_trans[OF piece_boundG Cons.prems] lim]])
qed

definition chunksGrammarG where "chunksGrammarG = StreamG (LoopL chunkStepG) 12"

theorem chunksGrammarG_correct:
 "derivesG chunksGrammarG (wire (prepareG (compiledH d))) (htmlBitsW (render (resolveRefs d)))"
proof -
 obtain cs ds where eq: "prepareG (compiledH d) = ([],cs,ds)" unfolding prepareG_def by blast
 show ?thesis unfolding chunksGrammarG_def prepare_correctG[symmetric] eq fst_conv snd_conv
    by (rule derivesG.stream[OF stream_chunksG[OF order_refl]]) simp
qed


definition checkOutputG where
 "checkOutputG hit = (let
   key = (if hit then [4,1] else [4,2]) :: glyphs;
   ds = [([4,1],[True,False]),([4,1],[False])] :: chunksG;
   cs = [([],[]),(key,[]),([],[True]),(key,[]),([],[False])] :: chunksG
   in evaluateG chunksGrammarG 100 (bufferG [] cs ds) =
      Some (if hit then [True,False,True,True,False,False] else [True,False]))"

ML \<open>
 val _ = if List.all @{code checkOutputG} [false,true] then ()
   else error "Shared output stream disagrees on empty fragments or repeated keys"
\<close>


definition checkDocumentOutputG where
 "checkDocumentOutputG rule = (let d = ([],if rule then [Thematic] else []) :: documentCM;
    x = wire (prepareG (compiledH d))
    in evaluateG chunksGrammarG 2048 x = Some (htmlBitsW (render (resolveRefs d))) \<and>
       (if rule then True else runLocalG 3000000 chunksGrammarG x = Some [False]))"

ML \<open>
 val _ = if List.all @{code checkDocumentOutputG} [false,true] then ()
   else error "Encoded document output disagrees with rendering"
\<close>

end
