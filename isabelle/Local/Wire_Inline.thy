theory Wire_Inline
imports Wire_Chars Wire_State Wire_Span
begin

section \<open>Local scanner expressions\<close>

abbreviation D where "D A s \<equiv> C A (\<lambda>x. frontState (s x))"

lemma D_suffixI [wired]: "D A s \<Longrightarrow> C A (\<lambda>x. suffixI (s x))"
 unfolding frontState_def by (drule C_fst) simp
lemma D_prior [wired]: "D A s \<Longrightarrow> C A (\<lambda>x. prior (s x))"
 unfolding frontState_def by (drule C_snd, drule C_fst) simp
lemma D_pieces [wired]: "D A s \<Longrightarrow> C A (\<lambda>x. enc_stack (pieces (s x)))"
 unfolding frontState_def by (drule C_snd, drule C_snd, drule C_fst) simp
lemma D_heightI [wired]: "D A s \<Longrightarrow> C A (\<lambda>x. heightI (s x))"
 unfolding frontState_def by (drule C_snd, drule C_snd, drule C_snd, drule C_fst) simp
lemma D_brackets [wired]: "D A s \<Longrightarrow> C A (\<lambda>x. map bracketState (brackets (s x)))"
 unfolding frontState_def by (drule C_snd, drule C_snd, drule C_snd, drule C_snd, drule C_fst) simp
lemma D_epoch [wired]: "D A s \<Longrightarrow> C A (\<lambda>x. epoch (s x))"
 unfolding frontState_def by (drule C_snd, drule C_snd, drule C_snd, drule C_snd, drule C_snd) simp

lemma D_Scan [wired]:
 "C A xs \<Longrightarrow> C A c \<Longrightarrow> C A (\<lambda>s. enc_stack (ps s)) \<Longrightarrow> C A h \<Longrightarrow>
   C A (\<lambda>s. map bracketState (bs s)) \<Longrightarrow> C A e \<Longrightarrow>
   D A (\<lambda>s. Scan (xs s) (c s) (ps s) (h s) (bs s) (e s))"
 unfolding frontState_def scanner.sel by wire

lemma D_if [wired]:
 "C A b \<Longrightarrow> D A f \<Longrightarrow> D A g \<Longrightarrow> D A (\<lambda>x. if b x then f x else g x)"
 by (simp only: if_distrib[of frontState]) wire
lemma D_case_prod [wired]:
 assumes "D A (\<lambda>x. f x (fst (p x)) (snd (p x)))"
 shows "D A (\<lambda>x. case p x of (a,b) \<Rightarrow> f x a b)"
 unfolding case_prod_beta by (rule assms)
lemma D_case_option [wired]:
 assumes "C A u" "D A z" "D A (\<lambda>s. f s (the (u s)))"
 shows "D A (\<lambda>s. case u s of None \<Rightarrow> z s | Some x \<Rightarrow> f s x)"
 by (rule builds_change[OF D_if[OF C_none[OF assms(1)] assms(2,3)]],
     rename_tac s, case_tac "u s") simp_all
lemma D_Let [wired]: "D A (\<lambda>x. f x (g x)) \<Longrightarrow> D A (\<lambda>x. let v=g x in f x v)"
 unfolding Let_def by assumption

section \<open>Extending the postfix piece stream\<close>

fun pieceCellsW where
 "pieceCellsW (Node v) = enc_span v @ [AddPiece]"
| "pieceCellsW (Run d k) =
   BeginWidth # replicate k IncWidth @ [EndWidth (mark d=42) (opens d) (closes d)]"

lemma stack_consW: "enc_stack (p#ps) = enc_stack ps @ pieceCellsW p"
 by (cases p) simp_all

lemma C_stack_consW [wired]:
 "C A (\<lambda>x. pieceCellsW (p x)) \<Longrightarrow> C A (\<lambda>x. enc_stack (ps x)) \<Longrightarrow>
  C A (\<lambda>x. enc_stack (p x#ps x))"
 unfolding stack_consW by wire

lemma C_piece_node [wired]:
 "C A (\<lambda>x. enc_span (v x)) \<Longrightarrow> C A (\<lambda>x. pieceCellsW (Node (v x)))"
 unfolding pieceCellsW.simps by wire

lemma C_text_cells [wired]: "C A xs \<Longrightarrow> C A (\<lambda>x. text_cells (xs x))"
proof -
 have eq: "text_cells ys = BeginText # map GlyphToken (rev ys)" for ys
    by (induction ys) simp_all
 show "C A xs \<Longrightarrow> C A (\<lambda>x. text_cells (xs x))" unfolding eq by wire
qed

lemma C_enc_plain [wired]: "C A xs \<Longrightarrow> C A (\<lambda>x. enc_span (Plain (xs x)))"
 unfolding enc_span.simps by wire
lemma C_enc_code [wired]: "C A xs \<Longrightarrow> C A (\<lambda>x. enc_span (InlineCode (xs x)))"
 unfolding enc_span.simps by wire
lemma C_enc_html [wired]: "C A xs \<Longrightarrow> C A (\<lambda>x. enc_span (InlineHTML (xs x)))"
 unfolding enc_span.simps by wire

lemma C_bool_tableW:
 assumes b: "C A b"
 shows "C A (\<lambda>s. f (b s::bool))"
 by (rule builds_change[OF C_if[OF b C_const[where a="f True"] C_const[where a="f False"]]],
     rename_tac s, case_tac "b s") simp_all

lemma C_enc_break [wired]: "C A b \<Longrightarrow> C A (\<lambda>s. enc_span (Break (b s)))"
 by (rule C_bool_tableW[where f="\<lambda>b. enc_span (Break b)"])

lemma C_widthW [wired]:
 assumes a: "C A a" and b: "C A b" and c: "C A c"
 shows "C A (\<lambda>s. EndWidth (a s) (b s) (c s))"
proof -
 have one: "C A (\<lambda>s. EndWidth i j (c s))" for i j by (rule C_bool_tableW[OF c])
 have two: "C A (\<lambda>s. EndWidth i (b s) (c s))" for i
   by (rule builds_change[OF C_if[OF b one[of i True] one[of i False]]],
       rename_tac s, case_tac "b s") simp_all
 show ?thesis by (rule builds_change[OF C_if[OF a two[of True] two[of False]]],
        rename_tac s, case_tac "a s") simp_all
qed

lemma D_pushPiece [wired]:
 "D A s \<Longrightarrow> C A (\<lambda>x. pieceCellsW (p x)) \<Longrightarrow> C A c \<Longrightarrow> C A xs \<Longrightarrow>
   D A (\<lambda>x. pushPiece (s x) (p x) (c x) (xs x))"
 unfolding pushPiece_def by wire

lemma D_emitI [wired]:
 "D A s \<Longrightarrow> C A (\<lambda>x. enc_span (v x)) \<Longrightarrow> C A c \<Longrightarrow> C A xs \<Longrightarrow>
   D A (\<lambda>x. emitI (s x) (v x) (c x) (xs x))"
 by (rule D_pushPiece, assumption, rule C_piece_node, assumption+)

section \<open>Plain text, spacing, delimiters and opening brackets\<close>

lemma C_runOfW [wired]:
 "C A c \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. runOf (c s) (xs s))"
 by (rule C_takeWhile[where p="(=)"]) wire+

lemma C_flank [wired]:
 "C A a \<Longrightarrow> C A b \<Longrightarrow> C A (\<lambda>s. flank t (a s) (b s))"
 unfolding flank_def by wire

lemma C_run_pieceW [wired]:
 "C A a \<Longrightarrow> C A c \<Longrightarrow> C A b \<Longrightarrow> C A n \<Longrightarrow> C A k \<Longrightarrow>
  C A (\<lambda>s. pieceCellsW (Run (classify t (a s) (c s) (b s) (n s)) (k s)))"
 unfolding classify_def Let_def pieceCellsW.simps delimiter.sel by wire

lemma D_plainStep [wired]:
 "D A s \<Longrightarrow> C A c \<Longrightarrow> C A cs \<Longrightarrow> D A (\<lambda>x. plainStep (s x) (c x) (cs x))"
 unfolding plainStep_def Let_def by wire

lemma D_spaceStep [wired]:
 "D A s \<Longrightarrow> C A xs \<Longrightarrow> D A (\<lambda>x. spaceStep (s x) (xs x))"
 unfolding spaceStep_def Let_def by wire

lemma D_markerStep [wired]:
 "D A s \<Longrightarrow> C A c \<Longrightarrow> C A xs \<Longrightarrow> D A (\<lambda>x. markerStep t (s x) (c x) (xs x))"
 unfolding markerStep_def Let_def by wire

lemma C_bracket_consW [wired]:
 "C A xs \<Longrightarrow> C A k \<Longrightarrow> C A img \<Longrightarrow> C A e \<Longrightarrow> C A (\<lambda>s. map bracketState (bs s)) \<Longrightarrow>
  C A (\<lambda>s. map bracketState (Bracket (xs s) (k s) (img s) (e s) # bs s))"
 unfolding list.map bracketState.simps by wire

lemma D_openBracket [wired]:
 "D A s \<Longrightarrow> C A img \<Longrightarrow> C A xs \<Longrightarrow> D A (\<lambda>x. openBracket (s x) (img x) (xs x))"
 unfolding openBracket_def Let_def by wire

section \<open>The backtick search\<close>

text \<open>Each iteration removes one scalar and puts one scalar onto a
reversed accumulator. The tick counter gains at most one unary unit.
Replacing line feed by space also has a fixed maximum cost.\<close>

type_synonym tickStateW = "glyphs \<times> nat \<times> nat \<times> glyphs"

definition tickStepW :: "tickStateW \<Rightarrow> glyphs reading + tickStateW" where
 "tickStepW u =
    (let xs=fst u; w=fst (snd u); k=fst (snd (snd u)); acc=snd (snd (snd u)) in
       case xs of
         [] \<Rightarrow> Inl (if k=w then Some (rev (drop k acc),[]) else None)
       | c#cs \<Rightarrow> (if c=tick then Inr (cs,w,Suc k,c#acc)
                  else if k=w then Inl (Some (rev (drop k acc),c#cs))
                  else Inr (cs,w,0,(if c=lf then sp else c)#acc)))"

definition ticksW :: "tickStateW \<Rightarrow> glyphs reading" where
 "ticksW u = seekTicks (fst u) (fst (snd u)) (fst (snd (snd u))) (snd (snd (snd u)))"

lemma tickStepW_result:
 "(case tickStepW u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> ticksW z) = ticksW u"
 unfolding tickStepW_def Let_def ticksW_def
 by (cases "fst u") (simp_all split: if_splits)

lemma tickStepW_less:
 "tickStepW u = Inr z \<Longrightarrow> length (fst z) < length (fst u)"
 by (auto simp: tickStepW_def Let_def split: if_splits list.splits)

lemma tickStepW_size:
 assumes h: "tickStepW u = Inr z"
 shows "costL (wire z) \<le> costL (wire u) + (2 + costL (wire sp))"
proof -
 obtain xs w k acc where u: "u=(xs,w,k,acc)" by (cases u) auto
 obtain c cs where xs: "xs = c#cs" using h by (cases xs) (auto simp: u tickStepW_def)
 show ?thesis using h
   by (auto simp: u xs tickStepW_def Let_def split: if_splits; arith)
qed

lemma C_ticksW: "C wire ticksW"
 by (rule C_tail_list[OF _ tickStepW_result tickStepW_less tickStepW_size])
    (unfold tickStepW_def Let_def, wire)

lemma C_seekTicks [wired]:
 assumes "C A xs" "C A w" "C A k" "C A acc"
 shows "C A (\<lambda>s. seekTicks (xs s) (w s) (k s) (acc s))"
 using C_comp[OF C_pair[OF assms(1) C_pair[OF assms(2) C_pair[OF assms(3,4)]]] C_ticksW]
 by (simp only: ticksW_def fst_conv snd_conv)

lemma C_padCode [wired]: "C A xs \<Longrightarrow> C A (\<lambda>s. padCode (xs s))"
proof -
 have trim: "butlast ys = rev (tl (rev ys))" for ys :: glyphs by (induction ys rule: rev_induct) simp_all
 show "C A xs \<Longrightarrow> C A (\<lambda>s. padCode (xs s))" unfolding padCode_def trim by wire
qed

lemma D_codeStep [wired]:
 "D A s \<Longrightarrow> C A xs \<Longrightarrow> D A (\<lambda>x. codeStep (s x) (xs x))"
 unfolding codeStep_def Let_def by wire

end
