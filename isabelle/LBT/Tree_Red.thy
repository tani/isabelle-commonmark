theory Tree_Red
imports Tree_Step Tree_Finite
begin

section \<open>A tree representation for emphasis reduction\<close>

abbreviation tokensL where "tokensL t \<equiv> listL (symbolL (span_alphabet (ref_chars t)))"
abbreviation widthTree where "widthTree k \<equiv> listL (\<lambda>_. NilL) (replicate k ())"
abbreviation delimSetL where "delimSetL \<equiv> {d. small_d d}"
abbreviation delimL where "delimL \<equiv> symbolL delimSetL"

lemma delimSet_finite: "finite delimSetL"
proof -
 let ?A = "(\<lambda>(m,k,a,b). Delim m k a b) ` ({42,95} \<times> {..<3} \<times> UNIV \<times> UNIV)"
 have sub: "delimSetL \<subseteq> ?A"
   by (rule subsetI, rename_tac d, case_tac d, auto simp: small_d_def image_iff)
 show ?thesis by (rule finite_subset[OF sub]) simp
qed

lemma width_zero [simp]: "widthTree 0 = NilL" by simp
lemma width_suc [simp]: "widthTree (Suc n) = doneL (widthTree n)" by simp

fun pieceL where
 "pieceL t (Node v) = PairL NilL (tokensL t (enc_span v))"
| "pieceL t (Run d k) = PairL (doneL (delimL d)) (widthTree k)"
abbreviation stackL where "stackL t \<equiv> listL (pieceL t)"
abbreviation bodyL where "bodyL t vs \<equiv> tokensL t (enc_nodes vs)"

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

fun redEndL where
 "redEndL (RFinish ps acc) = acc"
| "redEndL _ = []"

definition redActionL where
 "redActionL t s = (case red_next s of None \<Rightarrow> doneL (bodyL t (redEndL s))
                     | Some u \<Rightarrow> moreL (redDataL t u))"

lemma builds_change:
 assumes "builds P A B" "\<And>x. P x \<Longrightarrow> B x = C x"
 shows "builds P A C"
 by (rule builds_cong[OF assms(1), where f=id]) (simp_all add: assms(2))

end
