theory Emphasis_Scan imports CommonMark_Lower.Paragraph_Rendering Emphasis_Resolution begin
hide_const (open) Paragraph_Rendering.a Paragraph_Rendering.b

interpretation G: emphasis_grid aa spc "mark True" "mark False" .

abbreviation lit1 where "lit1 c \<equiv> Node (Text [c])"
abbreviation op1 where "op1 b \<equiv> Delims (mark b) 1 True False"
abbreviation cl1 where "cl1 b \<equiv> Delims (mark b) 1 False True"

fun lhs where
  "lhs [] = []"
| "lhs (b#bs) = mark b # aa # spc # lhs bs"
fun rhs where
  "rhs [] = [spc,aa]"
| "rhs (b#bs) = spc # aa # mark b # rhs bs"
fun lp where
  "lp [] = []"
| "lp (b#bs) = op1 b # lit1 aa # lit1 spc # lp bs"
fun rp where
  "rp [] = [lit1 spc,lit1 aa]"
| "rp (b#bs) = lit1 spc # lit1 aa # cl1 b # rp bs"

definition pre where
  "pre x g = [lit1 aa,lit1 spc] @ lp (False#x) @ replicate g (lit1 aa)"
definition pieces where
  "pieces x g y = pre x g @ rp (rev y)"

lemma doc_eq: "G.doc x g y = [aa,spc] @ lhs (False#x) @ replicate g aa @ rhs (rev y)"
proof -
  have l: "lhs u = concat (map (\<lambda>b. [if b then mark True else mark False,aa,spc]) u)" for u
    by (induction u; simp split: if_splits)
  have r: "rhs u = concat (map (\<lambda>b. [spc,aa,if b then mark True else mark False]) u) @ [spc,aa]" for u
    by (induction u; simp split: if_splits)
  show ?thesis by (simp add: G.doc_def G.left_word_def G.right_word_def l r)
qed

definition scanned where
  "scanned q s ps \<longleftrightarrow> (\<forall>acc. cvi_runs [] q s acc [] (rev ps @ acc))"

lemma scan_step:
  assumes "\<And>acc. cvi_move [] q (c#r) acc [] (Some c,r,p#acc,[])"
      "scanned (Some c) r ps"
  shows "scanned q (c#r) (p#ps)"
  unfolding scanned_def
  by (intro allI; simp only: rev.simps append_assoc append_Cons append_Nil;
      rule cvi_runs.step[OF assms(1)]; use assms(2) in \<open>simp add: scanned_def\<close>)

lemmas lexsimps = cvi_move_Cons cvi_lex_def cvi_text_def cvi_defs cvi_head_def
  point_scalar_of scalar_valid_def horizontal_def Let_def

lemma scan_a: "scanned (Some aa) r ps \<Longrightarrow> scanned q (aa#r) (lit1 aa#ps)"
  by (rule scan_step) (simp_all add: lexsimps)
lemma scan_space: "scanned (Some spc) (aa#r) ps \<Longrightarrow> scanned q (spc#aa#r) (lit1 spc#ps)"
  by (rule scan_step) (simp_all add: lexsimps)
lemma scan_space_m: "scanned (Some spc) (mark b#r) ps \<Longrightarrow> scanned q (spc#mark b#r) (lit1 spc#ps)"
  by (rule scan_step) (simp_all add: lexsimps mark_def split: if_splits)
lemma scan_open:
  "scanned (Some (mark b)) (aa#r) ps \<Longrightarrow> scanned (Some spc) (mark b#aa#r) (op1 b#ps)"
  by (rule scan_step; cases b; simp add: lexsimps mark_def flanks[of True, unfolded mark_def, simplified] flanks[of False, unfolded mark_def, simplified])
lemma scan_close:
  "scanned (Some (mark b)) (spc#r) ps \<Longrightarrow> scanned (Some aa) (mark b#spc#r) (cl1 b#ps)"
  by (rule scan_step; cases b; simp add: lexsimps mark_def flanks[of True, unfolded mark_def, simplified] flanks[of False, unfolded mark_def, simplified])

lemma scan_rhs: "scanned q (rhs ys) (rp ys)"
proof (induction ys arbitrary: q)
  case Nil show ?case by (simp only: rhs.simps rp.simps; intro scan_space scan_a; simp add: scanned_def cvi_unwind_def)
next
  case (Cons b ys)
  obtain r where r: "rhs ys = spc#r" by (cases ys) auto
  show ?case unfolding rhs.simps rp.simps r
    by (intro scan_space scan_a scan_close; rule Cons.IH[unfolded r])
qed
lemma scan_gap:
  "scanned q (replicate g aa @ rhs ys) (replicate g (lit1 aa) @ rp ys)"
  by (induction g arbitrary: q; simp only: replicate.simps append.simps; intro scan_rhs scan_a; assumption)
lemma scan_lhs:
  "scanned (Some spc) (lhs xs @ aa # r) (lp xs @ ps)"
  if "scanned (Some spc) (aa#r) ps"
  using that
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons b xs)
  note ih = Cons.IH[OF Cons.prems]
  have step: "scanned (Some aa) (spc # (lhs xs @ aa # r)) (lit1 spc # (lp xs @ ps))"
  proof (cases xs)
    case Nil
    show ?thesis unfolding Nil lhs.simps append.simps by (rule scan_space, rule ih[unfolded Nil lhs.simps append.simps])
  next
    case (Cons u us)
    show ?thesis unfolding Cons lhs.simps append.simps by (rule scan_space_m, rule ih[unfolded Cons lhs.simps append.simps])
  qed
  show ?case by (simp only: lhs.simps lp.simps append.simps; rule scan_open; rule scan_a; rule step)
qed

lemma document_scan:
  "0<g \<Longrightarrow> scanned None (G.doc x g y) (pieces x g y)"
proof -
  assume "0<g"
  then obtain n where g: "g=Suc n" by (cases g) auto
  have h: "scanned (Some spc) (lhs (False#x) @ aa # (replicate n aa @ rhs (rev y)))
        (lp (False#x) @ lit1 aa # (replicate n (lit1 aa) @ rp (rev y)))"
    by (rule scan_lhs, rule scan_a, rule scan_gap)
  show ?thesis unfolding g doc_eq pieces_def pre_def
    by (simp only: append_assoc append.simps replicate.simps lhs.simps;
        rule scan_a; rule scan_space_m; rule h[unfolded lhs.simps append.simps])
qed

lemma document_scan_field:
  "0<g \<Longrightarrow> cvi_field [] (G.doc x g y) (cvi_merges (resolve_runs (pieces x g y)))"
  unfolding cvi_field_def
  by (intro exI[of _ "rev (pieces x g y)"] conjI; use document_scan[of g x y, unfolded scanned_def, rule_format, of "[]"] in auto)
end
