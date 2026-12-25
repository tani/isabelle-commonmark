theory Bracket_Stack_Grouping
  imports CommonMark_Grammar.Bracket_Stack CommonMark_Lexical.Delimiter_Stack_Relation
begin

section \<open>Balanced open brackets and their intervening piece intervals\<close>

inductive grouped :: "references \<Rightarrow> piece list \<Rightarrow> cvi_bracket list \<Rightarrow> b_cell list \<Rightarrow> bool" for rs where
  root: "pieces_on rs (rev acc) w \<Longrightarrow> grouped rs acc [] (b_word w)"
| nested: "pieces_on rs (rev acc) w \<Longrightarrow> grouped rs par st zs \<Longrightarrow>
    grouped rs acc (Bracket img act src par # st) (b_word w @ BO img act # zs)"

lemma empty_group: "grouped rs [] [] []"
  using grouped.root[where rs=rs and acc="[]" and w="[]"] pieces_on.nil by simp

lemma grouped_add:
  "grouped rs acc st zs \<Longrightarrow> pieces_on rs ps w \<Longrightarrow> grouped rs (rev ps @ acc) st (b_word w @ zs)"
proof (induction rule: grouped.induct)
  case (root acc z)
  show ?case using grouped.root[of rs "rev ps @ acc" "z@w"] pieces_append[OF root.hyps root.prems] by simp
next
  case (nested acc z par st ys img act src)
  have g: "pieces_on rs (rev (rev ps @ acc)) (z @ w)" using pieces_append[OF nested.hyps(1) nested.prems] by simp
  show ?case using grouped.nested[OF g nested.hyps(2), where img=img and act=act and src=src] by simp
qed

lemma grouped_open:
  "grouped rs acc st zs \<Longrightarrow> grouped rs [] (Bracket img True src acc # st) (BO img True # zs)"
  using grouped.nested[where rs=rs and acc="[]" and w="[]" and par=acc and st=st and zs=zs and img=img and act=True and src=src]
    pieces_on.nil by simp

lemma grouped_deact:
  "grouped rs acc st zs \<Longrightarrow> grouped rs acc (map cvi_deact st) (map b_off zs)"
proof (induction rule: grouped.induct)
  case root then show ?case by (simp add: comp_def grouped.root)
next
  case (nested acc z par st ys img act src)
  show ?case using grouped.nested[OF nested.hyps(1) nested.IH, where img=img and act="img \<and> act" and src=src]
    by (simp add: cvi_deact_def comp_def)
qed

lemma grouped_link:
  assumes par: "grouped rs par st zs" and p: "paints rs v [a]"
  shows "grouped rs (Node a # par) (if img then st else map cvi_deact st)
    (b_word (finished v) @ (if img then zs else map b_off zs))"
proof -
  have g: "grouped rs par (if img then st else map cvi_deact st) (if img then zs else map b_off zs)"
    by (cases img; simp add: par grouped_deact)
  show ?thesis using grouped_add[OF g pieces_on.node[OF p pieces_on.nil]] by simp
qed

lemma literal_pieces: "pieces_on rs [cvi_text [c]] [b_lit c]"
  using pieces_on.node[OF paints_literal[of rs "[c]"] pieces_on.nil] by (simp add: cvi_text_def)

lemma opener_pieces: "pieces_on rs (cvi_opener img) (b_opener img)"
  using pieces_append[OF literal_pieces[of rs cvi_bang] literal_pieces[of rs cvi_lbr]] literal_pieces[of rs cvi_lbr]
  by (cases img; simp add: cvi_opener_def cvi_defs)

lemma grouped_fail:
  assumes g: "grouped rs par st zs" and p: "pieces_on rs (rev acc) w"
  shows "grouped rs ((cvi_text [cvi_rbr] # acc) @ rev (cvi_opener img) @ par) st
    (b_word (b_opener img @ w @ [b_lit (scalar_of 93)]) @ zs)"
  using grouped_add[OF g pieces_append[OF opener_pieces[where img=img] pieces_append[OF p literal_pieces[where c=cvi_rbr]]]]
  by (simp add: cvi_defs)

lemma b_flat_piece [simp]: "concat (map b_flat (b_word w)) = rev w"
  by (induction w; simp_all)

lemma grouped_finish:
  "grouped rs acc st zs \<Longrightarrow> pieces_on rs (rev (cvi_unwind acc st)) (b_flatten zs)"
proof (induction rule: grouped.induct)
  case root then show ?case by (simp add: cvi_unwind_def del: map_map split del: if_split)
next
  case (nested acc z par st ys img act src)
  show ?case using pieces_append[OF nested.IH pieces_append[OF opener_pieces[where img=img] nested.hyps(1)]]
    by (simp add: cvi_unwind_def del: map_map split del: if_split)
qed

end
