theory Span_Code
imports Bracket_Encoding
begin

section \<open>Postfix code for inline syntax and the live piece stack\<close>

text \<open>Tags construct the values immediately below them on a stack.
There are no pointers, indices or length fields. The only variable-sized
payloads are words of scalar tokens and unary residual run widths.\<close>

datatype span_cell = GlyphToken nat | BeginText | EndPlain | EndCode | EndHTML
  | EndBreak bool | EndEmph bool | EndDirect bool | EndIndirect bool
  | BeginNodes | AddNode | BeginStack | AddPiece | BeginWidth | IncWidth
  | EndWidth bool bool bool

definition span_alphabet :: "nat set \<Rightarrow> span_cell set" where
 "span_alphabet A = image GlyphToken A \<union>
  {BeginText,EndPlain,EndCode,EndHTML,BeginNodes,AddNode,BeginStack,AddPiece,BeginWidth,IncWidth}
  \<union> image EndBreak UNIV \<union> image EndEmph UNIV \<union> image EndDirect UNIV \<union> image EndIndirect UNIV
  \<union> image (\<lambda>(b,c,d). EndWidth b c d) UNIV"

lemma finite_span_alphabet: "finite A \<Longrightarrow> finite (span_alphabet A)"
 by (simp add: span_alphabet_def)

primrec text_cells :: "glyphs \<Rightarrow> span_cell list" where
 "text_cells [] = [BeginText]"
| "text_cells (c#cs) = text_cells cs @ [GlyphToken c]"

fun address_cells :: "bool \<Rightarrow> address \<Rightarrow> span_cell list" where
 "address_cells b (Direct (url,title)) = text_cells url @ text_cells title @ [EndDirect b]"
| "address_cells b (Indirect key) = text_cells key @ [EndIndirect b]"

primrec node_sequence :: "span_cell list list \<Rightarrow> span_cell list" where
 "node_sequence [] = [BeginNodes]"
| "node_sequence (c # cs) = node_sequence cs @ c @ [AddNode]"

primrec enc_span :: "inline \<Rightarrow> span_cell list" where
 "enc_span (Plain s) = text_cells s @ [EndPlain]"
| "enc_span (InlineCode s) = text_cells s @ [EndCode]"
| "enc_span (InlineHTML s) = text_cells s @ [EndHTML]"
| "enc_span (Break b) = [EndBreak b]"
| "enc_span (Emphasis b xs) = node_sequence (map enc_span xs) @ [EndEmph b]"
| "enc_span (Link b d xs) = node_sequence (map enc_span xs) @ address_cells b d"

definition enc_nodes where "enc_nodes xs = node_sequence (map enc_span xs)"

primrec enc_stack :: "stack \<Rightarrow> span_cell list" where
 "enc_stack [] = [BeginStack]"
| "enc_stack (p#ps) = enc_stack ps @
    (case p of Node v \<Rightarrow> enc_span v @ [AddPiece]
     | Run d k \<Rightarrow> BeginWidth # replicate k IncWidth @ [EndWidth (mark d = 42) (opens d) (closes d)])"

section \<open>A left inverse\<close>

datatype span_value = TextValue glyphs | NodeValue inline | NodesValue "inline list"
  | StackValue stack | WidthValue nat

primrec act_span :: "span_cell \<Rightarrow> span_value list \<Rightarrow> span_value list" where
 "act_span (GlyphToken c) vs =
    (case vs of TextValue xs # rest \<Rightarrow> TextValue (c#xs)#rest | _ \<Rightarrow> [])"
| "act_span BeginText vs = TextValue []#vs"
| "act_span EndPlain vs =
    (case vs of TextValue s # rest \<Rightarrow> NodeValue (Plain s)#rest | _ \<Rightarrow> [])"
| "act_span EndCode vs =
    (case vs of TextValue s # rest \<Rightarrow> NodeValue (InlineCode s)#rest | _ \<Rightarrow> [])"
| "act_span EndHTML vs =
    (case vs of TextValue s # rest \<Rightarrow> NodeValue (InlineHTML s)#rest | _ \<Rightarrow> [])"
| "act_span (EndBreak b) vs = NodeValue (Break b)#vs"
| "act_span (EndEmph b) vs =
    (case vs of NodesValue xs # rest \<Rightarrow> NodeValue (Emphasis b xs)#rest | _ \<Rightarrow> [])"
| "act_span (EndDirect b) vs =
    (case vs of TextValue title # TextValue url # NodesValue xs # rest \<Rightarrow>
       NodeValue (Link b (Direct (url,title)) xs)#rest | _ \<Rightarrow> [])"
| "act_span (EndIndirect b) vs =
    (case vs of TextValue key # NodesValue xs # rest \<Rightarrow>
       NodeValue (Link b (Indirect key) xs)#rest | _ \<Rightarrow> [])"
| "act_span BeginNodes vs = NodesValue []#vs"
| "act_span AddNode vs =
    (case vs of NodeValue v # NodesValue xs # rest \<Rightarrow> NodesValue (v#xs)#rest | _ \<Rightarrow> [])"
| "act_span BeginStack vs = StackValue []#vs"
| "act_span AddPiece vs =
    (case vs of NodeValue v # StackValue ps # rest \<Rightarrow> StackValue (Node v#ps)#rest | _ \<Rightarrow> [])"
| "act_span BeginWidth vs = WidthValue 0#vs"
| "act_span IncWidth vs =
    (case vs of WidthValue k # rest \<Rightarrow> WidthValue (Suc k)#rest | _ \<Rightarrow> [])"
| "act_span (EndWidth star l r) vs =
    (case vs of WidthValue k # StackValue ps # rest \<Rightarrow>
       StackValue (Run (Delim (if star then 42 else 95) k l r) k#ps)#rest | _ \<Rightarrow> [])"

lemma text_cells_inverse [simp]:
 "fold act_span (text_cells xs) vs = TextValue xs # vs"
 by (induction xs) (simp_all add: fold_append)

lemma address_cells_inverse [simp]:
 "fold act_span (address_cells b d) (NodesValue xs#vs) = NodeValue (Link b d xs)#vs"
 by (cases d) (auto simp: fold_append split: prod.splits)

lemma node_sequence_inverse:
 assumes ih: "\<And>x vs. x \<in> set xs \<Longrightarrow> fold act_span (enc_span x) vs = NodeValue x#vs"
 shows "fold act_span (node_sequence (map enc_span xs)) vs = NodesValue xs#vs"
 using ih by (induction xs) (simp_all add: fold_append)

lemma enc_span_inverse:
 "fold act_span (enc_span x) vs = NodeValue x#vs"
proof (induction x arbitrary: vs)
 case (Emphasis b xs)
 then show ?case by (simp add: fold_append node_sequence_inverse[OF Emphasis.IH])
next
 case (Link b d xs)
 then show ?case by (simp add: fold_append node_sequence_inverse[OF Link.IH])
qed (simp_all add: fold_append)

lemma enc_nodes_inverse:
 "fold act_span (enc_nodes xs) vs = NodesValue xs#vs"
 unfolding enc_nodes_def by (rule node_sequence_inverse) (rule enc_span_inverse)

theorem enc_nodes_inj: "enc_nodes xs = enc_nodes ys \<Longrightarrow> xs=ys"
 by (drule arg_cong[where f="\<lambda>w. fold act_span w []"]) (simp add: enc_nodes_inverse)

lemma width_inverse:
 "fold act_span (replicate n IncWidth) (WidthValue k#vs) = WidthValue (n+k)#vs"
 by (induction n arbitrary: k) simp_all

lemma enc_stack_inverse:
 assumes "\<forall>p\<in>set ps. run_canonical p"
 shows "fold act_span (enc_stack ps) vs = StackValue ps#vs"
 using assms
proof (induction ps)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 show ?case
 proof (cases p)
  case (Node v)
  with Cons show ?thesis by (simp add: fold_append enc_span_inverse)
 next
  case (Run d k)
  with Cons show ?thesis by (cases d) (auto simp: fold_append width_inverse simp del: fold_replicate)
 qed
qed

theorem enc_stack_inj:
 assumes "enc_stack ps = enc_stack qs" "\<forall>p\<in>set ps. run_canonical p" "\<forall>q\<in>set qs. run_canonical q"
 shows "ps = qs"
 using arg_cong[OF assms(1), where f="\<lambda>w. fold act_span w []"]
 by (simp add: enc_stack_inverse[OF assms(2)] enc_stack_inverse[OF assms(3)])

section \<open>Linear size\<close>

lemma length_text_cells [simp]: "length (text_cells xs) = length xs + 1"
 by (induction xs) simp_all

lemma length_address_cells: "length (address_cells b d) \<le> address_mass d + 3"
 by (cases d) (auto split: prod.splits)

lemma length_node_sequence:
 assumes ih: "\<And>x. x \<in> set xs \<Longrightarrow> length (enc_span x) + 1 \<le> 6 * span_mass x"
 shows "length (node_sequence (map enc_span xs)) \<le> 6 * nodes_mass xs + 1"
 using ih
proof (induction xs)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 have h: "length (enc_span x) + 1 \<le> 6 * span_mass x" by (rule Cons.prems) simp
 have t: "length (node_sequence (map enc_span xs)) \<le> 6 * nodes_mass xs + 1"
    by (rule Cons.IH) (rule Cons.prems, simp)
 show ?case using h t by (simp; arith)
qed

lemma length_enc_span: "length (enc_span x) + 1 \<le> 6 * span_mass x"
proof (induction x)
 case (Emphasis b xs)
 have h: "length (node_sequence (map enc_span xs)) \<le> 6 * nodes_mass xs + 1"
   by (rule length_node_sequence, rule Emphasis.IH, assumption)
 show ?case using h by (simp; arith)
next
 case (Link b d xs)
 have h: "length (node_sequence (map enc_span xs)) \<le> 6 * nodes_mass xs + 1"
   by (rule length_node_sequence, rule Link.IH, assumption)
 show ?case using h length_address_cells[of b d] by (simp; arith)
qed (simp; arith)+

theorem length_enc_nodes: "length (enc_nodes xs) \<le> 6 * nodes_mass xs + 1"
 unfolding enc_nodes_def by (rule length_node_sequence) (rule length_enc_span)

theorem length_enc_stack: "length (enc_stack ps) \<le> 6 * stack_mass ps + 1"
proof (induction ps)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 show ?case
 proof (cases p)
  case (Node v)
  with Cons.IH length_enc_span[of v] show ?thesis by (simp; arith)
 next
  case (Run d k)
  with Cons.IH show ?thesis by (simp; arith)
 qed
qed

section \<open>Finite alphabet\<close>

fun address_letters :: "address \<Rightarrow> nat set" where
 "address_letters (Direct (url,title)) = set url \<union> set title"
| "address_letters (Indirect key) = set key"

primrec span_letters :: "inline \<Rightarrow> nat set" where
 "span_letters (Plain s) = set s"
| "span_letters (InlineCode s) = set s"
| "span_letters (InlineHTML s) = set s"
| "span_letters (Break b) = {}"
| "span_letters (Emphasis b xs) = \<Union> (set (map span_letters xs))"
| "span_letters (Link b d xs) = address_letters d \<union> \<Union> (set (map span_letters xs))"

fun piece_letters :: "piece \<Rightarrow> nat set" where
 "piece_letters (Node v) = span_letters v"
| "piece_letters (Run d k) = {mark d}"

abbreviation nodes_letters where "nodes_letters xs \<equiv> \<Union> (set (map span_letters xs))"
abbreviation stack_letters where "stack_letters ps \<equiv> \<Union> (set (map piece_letters ps))"

lemma width_tag [simp]:
 "EndWidth b c d \<in> image (\<lambda>(b,c,d). EndWidth b c d) UNIV"
 by (rule image_eqI[where x="(b,c,d)"]) simp_all

lemma tag_cells [simp]:
 "BeginText \<in> span_alphabet A" "EndPlain \<in> span_alphabet A"
 "EndCode \<in> span_alphabet A" "EndHTML \<in> span_alphabet A"
 "BeginNodes \<in> span_alphabet A" "AddNode \<in> span_alphabet A"
 "BeginStack \<in> span_alphabet A" "AddPiece \<in> span_alphabet A"
 "BeginWidth \<in> span_alphabet A" "IncWidth \<in> span_alphabet A"
 "EndBreak b \<in> span_alphabet A" "EndEmph b \<in> span_alphabet A"
 "EndDirect b \<in> span_alphabet A" "EndIndirect b \<in> span_alphabet A"
 "EndWidth b c d \<in> span_alphabet A"
 "GlyphToken x \<in> span_alphabet A \<longleftrightarrow> x \<in> A"
 by (auto simp: span_alphabet_def)

lemma text_cells_alphabet:
 "set xs \<subseteq> A \<Longrightarrow> set (text_cells xs) \<subseteq> span_alphabet A"
 by (induction xs) auto

lemma address_cells_alphabet:
 assumes h: "address_letters d \<subseteq> A"
 shows "set (address_cells b d) \<subseteq> span_alphabet A"
proof (cases d)
 case (Direct q)
 with h show ?thesis by (cases q) (simp add: text_cells_alphabet)
next
 case (Indirect key)
 with h show ?thesis by (simp add: text_cells_alphabet)
qed

lemma node_sequence_alphabet:
 assumes ih: "\<And>x. x \<in> set xs \<Longrightarrow> span_letters x \<subseteq> A \<Longrightarrow> set (enc_span x) \<subseteq> span_alphabet A"
     and a: "nodes_letters xs \<subseteq> A"
 shows "set (node_sequence (map enc_span xs)) \<subseteq> span_alphabet A"
 using ih a
proof (induction xs)
 case Nil
 then show ?case by simp
next
 case (Cons x xs)
 have a: "span_letters x \<subseteq> A" "nodes_letters xs \<subseteq> A"
   using Cons.prems(2) by simp_all
 have h: "set (enc_span x) \<subseteq> span_alphabet A"
   by (rule Cons.prems(1)[OF _ a(1)]) simp
 have t: "set (node_sequence (map enc_span xs)) \<subseteq> span_alphabet A"
   by (rule Cons.IH[OF _ a(2)], rule Cons.prems(1)) simp_all
 show ?case by (simp add: h t)
qed

lemma enc_span_alphabet:
 assumes h: "span_letters x \<subseteq> A"
 shows "set (enc_span x) \<subseteq> span_alphabet A"
 using h
proof (induction x)
 case (Emphasis b xs)
 have c: "nodes_letters xs \<subseteq> A" using Emphasis.prems by simp
 have h: "set (node_sequence (map enc_span xs)) \<subseteq> span_alphabet A"
   by (rule node_sequence_alphabet[OF _ c], rule Emphasis.IH) assumption+
 show ?case by (simp add: h)
next
 case (Link b d xs)
 have c: "nodes_letters xs \<subseteq> A" "address_letters d \<subseteq> A" using Link.prems by simp_all
 have h: "set (node_sequence (map enc_span xs)) \<subseteq> span_alphabet A"
   by (rule node_sequence_alphabet[OF _ c(1)], rule Link.IH) assumption+
 show ?case by (simp add: h address_cells_alphabet[OF c(2)])
qed (simp_all add: text_cells_alphabet)

theorem enc_nodes_alphabet:
 "nodes_letters xs \<subseteq> A \<Longrightarrow> set (enc_nodes xs) \<subseteq> span_alphabet A"
 unfolding enc_nodes_def by (rule node_sequence_alphabet) (rule enc_span_alphabet, assumption, assumption)

theorem enc_stack_alphabet:
 assumes h: "stack_letters ps \<subseteq> A"
 shows "set (enc_stack ps) \<subseteq> span_alphabet A"
 using h
proof (induction ps)
 case Nil
 then show ?case by simp
next
 case (Cons p ps)
 have a: "piece_letters p \<subseteq> A" "stack_letters ps \<subseteq> A"
    using Cons.prems by simp_all
 have rest: "set (enc_stack ps) \<subseteq> span_alphabet A" by (rule Cons.IH[OF a(2)])
 show ?case
 proof (cases p)
  case (Node v)
  have "span_letters v \<subseteq> A" using a(1) by (simp add: Node)
  then show ?thesis by (simp add: rest Node enc_span_alphabet)
 next
  case (Run d k)
  show ?thesis by (simp add: rest Run set_replicate_conv_if split: if_splits)
 qed
qed

end
