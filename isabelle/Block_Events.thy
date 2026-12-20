theory Block_Events
imports Leaf_Space
begin

section \<open>Linear stream of block events\<close>

text \<open>Keep the ordered block boundaries while changing just the arguments
of paragraphs and headings. The stream supports a left-to-right pass with
one active scanner, irrespective of block nesting.\<close>

datatype tagB = ParaT | HeadT nat | RuleT | CodeT | RawT | QuoteT
 | ListT "nat option" bool | MoreT | EndT | LetterT nat
type_synonym 'a event = "tagB + 'a"

fun chunks :: "'a event list list \<Rightarrow> 'a event list" where
 "chunks [] = [Inl EndT]"
| "chunks (w#ws) = Inl MoreT # w @ chunks ws"

definition textB :: "glyphs \<Rightarrow> 'a event list" where
 "textB xs = map (\<lambda>c. Inl (LetterT c)) xs @ [Inl EndT]"

primrec events :: "'a blockNode \<Rightarrow> 'a event list" where
 "events (Paragraph x) = [Inl ParaT,Inr x]"
| "events (Header k x) = [Inl (HeadT k),Inr x]"
| "events Thematic = [Inl RuleT]"
| "events (CodeBlock a b) = Inl CodeT # textB a @ textB b"
| "events (RawBlock a) = Inl RawT # textB a"
| "events (Quote bs) = Inl QuoteT # chunks (map events bs)"
| "events (Listing k t bss) = Inl (ListT k t) # chunks (map chunks (map (map events) bss))"

definition streamB where "streamB bs = chunks (map events bs)"
lemma prefix_text [simp]:
 "(textB xs @ u = textB ys @ v) \<longleftrightarrow> (xs=ys \<and> u=v)"
 unfolding textB_def
proof (induction xs arbitrary: ys)
 case Nil
 then show ?case by (cases ys) simp_all
next
 case (Cons c cs)
 then show ?case by (cases ys) (simp_all add: conj_assoc)
qed

definition prefix_code where
 "prefix_code f x \<longleftrightarrow> (\<forall>y u v. f x @ u = f y @ v \<longrightarrow> x=y \<and> u=v)"

lemma chunks_prefix:
 assumes h: "\<And>x. x\<in>set xs \<Longrightarrow> prefix_code f x"
 shows "prefix_code (\<lambda>w. chunks (map f w)) xs"
 unfolding prefix_code_def
proof (intro allI impI)
 fix ys u v
 show "chunks (map f xs) @ u = chunks (map f ys) @ v \<Longrightarrow> xs=ys \<and> u=v"
 using h
 proof (induction xs arbitrary: ys)
  case Nil
  then show ?case by (cases ys) auto
 next
  case (Cons x xs)
  show ?case
  proof (cases ys)
   case Nil
   with Cons.prems show ?thesis by simp
  next
   case (Cons y zs)
   have p: "prefix_code f x" by (rule Cons.prems(2)) simp
   have a: "x=y \<and> chunks (map f xs) @ u = chunks (map f zs) @ v"
    using p[unfolded prefix_code_def] Cons.prems(1) Cons by (simp; blast)
   have "xs=zs \<and> u=v"
     by (rule Cons.IH[OF a[THEN conjunct2]]) (auto intro: Cons.prems(2))
   with Cons a show ?thesis by simp
  qed
 qed
qed

lemma events_prefix: "prefix_code events b"
proof (induction b)
 case (Quote bs)
 have h: "prefix_code (\<lambda>w. chunks (map events w)) bs"
   by (rule chunks_prefix) (auto intro: Quote.IH)
 show ?case unfolding prefix_code_def
  proof (intro allI impI)
  fix y u v
  assume "events (Quote bs) @ u = events y @ v"
  then show "Quote bs = y \<and> u=v" by (cases y) (auto dest: h[unfolded prefix_code_def, rule_format])
 qed
next
 case (Listing st tight bss)
 have h: "prefix_code (\<lambda>w. chunks (map (\<lambda>u. chunks (map events u)) w)) bss"
   by (rule chunks_prefix, rule chunks_prefix) (auto intro: Listing.IH)
 show ?case unfolding prefix_code_def
  proof (intro allI impI)
  fix y u v
  assume "events (Listing st tight bss) @ u = events y @ v"
  then show "Listing st tight bss = y \<and> u=v" by (cases y) (auto simp: comp_def dest: h[unfolded prefix_code_def, rule_format])
 qed
qed (unfold prefix_code_def, (intro allI impI, case_tac y, simp_all)+)

lemma stream_injective: "streamB bs = streamB cs \<Longrightarrow> bs=cs"
proof -
 have p: "prefix_code streamB bs"
   unfolding streamB_def[abs_def] by (rule chunks_prefix) (rule events_prefix)
 assume "streamB bs = streamB cs"
 then have "streamB bs @ [] = streamB cs @ []" by simp
 then show "bs=cs" using p unfolding prefix_code_def by blast
qed

abbreviation onText where "onText f \<equiv> map_sum id f"
lemma onText_text [simp]: "map (onText f) (textB xs) = textB xs"
 by (simp add: textB_def comp_def)
lemma onText_chunks:
 "map (onText f) (chunks ws) = chunks (map (map (onText f)) ws)"
 by (induction ws) simp_all

lemma onText_left: "onText f (Inl a) = Inl a" by simp
lemma onText_events:
 "map (onText f) (events b) = events (map_blockNode f b)"
proof (induction b)
 case (Quote bs)
 have "map (map (onText f)) (map events bs) = map events (map (map_blockNode f) bs)"
    by (simp only: map_map, rule map_cong) (auto intro: Quote.IH)
 then show ?case by (simp only: events.simps blockNode.map list.map onText_chunks onText_left)
next
 case (Listing k t bss)
 have a: "map (onText f) (chunks (map events bs)) = chunks (map events (map (map_blockNode f) bs))"
   if "bs\<in>set bss" for bs
 proof -
  have "map (map (onText f)) (map events bs) = map events (map (map_blockNode f) bs)"
   by (simp only: map_map, rule map_cong) (auto intro: Listing.IH[OF that])
  then show ?thesis by (simp only: onText_chunks)
 qed
 have "map (map (onText f)) (map chunks (map (map events) bss)) =
   map chunks (map (map events) (map (map (map_blockNode f)) bss))"
   by (simp only: map_map, rule map_cong) (auto simp: comp_def a)
 then show ?case by (simp only: events.simps blockNode.map list.map onText_chunks onText_left)
qed (simp_all add: textB_def comp_def)

theorem stream_build:
 "streamB (map (buildTree t ks) bs) = map (onText (inlines t ks)) (streamB bs)"
 unfolding streamB_def by (simp only: onText_chunks map_map comp_def onText_events buildTree_def)
end
