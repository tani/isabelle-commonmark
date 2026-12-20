theory Inline_Alphabet
imports Span_Code Reference_Encoding Inline_Space Reduction_Space
begin

section \<open>The character alphabet is fixed across all inline reductions\<close>

abbreviation valid_stack where "valid_stack A ps \<equiv> stack_letters ps \<subseteq> A"
abbreviation valid_nodes where "valid_nodes A vs \<equiv> nodes_letters vs \<subseteq> A"

lemma literal_letters: "piece_letters p \<subseteq> A \<Longrightarrow> span_letters (literalPiece p) \<subseteq> A"
 by (cases p) auto

fun red_letters :: "nat set \<Rightarrow> reduction \<Rightarrow> bool" where
 "red_letters A (RScan ps todo) = (valid_stack A ps \<and> valid_stack A todo)"
| "red_letters A (RClose n b k ps todo) = (mark b \<in> A \<and> valid_stack A ps \<and> valid_stack A todo)"
| "red_letters A (RFind n b k ps todo rs acc) = (mark b \<in> A \<and> valid_stack A ps \<and>
     valid_stack A todo \<and> valid_stack A rs \<and> valid_nodes A acc)"
| "red_letters A (RFinish ps acc) = (valid_stack A ps \<and> valid_nodes A acc)"

lemma red_letters_next:
 "red_letters A s \<Longrightarrow> red_next s = Some t \<Longrightarrow> red_letters A t"
 apply (induction s rule: red_next.induct)
 apply (auto simp: found_run_def Let_def split: if_splits)
 by (blast dest: literal_letters)

lemma red_letters_keep:
 "red_steps B s u \<Longrightarrow> red_letters A s \<Longrightarrow> red_letters A u"
 by (induction rule: red_steps.induct) (blast intro: red_letters_next)+

lemma reduce_letters: "valid_stack A ps \<Longrightarrow> valid_nodes A (resolveRuns ps)"
proof -
 assume h: "valid_stack A ps"
 have c: "piece_letters (compact_piece p) = piece_letters p" for p by (cases p) simp_all
 have m: "stack_letters (map compact_piece ps) = stack_letters ps"
   by (induction ps) (simp_all add: c)
 have init: "red_letters A (RScan [] (rev (map compact_piece ps)))"
   proof -
   have e: "stack_letters (rev (map compact_piece ps)) = stack_letters (map compact_piece ps)"
      by (simp only: rev_map[symmetric] set_rev)
   show ?thesis by (simp only: red_letters.simps e m h) (simp add: h)
  qed
 from red_letters_keep[OF reduction_execution init] show ?thesis by simp
qed

section \<open>Alphabet preservation at every scanner step\<close>

fun raw_chars :: "bracket \<Rightarrow> nat set" where
 "raw_chars (Bracket raw k img stamp) = set raw"
definition live_chars :: "tables \<Rightarrow> scanner \<Rightarrow> bool" where
 "live_chars t s \<longleftrightarrow> valid_stack (ref_chars t) (pieces s) \<and>
           (\<forall>b\<in>set (brackets s). raw_chars b \<subseteq> ref_chars t)"

lemma ref_const: "c \<le> 1114111 \<Longrightarrow> c \<in> ref_chars t"
 by (rule subsetD[OF ref_chars_unicode]) simp

lemma live_push:
 "live_chars t s \<Longrightarrow> piece_letters p \<subseteq> ref_chars t \<Longrightarrow> live_chars t (pushPiece s p c ys)"
 by (simp add: live_chars_def pushPiece_def)

lemma live_open:
 "live_chars t s \<Longrightarrow> valid_ref_word t xs \<Longrightarrow> live_chars t (openBracket s img xs)"
 by (cases img) (auto simp: live_chars_def openBracket_def Let_def intro: ref_const)

lemma ref_link_letters:
 "linkEnd t ks raw xs = Some ((d,c),ys) \<Longrightarrow> valid_ref_word t raw \<Longrightarrow>
      valid_ref_word t xs \<Longrightarrow> address_letters d \<subseteq> ref_chars t"
 by (drule (2) ref_linkEnd_chars) (auto split: address.splits prod.splits)

lemma stack_take_letters: "valid_stack A ps \<Longrightarrow> valid_stack A (take n ps)"
 by (auto dest: in_set_takeD)
lemma stack_drop_letters: "valid_stack A ps \<Longrightarrow> valid_stack A (drop n ps)"
 by (auto dest: in_set_dropD)

lemma live_close:
 assumes h: "live_chars t s" and cs: "valid_ref_word t xs"
 shows "live_chars t (closeBracket t ks s xs)"
proof -
 have stk: "valid_stack (ref_chars t) (pieces s)"
    and bs: "\<forall>b\<in>set (brackets s). raw_chars b \<subseteq> ref_chars t"
    using h unfolding live_chars_def by auto
 have rs: "valid_nodes (ref_chars t) (resolveRuns (take n (pieces s)))" for n
    by (rule reduce_letters[OF stack_take_letters[OF stk]])
 have dr: "valid_stack (ref_chars t) (drop n (pieces s))" for n
    by (rule stack_drop_letters[OF stk])
 have liter: "live_chars t (emitI s (Plain [93]) 93 xs)"
    by (rule live_push[OF h]) (auto intro: ref_const)
 show ?thesis
 proof (cases "brackets s")
  case Nil then show ?thesis by (simp add: closeBracket_def liter)
 next
  case (Cons b older)
  obtain raw k img stamp where e: "b=Bracket raw k img stamp" by (cases b)
  have raw: "valid_ref_word t raw" and older: "\<forall>b\<in>set older. raw_chars b \<subseteq> ref_chars t"
    using bs by (simp_all add: Cons e)
  have unlinked: "live_chars t (Scan xs 93 (Node (Plain [93])#pieces s) (Suc (heightI s)) older (epoch s))"
    using stk older by (auto simp: live_chars_def intro: ref_const)
  have linked: "live_chars t (Scan ys c (Node (Link img d (resolveRuns (take n (pieces s))))
                 # drop m (pieces s)) q older r)" if a: "linkEnd t ks raw xs = Some ((d,c),ys)" for ys c d n m q r img
     using ref_link_letters[OF a raw cs] rs[of n] dr[of m] older by (auto simp: live_chars_def)
  show ?thesis
    by (auto simp: closeBracket_def Cons e Let_def unlinked split: if_splits option.splits prod.splits; rule linked; assumption)
 qed
qed

lemma live_plain: "live_chars t s \<Longrightarrow> valid_ref_word t (c#cs) \<Longrightarrow> live_chars t (plainStep s c cs)"
 unfolding plainStep_def Let_def
 by (rule live_push; auto dest: set_takeWhileD)

lemma live_marker: "live_chars t s \<Longrightarrow> c \<in> ref_chars t \<Longrightarrow> live_chars t (markerStep t s c xs)"
 unfolding markerStep_def Let_def
 by (rule live_push; simp add: classify_def Let_def)

lemma seek_letters:
 "seekTicks xs w k acc = Some (body,ys) \<Longrightarrow> valid_ref_word t xs \<Longrightarrow>
     valid_ref_word t acc \<Longrightarrow> valid_ref_word t body"
proof (induction xs arbitrary: k acc)
 case Nil
 have h: "valid_ref_word t (drop k acc)" by (rule subset_trans[OF set_drop_subset Nil.prems(3)])
 have z: "body = rev (drop k acc)" using Nil.prems(1) by (auto split: if_splits)
 show ?case by (simp add: z h)
next
 case (Cons c cs)
 have ok: "valid_ref_word t cs" "valid_ref_word t (c#acc)" using Cons.prems(2,3) by auto
 have ok': "valid_ref_word t ((if c=lf then sp else c)#acc)" using ok by (auto intro: ref_const)
 show ?case
 proof (cases "c=tick")
  case True
  have a: "seekTicks cs w (k+1) (c#acc) = Some (body,ys)" using True Cons.prems(1) by simp
  show ?thesis by (rule Cons.IH[OF a ok(1) ok(2)])
 next
  case False
  show ?thesis
  proof (cases "k=w")
   case True
   have h: "valid_ref_word t (drop k acc)" by (rule subset_trans[OF set_drop_subset Cons.prems(3)])
   have z: "body = rev (drop k acc)" using False True Cons.prems(1) by simp
   show ?thesis by (simp add: z h)
  next
   case False
   have a: "seekTicks cs w 0 ((if c=lf then sp else c)#acc) = Some (body,ys)"
      using False \<open>c\<noteq>tick\<close> Cons.prems(1) by simp
   show ?thesis by (rule Cons.IH[OF a ok(1) ok'])
  qed
 qed
qed

lemma live_code:
 assumes h: "live_chars t s" and xs: "valid_ref_word t xs"
 shows "live_chars t (codeStep s xs)"
proof -
 let ?ticks = "runOf tick xs"
 let ?w = "length ?ticks"
 let ?ys = "drop ?w xs"
 have ct: "valid_ref_word t ?ticks" using xs by (auto dest!: set_takeWhileD)
 have cr: "valid_ref_word t ?ys" by (rule subset_trans[OF set_drop_subset xs])
 show ?thesis
 proof (cases "seekTicks ?ys ?w 0 []")
  case None
  have "live_chars t (emitI s (Plain ?ticks) tick ?ys)"
    by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps ct)
  then show ?thesis by (simp add: codeStep_def Let_def None)
 next
  case (Some pair)
  obtain body ys where e: "pair=(body,ys)" by (cases pair)
  have a: "seekTicks ?ys ?w 0 [] = Some (body,ys)" using Some e by simp
  have b: "valid_ref_word t body" by (rule seek_letters[OF a cr]) simp
  have p: "valid_ref_word t (padCode body)"
     using b by (cases body) (auto simp: padCode_def split: if_splits dest: in_set_butlastD)
  have "live_chars t (emitI s (InlineCode (padCode body)) tick ys)"
    by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps p)
  then show ?thesis by (simp add: codeStep_def Let_def a)
 qed
qed

lemma live_space:
 assumes h: "live_chars t s" and xs: "valid_ref_word t xs"
 shows "live_chars t (spaceStep s xs)"
proof -
 have a: "valid_ref_word t (runOf sp xs)" using xs by (auto dest!: set_takeWhileD)
 have lit: "live_chars t (emitI s (Plain (runOf sp xs)) sp ys)" for ys
   by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps a)
 have br: "live_chars t (emitI s (Break b) lf ys)" for b ys by (rule live_push[OF h]) simp
 show ?thesis unfolding spaceStep_def Let_def
   by (simp add: lit br split: if_split)
qed

lemma auto_letters:
 assumes xs: "valid_ref_word t cs" and h: "autoLink cs = Some ((url,body),ys)"
 shows "valid_ref_word t url \<and> valid_ref_word t body"
proof -
 let ?b = "takeWhile (\<lambda>c. 32<c \<and> \<not> has [60,62,127] c) cs"
 have b: "valid_ref_word t ?b" using xs by (auto dest!: set_takeWhileD)
 have a: "body=?b \<and> (url=?b \<or> url=ascii ''mailto:'' @ ?b)"
   using h by (auto simp: autoLink_def Let_def split: if_splits)
 have char_ok: "nat_of_char c \<le> 1114111" for c unfolding nat_of_char_def using nat_of_char_less_256[of c] by arith
 have m: "valid_ref_word t (ascii ''mailto:'')"
    by (rule subset_trans[OF _ ref_chars_unicode]) (simp add: ascii_def char_ok)
 show ?thesis using a b m by auto
qed

lemma live_angle:
 assumes h: "live_chars t s" and cs: "valid_ref_word t cs"
 shows "live_chars t (angleStep s cs)"
proof -
 have w: "valid_ref_word t (60#cs)" using cs by (auto intro: ref_const)
 have plain: "live_chars t (plainStep s 60 cs)" by (rule live_plain[OF h w])
 have html: "live_chars t (emitI s (InlineHTML (take n (60#cs))) 62 ys)" for n ys
   by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps; rule subset_trans[OF set_take_subset w])
 have link: "live_chars t (emitI s (Link False (Direct (url,[])) [Plain body]) 62 ys)"
   if "autoLink cs = Some ((url,body),ys)" for url body ys
   by (rule live_push[OF h]) (use auto_letters[OF cs that] in auto)
 show ?thesis by (auto simp: angleStep_def plain html split: option.splits prod.splits intro: link)
qed

lemma live_next:
 assumes h: "live_chars t s" and w: "valid_ref_word t (c#cs)"
 shows "live_chars t (nextInline t ks s c cs)"
proof -
 have cs: "valid_ref_word t cs" and c: "c\<in>ref_chars t" using w by auto
 have a: "at0 cs \<in> ref_chars t" using cs by (cases cs) (auto intro: ref_const)
 have escape: "live_chars t (emitI s (Break True) lf (dropWhile horizontal (tl cs)))"
   by (rule live_push[OF h]) simp
 have punct: "live_chars t (emitI s (Plain [at0 cs]) (at0 cs) (tl cs))"
   by (rule live_push[OF h]) (simp add: a)
 have plain: "live_chars t (plainStep s c cs)" by (rule live_plain[OF h w])
 have ep: "live_chars t (emitI s (Plain v) 59 ys)" if "entity t cs = Some (v,ys)" for v ys
   by (rule live_push[OF h]) (simp only: piece_letters.simps span_letters.simps ref_entity_chars[OF that])
 have ent: "live_chars t (case entity t cs of None \<Rightarrow> plainStep s c cs | Some (v,ys) \<Rightarrow> emitI s (Plain v) 59 ys)"
   by (auto split: option.splits prod.splits simp: plain intro: ep)
 have cond: "live_chars t x \<Longrightarrow> live_chars t y \<Longrightarrow> live_chars t (if b then x else y)" for b x y
   by (cases b) simp_all
 show ?thesis
   unfolding nextInline_def
   by (intro cond escape punct ent plain live_code[OF h w] live_angle[OF h cs]
         live_marker[OF h c] live_open[OF h w] live_open[OF h cs] live_close[OF h cs] live_space[OF h w])
qed

lemma live_scan:
 assumes h: "live_chars t s" and v: "valid_ref_word t (suffixI s)"
 shows "live_chars t (scanState n t ks s)"
 using h v
proof (induction n arbitrary: s)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases "suffixI s")
  case Nil then show ?thesis using Suc.prems(1) by simp
 next
  case (Cons c cs)
  have w: "valid_ref_word t (c#cs)" using Suc.prems(2) Cons by simp
  obtain zs where z: "cs = zs @ suffixI (nextInline t ks s c cs)"
     using nextInline_suffix[of cs t ks s c] by blast
  have v': "valid_ref_word t (suffixI (nextInline t ks s c cs))"
    using w by (subst (asm) z) auto
  show ?thesis using Suc.IH[OF live_next[OF Suc.prems(1) w] v'] by (simp add: Cons)
 qed
qed

theorem scan_letters:
 assumes h: "valid_ref_word t xs"
 shows "stack_letters (pieces (scanState n t ks (Scan xs lf [] 0 [] 0))) \<subseteq> ref_chars t"
proof -
 have "live_chars t (scanState n t ks (Scan xs lf [] 0 [] 0))"
   by (rule live_scan) (simp_all add: live_chars_def h)
 then show ?thesis unfolding live_chars_def by blast
qed

theorem inlines_letters:
 assumes h: "valid_ref_word t xs"
 shows "nodes_letters (inlines t ks xs) \<subseteq> ref_chars t"
 unfolding inlines_def
 by (rule reduce_letters) (use scan_letters[OF h, of "length xs" ks] in \<open>simp add: scan_state_projection\<close>)

end
