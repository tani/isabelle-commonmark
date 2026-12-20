theory Reference_Encoding
imports Reference_Space
begin

section \<open>Self-delimiting representation of the ordered definition tape\<close>

definition ref_field :: "glyphs \<Rightarrow> nat option list" where
 "ref_field xs = map Some xs @ [None]"

fun encode_refs :: "tape \<Rightarrow> nat option list" where
 "encode_refs [] = []"
| "encode_refs ((k,u,v)#ds) = ref_field k @ ref_field u @ ref_field v @ encode_refs ds"

lemma field_prefix [simp]:
 "ref_field xs @ a = ref_field ys @ b \<longleftrightarrow> xs=ys \<and> a=b"
 unfolding ref_field_def append_assoc
proof (induction xs arbitrary: ys)
 case Nil
 show ?case by (cases ys) simp_all
next
 case (Cons x xs)
 then show ?case by (cases ys) (simp_all add: conj_assoc)
qed

lemma ref_field_nonempty [simp]: "ref_field xs \<noteq> []"
 by (simp add: ref_field_def)

lemma ref_code_inject:
 "encode_refs ds = encode_refs es \<Longrightarrow> ds=es"
proof (induction ds arbitrary: es)
 case Nil
 then show ?case by (cases es) (auto simp: split_paired_all)
next
 case (Cons d ds)
 note h=Cons.prems and ih=Cons.IH
 obtain x y z where d: "d=(x,y,z)" by (metis prod.exhaust)
 show ?case
 proof (cases es)
  case Nil
  with d Cons.prems show ?thesis by simp
 next
  case (Cons w ws)
  obtain a b c where w: "w=(a,b,c)" by (metis prod.exhaust)
  with d Cons h have eq: "x=a \<and> y=b \<and> z=c \<and> encode_refs ds=encode_refs ws" by simp
  with ih d w Cons show ?thesis by auto
 qed
qed

lemma ref_code_length: "length (encode_refs ds) \<le> 3 * tape_mass ds"
proof (induction ds)
 case Nil
 show ?case by simp
next
 case (Cons d ds)
 obtain x y z where d: "d=(x,y,z)" by (metis prod.exhaust)
 show ?case using Cons.IH by (simp add: d ref_field_def tape_mass_def; arith)
qed

primrec dict_chars :: "dictionary \<Rightarrow> nat set" where
 "dict_chars Vacant = {}"
| "dict_chars (Branch l a b v r) = set v \<union> dict_chars l \<union> dict_chars r"

definition ref_chars :: "tables \<Rightarrow> nat set" where
 "ref_chars t = {..1114111} \<union> dict_chars (folding t) \<union> dict_chars (entities t)"

definition ref_alphabet :: "tables \<Rightarrow> nat option set" where
 "ref_alphabet t = insert None (Some ` (ref_chars t))"

lemma dict_chars_finite [simp]: "finite (dict_chars d)"
 by (induction d) simp_all

lemma finite_ref_chars [simp]: "finite (ref_chars t)"
 by (simp add: ref_chars_def)

lemma finite_ref_alphabet [simp]: "finite (ref_alphabet t)"
 by (simp add: ref_alphabet_def ref_chars_def)

lemma ref_lookup_chars: "lookupD d k = Some x \<Longrightarrow> set x \<subseteq> dict_chars d"
 by (induction d) (auto split: if_splits)

abbreviation valid_ref_word where "valid_ref_word t xs \<equiv> set xs \<subseteq> ref_chars t"

abbreviation tape_valid where "tape_valid t ds \<equiv> set (encode_refs ds) \<subseteq> ref_alphabet t"
lemma ref_chars_unicode: "{..1114111} \<subseteq> ref_chars t"
 by (auto simp: ref_chars_def)

lemma ref_word_tail:
 "ref_tail xs ys \<Longrightarrow> valid_ref_word t xs \<Longrightarrow> valid_ref_word t ys"
 by (auto simp: ref_tail_def)

lemma ref_word_tl: "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (tl xs)"
 by (rule ref_word_tail[OF ref_tail_tl])

lemma ref_word_gap: "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (gap xs)"
 by (rule ref_word_tail[OF ref_tail_gap])

lemma ref_word_at0: "valid_ref_word t xs \<Longrightarrow> at0 xs \<in> ref_chars t"
 by (cases xs) (auto simp: ref_chars_def)

lemma ref_numeric_chars:
 "numeric base limit xs = Some (v,ys) \<Longrightarrow> valid_ref_word t v"
 by (auto simp: numeric_def Let_def ref_chars_def scalar_range split: if_splits)

lemma ref_entity_chars:
 "entity t xs = Some (v,ys) \<Longrightarrow> valid_ref_word t v"
proof (cases "at0 xs=35")
 case True
 then show "entity t xs = Some (v,ys) \<Longrightarrow> valid_ref_word t v"
   by (auto simp: entity_def split: if_splits dest!: ref_numeric_chars[where t=t])
next
 case False
 then show "entity t xs = Some (v,ys) \<Longrightarrow> valid_ref_word t v"
   by (auto simp: entity_def Let_def ref_chars_def split: if_splits dest!: ref_lookup_chars)
qed

lemma ref_decode_chars:
 assumes "valid_ref_word t xs" "valid_ref_word t acc"
 shows "valid_ref_word t (decodeEsc n t xs acc)"
 using assms
proof (induction n arbitrary: xs acc)
 case 0
 then show ?case by simp
next
 case (Suc n)
 show ?case
 proof (cases xs)
  case Nil
  then show ?thesis using Suc.prems by simp
 next
  case (Cons c cs)
  have cs: "valid_ref_word t cs" "c \<in> ref_chars t" using Suc.prems Cons by auto
  have h1: "valid_ref_word t (decodeEsc n t (tl cs) (at0 cs#acc))"
    by (rule Suc.IH[OF ref_word_tl[OF cs(1)]]) (simp add: ref_word_at0[OF cs(1)] Suc.prems)
  have h2: "valid_ref_word t (decodeEsc n t cs (c#acc))"
    by (rule Suc.IH[OF cs(1)]) (simp add: cs Suc.prems)
  have h3: "valid_ref_word t (decodeEsc n t ys (rev v@acc))"
    if "entity t cs = Some (v,ys)" for v ys
  proof -
   have "ref_tail cs ys" unfolding ref_tail_def by (rule entity_suffix[OF that])
   then show ?thesis by (rule Suc.IH[OF ref_word_tail[OF _ cs(1)]]) (simp add: ref_entity_chars[OF that] Suc.prems)
  qed
  show ?thesis unfolding Cons using h1 h2 h3 by (auto split: if_splits option.splits prod.splits)
 qed
qed

lemma ref_unescape_chars:
 "valid_ref_word t xs \<Longrightarrow> valid_ref_word t (unescape t xs)"
 unfolding unescape_def by (rule ref_decode_chars) simp_all

lemma ref_fold_chars:
 "c \<in> ref_chars t \<Longrightarrow> valid_ref_word t (casefold t c)"
 by (auto simp: casefold_def lower_def ref_chars_def split: if_splits option.splits dest!: ref_lookup_chars)

lemma ref_collapse_chars:
 assumes "valid_ref_word t xs" "valid_ref_word t acc"
 shows "valid_ref_word t (collapse xs pending acc)"
 using assms
proof (induction xs arbitrary: acc pending)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have sp: "sp \<in> ref_chars t" by (simp add: ref_chars_def)
 have cs: "valid_ref_word t cs" and c: "c \<in> ref_chars t" using Cons.prems by auto
 have x: "valid_ref_word t (collapse cs (acc\<noteq>[]) acc)" by (rule Cons.IH[OF cs Cons.prems(2)])
 have y: "valid_ref_word t (collapse cs False (c#(if pending then sp#acc else acc)))"
   by (rule Cons.IH[OF cs]) (cases pending; simp add: sp c Cons.prems)
 show ?case by (simp only: collapse.simps; split if_split; simp only: x y; blast)
qed

lemma ref_enclosed_chars:
 assumes "enclosed xs stop banned title esc acc = Some (raw,ys)"
      "valid_ref_word t xs" "valid_ref_word t acc"
 shows "valid_ref_word t raw"
 using assms
proof (induction xs arbitrary: acc esc)
 case Nil
 then show ?case by simp
next
 case (Cons c cs)
 have cs: "valid_ref_word t cs" and a: "valid_ref_word t (c#acc)" using Cons.prems by auto
 have step: "valid_ref_word t raw" if "enclosed cs stop banned title b (c#acc)=Some (raw,ys)" for b
   by (rule Cons.IH[OF that cs a])
 show ?case using Cons.prems(1,3) step[of False] step[of "c=slash"]
   by (simp only: enclosed.simps split: if_splits; auto)
qed

lemma ref_balanced_chars:
 assumes "balanced xs depth esc acc = Some (raw,ys)"
     "valid_ref_word t xs" "valid_ref_word t acc"
 shows "valid_ref_word t raw"
 using assms
proof (induction xs arbitrary: acc esc depth)
 case Nil
 then show ?case by (auto split: if_splits)
next
 case (Cons c cs)
 have cs: "valid_ref_word t cs" and a: "valid_ref_word t (c#acc)" using Cons.prems by auto
 have step: "valid_ref_word t raw" if "balanced cs k b (c#acc)=Some (raw,ys)" for k b
   by (rule Cons.IH[OF that cs a])
 show ?case using Cons.prems(1,3) step[of depth False] step[of "if c=40 then depth+1 else if c=41 then depth-1 else depth" "c=slash"]
   by (simp only: balanced.simps split: if_splits; auto)
qed

lemma ref_label_chars:
 assumes h: "label t xs = Some (k,ys)" and s: "valid_ref_word t xs"
 shows "valid_ref_word t k"
proof -
 obtain raw where r: "enclosed (tl xs) 93 [91] False False [] = Some (raw,ys)"
   "k = collapse (concat (map (casefold t) raw)) False []"
   using h by (auto simp: label_def guardP_def Let_def Option.bind_eq_Some_conv
                   split: if_splits)
 have v: "valid_ref_word t raw" by (rule ref_enclosed_chars[OF r(1) ref_word_tl[OF s]]) simp
 have chars: "valid_ref_word t (concat (map (casefold t) raw))"
   using v by (auto dest: ref_fold_chars[where t=t])
 show ?thesis unfolding r(2) by (rule ref_collapse_chars[OF chars]) simp
qed

lemma ref_destination_chars:
 assumes h: "destination t xs = Some (url,ys)" and s: "valid_ref_word t xs"
 shows "valid_ref_word t url"
proof -
 obtain raw where r: "(if at0 xs=60 then enclosed (tl xs) 62 [60,lf] False False []
     else balanced xs 0 False []) = Some (raw,ys)" "url=unescape t raw"
   using h unfolding destination_def by (auto simp: Option.bind_eq_Some_conv split: if_splits)
 have "valid_ref_word t raw" using r(1) s ref_word_tl[OF s]
   by (cases "at0 xs=60") (auto dest!: ref_enclosed_chars[where t=t] ref_balanced_chars[where t=t])
 then show ?thesis unfolding r(2) by (rule ref_unescape_chars)
qed

lemma ref_title_chars:
 assumes h: "titled t e url xs = Some ((u,v),ys)" and s: "valid_ref_word t xs"
 shows "u=url \<and> valid_ref_word t v"
proof -
 obtain raw zs q where r: "enclosed (tl (gap xs)) (if q=40 then 41 else q) [q] True False []=Some (raw,zs)"
    "u=url" "v=unescape t raw"
    using h unfolding titled_def Let_def by (auto simp: Option.bind_eq_Some_conv)
 have "valid_ref_word t raw"
   by (rule ref_enclosed_chars[OF r(1) ref_word_tl[OF ref_word_gap[OF s]]]) simp
 then show ?thesis unfolding r(2,3) by (simp add: ref_unescape_chars)
qed

lemma ref_body_chars:
 assumes h: "linkBody t e xs = Some ((u,v),ys)" and s: "valid_ref_word t xs"
 shows "valid_ref_word t u \<and> valid_ref_word t v"
proof -
 obtain url zs where d: "destination t xs=Some (url,zs)"
   "(titled t e url zs \<oplus>\<^sub>p map_option (\<lambda>zs. ((url,[]),zs)) (finish e zs)) = Some ((u,v),ys)"
   using h unfolding linkBody_def by (auto simp: Option.bind_eq_Some_conv)
 have a: "valid_ref_word t url" by (rule ref_destination_chars[OF d(1) s])
 have b: "valid_ref_word t zs" by (rule ref_word_tail[OF _ s]) (use destination_space[OF d(1)] in \<open>auto simp: ref_cost_def\<close>)
 show ?thesis
 proof (cases "titled t e url zs")
  case None
  with d(2) a show ?thesis by (auto simp: retry_def)
 next
  case (Some z)
  with d(2) have "titled t e url zs = Some ((u,v),ys)" by (simp add: retry_def)
  from ref_title_chars[OF this b] a show ?thesis by simp
 qed
qed

lemma ref_def_chars:
 assumes h: "referenceDef t xs = Some ((key,u,v),ys)" and s: "valid_ref_word t xs"
 shows "valid_ref_word t key \<and> valid_ref_word t u \<and> valid_ref_word t v \<and> valid_ref_word t ys"
proof -
 let ?src = "drop (length (runOf sp (take 3 xs))) xs"
 obtain rs where a: "label t ?src = Some (key,rs)"
     "linkBody t LineEnd (gap (tl rs)) = Some ((u,v),ys)"
   using h unfolding referenceDef_def by (auto simp: Option.bind_eq_Some_conv)
 have src: "valid_ref_word t ?src" by (rule ref_word_tail[OF ref_tail_drop s])
 have key: "valid_ref_word t key" by (rule ref_label_chars[OF a(1) src])
 have rs: "valid_ref_word t rs" by (rule ref_word_tail[OF _ src]) (use label_space[OF a(1)] in \<open>auto simp: ref_cost_def\<close>)
 have tail: "valid_ref_word t ys" by (rule ref_word_tail[OF _ s]) (use referenceDef_space[OF h] in \<open>auto simp: ref_cost_def\<close>)
 show ?thesis using key tail ref_body_chars[OF a(2) ref_word_gap[OF ref_word_tl[OF rs]]] by blast
qed

lemma ref_code_cons:
 assumes "valid_ref_word t k" "valid_ref_word t u" "valid_ref_word t v"
   "set (encode_refs ds) \<subseteq> ref_alphabet t"
 shows "set (encode_refs ((k,u,v)#ds)) \<subseteq> ref_alphabet t"
 using assms by (auto simp: ref_field_def ref_alphabet_def)

theorem definitions_alphabet:
 assumes h: "definitions n t ds xs = (ds',ys)"
    and q: "valid_ref_word t xs" "set (encode_refs ds) \<subseteq> ref_alphabet t"
 shows "set (encode_refs ds') \<subseteq> ref_alphabet t"
 using h q
proof (induction n arbitrary: ds xs)
 case 0
 then show ?case by auto
next
 case (Suc n)
 show ?case
 proof (cases "referenceDef t xs")
  case None
  with Suc.prems show ?thesis by auto
 next
  case (Some z)
  obtain k u v rs where z: "z=((k,u,v),rs)" by (metis prod.exhaust)
  have a: "referenceDef t xs = Some ((k,u,v),rs)" using Some z by simp
  have b: "definitions n t ((k,u,v)#ds) rs = (ds',ys)" using a Suc.prems by simp
  have ch: "valid_ref_word t k" "valid_ref_word t u" "valid_ref_word t v" "valid_ref_word t rs"
    using ref_def_chars[OF a Suc.prems(2)] by blast+
  show ?thesis by (rule Suc.IH[OF b ch(4) ref_code_cons[OF ch(1,2,3) Suc.prems(3)]])
 qed
qed

theorem definitions_encoding:
 assumes h: "definitions n t [] xs = (ds,ys)" and s: "set xs \<subseteq> {..1114111}"
 shows "finite (ref_alphabet t) \<and> set (encode_refs ds) \<subseteq> ref_alphabet t \<and>
        length (encode_refs ds) \<le> 3 * refK t * length xs"
proof -
 have a: "valid_ref_word t xs" using s by (auto simp: ref_chars_def)
 have b: "set (encode_refs ds) \<subseteq> ref_alphabet t" by (rule definitions_alphabet[OF h a]) simp
 have c: "tape_mass ds \<le> refK t * length xs" using definitions_mass[OF h] by (simp; arith)
 show ?thesis using b c ref_code_length[of ds] by (simp add: mult.assoc; arith)
qed

lemma ref_reference_chars:
 assumes h: "reference t ks raw xs = Some (d,ys)" and v: "valid_ref_word t raw" "valid_ref_word t xs"
 shows "\<exists>k. d = Indirect k \<and> valid_ref_word t k"
proof (cases "label t xs")
 case None
 have x: "label t raw \<noteq> None" using h None by (cases "label t raw") (auto simp: reference_def)
 obtain k rs where r: "label t raw = Some (k,rs)" using x by (cases "label t raw") auto
 have eq: "d=Indirect k" using h unfolding reference_def None r by (simp add: guardP_def split: if_splits)
 show ?thesis using eq ref_label_chars[OF r v(1)] by blast
next
 case (Some z)
 obtain k rs where r: "label t xs = Some (k,rs)" using Some by (cases z) auto
 have eq: "d=Indirect k" using h unfolding reference_def r by (simp add: guardP_def split: if_splits)
 show ?thesis using eq ref_label_chars[OF r v(2)] by blast
qed

lemma ref_linkEnd_chars:
 assumes h: "linkEnd t ks raw xs = Some ((d,c),ys)" and v: "valid_ref_word t raw" "valid_ref_word t xs"
 shows "(case d of Direct (u,v) \<Rightarrow> valid_ref_word t u \<and> valid_ref_word t v | Indirect k \<Rightarrow> valid_ref_word t k)"
proof (cases "inlineTarget t xs")
 case None
 with h have "reference t ks raw xs = Some (d,ys)" by (auto simp: linkEnd_def retry_def)
 from ref_reference_chars[OF this v] show ?thesis by auto
next
 case (Some z)
 with h obtain u w where a: "inlineTarget t xs=Some ((u,w),ys)" "d=Direct (u,w)"
    by (auto simp: linkEnd_def retry_def split: prod.splits)
 have s: "valid_ref_word t (gap (tl xs))" by (rule ref_word_gap[OF ref_word_tl[OF v(2)]])
 show ?thesis using a(1) unfolding a(2) inlineTarget_def Let_def
    by (auto split: if_splits dest: ref_body_chars[OF _ s])
qed

lemma ref_code_append:
 "encode_refs (ds@es) = encode_refs ds @ encode_refs es"
proof (induction ds)
 case Nil
 show ?case by simp
next
 case (Cons d ds)
 obtain x y z where d: "d=(x,y,z)" by (metis prod.exhaust)
 show ?case by (simp add: d Cons.IH)
qed

lemma ref_code_set_rev:
 "set (encode_refs (rev ds)) = set (encode_refs ds)"
proof (induction ds)
 case Nil
 show ?case by simp
next
 case (Cons d ds)
 obtain x y z where d: "d=(x,y,z)" by (metis prod.exhaust)
 show ?case by (auto simp: d Cons.IH ref_code_append)
qed

lemma tape_valid_rev [simp]: "tape_valid t (rev ds) = tape_valid t ds"
 by (simp add: ref_code_set_rev)
lemma tape_valid_nil [simp]: "tape_valid t []"
 by simp

lemma ref_valid_trim:
 assumes "valid_ref_word t xs"
 shows "valid_ref_word t (trim xs)"
proof -
 have d: "valid_ref_word t (dropWhile white xs)" by (rule ref_word_tail[OF ref_tail_dwhile assms])
 have r: "valid_ref_word t (rev (dropWhile white xs))" using d by simp
 have q: "valid_ref_word t (dropWhile white (rev (dropWhile white xs)))"
   by (rule ref_word_tail[OF ref_tail_dwhile r])
 show ?thesis using q by (simp add: trim_def rtrim_def)
qed

lemma definitions_valid:
 assumes s: "set xs \<subseteq> ref_chars t" and d: "tape_valid t ds" and h: "definitions n t ds xs = (env,tx)"
 shows "set tx \<subseteq> ref_chars t \<and> tape_valid t env"
proof -
 have a: "tape_valid t env" by (rule definitions_alphabet[OF h s d])
 have "valid_ref_word t tx" using h s
 proof (induction n arbitrary: ds xs)
  case 0
  then show ?case by (simp; metis ref_valid_trim)
 next
  case (Suc n)
  show ?case
  proof (cases "referenceDef t xs")
   case None
   with Suc.prems ref_valid_trim[OF Suc.prems(2)] show ?thesis by auto
  next
   case (Some z)
   obtain k u v rs where z: "z=((k,u,v),rs)" by (metis prod.exhaust)
   have b: "referenceDef t xs = Some ((k,u,v),rs)" using Some z by simp
   have c: "definitions n t ((k,u,v)#ds) rs = (env,tx)" using b Suc.prems by simp
   show ?thesis by (rule Suc.IH[OF c]) (use ref_def_chars[OF b Suc.prems(2)] in blast)
  qed
 qed
 then show ?thesis using a by blast
qed

end
