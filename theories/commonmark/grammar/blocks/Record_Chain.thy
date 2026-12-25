theory Record_Chain
  imports Container_Closing Opening_Chain_Push
begin

section \<open>Recording the container starts\<close>

fun start_beams :: "open_symbol \<Rightarrow> fr_sym option \<Rightarrow> beam list" where
  "start_beams QuoteOpen f = [BQuoteStart]"
| "start_beams (ItemOpen k c hi lo nd) f =
    (if (case f of None \<Rightarrow> False | Some x \<Rightarrow> fr_joins k c x) then [BItemStart]
     else [BListStart (if k then Some (hi,lo) else None), BItemStart])"

lemma start_beams_length: "length (start_beams x f) \<le> 2"
  by (cases x; simp split: if_splits)

locale record_codec = push_codec enc dec oenc odec + close_codec enc dec raw
  for enc :: "fr_sym \<Rightarrow> 'a" and dec oenc odec raw
begin

definition record_one :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "record_one p i j = (Predict (\<lambda>v. case v p of None \<Rightarrow> Silent | Some x \<Rightarrow>
     pushes j (map raw (start_beams (odec x) (map_option dec (v i))))) ;; push_open p i)"

definition record_chain :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "record_chain p i j = Repeat (Consume p) (\<lambda>v. v p \<noteq> None) (record_one p i j)"

lemma record_one_derives:
  assumes dis: "distinct [i,j,p]" and src: "s p = map oenc (x#xs)" and frames: "s i = map enc fs"
    and size: "length fs + 2 \<le> n" and budget: "length (s j) + 2 \<le> n"
  shows "derives n (record_one p i j) s [] (s(j := rev (map raw (start_beams x (map_option dec (peek s i)))) @ s j,
         p := map oenc xs, i := map enc (fr_push1 x fs)))"
proof -
  let ?ys = "map raw (start_beams x (map_option dec (peek s i)))"
  let ?s = "s(j := rev ?ys @ s j)"
  have a: "derives n (pushes j ?ys) s [] ?s"
    by (rule pushes_derives) (use budget start_beams_length[of x "map_option dec (peek s i)"] in simp)
  have b: "derives n (push_open p i) ?s [] (?s(p := map oenc xs, i := map enc (fr_push1 x fs)))"
    by (rule push_open_derives) (use dis src frames size in auto)
  have h: "peek s p = Some (oenc x)" by (simp add: peek_def src)
  show ?thesis unfolding record_one_def by (rule derives_seq0[OF _ b], rule derives.inspect) (simp only: h option.case odec_oenc a)
qed

end

end
